import OMAStatements.S_oeis_a321309

open OMA.S_oeis_a321309

namespace OMA.P_oeis_a321309

/-! ## Part 1: Basic properties of `graphProb`, `longestPathLen`, and Fekete subadditivity -/

private lemma sum_bool_prod {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ g : α → Bool, (∏ a : α, if g a then p else 1 - p) = 1 := by
  have h := Fintype.prod_sum (fun (_ : α) (b : Bool) => if b then p else 1 - p)
  rw [← h]
  apply Finset.prod_eq_one
  intro a _
  simp

private lemma graphProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Edge n → Bool) : 0 ≤ graphProb n p g := by
  unfold graphProb
  apply Finset.prod_nonneg
  intro e _
  cases g e <;> simp <;> linarith

private lemma sum_graphProb (n : ℕ) (p : ℝ) :
    ∑ g : Edge n → Bool, graphProb n p g = 1 :=
  sum_bool_prod p

private lemma hasIncreasingPath_strictMono {n k : ℕ} {g : Edge n → Bool}
    {f : Fin (k + 1) → Fin n}
    (hf : ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true) :
    StrictMono f := by
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  intro i
  exact (hf i).1

private lemma hasIncreasingPath_lt {n k : ℕ} {g : Edge n → Bool} (h : HasIncreasingPath g k) :
    k < n := by
  rcases h with ⟨f, hf⟩
  have hsm := hasIncreasingPath_strictMono hf
  have hcard : Fintype.card (Fin (k + 1)) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hsm.injective
  simp only [Fintype.card_fin] at hcard
  omega

private lemma bddAbove_hasIncreasingPath {n : ℕ} (g : Edge n → Bool) :
    BddAbove { k : ℕ | HasIncreasingPath g k } :=
  ⟨n, fun _ hk => Nat.le_of_lt (hasIncreasingPath_lt hk)⟩

private lemma hasIncreasingPath_zero {n : ℕ} (hn : 0 < n) (g : Edge n → Bool) :
    HasIncreasingPath g 0 :=
  ⟨fun _ => ⟨0, hn⟩, fun i => Fin.elim0 i⟩

private lemma longestPathLen_le_of_forall {n m : ℕ} {g : Edge n → Bool}
    (h : ∀ k, HasIncreasingPath g k → k ≤ m) : longestPathLen g ≤ m := by
  unfold longestPathLen
  by_cases hne : { k : ℕ | HasIncreasingPath g k }.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le m

private lemma le_longestPathLen {n k : ℕ} {g : Edge n → Bool} (h : HasIncreasingPath g k) :
    k ≤ longestPathLen g :=
  le_csSup (bddAbove_hasIncreasingPath g) h

private lemma hasIncreasingPath_longestPathLen {n : ℕ} (hn : 0 < n) (g : Edge n → Bool) :
    HasIncreasingPath g (longestPathLen g) :=
  Nat.sSup_mem ⟨0, hasIncreasingPath_zero hn g⟩ (bddAbove_hasIncreasingPath g)

private lemma longestPathLen_zero_graph (g : Edge 0 → Bool) : longestPathLen g = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply longestPathLen_le_of_forall
  intro k hk
  exact absurd (hasIncreasingPath_lt hk) (Nat.not_lt_zero k)

private def restrictLeft {m n : ℕ} (g : Edge (m + n) → Bool) : Edge m → Bool :=
  fun e => g ⟨(Fin.castAdd n e.1.1, Fin.castAdd n e.1.2), by
    exact Fin.lt_def.mpr (Fin.lt_def.mp e.2)⟩

private def restrictRight {m n : ℕ} (g : Edge (m + n) → Bool) : Edge n → Bool :=
  fun e => g ⟨(Fin.natAdd m e.1.1, Fin.natAdd m e.1.2), by
    exact Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp e.2) m)⟩

private lemma longestPathLen_subadditive {m n : ℕ} (g : Edge (m + n) → Bool) :
    longestPathLen g + 1 ≤ (longestPathLen (restrictLeft g) + 1) +
      (longestPathLen (restrictRight g) + 1) := by
  by_cases hmn : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    simp [longestPathLen_zero_graph]
  · have hpos : 0 < m + n := Nat.pos_of_ne_zero hmn
    set k := longestPathLen g with hk_def
    have hk_path : HasIncreasingPath g k := by rw [hk_def]; exact hasIncreasingPath_longestPathLen hpos g
    rcases hk_path with ⟨f, hf⟩
    have hsm := hasIncreasingPath_strictMono hf
    -- Case 1: all vertices < m
    by_cases hallL : ∀ j : Fin (k + 1), (f j).val < m
    · have hL : HasIncreasingPath (restrictLeft g) k := by
        refine ⟨fun j => ⟨(f j).val, hallL j⟩, fun i => ?_⟩
        rcases hf i with ⟨hlt, hge⟩
        refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), ?_⟩
        simpa [restrictLeft] using hge
      have := le_longestPathLen hL
      omega
    -- Case 2: all vertices ≥ m
    · by_cases hallR : ∀ j : Fin (k + 1), m ≤ (f j).val
      · have hR : HasIncreasingPath (restrictRight g) k := by
          refine ⟨fun j => ⟨(f j).val - m, by have := (f j).isLt; have := hallR j; omega⟩, fun i => ?_⟩
          rcases hf i with ⟨hlt, hge⟩
          have h1 := hallR i.castSucc
          have h2 := hallR i.succ
          have hltv : (f i.castSucc).val < (f i.succ).val := Fin.lt_def.mp hlt
          refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
          have heq1 : Fin.natAdd m ⟨(f i.castSucc).val - m, by have := (f i.castSucc).isLt; omega⟩ = f i.castSucc := by
            ext; simp [Fin.natAdd]; omega
          have heq2 : Fin.natAdd m ⟨(f i.succ).val - m, by have := (f i.succ).isLt; omega⟩ = f i.succ := by
            ext; simp [Fin.natAdd]; omega
          simpa [restrictRight, heq1, heq2] using hge
        have := le_longestPathLen hR
        omega
      -- Case 3: crosses from < m to ≥ m
      · push Not at hallL hallR
        rcases hallR with ⟨j0, hj0⟩
        rcases hallL with ⟨j1, hj1⟩
        have h0_lt : (f 0).val < m := by
          by_cases h0 : (0 : Fin (k + 1)) = j0
          · rw [h0]; exact hj0
          · exact lt_trans (Fin.lt_def.mp (hsm (Fin.pos_of_ne_zero (Ne.symm h0)))) hj0
        have hlast_ge : m ≤ (f (Fin.last k)).val := by
          by_cases hlast : j1 = Fin.last k
          · rw [← hlast]; exact hj1
          · exact le_trans hj1 (le_of_lt (Fin.lt_def.mp (hsm (lt_of_le_of_ne (Fin.le_last j1) hlast))))
        -- Find first index r with m ≤ (f r).val
        let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => m ≤ (f j).val)
        have hSne : S.Nonempty := ⟨Fin.last k, by simp [S, hlast_ge]⟩
        let r := S.min' hSne
        have hr_mem : r ∈ S := Finset.min'_mem S hSne
        have hr_ge : m ≤ (f r).val := (Finset.mem_filter.mp hr_mem).2
        have hr_pos : 0 < r.val := by
          by_contra h0
          have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [hr0] at hr_ge
          omega
        -- Left path: 0, ..., r - 1 (length r.val - 1)
        have hL : HasIncreasingPath (restrictLeft g) (r.val - 1) := by
          refine ⟨fun j => ⟨(f ⟨j.val, by omega⟩).val, ?_⟩, fun i => ?_⟩
          · by_contra hge
            push Not at hge
            have hmem : (⟨j.val, by omega⟩ : Fin (k + 1)) ∈ S := by simp [S, hge]
            have hle := Finset.min'_le S _ hmem
            have : r.val ≤ j.val := hle
            omega
          · have hi_lt : i.val < k := by omega
            rcases hf ⟨i.val, hi_lt⟩ with ⟨hlt, hge⟩
            refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), ?_⟩
            simpa [restrictLeft] using hge
        -- Right path: r, ..., k (length k - r.val)
        have hR : HasIncreasingPath (restrictRight g) (k - r.val) := by
          refine ⟨fun j => ⟨(f ⟨r.val + j.val, by omega⟩).val - m, by
            have := (f ⟨r.val + j.val, by omega⟩).isLt; omega⟩, fun i => ?_⟩
          have hi_lt : r.val + i.val < k := by omega
          rcases hf ⟨r.val + i.val, hi_lt⟩ with ⟨hlt, hge⟩
          have hge1 : m ≤ (f ⟨r.val + i.val, by omega⟩).val := by
            by_cases h0 : i.val = 0
            · simpa [h0] using hr_ge
            · exact le_trans hr_ge (le_of_lt (Fin.lt_def.mp (hsm (show r < ⟨r.val + i.val, by omega⟩ from
                Fin.lt_def.mpr (by dsimp; omega)))))
          have hge2 : m ≤ (f ⟨r.val + (i.val + 1), by omega⟩).val :=
            le_trans hr_ge (le_of_lt (Fin.lt_def.mp (hsm (show r < ⟨r.val + (i.val + 1), by omega⟩ from
              Fin.lt_def.mpr (by dsimp; omega)))))
          have hcs : (⟨r.val + i.val, hi_lt⟩ : Fin k).castSucc = ⟨r.val + i.val, by omega⟩ := rfl
          have hsc : (⟨r.val + i.val, hi_lt⟩ : Fin k).succ = ⟨r.val + (i.val + 1), by omega⟩ := by
            ext; dsimp; omega
          have hltv : (f ⟨r.val + i.val, by omega⟩).val < (f ⟨r.val + (i.val + 1), by omega⟩).val := by
            have := Fin.lt_def.mp hlt
            rw [hcs, hsc] at this
            exact this
          refine ⟨Fin.lt_def.mpr (by dsimp; omega), ?_⟩
          have heq1 : Fin.natAdd m ⟨(f ⟨r.val + i.val, by omega⟩).val - m, by
              have := (f ⟨r.val + i.val, by omega⟩).isLt; omega⟩ =
              f (⟨r.val + i.val, hi_lt⟩ : Fin k).castSucc := by
            rw [hcs]; ext; simp [Fin.natAdd]; omega
          have heq2 : Fin.natAdd m ⟨(f ⟨r.val + (i.val + 1), by omega⟩).val - m, by
              have := (f ⟨r.val + (i.val + 1), by omega⟩).isLt; omega⟩ =
              f (⟨r.val + i.val, hi_lt⟩ : Fin k).succ := by
            rw [hsc]; ext; simp [Fin.natAdd]; omega
          simpa [restrictRight, heq1, heq2] using hge
        have hL_le := le_longestPathLen hL
        have hR_le := le_longestPathLen hR
        omega

private def edgeSplitEquiv (m n : ℕ) :
    Edge (m + n) ≃ Edge m ⊕ Edge n ⊕ (Fin m × Fin n) where
  toFun e :=
    if h1 : e.1.1.val < m then
      if h2 : e.1.2.val < m then
        Sum.inl ⟨(⟨e.1.1.val, h1⟩, ⟨e.1.2.val, h2⟩), Fin.lt_def.mpr (Fin.lt_def.mp e.2)⟩
      else
        Sum.inr (Sum.inr (⟨e.1.1.val, h1⟩, ⟨e.1.2.val - m, by have := e.1.2.isLt; omega⟩))
    else
      Sum.inr (Sum.inl ⟨(⟨e.1.1.val - m, by have := e.1.1.isLt; omega⟩,
        ⟨e.1.2.val - m, by have := e.1.2.isLt; omega⟩),
        Fin.lt_def.mpr (by have := Fin.lt_def.mp e.2; dsimp; omega)⟩)
  invFun s :=
    match s with
    | Sum.inl e => ⟨(Fin.castAdd n e.1.1, Fin.castAdd n e.1.2), Fin.lt_def.mpr (Fin.lt_def.mp e.2)⟩
    | Sum.inr (Sum.inl e) => ⟨(Fin.natAdd m e.1.1, Fin.natAdd m e.1.2),
        Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp e.2) m)⟩
    | Sum.inr (Sum.inr p) => ⟨(Fin.castAdd n p.1, Fin.natAdd m p.2),
        Fin.lt_def.mpr (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)⟩
  left_inv e := by
    ext
    · dsimp
      split_ifs with h1 h2 <;> (simp [Fin.castAdd, Fin.natAdd]; try omega)
    · dsimp
      split_ifs with h1 h2 <;> (simp [Fin.castAdd, Fin.natAdd]; try omega)
  right_inv s := by
    rcases s with e | (e | p)
    · dsimp
      have h1 : e.1.1.val < m := e.1.1.isLt
      have h2 : e.1.2.val < m := e.1.2.isLt
      simp [h1, h2]
    · dsimp
      have h1 : ¬ (m + e.1.1.val < m) := by omega
      simp [h1]
    · dsimp
      have h1 : p.1.val < m := p.1.isLt
      have h2 : ¬ (m + p.2.val < m) := by omega
      simp [h1, h2]

private lemma expectedLongestPath_subadditive {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    expectedLongestPath (m + n) p + 1 ≤
      (expectedLongestPath m p + 1) + (expectedLongestPath n p + 1) := by
  have hsum1 : expectedLongestPath (m + n) p + 1 =
      ∑ g : Edge (m + n) → Bool, graphProb (m + n) p g * ((longestPathLen g : ℝ) + 1) := by
    unfold expectedLongestPath
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_graphProb]
  rw [hsum1]
  have hle : ∑ g : Edge (m + n) → Bool, graphProb (m + n) p g * ((longestPathLen g : ℝ) + 1) ≤
      ∑ g : Edge (m + n) → Bool, graphProb (m + n) p g *
        (((longestPathLen (restrictLeft g) : ℝ) + 1) +
         ((longestPathLen (restrictRight g) : ℝ) + 1)) := by
    apply Finset.sum_le_sum
    intro g _
    apply mul_le_mul_of_nonneg_left _ (graphProb_nonneg (m + n) hp0 hp1 g)
    exact_mod_cast longestPathLen_subadditive g
  refine le_trans hle ?_
  -- Reindex g : Edge (m + n) → Bool by (gL, gR, gC)
  let eqv : (Edge (m + n) → Bool) ≃ ((Edge m → Bool) × (Edge n → Bool) × (Fin m × Fin n → Bool)) :=
    (Equiv.arrowCongr (edgeSplitEquiv m n) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))
  rw [← Equiv.sum_comp eqv.symm]
  have hprob : ∀ x : (Edge m → Bool) × (Edge n → Bool) × (Fin m × Fin n → Bool),
      graphProb (m + n) p (eqv.symm x) =
        graphProb m p x.1 * (graphProb n p x.2.1 * (∏ e : Fin m × Fin n, if x.2.2 e then p else 1 - p)) := by
    intro ⟨gL, gR, gC⟩
    unfold graphProb
    rw [← Equiv.prod_comp (edgeSplitEquiv m n).symm]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [eqv]
  have hL : ∀ x : (Edge m → Bool) × (Edge n → Bool) × (Fin m × Fin n → Bool),
      restrictLeft (eqv.symm x) = x.1 := by
    intro ⟨gL, gR, gC⟩; funext e
    dsimp [restrictLeft, eqv, edgeSplitEquiv]
    have h1 : e.1.1.val < m := e.1.1.isLt
    have h2 : e.1.2.val < m := e.1.2.isLt
    simp [Fin.castAdd, h1, h2]
  have hR : ∀ x : (Edge m → Bool) × (Edge n → Bool) × (Fin m × Fin n → Bool),
      restrictRight (eqv.symm x) = x.2.1 := by
    intro ⟨gL, gR, gC⟩; funext e
    dsimp [restrictRight, eqv, edgeSplitEquiv]
    have h1 : ¬ (m + e.1.1.val < m) := by omega
    simp [Fin.natAdd, h1]
  simp_rw [hprob, hL, hR]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hC : ∀ (gL : Edge m → Bool) (gR : Edge n → Bool),
      ∑ gC : Fin m × Fin n → Bool,
        graphProb m p gL * (graphProb n p gR * (∏ e : Fin m × Fin n, if gC e then p else 1 - p)) *
          ((longestPathLen gL : ℝ) + 1 + ((longestPathLen gR : ℝ) + 1)) =
      graphProb m p gL * graphProb n p gR *
        (((longestPathLen gL : ℝ) + 1) + ((longestPathLen gR : ℝ) + 1)) := by
    intro gL gR
    have h1 : ∀ gC : Fin m × Fin n → Bool,
        graphProb m p gL * (graphProb n p gR * (∏ e : Fin m × Fin n, if gC e then p else 1 - p)) *
          ((longestPathLen gL : ℝ) + 1 + ((longestPathLen gR : ℝ) + 1)) =
        (∏ e : Fin m × Fin n, if gC e then p else 1 - p) *
          (graphProb m p gL * graphProb n p gR *
            (((longestPathLen gL : ℝ) + 1) + ((longestPathLen gR : ℝ) + 1))) := fun _ => by ring
    simp_rw [h1, ← Finset.sum_mul, sum_bool_prod, one_mul]
  simp_rw [hC]
  have hsplit : ∀ (gL : Edge m → Bool),
      ∑ gR : Edge n → Bool,
        graphProb m p gL * graphProb n p gR *
          (((longestPathLen gL : ℝ) + 1) + ((longestPathLen gR : ℝ) + 1)) =
      graphProb m p gL * ((longestPathLen gL : ℝ) + 1) +
        graphProb m p gL * (expectedLongestPath n p + 1) := by
    intro gL
    have h1 : ∀ gR : Edge n → Bool,
        graphProb m p gL * graphProb n p gR *
          (((longestPathLen gL : ℝ) + 1) + ((longestPathLen gR : ℝ) + 1)) =
        graphProb n p gR * (graphProb m p gL * ((longestPathLen gL : ℝ) + 1)) +
        graphProb m p gL * (graphProb n p gR * ((longestPathLen gR : ℝ) + 1)) := fun _ => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_graphProb, one_mul, ← Finset.mul_sum]
    have hRsum : ∑ gR : Edge n → Bool, graphProb n p gR * ((longestPathLen gR : ℝ) + 1) =
        expectedLongestPath n p + 1 := by
      unfold expectedLongestPath
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, sum_graphProb]
    rw [hRsum]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_graphProb, one_mul]
  have hLsum : ∑ gL : Edge m → Bool, graphProb m p gL * ((longestPathLen gL : ℝ) + 1) =
      expectedLongestPath m p + 1 := by
    unfold expectedLongestPath
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_graphProb]
  rw [hLsum]

private lemma expectedLongestPath_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ expectedLongestPath n p := by
  unfold expectedLongestPath
  apply Finset.sum_nonneg
  intro g _
  exact mul_nonneg (graphProb_nonneg n hp0 hp1 g) (Nat.cast_nonneg _)

private lemma tendsto_growthRate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => expectedLongestPath n p / (n : ℝ))
      Filter.atTop (nhds (growthRate p)) := by
  let u : ℕ → ℝ := fun n => expectedLongestPath n p + 1
  have hsub : Subadditive u := fun m n => expectedLongestPath_subadditive hp0 hp1 m n
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (by linarith [expectedLongestPath_nonneg hp0 hp1 n]) (Nat.cast_nonneg n)
  have htu : Filter.Tendsto (fun n : ℕ => u n / (n : ℝ)) Filter.atTop (nhds hsub.lim) :=
    hsub.tendsto_lim hbdd
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hdiff : Filter.Tendsto (fun n : ℕ => expectedLongestPath n p / (n : ℝ))
      Filter.atTop (nhds (hsub.lim - 0)) := by
    have heq : (fun n : ℕ => expectedLongestPath n p / (n : ℝ)) =
        (fun n : ℕ => u n / (n : ℝ) - (1 : ℝ) / (n : ℝ)) := by
      funext n; dsimp [u]; rw [add_div, add_sub_cancel_right]
    rw [heq]
    exact htu.sub hinv
  rw [sub_zero] at hdiff
  have hlim : growthRate p = hsub.lim := hdiff.limUnder_eq
  rw [hlim]
  exact hdiff



/-! ## Part 2: Truncated geometric distribution, `ibmStep`, and exact DAG-to-IBM coupling -/

private def truncGeomProb (B : ℕ) (q : ℝ) (k : Fin (B + 1)) : ℝ :=
  if k.val < B then (1 - q) * q ^ k.val else q ^ B

private def truncGeomProdProb (B T : ℕ) (q : ℝ) (ξ : Fin T → Fin (B + 1)) : ℝ :=
  ∏ t : Fin T, truncGeomProb B q (ξ t)

private lemma truncGeomProb_nonneg (B : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k : Fin (B + 1)) : 0 ≤ truncGeomProb B q k := by
  unfold truncGeomProb
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg hq0 _)
  · exact pow_nonneg hq0 _

private lemma truncGeomProdProb_nonneg (B T : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ξ : Fin T → Fin (B + 1)) : 0 ≤ truncGeomProdProb B T q ξ :=
  Finset.prod_nonneg fun t _ => truncGeomProb_nonneg B hq0 hq1 (ξ t)

private lemma truncGeomProb_le_pow (B : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (k : Fin (B + 1)) : truncGeomProb B q k ≤ q ^ k.val := by
  unfold truncGeomProb
  split_ifs with h
  · nlinarith [pow_nonneg hq0 k.val]
  · have hkeq : k.val = B := by omega
    rw [hkeq]

private lemma sum_truncGeomProb_ge (B : ℕ) (q : ℝ) (a : ℕ) (ha : a ≤ B) :
    ∑ k : Fin (B + 1), (if a ≤ k.val then truncGeomProb B q k else 0) = q ^ a := by
  induction B generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp [truncGeomProb]
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlast : a = B + 1
    · subst hlast
      have h0 : ∑ x : Fin (B + 1), (if B + 1 ≤ x.castSucc.val then truncGeomProb (B + 1) q x.castSucc else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hx : ¬ (B + 1 ≤ x.val) := by omega
        simp [hx]
      rw [h0, zero_add]
      simp [truncGeomProb]
    · have haB : a ≤ B := by omega
      have hterm : (if a ≤ (Fin.last (B + 1)).val then truncGeomProb (B + 1) q (Fin.last (B + 1)) else 0) = q ^ (B + 1) := by
        simp [truncGeomProb, ha]
      rw [hterm]
      have hsplit : ∑ x : Fin (B + 1), (if a ≤ x.castSucc.val then truncGeomProb (B + 1) q x.castSucc else 0) =
          (∑ x : Fin (B + 1), (if a ≤ x.val then truncGeomProb B q x else 0)) - q ^ (B + 1) := by
        have hdiff : ∀ x : Fin (B + 1),
            (if a ≤ x.castSucc.val then truncGeomProb (B + 1) q x.castSucc else 0) =
            (if a ≤ x.val then truncGeomProb B q x else 0) -
              (if x.val = B then q ^ (B + 1) else 0) := by
          intro x
          simp only [Fin.val_castSucc, truncGeomProb]
          by_cases hxB : x.val < B
          · have hxB1 : x.val < B + 1 := by omega
            have hne : x.val ≠ B := by omega
            simp [hxB, hxB1, hne]
          · have hxBeq : x.val = B := by omega
            rw [hxBeq]
            have hB1 : B < B + 1 := Nat.lt_succ_self B
            have hBn : ¬ (B < B) := lt_irrefl B
            simp only [haB, hB1, hBn, ↓reduceIte]
            ring
        simp_rw [hdiff, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single (Fin.last B)]
        · simp
        · intro b _ hb
          have : b.val ≠ B := fun h => hb (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplit, ih a haB]
      ring

private lemma sum_truncGeomProb (B : ℕ) (q : ℝ) :
    ∑ k : Fin (B + 1), truncGeomProb B q k = 1 := by
  have h := sum_truncGeomProb_ge B q 0 (Nat.zero_le B)
  simpa using h

private lemma sum_truncGeomProb_Ico (B : ℕ) (q : ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ B) :
    ∑ k : Fin (B + 1), (if a ≤ k.val ∧ k.val < b then truncGeomProb B q k else 0) =
      q ^ a - q ^ b := by
  have h1 := sum_truncGeomProb_ge B q a (le_trans hab hb)
  have h2 := sum_truncGeomProb_ge B q b hb
  have hsplit : ∀ k : Fin (B + 1),
      (if a ≤ k.val then truncGeomProb B q k else 0) =
      (if a ≤ k.val ∧ k.val < b then truncGeomProb B q k else 0) +
      (if b ≤ k.val then truncGeomProb B q k else 0) := by
    intro k
    by_cases hka : a ≤ k.val <;> by_cases hkb : k.val < b <;> (simp [hka, hkb]; try omega)
  have hsum : ∑ k : Fin (B + 1), (if a ≤ k.val then truncGeomProb B q k else 0) =
      ∑ k : Fin (B + 1), ((if a ≤ k.val ∧ k.val < b then truncGeomProb B q k else 0) +
        (if b ≤ k.val then truncGeomProb B q k else 0)) :=
    Finset.sum_congr rfl fun k _ => hsplit k
  rw [Finset.sum_add_distrib, h1, h2] at hsum
  linarith

private lemma sum_truncGeomProdProb (B T : ℕ) (q : ℝ) :
    ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ = 1 := by
  unfold truncGeomProdProb
  rw [← Fintype.prod_sum (fun (_ : Fin T) (k : Fin (B + 1)) => truncGeomProb B q k)]
  apply Finset.prod_eq_one
  intro t _
  exact sum_truncGeomProb B q

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if a ≤ x then x :: a :: as else a :: insertDesc x as

private lemma insertDesc_length (x : ℕ) (l : List ℕ) :
    (insertDesc x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold insertDesc
    split_ifs <;> simp [ih]

private lemma insertDesc_perm (x : ℕ) (l : List ℕ) :
    (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap x a as)

private lemma insertDesc_isDesc {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a as ih =>
    unfold insertDesc
    rw [List.pairwise_cons] at hl
    split_ifs with hax
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hax
      · exact le_trans (hl.1 y hy) hax
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro y hy
      have hy' : y ∈ x :: as := (insertDesc_perm x as).subset hy
      simp only [List.mem_cons] at hy'
      rcases hy' with rfl | hy'
      · omega
      · exact hl.1 y hy'

private lemma insertDesc_headD {x : ℕ} {l : List ℕ} :
    (insertDesc x l).headD 0 = max x (l.headD 0) := by
  cases l with
  | nil => simp [insertDesc]
  | cons a as =>
    unfold insertDesc
    split_ifs with hax
    · simp [max_eq_left hax]
    · simp [max_eq_right (le_of_not_ge hax)]

private lemma insertDesc_count (x y : ℕ) (l : List ℕ) :
    (insertDesc x l).count y = l.count y + if x = y then 1 else 0 := by
  have hp := insertDesc_perm x l
  rw [hp.count_eq, List.count_cons]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

private lemma pairwise_ge_eq_of_perm {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)) (hp : l₁.Perm l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a as)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : b ≤ a := by
        have hmem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hb
        · exact le_refl _
        · exact h₁.1 b hb
      have hba : a ≤ b := by
        have hmem : a ∈ b :: bs := hp.subset List.mem_cons_self
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | ha
        · exact le_refl _
        · exact h₂.1 a ha
      have heq : a = b := le_antisymm hba hab
      subst heq
      congr 1
      exact ih h₁.2 h₂.2 (hp.cons_inv)

private def sortDesc (l : List ℕ) : List ℕ :=
  l.foldr insertDesc []

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    exact (insertDesc_perm a (sortDesc as)).trans (ih.cons a)

private lemma sortDesc_isDesc (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons a as ih =>
    exact insertDesc_isDesc ih

private lemma sortDesc_insertDesc (x : ℕ) (l : List ℕ) :
    sortDesc (x :: l) = insertDesc x (sortDesc l) := rfl

private def ibmNextVal (l : List ℕ) (ξ : ℕ) : ℕ :=
  match l[ξ]? with
  | some v => v + 1
  | none => 0

private def ibmStep (l : List ℕ) (ξ : ℕ) : List ℕ :=
  insertDesc (ibmNextVal l ξ) l

private def ibmRun : (T : ℕ) → (Fin T → ℕ) → List ℕ
  | 0, _ => []
  | T + 1, ξ => ibmStep (ibmRun T (fun i => ξ i.castSucc)) (ξ (Fin.last T))

private lemma ibmRun_length (T : ℕ) (ξ : Fin T → ℕ) : (ibmRun T ξ).length = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [ibmRun, ibmStep, insertDesc_length, ih]

private lemma ibmRun_isDesc (T : ℕ) (ξ : Fin T → ℕ) : (ibmRun T ξ).Pairwise (· ≥ ·) := by
  induction T with
  | zero => simp [ibmRun]
  | succ T ih => exact insertDesc_isDesc (ih _)

/-- Length of the longest increasing path in `g` ending at vertex `v`. -/
private noncomputable def vertexDepth {n : ℕ} (g : Edge n → Bool) (v : Fin n) : ℕ :=
  sSup { k : ℕ | ∃ f : Fin (k + 1) → Fin n, f (Fin.last k) = v ∧
    ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true }

private lemma vertexDepth_bddAbove {n : ℕ} (g : Edge n → Bool) (v : Fin n) :
    BddAbove { k : ℕ | ∃ f : Fin (k + 1) → Fin n, f (Fin.last k) = v ∧
      ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true } := by
  refine ⟨n, fun k hk => ?_⟩
  rcases hk with ⟨f, _, hf⟩
  exact Nat.le_of_lt (hasIncreasingPath_lt ⟨f, hf⟩)

private lemma vertexDepth_zero_mem {n : ℕ} (g : Edge n → Bool) (v : Fin n) :
    0 ∈ { k : ℕ | ∃ f : Fin (k + 1) → Fin n, f (Fin.last k) = v ∧
      ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true } :=
  ⟨fun _ => v, rfl, fun i => Fin.elim0 i⟩

private lemma vertexDepth_mem {n : ℕ} (g : Edge n → Bool) (v : Fin n) :
    ∃ f : Fin (vertexDepth g v + 1) → Fin n, f (Fin.last (vertexDepth g v)) = v ∧
      ∀ i : Fin (vertexDepth g v), ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true :=
  Nat.sSup_mem ⟨0, vertexDepth_zero_mem g v⟩ (vertexDepth_bddAbove g v)

private lemma le_vertexDepth {n k : ℕ} {g : Edge n → Bool} {v : Fin n}
    (f : Fin (k + 1) → Fin n) (hlast : f (Fin.last k) = v)
    (hf : ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true) :
    k ≤ vertexDepth g v :=
  le_csSup (vertexDepth_bddAbove g v) ⟨f, hlast, hf⟩

private lemma vertexDepth_le_longestPathLen {n : ℕ} (g : Edge n → Bool) (v : Fin n) :
    vertexDepth g v ≤ longestPathLen g := by
  rcases vertexDepth_mem g v with ⟨f, _, hf⟩
  exact le_longestPathLen ⟨f, hf⟩

private lemma longestPathLen_eq_headD_sortDesc {n : ℕ} (g : Edge n → Bool) :
    longestPathLen g = (sortDesc (List.ofFn (vertexDepth g))).headD 0 := by
  cases n with
  | zero =>
    simp [longestPathLen_zero_graph, sortDesc]
  | succ n =>
    set l := sortDesc (List.ofFn (vertexDepth g))
    have hperm : l.Perm (List.ofFn (vertexDepth g)) := sortDesc_perm _
    have hdesc : l.Pairwise (· ≥ ·) := sortDesc_isDesc _
    have hne : l ≠ [] := by
      intro h
      have hlen := hperm.length_eq
      simp [h] at hlen
    rcases List.exists_cons_of_ne_nil hne with ⟨a, as, hl⟩
    simp only [hl, List.headD_cons]
    have ha_mem : a ∈ List.ofFn (vertexDepth g) := hperm.subset (by simp [hl])
    rw [List.mem_ofFn] at ha_mem
    rcases ha_mem with ⟨v₀, hv₀⟩
    have hle1 : a ≤ longestPathLen g := by
      rw [← hv₀]; exact vertexDepth_le_longestPathLen g v₀
    have hle2 : longestPathLen g ≤ a := by
      rcases hasIncreasingPath_longestPathLen (Nat.succ_pos n) g with ⟨f, hf⟩
      set v := f (Fin.last (longestPathLen g))
      have hv_ge : longestPathLen g ≤ vertexDepth g v := le_vertexDepth f rfl hf
      have hv_mem : vertexDepth g v ∈ a :: as := by
        rw [← hl]
        exact hperm.symm.subset (List.mem_ofFn.mpr ⟨v, rfl⟩)
      rw [hl, List.pairwise_cons] at hdesc
      simp only [List.mem_cons] at hv_mem
      rcases hv_mem with hv_eq | hv_in
      · omega
      · exact le_trans hv_ge (hdesc.1 _ hv_in)
    omega

/-- Split `Edge (n + 1)` into `Edge n` and incoming edges `Fin n` to `Fin.last n`. -/
private def edgeSnocEquiv (n : ℕ) : Edge (n + 1) ≃ Edge n ⊕ Fin n where
  toFun e :=
    if h : e.1.2.val < n then
      Sum.inl ⟨(⟨e.1.1.val, by have := Fin.lt_def.mp e.2; omega⟩, ⟨e.1.2.val, h⟩),
        Fin.lt_def.mpr (Fin.lt_def.mp e.2)⟩
    else
      Sum.inr ⟨e.1.1.val, by have := Fin.lt_def.mp e.2; have := e.1.2.isLt; omega⟩
  invFun s :=
    match s with
    | Sum.inl e => ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.lt_def.mpr (Fin.lt_def.mp e.2)⟩
    | Sum.inr u => ⟨(u.castSucc, Fin.last n), Fin.lt_def.mpr (by simp)⟩
  left_inv e := by
    ext
    · dsimp; split_ifs <;> simp
    · dsimp; split_ifs with h
      · rfl
      · have := e.1.2.isLt; simp [Fin.last]; omega
  right_inv s := by
    rcases s with e | u
    · dsimp; have h : e.1.2.val < n := e.1.2.isLt; simp [h]
    · dsimp; simp

private def extendGraph {n : ℕ} (g : Edge n → Bool) (e : Fin n → Bool) : Edge (n + 1) → Bool :=
  fun x => match edgeSnocEquiv n x with
    | Sum.inl x' => g x'
    | Sum.inr u => e u

private lemma graphProb_extendGraph (n : ℕ) (p : ℝ) (g : Edge n → Bool) (e : Fin n → Bool) :
    graphProb (n + 1) p (extendGraph g e) =
      graphProb n p g * ∏ u : Fin n, if e u then p else 1 - p := by
  unfold graphProb
  rw [← Equiv.prod_comp (edgeSnocEquiv n).symm, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl; intro x _
    simp [extendGraph]
  · apply Finset.prod_congr rfl; intro u _
    simp [extendGraph]

private lemma vertexDepth_extendGraph_castSucc {n : ℕ} (g : Edge n → Bool) (e : Fin n → Bool)
    (u : Fin n) : vertexDepth (extendGraph g e) u.castSucc = vertexDepth g u := by
  apply le_antisymm
  · set k := vertexDepth (extendGraph g e) u.castSucc with hk_def
    have hmem : ∃ f : Fin (k + 1) → Fin (n + 1), f (Fin.last k) = u.castSucc ∧
        ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, extendGraph g e ⟨(f i.castSucc, f i.succ), h⟩ = true := by
      rw [hk_def]; exact vertexDepth_mem (extendGraph g e) u.castSucc
    rcases hmem with ⟨f, hlast, hf⟩
    have hsm := hasIncreasingPath_strictMono hf
    have hlt : ∀ j : Fin (k + 1), (f j).val < n := by
      intro j
      have hle : f j ≤ f (Fin.last k) := hsm.monotone (Fin.le_last j)
      rw [hlast] at hle
      have h1 := Fin.le_def.mp hle
      have h2 := u.isLt
      simp only [Fin.val_castSucc] at h1
      omega
    refine le_vertexDepth (fun j => ⟨(f j).val, hlt j⟩) ?_ ?_
    · ext; simp [hlast]
    · intro i
      rcases hf i with ⟨hi, hge⟩
      refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hi), ?_⟩
      have h2lt : (f i.succ).val < n := hlt i.succ
      simpa [extendGraph, edgeSnocEquiv, h2lt] using hge
  · rcases vertexDepth_mem g u with ⟨f, hlast, hf⟩
    refine le_vertexDepth (fun j => (f j).castSucc) (by simp [hlast]) ?_
    intro i
    rcases hf i with ⟨hi, hge⟩
    refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hi), ?_⟩
    have h2lt : (f i.succ).val < n := (f i.succ).isLt
    simpa [extendGraph, edgeSnocEquiv, h2lt] using hge

/-- First index `i < n` with `b i = true`, or `n` if all are `false`. -/
private def firstTrue : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, b => if b 0 then 0 else firstTrue (fun i : Fin n => b i.succ) + 1

private lemma firstTrue_le {n : ℕ} (b : Fin n → Bool) : firstTrue b ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    unfold firstTrue
    split_ifs
    · exact Nat.zero_le _
    · have := ih (fun i : Fin n => b i.succ); omega

private lemma firstTrue_eq_true {n : ℕ} {b : Fin n → Bool} (h : firstTrue b < n) :
    b ⟨firstTrue b, h⟩ = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : b 0 = true
    · have hft : firstTrue b = 0 := by simp [firstTrue, h0]
      simp [hft, h0]
    · have hft : firstTrue b = firstTrue (fun i : Fin n => b i.succ) + 1 := by
        simp [firstTrue, h0]
      have h' : firstTrue (fun i : Fin n => b i.succ) < n := by omega
      have hsub := ih h'
      have heq : (⟨firstTrue b, h⟩ : Fin (n + 1)) = (⟨firstTrue (fun i : Fin n => b i.succ), h'⟩ : Fin n).succ := by
        ext; simp [hft]
      rw [heq]
      exact hsub

private lemma firstTrue_lt_false {n : ℕ} (b : Fin n → Bool) (i : Fin n) (hi : i.val < firstTrue b) :
    b i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h0 : b 0 = true
    · have hft : firstTrue b = 0 := by simp [firstTrue, h0]
      omega
    · have hft : firstTrue b = firstTrue (fun i : Fin n => b i.succ) + 1 := by
        simp [firstTrue, h0]
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro _; exact Bool.eq_false_iff.mpr h0
      · intro j hi
        have hj : j.val < firstTrue (fun k : Fin n => b k.succ) := by
          simp only [Fin.val_succ, hft] at hi; omega
        exact ih (fun k : Fin n => b k.succ) j hj

private lemma vertexDepth_extendGraph_last {n : ℕ} (g : Edge n → Bool) (e : Fin n → Bool)
    (σ : Fin n ≃ Fin n)
    (hσ : ∀ i j : Fin n, i ≤ j → vertexDepth g (σ j) ≤ vertexDepth g (σ i)) :
    vertexDepth (extendGraph g e) (Fin.last n) =
      ibmNextVal (List.ofFn (fun i : Fin n => vertexDepth g (σ i))) (firstTrue (e ∘ σ)) := by
  unfold ibmNextVal
  by_cases hft : firstTrue (e ∘ σ) < n
  · have hget : (List.ofFn (fun i : Fin n => vertexDepth g (σ i)))[firstTrue (e ∘ σ)]? =
        some (vertexDepth g (σ ⟨firstTrue (e ∘ σ), hft⟩)) := by
      simp [hft]
    rw [hget]
    apply le_antisymm
    · -- Any path ending at Fin.last n has length ≤ vertexDepth g (σ firstTrue) + 1
      generalize hk_def : vertexDepth (extendGraph g e) (Fin.last n) = k
      have hmem : ∃ f : Fin (k + 1) → Fin (n + 1), f (Fin.last k) = Fin.last n ∧
          ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, extendGraph g e ⟨(f i.castSucc, f i.succ), h⟩ = true := by
        rw [← hk_def]; exact vertexDepth_mem (extendGraph g e) (Fin.last n)
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        rcases hmem with ⟨f, hlast, hf⟩
        have hlast_edge := hf (Fin.last k')
        rcases hlast_edge with ⟨hlt, hge⟩
        have hfl : f (Fin.last k').succ = Fin.last n := by
          have : (Fin.last k').succ = Fin.last (k' + 1) := rfl
          rw [this, hlast]
        have hprev_lt : (f (Fin.last k').castSucc).val < n := by
          have := Fin.lt_def.mp hlt
          rw [hfl] at this
          exact this
        let u : Fin n := ⟨(f (Fin.last k').castSucc).val, hprev_lt⟩
        have heu : e u = true := by
          have hnotlt : ¬ (f (Fin.last (k' + 1))).val < n := by rw [hlast]; simp
          simpa [extendGraph, edgeSnocEquiv, hnotlt, u] using hge
        have hk'_le : k' ≤ vertexDepth g u := by
          have hsm := hasIncreasingPath_strictMono hf
          have hall_lt : ∀ j : Fin (k' + 1), (f j.castSucc).val < n := by
            intro j
            have hle : f j.castSucc ≤ f (Fin.last k').castSucc :=
              hsm.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
            have := Fin.le_def.mp hle
            omega
          refine le_vertexDepth (fun j => ⟨(f j.castSucc).val, hall_lt j⟩) rfl ?_
          intro i
          rcases hf i.castSucc with ⟨hi, hgi⟩
          have h2lt : (f i.castSucc.succ).val < n := hall_lt i.succ
          refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hi), ?_⟩
          simpa [extendGraph, edgeSnocEquiv, h2lt] using hgi
        let idx := σ.symm u
        have hidx_true : (e ∘ σ) idx = true := by simp [idx, heu]
        have hidx_ge : firstTrue (e ∘ σ) ≤ idx.val := by
          by_contra hlt'
          push Not at hlt'
          have := firstTrue_lt_false (e ∘ σ) idx hlt'
          rw [this] at hidx_true
          exact Bool.false_ne_true hidx_true
        have hdep_le : vertexDepth g u ≤ vertexDepth g (σ ⟨firstTrue (e ∘ σ), hft⟩) := by
          have := hσ ⟨firstTrue (e ∘ σ), hft⟩ idx (Fin.le_def.mpr hidx_ge)
          simpa [idx] using this
        dsimp
        omega
    · -- Construct a path of length vertexDepth g (σ firstTrue) + 1 ending at Fin.last n
      let u := σ ⟨firstTrue (e ∘ σ), hft⟩
      have heu : e u = true := firstTrue_eq_true hft
      set m := vertexDepth g u with hm_def
      have hmem : ∃ f : Fin (m + 1) → Fin n, f (Fin.last m) = u ∧
          ∀ i : Fin m, ∃ h : f i.castSucc < f i.succ, g ⟨(f i.castSucc, f i.succ), h⟩ = true := by
        rw [hm_def]; exact vertexDepth_mem g u
      rcases hmem with ⟨f, hlast, hf⟩
      let f' : Fin (m + 1 + 1) → Fin (n + 1) :=
        Fin.snoc (fun j => (f j).castSucc) (Fin.last n)
      refine le_vertexDepth f' (by simp [f']) ?_
      intro i
      refine Fin.lastCases ?_ ?_ i
      · have h1 : f' (Fin.last m).castSucc = u.castSucc := by
          simp [f', hlast]
        have h2 : f' (Fin.last m).succ = Fin.last n := by
          have : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [this]; simp [f']
        refine ⟨by rw [h1, h2]; exact Fin.lt_def.mpr (by simp), ?_⟩
        have hnotlt : ¬ (f' (Fin.last (m + 1))).val < n := by simp [f']
        simpa [extendGraph, edgeSnocEquiv, h1, h2, hnotlt] using heu
      · intro j
        rcases hf j with ⟨hj, hgj⟩
        have h1 : f' j.castSucc.castSucc = (f j.castSucc).castSucc := by simp [f']
        have h2 : f' j.castSucc.succ = (f j.succ).castSucc := by
          have hidx : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hidx]; simp only [f', Fin.snoc_castSucc]
        refine ⟨by rw [h1, h2]; exact Fin.lt_def.mpr (Fin.lt_def.mp hj), ?_⟩
        have h2lt : (f j.succ).val < n := (f j.succ).isLt
        simpa [h1, h2, extendGraph, edgeSnocEquiv, h2lt] using hgj
  · -- All incoming edges are false!
    have hnone : (List.ofFn (fun i : Fin n => vertexDepth g (σ i)))[firstTrue (e ∘ σ)]? = none := by
      rw [List.getElem?_eq_none]
      simp only [List.length_ofFn]
      omega
    rw [hnone]
    apply Nat.eq_zero_of_le_zero
    generalize hk_def : vertexDepth (extendGraph g e) (Fin.last n) = k
    have hmem : ∃ f : Fin (k + 1) → Fin (n + 1), f (Fin.last k) = Fin.last n ∧
        ∀ i : Fin k, ∃ h : f i.castSucc < f i.succ, extendGraph g e ⟨(f i.castSucc, f i.succ), h⟩ = true := by
      rw [← hk_def]; exact vertexDepth_mem (extendGraph g e) (Fin.last n)
    cases k with
    | zero => exact le_refl 0
    | succ k' =>
      rcases hmem with ⟨f, hlast, hf⟩
      rcases hf (Fin.last k') with ⟨hlt, hge⟩
      have hfl : f (Fin.last k').succ = Fin.last n := by
        have : (Fin.last k').succ = Fin.last (k' + 1) := rfl
        rw [this, hlast]
      have hprev_lt : (f (Fin.last k').castSucc).val < n := by
        have := Fin.lt_def.mp hlt
        rw [hfl] at this
        exact this
      let u : Fin n := ⟨(f (Fin.last k').castSucc).val, hprev_lt⟩
      have heu : e u = true := by
        have hnotlt : ¬ (f (Fin.last (k' + 1))).val < n := by rw [hlast]; simp
        simpa [extendGraph, edgeSnocEquiv, hnotlt, u] using hge
      have hidx_false : (e ∘ σ) (σ.symm u) = false :=
        firstTrue_lt_false (e ∘ σ) (σ.symm u) (by have := (σ.symm u).isLt; omega)
      simp [heu] at hidx_false

private lemma sum_firstTrue_eq (n B : ℕ) (hB : n ≤ B) (q : ℝ) (F : ℕ → ℝ)
    (hF : ∀ k, n ≤ k → F k = F n) :
    ∑ b : Fin n → Bool, (∏ i : Fin n, if b i then 1 - q else q) * F (firstTrue b) =
      ∑ k : Fin (B + 1), truncGeomProb B q k * F k.val := by
  induction n generalizing F with
  | zero =>
    have h1 : ∑ b : Fin 0 → Bool, (∏ i : Fin 0, if b i then 1 - q else q) * F (firstTrue b) = F 0 := by
      simp [firstTrue]
    rw [h1]
    have h2 : ∀ k : Fin (B + 1), truncGeomProb B q k * F k.val = truncGeomProb B q k * F 0 := by
      intro k; rw [hF k.val (Nat.zero_le _)]
    simp_rw [h2, ← Finset.sum_mul, sum_truncGeomProb, one_mul]
  | succ n ih =>
    -- Split b : Fin (n + 1) → Bool into (b 0, fun i => b i.succ)
    let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun b => (b 0, fun i => b i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun b => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b0, bs⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    -- True branch: b 0 = true, firstTrue = 0
    have hT' : ∑ bs : Fin n → Bool,
        (∏ i : Fin (n + 1), if eqv.symm (true, bs) i then 1 - q else q) *
          F (firstTrue (eqv.symm (true, bs))) = (1 - q) * F 0 := by
      have hterm : ∀ bs : Fin n → Bool,
          (∏ i : Fin (n + 1), if eqv.symm (true, bs) i then 1 - q else q) *
            F (firstTrue (eqv.symm (true, bs))) =
          (∏ i : Fin n, if bs i then (1 - q) else 1 - (1 - q)) * ((1 - q) * F 0) := by
        intro bs
        rw [Fin.prod_univ_succ]
        have hft : firstTrue (eqv.symm (true, bs)) = 0 := by simp [eqv, firstTrue]
        rw [hft]
        have h1q : 1 - (1 - q) = q := by ring
        simp [eqv, h1q]
        ring
      simp_rw [hterm, ← Finset.sum_mul, sum_bool_prod (1 - q), one_mul]
    have hFl : ∑ bs : Fin n → Bool,
        (∏ i : Fin (n + 1), if eqv.symm (false, bs) i then 1 - q else q) *
          F (firstTrue (eqv.symm (false, bs))) =
        q * ∑ k : Fin (B + 1), truncGeomProb B q k * F (k.val + 1) := by
      have hterm : ∀ bs : Fin n → Bool,
          (∏ i : Fin (n + 1), if eqv.symm (false, bs) i then 1 - q else q) *
            F (firstTrue (eqv.symm (false, bs))) =
          q * ((∏ i : Fin n, if bs i then 1 - q else q) * F (firstTrue bs + 1)) := by
        intro bs
        rw [Fin.prod_univ_succ]
        have hft : firstTrue (eqv.symm (false, bs)) = firstTrue bs + 1 := by
          simp [eqv, firstTrue]
        rw [hft]
        simp [eqv]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact ih (by omega) (fun k => F (k + 1)) (fun k hk => hF (k + 1) (by omega))
    rw [hT', hFl]
    cases B with
    | zero => omega
    | succ B' =>
      symm
      rw [Fin.sum_univ_succ]
      have h0 : truncGeomProb (B' + 1) q 0 * F (0 : Fin (B' + 2)).val = (1 - q) * F 0 := by
        simp [truncGeomProb]
      rw [h0]
      congr 1
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rw [mul_add, mul_add, Finset.mul_sum]
      have hmid : ∑ x : Fin B', truncGeomProb (B' + 1) q x.castSucc.succ * F x.castSucc.succ.val =
          ∑ x : Fin B', q * (truncGeomProb (B' + 1) q x.castSucc.castSucc * F (x.castSucc.castSucc.val + 1)) := by
        apply Finset.sum_congr rfl
        intro x _
        have hx1 : x.val < B' + 1 := by omega
        have hx2 : x.val + 1 < B' + 1 := by omega
        simp only [truncGeomProb, Fin.val_castSucc, Fin.val_succ, hx1, hx2, ↓reduceIte]
        ring
      have hFB : F (B' + 1 + 1) = F (B' + 1) := by
        rw [hF (B' + 1 + 1) (by omega), hF (B' + 1) (by omega)]
      have hlast1 : (Fin.last B').castSucc.val = B' := by simp
      have hlast2 : (Fin.last (B' + 1)).val = B' + 1 := by simp
      have hlast3 : (Fin.last B').succ.val = B' + 1 := by simp
      have htail : truncGeomProb (B' + 1) q (Fin.last B').succ * F (Fin.last B').succ.val =
          q * (truncGeomProb (B' + 1) q (Fin.last B').castSucc * F ((Fin.last B').castSucc.val + 1)) +
          q * (truncGeomProb (B' + 1) q (Fin.last (B' + 1)) * F ((Fin.last (B' + 1)).val + 1)) := by
        simp only [truncGeomProb, hlast1, hlast2, hlast3, Nat.lt_succ_self, lt_irrefl, ↓reduceIte, hFB]
        ring
      linarith [hmid, htail]

private lemma exists_desc_equiv {n : ℕ} (d : Fin n → ℕ) :
    ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, i ≤ j → d (σ j) ≤ d (σ i) := by
  let l := Tuple.sort (fun i : Fin n => OrderDual.toDual (d i))
  refine ⟨l, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun i : Fin n => OrderDual.toDual (d i)) hij
  exact h

private lemma dag_ibm_coupling (T B : ℕ) (hB : T ≤ B) (q : ℝ) (f : List ℕ → ℝ) :
    ∑ g : Edge T → Bool, graphProb T (1 - q) g * f (sortDesc (List.ofFn (vertexDepth g))) =
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ * f (ibmRun T (fun t => (ξ t).val)) := by
  induction T generalizing f with
  | zero =>
    simp [graphProb, truncGeomProdProb, ibmRun, sortDesc]
  | succ T ih =>
    -- Split Edge (T + 1) → Bool into (Edge T → Bool) × (Fin T → Bool)
    let eqvG : (Edge (T + 1) → Bool) ≃ (Edge T → Bool) × (Fin T → Bool) :=
      (Equiv.arrowCongr (edgeSnocEquiv T) (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)
    rw [← Equiv.sum_comp eqvG.symm, Fintype.sum_prod_type]
    -- Split Fin (T + 1) → Fin (B + 1) into (Fin T → Fin (B + 1)) × Fin (B + 1)
    let eqvX : (Fin (T + 1) → Fin (B + 1)) ≃ (Fin T → Fin (B + 1)) × Fin (B + 1) :=
      { toFun := fun ξ => (fun i => ξ i.castSucc, ξ (Fin.last T))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ξ => by funext i; refine Fin.lastCases (by simp) (fun _ => by simp) i
        right_inv := fun ⟨ξ', x⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp eqvX.symm, Fintype.sum_prod_type]
    -- Show inner sum over e : Fin T → Bool equals inner sum over k : Fin (B + 1) for each g
    have hinner : ∀ g : Edge T → Bool,
        ∑ e : Fin T → Bool, graphProb (T + 1) (1 - q) (eqvG.symm (g, e)) *
          f (sortDesc (List.ofFn (vertexDepth (eqvG.symm (g, e))))) =
        graphProb T (1 - q) g *
          ∑ k : Fin (B + 1), truncGeomProb B q k *
            f (ibmStep (sortDesc (List.ofFn (vertexDepth g))) k.val) := by
      intro g
      have hge : ∀ e, eqvG.symm (g, e) = extendGraph g e := fun e => by
        funext x; simp [eqvG, extendGraph]; cases edgeSnocEquiv T x <;> rfl
      simp_rw [hge, graphProb_extendGraph]
      have h1q : 1 - (1 - q) = q := by ring
      simp_rw [h1q]
      -- Pick descending ordering σ of Fin T
      rcases exists_desc_equiv (vertexDepth g) with ⟨σ, hσ⟩
      have hsort : sortDesc (List.ofFn (vertexDepth g)) =
          List.ofFn (fun i : Fin T => vertexDepth g (σ i)) := by
        apply pairwise_ge_eq_of_perm (sortDesc_isDesc _)
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_ofFn]
          exact hσ ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Fin.le_def.mpr (le_of_lt hij))
        · refine (sortDesc_perm _).trans ?_
          rw [List.ofFn_eq_map, List.ofFn_eq_map]
          have hfin : (List.finRange T).Perm ((List.finRange T).map σ) := by
            refine (List.perm_ext_iff_of_nodup (List.nodup_finRange T)
              ((List.nodup_finRange T).map σ.injective)).mpr ?_
            intro x
            simp only [List.mem_finRange, List.mem_map, true_iff]
            exact ⟨σ.symm x, trivial, σ.apply_symm_apply x⟩
          have hmap := hfin.map (vertexDepth g)
          rw [List.map_map] at hmap
          exact hmap
      -- Reindex e : Fin T → Bool by b = e ∘ σ
      let eqvE : (Fin T → Bool) ≃ (Fin T → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
      rw [← Equiv.sum_comp eqvE.symm]
      have hstep : ∀ b : Fin T → Bool,
          sortDesc (List.ofFn (vertexDepth (extendGraph g (eqvE.symm b)))) =
            ibmStep (sortDesc (List.ofFn (vertexDepth g))) (firstTrue b) := by
        intro b
        have hperm : (List.ofFn (vertexDepth (extendGraph g (eqvE.symm b)))).Perm
            (vertexDepth (extendGraph g (eqvE.symm b)) (Fin.last T) ::
              List.ofFn (vertexDepth g)) := by
          rw [List.ofFn_succ', List.concat_eq_append]
          have hcast : (fun i : Fin T => vertexDepth (extendGraph g (eqvE.symm b)) i.castSucc) =
              vertexDepth g := by
            funext u; exact vertexDepth_extendGraph_castSucc g (eqvE.symm b) u
          rw [hcast]
          exact List.perm_append_singleton _ _
        have h1 : sortDesc (List.ofFn (vertexDepth (extendGraph g (eqvE.symm b)))) =
            insertDesc (vertexDepth (extendGraph g (eqvE.symm b)) (Fin.last T))
              (sortDesc (List.ofFn (vertexDepth g))) := by
          apply pairwise_ge_eq_of_perm (sortDesc_isDesc _) (insertDesc_isDesc (sortDesc_isDesc _))
          exact (sortDesc_perm _).trans (hperm.trans ((sortDesc_perm _).symm.cons _ |>.trans (insertDesc_perm _ _).symm))
        rw [h1, hsort]
        have hcomp : eqvE.symm b ∘ σ = b := by
          funext i; simp [eqvE]
        have hlast := vertexDepth_extendGraph_last g (eqvE.symm b) σ hσ
        rw [hcomp] at hlast
        rw [hlast]
        rfl
      simp_rw [hstep]
      have hprod : ∀ b : Fin T → Bool,
          (∏ u : Fin T, if eqvE.symm b u then 1 - q else q) =
          (∏ i : Fin T, if b i then 1 - q else q) := by
        intro b
        rw [← Equiv.prod_comp σ]
        apply Finset.prod_congr rfl
        intro i _
        simp [eqvE]
      simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
      congr 1
      apply sum_firstTrue_eq T B (by omega) q
        (fun k => f (ibmStep (sortDesc (List.ofFn (vertexDepth g))) k))
      intro k hk
      have hlen : (sortDesc (List.ofFn (vertexDepth g))).length = T := by
        rw [(sortDesc_perm _).length_eq, List.length_ofFn]
      have h1 : ibmNextVal (sortDesc (List.ofFn (vertexDepth g))) k = 0 := by
        unfold ibmNextVal
        rw [List.getElem?_eq_none (by omega)]
      have h2 : ibmNextVal (sortDesc (List.ofFn (vertexDepth g))) T = 0 := by
        unfold ibmNextVal
        rw [List.getElem?_eq_none (by omega)]
      simp [ibmStep, h1, h2]
    simp_rw [hinner]
    -- Apply IH to F(l) := ∑ k, truncGeomProb B q k * f (ibmStep l k.val)
    have hIH := ih (by omega) (fun l => ∑ k : Fin (B + 1), truncGeomProb B q k * f (ibmStep l k.val))
    rw [hIH]
    apply Finset.sum_congr rfl
    intro ξ' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hp : truncGeomProdProb B (T + 1) q (eqvX.symm (ξ', k)) =
        truncGeomProdProb B T q ξ' * truncGeomProb B q k := by
      unfold truncGeomProdProb
      rw [Fin.prod_univ_castSucc]
      simp [eqvX]
    have hr : ibmRun (T + 1) (fun t => (eqvX.symm (ξ', k) t).val) =
        ibmStep (ibmRun T (fun t => (ξ' t).val)) k.val := by
      simp [ibmRun, eqvX]
    rw [hp, hr]
    ring

private lemma expectedLongestPath_eq_ibm (T B : ℕ) (hB : T ≤ B) (q : ℝ) :
    expectedLongestPath T (1 - q) =
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
        ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ) := by
  unfold expectedLongestPath
  have h := dag_ibm_coupling T B hB q (fun l => (l.headD 0 : ℝ))
  rw [← h]
  apply Finset.sum_congr rfl
  intro g _
  rw [longestPathLen_eq_headD_sortDesc g]

/-! ## Part 3: `N`-bin model coupling (upper bound and `O(q^{\binom{N+2}{2}})` lower bound) -/

private def countGe (l : List ℕ) (x : ℕ) : ℕ :=
  l.countP (fun v => decide (x ≤ v))

private lemma countGe_nil (x : ℕ) : countGe [] x = 0 := rfl

private lemma countGe_insertDesc (a x : ℕ) (l : List ℕ) :
    countGe (insertDesc a l) x = countGe l x + if x ≤ a then 1 else 0 := by
  unfold countGe
  rw [(insertDesc_perm a l).countP_eq, List.countP_cons]
  by_cases h : x ≤ a <;> simp [h]

private lemma countGe_le_length (l : List ℕ) (x : ℕ) : countGe l x ≤ l.length :=
  List.countP_le_length

private lemma countGe_antitone (l : List ℕ) {x y : ℕ} (hxy : x ≤ y) :
    countGe l y ≤ countGe l x := by
  unfold countGe
  induction l with
  | nil => exact le_refl 0
  | cons a as ih =>
    simp only [List.countP_cons]
    by_cases hy : y ≤ a
    · have hx : x ≤ a := le_trans hxy hy
      simp [hy, hx]; omega
    · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split_ifs <;> omega

private lemma countGe_eq_sum_count_add (l : List ℕ) (x : ℕ) :
    countGe l x = l.count x + countGe l (x + 1) := by
  unfold countGe
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons, List.count_cons]
    by_cases h : a = x
    · subst h
      have h2 : ¬ (a + 1 ≤ a) := by omega
      simp [h2, ih]; omega
    · by_cases hx : x ≤ a
      · have hx1 : x + 1 ≤ a := by omega
        have hne : (a == x) = false := beq_false_of_ne h
        simp [hx, hx1, hne, ih]; omega
      · have hx1 : ¬ (x + 1 ≤ a) := by omega
        have hne : (a == x) = false := beq_false_of_ne h
        simp [hx, hx1, hne, ih]

private lemma countGe_eq_length_of_forall_ge {l : List ℕ} {x : ℕ} (h : ∀ v ∈ l, x ≤ v) :
    countGe l x = l.length := by
  unfold countGe
  rw [List.countP_eq_length]
  intro v hv
  simp [h v hv]

private lemma countGe_eq_zero_of_forall_lt {l : List ℕ} {x : ℕ} (h : ∀ v ∈ l, v < x) :
    countGe l x = 0 := by
  unfold countGe
  rw [List.countP_eq_zero]
  intro v hv
  have := h v hv
  simp only [decide_eq_true_eq]
  omega

private lemma isDesc_getElem_ge_iff_lt_countGe {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (x ξ : ℕ) :
    (∃ v, l[ξ]? = some v ∧ x ≤ v) ↔ ξ < countGe l x := by
  induction l generalizing ξ with
  | nil => simp [countGe]
  | cons a as ih =>
    rw [List.pairwise_cons] at hl
    unfold countGe
    simp only [List.countP_cons]
    by_cases hxa : x ≤ a
    · simp only [hxa, decide_true, ↓reduceIte]
      cases ξ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, exists_eq_left', hxa, true_iff]
        omega
      | succ ξ' =>
        simp only [List.getElem?_cons_succ]
        rw [ih hl.2 ξ']
        unfold countGe
        omega
    · simp only [hxa, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hzero : countGe as x = 0 := by
        apply countGe_eq_zero_of_forall_lt
        intro v hv
        have := hl.1 v hv
        omega
      change (∃ v, (a :: as)[ξ]? = some v ∧ x ≤ v) ↔ ξ < countGe as x
      rw [hzero]
      simp only [Nat.not_lt_zero, iff_false, not_exists, not_and]
      intro v hv
      have hmem : v ∈ a :: as := List.mem_of_getElem? hv
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hvas
      · exact hxa
      · have := hl.1 v hvas; omega

private lemma isDesc_headD_ge_iff {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hne : l ≠ []) (x : ℕ) :
    x ≤ l.headD 0 ↔ 1 ≤ countGe l x := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, as, rfl⟩
  have h := isDesc_getElem_ge_iff_lt_countGe hl x 0
  simp only [List.getElem?_cons_zero, Option.some.injEq, exists_eq_left'] at h
  simp only [List.headD_cons]
  omega

private lemma isDesc_mem_le_headD {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {v : ℕ} (hv : v ∈ l) :
    v ≤ l.headD 0 := by
  cases l with
  | nil => cases hv
  | cons a as =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons] at hv
    simp only [List.headD_cons]
    rcases hv with rfl | hvas
    · exact le_refl v
    · exact hl.1 v hvas

private def nbinInitList (N : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin N => N - 1 - i.val)

private lemma nbinInitList_isDesc (N : ℕ) : (nbinInitList N).Pairwise (· ≥ ·) := by
  unfold nbinInitList
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  omega

private lemma nbinInitList_headD {N : ℕ} (hN : 1 ≤ N) :
    (nbinInitList N).headD 0 = N - 1 := by
  cases N with
  | zero => omega
  | succ N' =>
    simp [nbinInitList, List.ofFn_succ]

private lemma nbinInitList_count {N : ℕ} (_hN : 1 ≤ N) (d : ℕ) (hd : d < N) :
    (nbinInitList N).count (N - 1 - d) = 1 := by
  unfold nbinInitList
  have hnd : (List.ofFn (fun i : Fin N => N - 1 - i.val)).Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    dsimp at hij
    ext
    have hi := i.isLt; have hj := j.isLt
    omega
  rw [List.Nodup.count hnd]
  have hmem : N - 1 - d ∈ List.ofFn (fun i : Fin N => N - 1 - i.val) :=
    List.mem_ofFn.mpr ⟨⟨d, hd⟩, rfl⟩
  simp [hmem]

private def nbinNextVal (N : ℕ) (l : List ℕ) (ξ : ℕ) : ℕ :=
  max (ibmNextVal l ξ) (l.headD 0 + 1 - N)

private def nbinListStep (N : ℕ) (l : List ℕ) (ξ : ℕ) : List ℕ :=
  insertDesc (nbinNextVal N l ξ) l

private def nbinListRun (N : ℕ) : (T : ℕ) → (Fin T → ℕ) → List ℕ
  | 0, _ => nbinInitList N
  | T + 1, ξ => nbinListStep N (nbinListRun N T (fun i => ξ i.castSucc)) (ξ (Fin.last T))

private lemma nbinListRun_isDesc (N T : ℕ) (ξ : Fin T → ℕ) :
    (nbinListRun N T ξ).Pairwise (· ≥ ·) := by
  induction T with
  | zero => exact nbinInitList_isDesc N
  | succ T ih => exact insertDesc_isDesc (ih _)

private lemma nbinListRun_headD_ge {N : ℕ} (hN : 1 ≤ N) (T : ℕ) (ξ : Fin T → ℕ) :
    N - 1 ≤ (nbinListRun N T ξ).headD 0 := by
  induction T with
  | zero => rw [nbinListRun, nbinInitList_headD hN]
  | succ T ih =>
    simp only [nbinListRun, nbinListStep, insertDesc_headD]
    exact le_trans (ih _) (le_max_right _ _)

private lemma nbinListRun_length (N T : ℕ) (ξ : Fin T → ℕ) :
    (nbinListRun N T ξ).length = N + T := by
  induction T with
  | zero => simp [nbinListRun, nbinInitList]
  | succ T ih =>
    simp [nbinListRun, nbinListStep, insertDesc_length, ih]; omega

private lemma ibmNextVal_le_nbinNextVal {N : ℕ} {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·))
    (hdom : ∀ x : ℕ, countGe l₁ x ≤ countGe l₂ x) (ξ : ℕ) :
    ibmNextVal l₁ ξ ≤ nbinNextVal N l₂ ξ := by
  unfold nbinNextVal
  refine le_trans ?_ (le_max_left _ _)
  unfold ibmNextVal
  cases hget : l₁[ξ]? with
  | none => exact Nat.zero_le _
  | some v =>
    have hlt : ξ < countGe l₁ v :=
      (isDesc_getElem_ge_iff_lt_countGe h1 v ξ).mp ⟨v, hget, le_refl v⟩
    have hlt2 : ξ < countGe l₂ v := lt_of_lt_of_le hlt (hdom v)
    rcases (isDesc_getElem_ge_iff_lt_countGe h2 v ξ).mpr hlt2 with ⟨w, hw, hvw⟩
    rw [hw]; dsimp
    omega

private lemma ibmRun_countGe_le_nbinListRun (N T : ℕ) (ξ : Fin T → ℕ) :
    ∀ x : ℕ, countGe (ibmRun T ξ) x ≤ countGe (nbinListRun N T ξ) x := by
  induction T with
  | zero =>
    intro x; simp [ibmRun, countGe]
  | succ T ih =>
    intro x
    simp only [ibmRun, ibmStep, nbinListRun, nbinListStep, countGe_insertDesc]
    have hdom := ih (fun i => ξ i.castSucc)
    have hstep := ibmNextVal_le_nbinNextVal (N := N) (ibmRun_isDesc T _) (nbinListRun_isDesc N T _)
      hdom (ξ (Fin.last T))
    have hx := hdom x
    split_ifs <;> omega

/-- Global upper bound: `ibmRun` front is at most `nbinListRun` front. -/
private lemma ibmRun_headD_le_nbinListRun_headD {N : ℕ} (_hN : 1 ≤ N) (T : ℕ) (ξ : Fin T → ℕ) :
    (ibmRun T ξ).headD 0 ≤ (nbinListRun N T ξ).headD 0 := by
  cases T with
  | zero => simp [ibmRun]
  | succ T =>
    have hne1 : ibmRun (T + 1) ξ ≠ [] := by
      intro h; have := ibmRun_length (T + 1) ξ; simp [h] at this
    have hne2 : nbinListRun N (T + 1) ξ ≠ [] := by
      intro h; have := nbinListRun_length N (T + 1) ξ; simp [h] at this
    have h1 : 1 ≤ countGe (ibmRun (T + 1) ξ) ((ibmRun (T + 1) ξ).headD 0) :=
      (isDesc_headD_ge_iff (ibmRun_isDesc (T + 1) ξ) hne1 _).mp (le_refl _)
    have h2 : 1 ≤ countGe (nbinListRun N (T + 1) ξ) ((ibmRun (T + 1) ξ).headD 0) :=
      le_trans h1 (ibmRun_countGe_le_nbinListRun N (T + 1) ξ _)
    exact (isDesc_headD_ge_iff (nbinListRun_isDesc N (T + 1) ξ) hne2 _).mpr h2

/-! ### Part 3b: Reset states and Terlat's `j_1 < ... < j_{N+1}` lower bound -/

private lemma ibmStep_zero_eq {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hne : l ≠ []) :
    ibmStep l 0 = (l.headD 0 + 1) :: l := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, as, rfl⟩
  simp [ibmStep, ibmNextVal, insertDesc]

private lemma nbinListStep_zero_eq {N : ℕ} (_hN : 1 ≤ N) {l : List ℕ} (hne : l ≠ []) :
    nbinListStep N l 0 = (l.headD 0 + 1) :: l := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, as, rfl⟩
  simp only [nbinListStep, nbinNextVal, ibmNextVal, List.getElem?_cons_zero, List.headD_cons]
  have hmax : max (a + 1) (a + 1 - N) = a + 1 := max_eq_left (Nat.sub_le _ _)
  rw [hmax]
  simp [insertDesc]

private lemma ibmRun_at_reset {N T : ℕ} (hN : 1 ≤ N) (ξ : Fin T → ℕ) (t : ℕ)
    (ht1 : N + 1 ≤ t) (ht2 : t ≤ T)
    (hzeros : ∀ r < N + 1, ξ ⟨t - 1 - r, by omega⟩ = 0) :
    let l := ibmRun t (fun i => ξ ⟨i.val, by omega⟩)
    N ≤ l.headD 0 ∧ ∀ d ≤ N, l.count (l.headD 0 - d) = 1 := by
  have hstep_k : ∀ k, (hk : k ≤ N + 1) → k ≥ 1 →
      k - 1 ≤ (ibmRun (t - (N + 1) + k) (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ∧
      ∀ d < k, (ibmRun (t - (N + 1) + k) (fun i => ξ ⟨i.val, by omega⟩)).count
        ((ibmRun (t - (N + 1) + k) (fun i => ξ ⟨i.val, by omega⟩)).headD 0 - d) = 1 := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      have hξ0 : ξ ⟨t - (N + 1) + k, by omega⟩ = 0 := by
        have h := hzeros (N - k) (by omega)
        have hidx : (⟨t - 1 - (N - k), by omega⟩ : Fin T) = ⟨t - (N + 1) + k, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at h
        exact h
      cases k with
      | zero =>
        refine ⟨Nat.zero_le _, fun d hd => ?_⟩
        have hd0 : d = 0 := by omega
        subst hd0
        rw [Nat.sub_zero]
        have hstep1 : ibmRun (t - (N + 1) + 1) (fun i => ξ ⟨i.val, by omega⟩) =
            ibmStep (ibmRun (t - (N + 1)) (fun i => ξ ⟨i.val, by omega⟩)) (ξ ⟨t - (N + 1), by omega⟩) := rfl
        rw [hstep1, show ξ ⟨t - (N + 1), by omega⟩ = 0 from by simpa using hξ0]
        set prev := ibmRun (t - (N + 1)) (fun i => ξ ⟨i.val, by omega⟩) with hprev_def
        cases hprev : prev with
        | nil => simp [ibmStep, ibmNextVal, insertDesc]
        | cons a as =>
          have hdesc : (a :: as).Pairwise (· ≥ ·) := by
            rw [← hprev, hprev_def]; exact ibmRun_isDesc _ _
          rw [ibmStep_zero_eq hdesc (List.cons_ne_nil a as)]
          simp only [List.headD_cons, List.count_cons_self]
          have hnotmem : a + 1 ∉ a :: as := by
            intro hm
            have := isDesc_mem_le_headD hdesc hm
            simp at this
          rw [List.count_eq_zero.mpr hnotmem]
      | succ k' =>
        have hih := ih (by omega) (by omega)
        set prev := ibmRun (t - (N + 1) + (k' + 1)) (fun i => ξ ⟨i.val, by omega⟩) with hprev_def
        have hprev_ne : prev ≠ [] := by
          intro h; have := ibmRun_length (t - (N + 1) + (k' + 1)) (fun i => ξ ⟨i.val, by omega⟩)
          rw [← hprev_def, h] at this; simp at this
        have hprev_desc : prev.Pairwise (· ≥ ·) := by rw [hprev_def]; exact ibmRun_isDesc _ _
        have hcurr : ibmRun (t - (N + 1) + (k' + 1 + 1)) (fun i => ξ ⟨i.val, by omega⟩) =
            (prev.headD 0 + 1) :: prev := by
          change ibmStep prev (ξ ⟨t - (N + 1) + (k' + 1), by omega⟩) = _
          rw [hξ0]
          exact ibmStep_zero_eq hprev_desc hprev_ne
        rw [hcurr]
        refine ⟨by simp only [List.headD_cons]; omega, fun d hd => ?_⟩
        simp only [List.headD_cons]
        cases d with
        | zero =>
          simp only [Nat.sub_zero, List.count_cons_self]
          have hnotmem : prev.headD 0 + 1 ∉ prev := by
            intro hm
            have := isDesc_mem_le_headD hprev_desc hm
            omega
          rw [List.count_eq_zero.mpr hnotmem]
        | succ d' =>
          have hsub : prev.headD 0 + 1 - (d' + 1) = prev.headD 0 - d' := by omega
          rw [hsub, List.count_cons]
          have hne : (prev.headD 0 + 1 == prev.headD 0 - d') = false := by
            apply beq_false_of_ne; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hih.2 d' (by omega)
  have h := hstep_k (N + 1) (le_refl _) (by omega)
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ T) (hb : b ≤ T),
      ibmRun a (fun i => ξ ⟨i.val, by omega⟩) = ibmRun b (fun i => ξ ⟨i.val, by omega⟩) := by
    intro a b hab ha hb; subst hab; rfl
  rw [hcongr (by omega : t - (N + 1) + (N + 1) = t) (by omega) ht2] at h
  exact ⟨by omega, fun d hd => h.2 d (by omega)⟩

private lemma nbinListRun_at_reset {N T : ℕ} (hN : 1 ≤ N) (ξ : Fin T → ℕ) (t : ℕ)
    (ht1 : N + 1 ≤ t) (ht2 : t ≤ T)
    (hzeros : ∀ r < N + 1, ξ ⟨t - 1 - r, by omega⟩ = 0) :
    let l := nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)
    ∀ d < N, l.count (l.headD 0 - d) = 1 := by
  have hstep_k : ∀ k, (hk : k ≤ N) →
      ∀ d < k, (nbinListRun N (t - N + k) (fun i => ξ ⟨i.val, by omega⟩)).count
        ((nbinListRun N (t - N + k) (fun i => ξ ⟨i.val, by omega⟩)).headD 0 - d) = 1 := by
    intro k
    induction k with
    | zero => intro _ d hd; omega
    | succ k ih =>
      intro hk
      have hξ0 : ξ ⟨t - N + k, by omega⟩ = 0 := by
        have h := hzeros (N - 1 - k) (by omega)
        have hidx : (⟨t - 1 - (N - 1 - k), by omega⟩ : Fin T) = ⟨t - N + k, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at h
        exact h
      set prev := nbinListRun N (t - N + k) (fun i => ξ ⟨i.val, by omega⟩) with hprev_def
      have hprev_ne : prev ≠ [] := by
        intro h; have := nbinListRun_length N (t - N + k) (fun i => ξ ⟨i.val, by omega⟩)
        rw [← hprev_def, h] at this; simp at this; omega
      have hprev_desc : prev.Pairwise (· ≥ ·) := by rw [hprev_def]; exact nbinListRun_isDesc N _ _
      have hcurr : nbinListRun N (t - N + (k + 1)) (fun i => ξ ⟨i.val, by omega⟩) =
          (prev.headD 0 + 1) :: prev := by
        change nbinListStep N prev (ξ ⟨t - N + k, by omega⟩) = _
        rw [hξ0]
        exact nbinListStep_zero_eq hN hprev_ne
      rw [hcurr]
      intro d hd
      simp only [List.headD_cons]
      cases d with
      | zero =>
        simp only [Nat.sub_zero, List.count_cons_self]
        have hnotmem : prev.headD 0 + 1 ∉ prev := by
          intro hm
          have := isDesc_mem_le_headD hprev_desc hm
          omega
        rw [List.count_eq_zero.mpr hnotmem]
      | succ d' =>
        have hsub : prev.headD 0 + 1 - (d' + 1) = prev.headD 0 - d' := by omega
        rw [hsub, List.count_cons]
        have hne : (prev.headD 0 + 1 == prev.headD 0 - d') = false := by
          apply beq_false_of_ne; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (by omega) d' (by omega)
  have h := hstep_k N (le_refl N)
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ T) (hb : b ≤ T),
      nbinListRun N a (fun i => ξ ⟨i.val, by omega⟩) = nbinListRun N b (fun i => ξ ⟨i.val, by omega⟩) := by
    intro a b hab ha hb; subst hab; rfl
  rw [hcongr (by omega : t - N + N = t) (by omega) ht2] at h
  exact h

/-- Run `ibmStep` for `L` steps starting from an arbitrary initial list `l₀`. -/
private def ibmIter (l₀ : List ℕ) : (L : ℕ) → (Fin L → ℕ) → List ℕ
  | 0, _ => l₀
  | L + 1, w => ibmStep (ibmIter l₀ L (fun i => w i.castSucc)) (w (Fin.last L))

/-- Run `nbinListStep N` for `L` steps starting from an arbitrary initial list `l₀`. -/
private def nbinIter (N : ℕ) (l₀ : List ℕ) : (L : ℕ) → (Fin L → ℕ) → List ℕ
  | 0, _ => l₀
  | L + 1, w => nbinListStep N (nbinIter N l₀ L (fun i => w i.castSucc)) (w (Fin.last L))

private lemma ibmRun_split_add (T t₀ L : ℕ) (h1T : t₀ + L ≤ T) (ξ : Fin T → ℕ) :
    ibmRun (t₀ + L) (fun i => ξ ⟨i.val, by omega⟩) =
      ibmIter (ibmRun t₀ (fun i => ξ ⟨i.val, by omega⟩)) L
        (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [ibmRun, ibmIter]
    congr 1
    exact ih (by omega)

private lemma ibmRun_split (T t₀ t₁ : ℕ) (h01 : t₀ ≤ t₁) (h1T : t₁ ≤ T) (ξ : Fin T → ℕ) :
    ibmRun t₁ (fun i => ξ ⟨i.val, by omega⟩) =
      ibmIter (ibmRun t₀ (fun i => ξ ⟨i.val, by omega⟩)) (t₁ - t₀)
        (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h01
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : t₀ + a ≤ T) (hb : t₀ + b ≤ T),
      ibmIter (ibmRun t₀ (fun i => ξ ⟨i.val, by omega⟩)) a (fun i => ξ ⟨t₀ + i.val, by omega⟩) =
      ibmIter (ibmRun t₀ (fun i => ξ ⟨i.val, by omega⟩)) b (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
    intro a b hab _ _; subst hab; rfl
  rw [ibmRun_split_add T t₀ L h1T ξ]
  exact hcongr (by omega) h1T (by omega)

private lemma nbinListRun_split_add (N T t₀ L : ℕ) (h1T : t₀ + L ≤ T) (ξ : Fin T → ℕ) :
    nbinListRun N (t₀ + L) (fun i => ξ ⟨i.val, by omega⟩) =
      nbinIter N (nbinListRun N t₀ (fun i => ξ ⟨i.val, by omega⟩)) L
        (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [nbinListRun, nbinIter]
    congr 1
    exact ih (by omega)

private lemma nbinListRun_split (N T t₀ t₁ : ℕ) (h01 : t₀ ≤ t₁) (h1T : t₁ ≤ T) (ξ : Fin T → ℕ) :
    nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩) =
      nbinIter N (nbinListRun N t₀ (fun i => ξ ⟨i.val, by omega⟩)) (t₁ - t₀)
        (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h01
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : t₀ + a ≤ T) (hb : t₀ + b ≤ T),
      nbinIter N (nbinListRun N t₀ (fun i => ξ ⟨i.val, by omega⟩)) a (fun i => ξ ⟨t₀ + i.val, by omega⟩) =
      nbinIter N (nbinListRun N t₀ (fun i => ξ ⟨i.val, by omega⟩)) b (fun i => ξ ⟨t₀ + i.val, by omega⟩) := by
    intro a b hab _ _; subst hab; rfl
  rw [nbinListRun_split_add N T t₀ L h1T ξ]
  exact hcongr (by omega) h1T (by omega)

private lemma ibmIter_isDesc {l₀ : List ℕ} (hl₀ : l₀.Pairwise (· ≥ ·)) (L : ℕ) (w : Fin L → ℕ) :
    (ibmIter l₀ L w).Pairwise (· ≥ ·) := by
  induction L with
  | zero => exact hl₀
  | succ L ih => exact insertDesc_isDesc (ih _)

private lemma nbinIter_isDesc (N : ℕ) {l₀ : List ℕ} (hl₀ : l₀.Pairwise (· ≥ ·)) (L : ℕ)
    (w : Fin L → ℕ) : (nbinIter N l₀ L w).Pairwise (· ≥ ·) := by
  induction L with
  | zero => exact hl₀
  | succ L ih => exact insertDesc_isDesc (ih _)

private lemma ibmIter_headD_mono (l₀ : List ℕ) (L : ℕ) (w : Fin L → ℕ) :
    l₀.headD 0 ≤ (ibmIter l₀ L w).headD 0 := by
  induction L with
  | zero => exact le_refl _
  | succ L ih =>
    simp only [ibmIter, ibmStep, insertDesc_headD]
    exact le_trans (ih _) (le_max_right _ _)

private lemma nbinIter_headD_mono (N : ℕ) (l₀ : List ℕ) (L : ℕ) (w : Fin L → ℕ) :
    l₀.headD 0 ≤ (nbinIter N l₀ L w).headD 0 := by
  induction L with
  | zero => exact le_refl _
  | succ L ih =>
    simp only [nbinIter, nbinListStep, insertDesc_headD]
    exact le_trans (ih _) (le_max_right _ _)

private lemma ibmStep_headD_le_succ {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (ξ : ℕ) :
    (ibmStep l ξ).headD 0 ≤ l.headD 0 + 1 := by
  simp only [ibmStep, insertDesc_headD]
  apply max_le _ (Nat.le_succ _)
  unfold ibmNextVal
  cases h : l[ξ]? with
  | none => exact Nat.zero_le _
  | some v =>
    have := isDesc_mem_le_headD hl (List.mem_of_getElem? h)
    dsimp; omega

private lemma nbinListStep_headD_le_succ {N : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (ξ : ℕ) :
    (nbinListStep N l ξ).headD 0 ≤ l.headD 0 + 1 := by
  simp only [nbinListStep, insertDesc_headD, nbinNextVal]
  apply max_le _ (Nat.le_succ _)
  apply max_le _ (Nat.sub_le _ _)
  unfold ibmNextVal
  cases h : l[ξ]? with
  | none => exact Nat.zero_le _
  | some v =>
    have := isDesc_mem_le_headD hl (List.mem_of_getElem? h)
    dsimp; omega

private lemma nbinIter_headD_le_add {N : ℕ} {l₀ : List ℕ} (hl₀ : l₀.Pairwise (· ≥ ·))
    (L : ℕ) (w : Fin L → ℕ) : (nbinIter N l₀ L w).headD 0 ≤ l₀.headD 0 + L := by
  induction L with
  | zero => simp [nbinIter]
  | succ L ih =>
    have hstep := nbinListStep_headD_le_succ (N := N) (l := nbinIter N l₀ L (fun i => w i.castSucc))
      (nbinIter_isDesc N hl₀ L (fun i => w i.castSucc)) (w (Fin.last L))
    have hih := ih (fun i => w i.castSucc)
    simp only [nbinIter]
    omega

/-- Fact A: starting with `≥ 1` particle in every bin at distance `0..N` behind front,
this remains true at every step of `ibmIter`. -/
private lemma ibmIter_bin_pos {N : ℕ} {l₀ : List ℕ} (hl₀ : l₀.Pairwise (· ≥ ·))
    (hM : N ≤ l₀.headD 0) (hbins : ∀ d ≤ N, 1 ≤ l₀.count (l₀.headD 0 - d))
    (L : ℕ) (w : Fin L → ℕ) :
    ∀ d ≤ N, 1 ≤ (ibmIter l₀ L w).count ((ibmIter l₀ L w).headD 0 - d) := by
  induction L with
  | zero => exact hbins
  | succ L ih =>
    let prev := ibmIter l₀ L (fun i => w i.castSucc)
    have hprev_desc : prev.Pairwise (· ≥ ·) := ibmIter_isDesc hl₀ L (fun i => w i.castSucc)
    have hprev_M : N ≤ prev.headD 0 := le_trans hM (ibmIter_headD_mono l₀ L _)
    have hprev_bins : ∀ d ≤ N, 1 ≤ prev.count (prev.headD 0 - d) := ih (fun i => w i.castSucc)
    have hle : (ibmStep prev (w (Fin.last L))).headD 0 ≤ prev.headD 0 + 1 :=
      ibmStep_headD_le_succ hprev_desc (w (Fin.last L))
    have hge : prev.headD 0 ≤ (ibmStep prev (w (Fin.last L))).headD 0 := by
      unfold ibmStep; rw [insertDesc_headD]; exact le_max_right _ _
    intro d hd
    change 1 ≤ (ibmStep prev (w (Fin.last L))).count ((ibmStep prev (w (Fin.last L))).headD 0 - d)
    by_cases hadv : (ibmStep prev (w (Fin.last L))).headD 0 = prev.headD 0
    · rw [hadv, ibmStep, insertDesc_count]
      have := hprev_bins d hd
      omega
    · have hadv1 : (ibmStep prev (w (Fin.last L))).headD 0 = prev.headD 0 + 1 := by omega
      rw [hadv1]
      cases d with
      | zero =>
        rw [Nat.sub_zero, ibmStep, insertDesc_count]
        have hnv : ibmNextVal prev (w (Fin.last L)) = prev.headD 0 + 1 := by
          have h1 : (ibmStep prev (w (Fin.last L))).headD 0 =
              max (ibmNextVal prev (w (Fin.last L))) (prev.headD 0) := insertDesc_headD
          omega
        simp [hnv]
      | succ d' =>
        have hsub : prev.headD 0 + 1 - (d' + 1) = prev.headD 0 - d' := by omega
        rw [hsub, ibmStep, insertDesc_count]
        have := hprev_bins d' (by omega)
        omega

/-- Fact B: Relative particle dominance on a reset block (`M_λ ≥ N`, `M_θ ≥ N - 1`). -/
private lemma block_rel_dom {N : ℕ} (hN : 1 ≤ N) {l₀ t₀ : List ℕ}
    (hl₀ : l₀.Pairwise (· ≥ ·)) (ht₀ : t₀.Pairwise (· ≥ ·))
    (hMl : N ≤ l₀.headD 0) (hMt : N - 1 ≤ t₀.headD 0)
    (hl_bins : ∀ d < N, l₀.count (l₀.headD 0 - d) = 1)
    (ht_bins : ∀ d < N, t₀.count (t₀.headD 0 - d) = 1)
    (L : ℕ) (w : Fin L → ℕ) :
    let Ml := l₀.headD 0
    let Mt := t₀.headD 0
    let ls := ibmIter l₀ L w
    let ts := nbinIter N t₀ L w
    (∀ a : ℕ, ts.headD 0 - Mt ≤ a →
      countGe ls (Ml + a + 1 - N) ≤ countGe ts (Mt + a + 1 - N)) ∧
    ls.headD 0 - Ml ≤ ts.headD 0 - Mt := by
  induction L with
  | zero =>
    dsimp [ibmIter, nbinIter]
    refine ⟨fun a _ => ?_, by omega⟩
    -- At step 0, compare countGe l₀ (Ml + a + 1 - N) and countGe t₀ (Mt + a + 1 - N)
    by_cases ha : a ≥ N
    · -- Both positions > front, so both countGe are 0!
      have h1 : countGe l₀ (l₀.headD 0 + a + 1 - N) = 0 := by
        apply countGe_eq_zero_of_forall_lt
        intro v hv; have := isDesc_mem_le_headD hl₀ hv; omega
      have h2 : countGe t₀ (t₀.headD 0 + a + 1 - N) = 0 := by
        apply countGe_eq_zero_of_forall_lt
        intro v hv; have := isDesc_mem_le_headD ht₀ hv; omega
      omega
    · -- a < N: distance behind front is d = N - 1 - a < N!
      -- Both l₀ and t₀ have count = 1 at front - 0, front - 1, ..., front - d, and 0 above front!
      have hcount_eq : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → N - 1 ≤ l.headD 0 →
          (∀ d < N, l.count (l.headD 0 - d) = 1) →
          ∀ m ≤ N, countGe l (l.headD 0 + 1 - m) = m := by
        intro l hl hM hcb m hm
        induction m with
        | zero =>
          apply countGe_eq_zero_of_forall_lt
          intro v hv; have := isDesc_mem_le_headD hl hv; omega
        | succ m' ihm =>
          have hstep : l.headD 0 + 1 - (m' + 1) + 1 = l.headD 0 + 1 - m' := by omega
          rw [countGe_eq_sum_count_add, hstep, ihm (by omega)]
          have hsub : l.headD 0 + 1 - (m' + 1) = l.headD 0 - m' := by omega
          rw [hsub, hcb m' (by omega)]
          omega
      have hsub1 : l₀.headD 0 + a + 1 - N = l₀.headD 0 + 1 - (N - a) := by omega
      have hsub2 : t₀.headD 0 + a + 1 - N = t₀.headD 0 + 1 - (N - a) := by omega
      rw [hsub1, hsub2, hcount_eq l₀ hl₀ (by omega) hl_bins (N - a) (by omega),
          hcount_eq t₀ ht₀ hMt ht_bins (N - a) (by omega)]
  | succ L ih =>
    let Ml := l₀.headD 0
    let Mt := t₀.headD 0
    let ls := ibmIter l₀ L (fun i => w i.castSucc)
    let ts := nbinIter N t₀ L (fun i => w i.castSucc)
    let ξ := w (Fin.last L)
    have hih := ih (fun i => w i.castSucc)
    have hdom : ∀ a : ℕ, ts.headD 0 - Mt ≤ a →
        countGe ls (Ml + a + 1 - N) ≤ countGe ts (Mt + a + 1 - N) := hih.1
    have hfront : ls.headD 0 - Ml ≤ ts.headD 0 - Mt := hih.2
    have hls_desc := ibmIter_isDesc hl₀ L (fun i => w i.castSucc)
    have hts_desc := nbinIter_isDesc N ht₀ L (fun i => w i.castSucc)
    have hls_M : Ml ≤ ls.headD 0 := ibmIter_headD_mono l₀ L _
    have hts_M : Mt ≤ ts.headD 0 := nbinIter_headD_mono N t₀ L _
    set pl := ibmNextVal ls ξ
    set pt := nbinNextVal N ts ξ
    have hrel_p : pl + Mt ≤ pt + Ml := by
      by_cases hbelow : pl ≤ Ml + (ts.headD 0 - Mt) + 1 - N
      · have hclamp : ts.headD 0 + 1 - N ≤ pt := le_max_right _ _
        omega
      · have hpl_pos : 1 ≤ pl := by omega
        have hpl_def : pl = ibmNextVal ls ξ := rfl
        cases hget : ls[ξ]? with
        | none =>
          have : pl = 0 := by simp [hpl_def, ibmNextVal, hget]
          omega
        | some v =>
          have hpl_eq : pl = v + 1 := by simp [hpl_def, ibmNextVal, hget]
          set a := v + N - 1 - Ml
          have ha_ge : ts.headD 0 - Mt ≤ a := by omega
          have hv_eq : Ml + a + 1 - N = v := by omega
          have hlt1 : ξ < countGe ls v :=
            (isDesc_getElem_ge_iff_lt_countGe hls_desc v ξ).mp ⟨v, hget, le_refl v⟩
          have hlt2 : ξ < countGe ts (Mt + a + 1 - N) := by
            rw [← hv_eq] at hlt1
            exact lt_of_lt_of_le hlt1 (hdom a ha_ge)
          rcases (isDesc_getElem_ge_iff_lt_countGe hts_desc (Mt + a + 1 - N) ξ).mpr hlt2 with ⟨u, hu, huv⟩
          have hpt_ge : u + 1 ≤ pt := by
            unfold pt nbinNextVal ibmNextVal
            rw [hu]; exact le_max_left _ _
          omega
    -- Now update countGe for all a ≥ (nbinListStep N ts ξ).headD 0 - Mt
    have hdom' : ∀ a : ℕ, (nbinListStep N ts ξ).headD 0 - Mt ≤ a →
        countGe (ibmStep ls ξ) (Ml + a + 1 - N) ≤ countGe (nbinListStep N ts ξ) (Mt + a + 1 - N) := by
      intro a ha
      have ha_old : ts.headD 0 - Mt ≤ a := by
        have : ts.headD 0 ≤ (nbinListStep N ts ξ).headD 0 := by
          simp only [nbinListStep, insertDesc_headD]; exact le_max_right _ _
        omega
      change countGe (insertDesc pl ls) (Ml + a + 1 - N) ≤ countGe (insertDesc pt ts) (Mt + a + 1 - N)
      rw [countGe_insertDesc, countGe_insertDesc]
      have h1 := hdom a ha_old
      split_ifs with h1' h2' <;> omega
    have hfront' : (ibmStep ls ξ).headD 0 - Ml ≤ (nbinListStep N ts ξ).headD 0 - Mt := by
      change (insertDesc pl ls).headD 0 - Ml ≤ (insertDesc pt ts).headD 0 - Mt
      rw [insertDesc_headD, insertDesc_headD]
      omega
    exact ⟨hdom', hfront'⟩

/-- Terlat's key combinatorial lemma: on any reset block where `nbinIter` pulls ahead of `ibmIter`,
the height `∑ i, w i` is at least `(N + 1) * (N + 2) / 2`. -/
private lemma block_diff_implies_height_ge {N : ℕ} (hN : 1 ≤ N) {l₀ t₀ : List ℕ}
    (hl₀ : l₀.Pairwise (· ≥ ·)) (ht₀ : t₀.Pairwise (· ≥ ·))
    (hMl : N ≤ l₀.headD 0) (hMt : N - 1 ≤ t₀.headD 0)
    (hl_bins : ∀ d ≤ N, l₀.count (l₀.headD 0 - d) = 1)
    (ht_bins : ∀ d < N, t₀.count (t₀.headD 0 - d) = 1)
    (L : ℕ) (w : Fin L → ℕ)
    (hdiff : (ibmIter l₀ L w).headD 0 - l₀.headD 0 < (nbinIter N t₀ L w).headD 0 - t₀.headD 0) :
    (N + 1) * (N + 2) / 2 ≤ ∑ s : Fin L, w s := by
  set Ml := l₀.headD 0
  set Mt := t₀.headD 0
  let ls : (s : ℕ) → s ≤ L → List ℕ := fun s hs => ibmIter l₀ s (fun i => w ⟨i.val, by omega⟩)
  let ts : (s : ℕ) → s ≤ L → List ℕ := fun s hs => nbinIter N t₀ s (fun i => w ⟨i.val, by omega⟩)
  let fl : (s : ℕ) → s ≤ L → ℕ := fun s hs => (ls s hs).headD 0 - Ml
  let ft : (s : ℕ) → s ≤ L → ℕ := fun s hs => (ts s hs).headD 0 - Mt
  let cntl : (s : ℕ) → s ≤ L → ℕ → ℕ := fun s hs d => (ls s hs).count ((ls s hs).headD 0 - d)
  let cntt : (s : ℕ) → s ≤ L → ℕ → ℕ := fun s hs d => (ts s hs).count ((ts s hs).headD 0 - d)
  -- Helper: sum of bin counts for distances 0..D equals countGe at (headD - D)
  have hsum_bins : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ D : ℕ, D ≤ l.headD 0 →
      countGe l (l.headD 0 - D) = ∑ d ∈ Finset.range (D + 1), l.count (l.headD 0 - d) := by
    intro l hl D hD
    induction D with
    | zero =>
      rw [Nat.sub_zero, zero_add, Finset.sum_range_one, Nat.sub_zero]
      rw [countGe_eq_sum_count_add]
      have h0 : countGe l (l.headD 0 + 1) = 0 := by
        apply countGe_eq_zero_of_forall_lt
        intro v hv; have := isDesc_mem_le_headD hl hv; omega
      omega
    | succ D' ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), countGe_eq_sum_count_add]
      have hstep : l.headD 0 - (D' + 1) + 1 = l.headD 0 - D' := by omega
      rw [hstep]; omega
  -- Fact A on ls: ∀ s hs d ≤ N, 1 ≤ cntl s hs d
  have hA : ∀ s (hs : s ≤ L) d, d ≤ N → 1 ≤ cntl s hs d := fun s hs d hd =>
    ibmIter_bin_pos hl₀ hMl (fun d' hd' => by rw [hl_bins d' hd']) s _ d hd
  -- Fact B on every s ≤ L
  have hB : ∀ s (hs : s ≤ L), fl s hs ≤ ft s hs := fun s hs =>
    (block_rel_dom hN hl₀ ht₀ hMl hMt (fun d hd => hl_bins d (le_of_lt hd)) ht_bins s _).2
  -- Define predicate P k s for k ∈ 1..N+1, s ≤ L
  let P : ℕ → (s : ℕ) → s ≤ L → Prop := fun k s hs =>
    if k = N + 1 then fl s hs ≠ ft s hs
    else fl s hs ≠ ft s hs ∨ ∃ d ≤ N - k, cntl s hs d ≠ cntt s hs d
  -- At s = 0, P k 0 is false for all k ∈ 1..N+1
  have hP0 : ∀ k, 1 ≤ k → k ≤ N + 1 → ¬ P k 0 (Nat.zero_le L) := by
    intro k hk1 hk2
    dsimp only [P]
    split_ifs with hkN
    · dsimp [fl, ft, ls, ts, ibmIter, nbinIter]; omega
    · push Not
      refine ⟨by dsimp [fl, ft, ls, ts, ibmIter, nbinIter]; omega, fun d hd => ?_⟩
      dsimp [cntl, cntt, ls, ts, ibmIter, nbinIter]
      rw [hl_bins d (by omega), ht_bins d (by omega)]
  -- Helper: given s_hi ≤ L with P k s_hi, there exists minimal j < s_hi with ¬ P k j and P k (j + 1)
  have hexists_min : ∀ k, 1 ≤ k → k ≤ N + 1 → ∀ s_hi (hs : s_hi ≤ L), P k s_hi hs →
      ∃ j : ℕ, ∃ hj : j < s_hi,
        (∀ s (hs' : s ≤ j), ¬ P k s (by omega)) ∧ P k (j + 1) (by omega) := by
    intro k hk1 hk2 s_hi hs hP
    classical
    let S : Finset (Fin (s_hi + 1)) := Finset.univ.filter (fun i => P k i.val (by omega))
    have hSne : S.Nonempty := ⟨Fin.last s_hi, by simp [S, hP]⟩
    let m := S.min' hSne
    have hm_P : P k m.val (by omega) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hP_congr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ L) (hb : b ≤ L),
        P k a ha ↔ P k b hb := by
      intro a b hab _ _; subst hab; exact Iff.rfl
    have hm_pos : 0 < m.val := by
      by_contra h0
      have hm0 : m.val = 0 := by omega
      exact hP0 k hk1 hk2 ((hP_congr hm0 (by omega) (Nat.zero_le L)).mp hm_P)
    refine ⟨m.val - 1, by omega, ?_, ?_⟩
    · intro s hs' hPs
      have hmem : (⟨s, by omega⟩ : Fin (s_hi + 1)) ∈ S := by simp [S, hPs]
      have hle := Finset.min'_le S _ hmem
      have : m.val ≤ s := hle
      omega
    · exact (hP_congr (by omega : m.val - 1 + 1 = m.val) (by omega) (by omega)).mpr hm_P
  -- Descending induction: for every k ∈ 1..N+1, build strictly increasing indices j_k < ... < j_{N+1} < L
  -- with w j_r ≥ N + 2 - r for all k ≤ r ≤ N + 1!
  have hdesc_ind : ∀ m ≤ N,
      let k := N + 1 - m
      ∃ idx : (r : ℕ) → k ≤ r → r ≤ N + 1 → Fin L,
        (∀ r1 h1a h1b r2 h2a h2b, r1 < r2 → idx r1 h1a h1b < idx r2 h2a h2b) ∧
        (∀ r ha hb, N + 2 - r ≤ w (idx r ha hb)) ∧
        (∀ s (hs : s ≤ (idx k (le_refl k) (by omega)).val), ¬ P k s (by omega)) ∧
        P k ((idx k (le_refl k) (by omega)).val + 1) (by omega) ∧
        (k ≤ N → fl ((idx k (le_refl k) (by omega)).val + 1) (by omega) =
          ft ((idx k (le_refl k) (by omega)).val + 1) (by omega)) := by
    intro m hm
    induction m with
    | zero =>
      -- Base case: k = N + 1
      have hPL : P (N + 1) L (le_refl L) := by
        dsimp only [P]; simp only [↓reduceIte]; dsimp only [fl, ft, ls, ts]; exact ne_of_lt hdiff
      rcases hexists_min (N + 1) (by omega) (le_refl _) L (le_refl L) hPL with ⟨j, hj, hmin, hPj1⟩
      -- At step j → j+1: fl j = ft j, fl (j+1) < ft (j+1), so w j ≥ cntl j 0 ≥ 1!
      have hfl_eq : fl j (by omega) = ft j (by omega) := by
        have hnot := hmin j (le_refl j)
        dsimp only [P] at hnot; simp only [↓reduceIte, not_not] at hnot
        exact hnot
      have hfl_lt : fl (j + 1) (by omega) < ft (j + 1) (by omega) := by
        have hle := hB (j + 1) (by omega)
        dsimp only [P] at hPj1; simp only [↓reduceIte] at hPj1
        omega
      have hwj : 1 ≤ w ⟨j, hj⟩ := by
        -- If w j = 0, then ls advances front by 1 (since ls is nonempty), so fl (j+1) = fl j + 1 ≥ ft (j+1)!
        by_contra hw0
        have hwz : w ⟨j, hj⟩ = 0 := by omega
        have hne : ls j (by omega) ≠ [] := by
          intro h; have := hA j (by omega) 0 (Nat.zero_le N); simp [cntl, h] at this
        have hls_step : ls (j + 1) (by omega) = ibmStep (ls j (by omega)) (w ⟨j, hj⟩) := rfl
        have hts_step : ts (j + 1) (by omega) = nbinListStep N (ts j (by omega)) (w ⟨j, hj⟩) := rfl
        have hls_adv : (ls (j + 1) (by omega)).headD 0 = (ls j (by omega)).headD 0 + 1 := by
          rw [hls_step, hwz, ibmStep_zero_eq (ibmIter_isDesc hl₀ j _) hne]; rfl
        have hts_le : (nbinListStep N (ts j (by omega)) (w ⟨j, hj⟩)).headD 0 ≤
            (ts j (by omega)).headD 0 + 1 :=
          nbinListStep_headD_le_succ (N := N)
            (nbinIter_isDesc N ht₀ j (fun i => w ⟨i.val, by omega⟩)) (w ⟨j, hj⟩)
        have hls_M : Ml ≤ (ls j (by omega)).headD 0 := ibmIter_headD_mono l₀ j _
        have hts_M : Mt ≤ (ts j (by omega)).headD 0 := nbinIter_headD_mono N t₀ j _
        dsimp only [fl, ft] at hfl_eq hfl_lt
        rw [hls_adv] at hfl_lt
        rw [hts_step] at hfl_lt
        omega
      refine ⟨fun r hr1 hr2 => ⟨j, hj⟩, fun r1 h1a h1b r2 h2a h2b hlt => by omega,
        fun r ha hb => by dsimp; omega,
        hmin, hPj1, fun h => by omega⟩
    | succ m' ihm =>
      let k_prev := N + 1 - m'
      let k := N + 1 - (m' + 1)
      have hk_rel : k_prev = k + 1 := by omega
      have hk_leN : k ≤ N := by omega
      have hk_ge1 : 1 ≤ k := by omega
      rcases ihm (by omega) with ⟨idx, hidx_mono, hidx_w, hidx_min, hidx_P, hidx_feq⟩
      set j_prev := idx k_prev (le_refl k_prev) (by omega)
      -- First prove P k j_prev.val holds!
      have hPk_jprev : P k j_prev.val (by omega) := by
        -- Show cntl j_prev (N - k) ≠ cntt j_prev (N - k)!
        dsimp only [P]
        have hkne : k ≠ N + 1 := by omega
        simp only [hkne, ↓reduceIte]
        right
        refine ⟨N - k, le_refl _, ?_⟩
        intro hcnt_eq
        -- At step j_prev → j_prev + 1:
        set s := j_prev.val
        have hsL : s < L := j_prev.isLt
        have hls_desc : (ls s (by omega)).Pairwise (· ≥ ·) := ibmIter_isDesc hl₀ s (fun i => w ⟨i.val, by omega⟩)
        have hts_desc : (ts s (by omega)).Pairwise (· ≥ ·) := nbinIter_isDesc N ht₀ s (fun i => w ⟨i.val, by omega⟩)
        have hls_M : Ml ≤ (ls s (by omega)).headD 0 := ibmIter_headD_mono l₀ s _
        have hts_M : Mt ≤ (ts s (by omega)).headD 0 := nbinIter_headD_mono N t₀ s _
        have hfl_s : fl s (by omega) = ft s (by omega) := by
          have hnot := hidx_min s (le_refl s)
          dsimp only [P] at hnot
          split_ifs at hnot
          · exact not_not.mp hnot
          · push Not at hnot; exact hnot.1
        have hcnt_lt : ∀ d < N - k, cntl s (by omega) d = cntt s (by omega) d := by
          intro d hd
          have hnot := hidx_min s (le_refl s)
          dsimp only [P] at hnot
          by_cases hkp : N + 1 - m' = N + 1
          · omega
          · simp only [hkp, ↓reduceIte] at hnot
            push Not at hnot
            exact hnot.2 d (by omega)
        have hcnt_le : ∀ d ≤ N - k, cntl s (by omega) d = cntt s (by omega) d := by
          intro d hd
          by_cases hlt : d < N - k
          · exact hcnt_lt d hlt
          · have : d = N - k := by omega
            subst this; exact hcnt_eq
        -- Therefore countGe at distance N - k behind front is EQUAL in ls s and ts s!
        have hcg_eq : countGe (ls s (by omega)) ((ls s (by omega)).headD 0 - (N - k)) =
            countGe (ts s (by omega)) ((ts s (by omega)).headD 0 - (N - k)) := by
          rw [hsum_bins _ hls_desc (N - k) (by omega), hsum_bins _ hts_desc (N - k) (by omega)]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mem_range] at hd
          exact hcnt_le d (by omega)
        -- Now analyze step s → s + 1!
        set pl := ibmNextVal (ls s (by omega)) (w ⟨s, hsL⟩)
        set pt := nbinNextVal N (ts s (by omega)) (w ⟨s, hsL⟩)
        by_cases hkp : N + 1 - m' = N + 1
        · have hPj1 : fl (s + 1) (by omega) ≠ ft (s + 1) (by omega) := by
            have hp : P k_prev (s + 1) (by omega) := hidx_P
            dsimp only [P] at hp
            rw [if_pos hkp] at hp
            exact hp
          have hlt := lt_of_le_of_ne (hB (s + 1) (by omega)) hPj1
          have hls_le : (ls (s + 1) (by omega)).headD 0 ≤ (ls s (by omega)).headD 0 + 1 :=
            ibmStep_headD_le_succ hls_desc (w ⟨s, hsL⟩)
          have hts_le : (ts (s + 1) (by omega)).headD 0 ≤ (ts s (by omega)).headD 0 + 1 :=
            nbinListStep_headD_le_succ (N := N) hts_desc (w ⟨s, hsL⟩)
          have hls_ge : (ls s (by omega)).headD 0 ≤ (ls (s + 1) (by omega)).headD 0 := by
            change _ ≤ (ibmStep _ _).headD 0; unfold ibmStep; rw [insertDesc_headD]; exact le_max_right _ _
          have hts_ge : (ts s (by omega)).headD 0 ≤ (ts (s + 1) (by omega)).headD 0 := by
            change _ ≤ (nbinListStep _ _ _).headD 0; unfold nbinListStep; rw [insertDesc_headD]; exact le_max_right _ _
          have hpt_adv : pt = (ts s (by omega)).headD 0 + 1 := by
            have h1 : (ts (s + 1) (by omega)).headD 0 = max pt ((ts s (by omega)).headD 0) :=
              insertDesc_headD
            dsimp only [fl, ft] at hfl_s hlt
            omega
          have hts_get : ∃ u, (ts s (by omega))[w ⟨s, hsL⟩]? = some u ∧ (ts s (by omega)).headD 0 ≤ u := by
            have hpt_def : pt = max (ibmNextVal (ts s (by omega)) (w ⟨s, hsL⟩)) ((ts s (by omega)).headD 0 + 1 - N) := rfl
            have hnotclamp : (ts s (by omega)).headD 0 + 1 - N < (ts s (by omega)).headD 0 + 1 := by omega
            have hne_max : ibmNextVal (ts s (by omega)) (w ⟨s, hsL⟩) = (ts s (by omega)).headD 0 + 1 := by omega
            unfold ibmNextVal at hne_max
            cases hg : (ts s (by omega))[w ⟨s, hsL⟩]? with
            | none => rw [hg] at hne_max; dsimp at hne_max; omega
            | some u => rw [hg] at hne_max; dsimp at hne_max; exact ⟨u, rfl, by omega⟩
          have hw_lt : w ⟨s, hsL⟩ < countGe (ts s (by omega)) ((ts s (by omega)).headD 0) :=
            (isDesc_getElem_ge_iff_lt_countGe hts_desc _ _).mp hts_get
          have hNk0 : N - k = 0 := by omega
          rw [hNk0, Nat.sub_zero, Nat.sub_zero] at hcg_eq
          rw [← hcg_eq] at hw_lt
          rcases (isDesc_getElem_ge_iff_lt_countGe hls_desc _ _).mpr hw_lt with ⟨v, hv, hvl⟩
          have hpl_adv : (ls s (by omega)).headD 0 + 1 ≤ pl := by
            change _ ≤ ibmNextVal (ls s (by omega)) (w ⟨s, hsL⟩)
            unfold ibmNextVal; rw [hv]; dsimp; omega
          have hls_adv : (ls s (by omega)).headD 0 + 1 ≤ (ls (s + 1) (by omega)).headD 0 := by
            change _ ≤ (ibmStep _ _).headD 0
            rw [ibmStep, insertDesc_headD]
            exact le_trans hpl_adv (le_max_left _ _)
          dsimp only [fl, ft] at hfl_s hlt
          omega
        · have hfeq1 : fl (s + 1) (by omega) = ft (s + 1) (by omega) := hidx_feq (by omega)
          have hPj1 : ∃ d₀ ≤ N - k_prev, cntl (s + 1) (by omega) d₀ ≠ cntt (s + 1) (by omega) d₀ := by
            have hp := hidx_P
            dsimp only [P] at hp; simp only [hkp, ↓reduceIte] at hp
            rcases hp with hne | hex
            · exact absurd hfeq1 hne
            · exact hex
          rcases hPj1 with ⟨d₀, hd₀_le, hd₀_ne⟩
          have hls_le : (ls (s + 1) (by omega)).headD 0 ≤ (ls s (by omega)).headD 0 + 1 :=
            ibmStep_headD_le_succ hls_desc (w ⟨s, hsL⟩)
          have hls_ge : (ls s (by omega)).headD 0 ≤ (ls (s + 1) (by omega)).headD 0 := by
            change _ ≤ (ibmStep _ _).headD 0; unfold ibmStep; rw [insertDesc_headD]; exact le_max_right _ _
          by_cases hadv : (ls (s + 1) (by omega)).headD 0 = (ls s (by omega)).headD 0 + 1
          · have hadv_t : (ts (s + 1) (by omega)).headD 0 = (ts s (by omega)).headD 0 + 1 := by
              dsimp only [fl, ft] at hfl_s hfeq1; omega
            cases d₀ with
            | zero =>
              have hcl : cntl (s + 1) (by omega) 0 = 1 := by
                dsimp only [cntl]; rw [hadv, Nat.sub_zero]
                change (insertDesc pl (ls s (by omega))).count ((ls s (by omega)).headD 0 + 1) = 1
                rw [insertDesc_count]
                have hpl_eq : pl = (ls s (by omega)).headD 0 + 1 := by
                  have := insertDesc_headD (x := pl) (l := ls s (by omega))
                  change (ls (s + 1) (by omega)).headD 0 = _ at this
                  omega
                have hnot : (ls s (by omega)).headD 0 + 1 ∉ ls s (by omega) := by
                  intro hm; have := isDesc_mem_le_headD hls_desc hm; omega
                rw [List.count_eq_zero.mpr hnot, hpl_eq]; simp
              have hct : cntt (s + 1) (by omega) 0 = 1 := by
                dsimp only [cntt]; rw [hadv_t, Nat.sub_zero]
                change (insertDesc pt (ts s (by omega))).count ((ts s (by omega)).headD 0 + 1) = 1
                rw [insertDesc_count]
                have hpt_eq : pt = (ts s (by omega)).headD 0 + 1 := by
                  have := insertDesc_headD (x := pt) (l := ts s (by omega))
                  change (ts (s + 1) (by omega)).headD 0 = _ at this
                  omega
                have hnot : (ts s (by omega)).headD 0 + 1 ∉ ts s (by omega) := by
                  intro hm; have := isDesc_mem_le_headD hts_desc hm; omega
                rw [List.count_eq_zero.mpr hnot, hpt_eq]; simp
              exact hd₀_ne (by rw [hcl, hct])
            | succ d' =>
              have hcl : cntl (s + 1) (by omega) (d' + 1) = cntl s (by omega) d' := by
                dsimp only [cntl]; rw [hadv]
                have hsub : (ls s (by omega)).headD 0 + 1 - (d' + 1) = (ls s (by omega)).headD 0 - d' := by omega
                rw [hsub]
                change (insertDesc pl (ls s (by omega))).count ((ls s (by omega)).headD 0 - d') = _
                rw [insertDesc_count]
                have hpl_eq : pl = (ls s (by omega)).headD 0 + 1 := by
                  have := insertDesc_headD (x := pl) (l := ls s (by omega))
                  change (ls (s + 1) (by omega)).headD 0 = _ at this
                  omega
                have hne : pl ≠ (ls s (by omega)).headD 0 - d' := by omega
                simp only [hne, ↓reduceIte, Nat.add_zero]
              have hct : cntt (s + 1) (by omega) (d' + 1) = cntt s (by omega) d' := by
                dsimp only [cntt]; rw [hadv_t]
                have hsub : (ts s (by omega)).headD 0 + 1 - (d' + 1) = (ts s (by omega)).headD 0 - d' := by omega
                rw [hsub]
                change (insertDesc pt (ts s (by omega))).count ((ts s (by omega)).headD 0 - d') = _
                rw [insertDesc_count]
                have hpt_eq : pt = (ts s (by omega)).headD 0 + 1 := by
                  have := insertDesc_headD (x := pt) (l := ts s (by omega))
                  change (ts (s + 1) (by omega)).headD 0 = _ at this
                  omega
                have hne : pt ≠ (ts s (by omega)).headD 0 - d' := by omega
                simp only [hne, ↓reduceIte, Nat.add_zero]
              exact hd₀_ne (by rw [hcl, hct, hcnt_le d' (by omega)])
          · -- Neither advanced! So ls (s+1).headD = ls s.headD and ts (s+1).headD = ts s.headD!
            have hls_stay : (ls (s + 1) (by omega)).headD 0 = (ls s (by omega)).headD 0 := by omega
            have hts_M1 : Mt ≤ (ts (s + 1) (by omega)).headD 0 := nbinIter_headD_mono N t₀ (s + 1) _
            have hts_stay : (ts (s + 1) (by omega)).headD 0 = (ts s (by omega)).headD 0 := by
              dsimp only [fl, ft] at hfl_s hfeq1; omega
            -- Since cntl (s+1) d₀ ≠ cntt (s+1) d₀ while cntl s d₀ = cntt s d₀:
            -- One of pl, pt equals (headD - d₀) and the other does NOT!
            have hcl_eq : cntl (s + 1) (by omega) d₀ =
                cntl s (by omega) d₀ + if pl = (ls s (by omega)).headD 0 - d₀ then 1 else 0 := by
              dsimp only [cntl]; rw [hls_stay]; exact insertDesc_count _ _ _
            have hct_eq : cntt (s + 1) (by omega) d₀ =
                cntt s (by omega) d₀ + if pt = (ts s (by omega)).headD 0 - d₀ then 1 else 0 := by
              dsimp only [cntt]; rw [hts_stay]; exact insertDesc_count _ _ _
            -- Since d₀ ≤ N - k_prev = N - k - 1 < N - 1, any particle added at distance ≤ d₀
            -- comes from a particle at distance ≤ d₀ + 1 ≤ N - k (NOT from the clamp at N - 1!).
            -- Wait: ALL bin counts at distances 0 .. N - k are EQUAL between ls s and ts s!
            -- So for EVERY d ≤ N - k, countGe ls (ls.headD - d) = countGe ts (ts.headD - d)!
            have hcg_all : ∀ d ≤ N - k,
                countGe (ls s (by omega)) ((ls s (by omega)).headD 0 - d) =
                countGe (ts s (by omega)) ((ts s (by omega)).headD 0 - d) := by
              intro d hd
              have hd1 : d ≤ (ls s (by omega)).headD 0 := le_trans hd (le_trans (Nat.sub_le N k) (le_trans hMl hls_M))
              have hNk_le : N - k ≤ N - 1 := Nat.sub_le_sub_left hk_ge1 N
              have hd2 : d ≤ (ts s (by omega)).headD 0 := le_trans hd (le_trans hNk_le (le_trans hMt hts_M))
              rw [hsum_bins _ hls_desc d hd1, hsum_bins _ hts_desc d hd2]
              apply Finset.sum_congr rfl
              intro d' hd'; rw [Finset.mem_range] at hd'
              exact hcnt_le d' (by omega)
            -- Hence pl = ls.headD - d₀ ↔ pt = ts.headD - d₀!!
            have hiff : pl = (ls s (by omega)).headD 0 - d₀ ↔ pt = (ts s (by omega)).headD 0 - d₀ := by
              -- Both are ≤ headD (since neither advanced), and pt ≥ ts.headD + 1 - N < ts.headD - d₀!
              have hpl_le : pl ≤ (ls s (by omega)).headD 0 := by
                have := insertDesc_headD (x := pl) (l := ls s (by omega))
                change (ls (s + 1) (by omega)).headD 0 = _ at this
                omega
              have hpt_le : pt ≤ (ts s (by omega)).headD 0 := by
                have := insertDesc_headD (x := pt) (l := ts s (by omega))
                change (ts (s + 1) (by omega)).headD 0 = _ at this
                omega
              have hge_iff : ∀ d ≤ N - k - 1,
                  (ls s (by omega)).headD 0 - d ≤ pl ↔ (ts s (by omega)).headD 0 - d ≤ pt := by
                intro d hd
                have h1 : (ls s (by omega)).headD 0 - d ≤ pl ↔
                    w ⟨s, hsL⟩ < countGe (ls s (by omega)) ((ls s (by omega)).headD 0 - (d + 1)) := by
                  rw [← isDesc_getElem_ge_iff_lt_countGe hls_desc]
                  change _ ≤ ibmNextVal (ls s (by omega)) (w ⟨s, hsL⟩) ↔ _
                  unfold ibmNextVal
                  cases hg : (ls s (by omega))[w ⟨s, hsL⟩]? with
                  | none =>
                    constructor
                    · intro h; dsimp at h; omega
                    · rintro ⟨v, hv, _⟩; cases hv
                  | some v =>
                    dsimp
                    constructor
                    · intro h; exact ⟨v, rfl, by omega⟩
                    · rintro ⟨v', hv', hle⟩; injection hv' with heq; subst heq; omega
                have h2 : (ts s (by omega)).headD 0 - d ≤ pt ↔
                    w ⟨s, hsL⟩ < countGe (ts s (by omega)) ((ts s (by omega)).headD 0 - (d + 1)) := by
                  rw [← isDesc_getElem_ge_iff_lt_countGe hts_desc]
                  change _ ≤ nbinNextVal N (ts s (by omega)) (w ⟨s, hsL⟩) ↔ _
                  unfold nbinNextVal ibmNextVal
                  have hcl_lt : (ts s (by omega)).headD 0 + 1 - N < (ts s (by omega)).headD 0 - d := by
                    have hNk1 : N - k - 1 < N - 1 := by
                      have h1 : N - k ≤ N - 1 := Nat.sub_le_sub_left hk_ge1 N
                      have hlt : k < N := by
                        have : N + 1 - m' ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.sub_le _ _) hkp)
                        exact lt_of_lt_of_le ((Nat.lt_succ_self k).trans_eq hk_rel.symm) this
                      have h2 : 1 ≤ N - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt (lt_of_le_of_lt hk_ge1 hlt))
                      exact (Nat.sub_lt_of_pos_le Nat.zero_lt_one h2).trans_le' (Nat.sub_le_sub_right h1 1)
                    have hdn : d < N - 1 := lt_of_le_of_lt hd hNk1
                    have hts_geN : N - 1 ≤ (ts s (by omega)).headD 0 := le_trans hMt hts_M
                    have haux : ∀ a b c : ℕ, 1 ≤ c → b < c - 1 → c - 1 ≤ a → a + 1 - c < a - b := fun _ _ _ _ _ _ => by omega
                    exact haux _ d N hN hdn hts_geN
                  cases hg : (ts s (by omega))[w ⟨s, hsL⟩]? with
                  | none =>
                    constructor
                    · intro h; dsimp at h; omega
                    · rintro ⟨u, hu, _⟩; cases hu
                  | some u =>
                    dsimp
                    constructor
                    · intro h; exact ⟨u, rfl, by omega⟩
                    · rintro ⟨u', hu', hle⟩; injection hu' with heq; subst heq; omega
                rw [h1, h2, hcg_all (d + 1) (by omega)]
              cases d₀ with
              | zero =>
                have h0 := hge_iff 0 (Nat.zero_le _)
                simp only [Nat.sub_zero] at h0 ⊢
                omega
              | succ d' =>
                have hNk_eq : N - k_prev = N - k - 1 := by
                  rw [hk_rel, Nat.sub_add_eq]
                have hd1 : d' + 1 ≤ N - k - 1 := hNk_eq ▸ hd₀_le
                have h1 := hge_iff (d' + 1) hd1
                have h2 := hge_iff d' (le_trans (Nat.le_succ d') hd1)
                have hNkm : N - k - 1 ≤ N - 1 := le_trans (Nat.sub_le _ 1) (Nat.sub_le_sub_left hk_ge1 N)
                have hd1_lt : d' + 1 ≤ (ls s (by omega)).headD 0 :=
                  le_trans hd1 (le_trans hNkm (le_trans (Nat.sub_le N 1) (le_trans hMl hls_M)))
                have hd2_lt : d' + 1 ≤ (ts s (by omega)).headD 0 :=
                  le_trans hd1 (le_trans hNkm (le_trans hMt hts_M))
                omega
            rw [hcl_eq, hct_eq, hcnt_le d₀ (by omega)] at hd₀_ne
            by_cases hp : pl = (ls s (by omega)).headD 0 - d₀
            · have hp' := hiff.mp hp
              simp only [hp, hp', ↓reduceIte] at hd₀_ne
              exact hd₀_ne rfl
            · have hp' : ¬ pt = (ts s (by omega)).headD 0 - d₀ := fun h => hp (hiff.mpr h)
              simp only [hp, hp', ↓reduceIte] at hd₀_ne
              exact hd₀_ne rfl
      -- Now apply hexists_min to P k at s_hi = j_prev.val!
      rcases hexists_min k hk_ge1 (by omega) j_prev.val (by omega) hPk_jprev with ⟨j, hj, hmin_k, hPk_j1⟩
      -- Note j < j_prev.val, so j + 1 ≤ j_prev.val, hence fl j = ft j AND fl (j+1) = ft (j+1)!
      have hfl_j : fl j (by omega) = ft j (by omega) := by
        have hnot := hmin_k j (le_refl j)
        dsimp only [P] at hnot
        have hkne : k ≠ N + 1 := by omega
        simp only [hkne, ↓reduceIte] at hnot
        push Not at hnot; exact hnot.1
      have hfl_j1 : fl (j + 1) (by omega) = ft (j + 1) (by omega) := by
        have hnot := hidx_min (j + 1) (Nat.succ_le_of_lt hj)
        dsimp only [P] at hnot
        split_ifs at hnot
        · exact not_not.mp hnot
        · push Not at hnot; exact hnot.1
      -- Prove w j ≥ N + 2 - k!
      have hwj : N + 2 - k ≤ w ⟨j, by omega⟩ := by
        -- At step j → j+1, ¬ P k j holds (so all cnt at d ≤ N - k agree),
        -- fl (j+1) = ft (j+1), and P k (j+1) holds (so some d₀ ≤ N - k has cntl ≠ cntt).
        have hls_desc : (ls j (by omega)).Pairwise (· ≥ ·) := ibmIter_isDesc hl₀ j (fun i => w ⟨i.val, by omega⟩)
        have hts_desc : (ts j (by omega)).Pairwise (· ≥ ·) := nbinIter_isDesc N ht₀ j (fun i => w ⟨i.val, by omega⟩)
        have hls_M : Ml ≤ (ls j (by omega)).headD 0 := ibmIter_headD_mono l₀ j _
        have hts_M : Mt ≤ (ts j (by omega)).headD 0 := nbinIter_headD_mono N t₀ j _
        have hcnt_j : ∀ d ≤ N - k, cntl j (by omega) d = cntt j (by omega) d := by
          have hnot := hmin_k j (le_refl j)
          dsimp only [P] at hnot
          have hkne : k ≠ N + 1 := by omega
          simp only [hkne, ↓reduceIte] at hnot
          push Not at hnot; exact hnot.2
        have hcg_lb : N + 2 - k ≤ countGe (ls j (by omega)) ((ls j (by omega)).headD 0 - (N - k + 1)) := by
          rw [hsum_bins _ hls_desc (N - k + 1) (by omega)]
          have h1 : ∑ d ∈ Finset.range (N - k + 1 + 1), (1 : ℕ) ≤
              ∑ d ∈ Finset.range (N - k + 1 + 1), (ls j (by omega)).count ((ls j (by omega)).headD 0 - d) := by
            apply Finset.sum_le_sum
            intro d hd; rw [Finset.mem_range] at hd
            exact hA j (by omega) d (by omega)
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
          omega
        -- Now prove countGe (ls j) (ls.headD - (N - k + 1)) ≤ w j!
        suffices hge_cg : countGe (ls j (by omega)) ((ls j (by omega)).headD 0 - (N - k + 1)) ≤ w ⟨j, by omega⟩ by
          omega
        by_contra hlt_cg
        push Not at hlt_cg
        -- Wait: if w j < countGe (ls j) (ls.headD - (N - k + 1)), does pl = pt (shifted)?
        -- Let d_hit be the distance of the w j-th particle in ls j!
        -- Actually, since countGe (ls j) (ls.headD - d) = countGe (ts j) (ts.headD - d) for ALL d ≤ N - k,
        -- and hlt_cg says w j < countGe (ls j) (ls.headD - (N - k + 1)):
        -- Wait: what if w j ≥ countGe (ls j) (ls.headD - (N - k))?
        -- Then in ls j, the w j-th particle is AT distance N - k + 1, so pl = ls.headD - (N - k)!
        -- And in ts j, by block_rel_dom, countGe (ts j) (ts.headD - (N - k + 1)) ≥ countGe (ls j) (ls.headD - (N - k + 1)) > w j
        -- (when k ≥ 2) OR pt ≥ ts.headD - (N - 1) = ts.headD - (N - k) (when k = 1)!
        -- AND w j ≥ countGe (ts j) (ts.headD - (N - k)), so pt ≤ ts.headD - (N - k)!
        -- SO pt = ts.headD - (N - k) TOO!! Hence pl and pt land at the EXACT SAME distance N - k!
        -- Let us check BOTH cases cleanly:
        set pl := ibmNextVal (ls j (by omega)) (w ⟨j, by omega⟩)
        set pt := nbinNextVal N (ts j (by omega)) (w ⟨j, by omega⟩)
        have hcg_eq_all : ∀ d ≤ N - k,
            countGe (ls j (by omega)) ((ls j (by omega)).headD 0 - d) =
            countGe (ts j (by omega)) ((ts j (by omega)).headD 0 - d) := by
          intro d hd
          rw [hsum_bins _ hls_desc d (by omega), hsum_bins _ hts_desc d (by omega)]
          apply Finset.sum_congr rfl
          intro d' hd'; rw [Finset.mem_range] at hd'
          exact hcnt_j d' (by omega)
        -- Show pl - Ml = pt - Mt (equivalently pl + Mt = pt + Ml)!
        have hrel_eq : pl + Mt = pt + Ml := by
          -- First, from block_rel_dom at step j, pl + Mt ≤ pt + Ml!
          have hdom_j := (block_rel_dom hN hl₀ ht₀ hMl hMt
            (fun d hd => hl_bins d (le_of_lt hd)) ht_bins j (fun i => w ⟨i.val, by omega⟩)).1
          have hle : pl + Mt ≤ pt + Ml := by
            by_cases hbelow : pl ≤ Ml + ft j (by omega) + 1 - N
            · have hclamp : (ts j (by omega)).headD 0 + 1 - N ≤ pt := le_max_right _ _
              dsimp only [ft] at hbelow; omega
            · have hpl_def : pl = ibmNextVal (ls j (by omega)) (w ⟨j, by omega⟩) := rfl
              cases hg : (ls j (by omega))[w ⟨j, by omega⟩]? with
              | none =>
                have : pl = 0 := by simp [hpl_def, ibmNextVal, hg]
                omega
              | some v =>
                have hpl_eq : pl = v + 1 := by simp [hpl_def, ibmNextVal, hg]
                set a := v + N - 1 - Ml
                have ha_ge : ft j (by omega) ≤ a := by
                  have hft_def : ft j (by omega) = (ts j (by omega)).headD 0 - Mt := rfl
                  omega
                have hv_eq : Ml + a + 1 - N = v := by omega
                have h1 : w ⟨j, by omega⟩ < countGe (ls j (by omega)) v :=
                  (isDesc_getElem_ge_iff_lt_countGe hls_desc v _).mp ⟨v, hg, le_refl v⟩
                rw [← hv_eq] at h1
                have h2 := lt_of_lt_of_le h1 (hdom_j a ha_ge)
                rcases (isDesc_getElem_ge_iff_lt_countGe hts_desc _ _).mpr h2 with ⟨u, hu, huv⟩
                have hpt_ge : u + 1 ≤ pt := by
                  change _ ≤ nbinNextVal N (ts j (by omega)) (w ⟨j, by omega⟩)
                  unfold nbinNextVal ibmNextVal; rw [hu]; exact le_max_left _ _
                omega
          -- Second, show pt + Ml ≤ pl + Mt!
          have hpl_ge : (ls j (by omega)).headD 0 - (N - k) ≤ pl := by
            rcases (isDesc_getElem_ge_iff_lt_countGe hls_desc _ _).mpr hlt_cg with ⟨v, hv, hvl⟩
            change _ ≤ ibmNextVal (ls j (by omega)) (w ⟨j, by omega⟩)
            unfold ibmNextVal; rw [hv]; dsimp; omega
          by_cases hpt_low : pt ≤ (ts j (by omega)).headD 0 - (N - k)
          · dsimp only [fl, ft] at hfl_j; omega
          · have hpt_notclamp : (ts j (by omega)).headD 0 + 1 - N < pt := by omega
            have hpt_def : pt = max (ibmNextVal (ts j (by omega)) (w ⟨j, by omega⟩)) ((ts j (by omega)).headD 0 + 1 - N) := rfl
            cases hu : (ts j (by omega))[w ⟨j, by omega⟩]? with
            | none =>
              have : pt = (ts j (by omega)).headD 0 + 1 - N := by simp [hpt_def, ibmNextVal, hu]
              omega
            | some u =>
              have hpt_eq : pt = max (u + 1) ((ts j (by omega)).headD 0 + 1 - N) := by
                simp [hpt_def, ibmNextVal, hu]
              have hu_ge : (ts j (by omega)).headD 0 - (N - k) ≤ u := by omega
              have hu_le : u ≤ (ts j (by omega)).headD 0 := isDesc_mem_le_headD hts_desc (List.mem_of_getElem? hu)
              set d_u := (ts j (by omega)).headD 0 - u
              have hdu_le : d_u ≤ N - k := by omega
              have hdu_eq : (ts j (by omega)).headD 0 - d_u = u := by omega
              have hlt_t : w ⟨j, by omega⟩ < countGe (ts j (by omega)) ((ts j (by omega)).headD 0 - d_u) :=
                (isDesc_getElem_ge_iff_lt_countGe hts_desc _ _).mp ⟨u, hu, by omega⟩
              rw [← hcg_eq_all d_u hdu_le] at hlt_t
              rcases (isDesc_getElem_ge_iff_lt_countGe hls_desc _ _).mpr hlt_t with ⟨v, hv, hvl⟩
              have hpl_ge2 : (ls j (by omega)).headD 0 - d_u + 1 ≤ pl := by
                change _ ≤ ibmNextVal (ls j (by omega)) (w ⟨j, by omega⟩)
                unfold ibmNextVal; rw [hv]; dsimp; omega
              dsimp only [fl, ft] at hfl_j
              omega
        have hPj1 := hPk_j1
        dsimp only [P] at hPj1
        have hkne : k ≠ N + 1 := by omega
        simp only [hkne, ↓reduceIte, hfl_j1, ne_eq, not_true_eq_false, false_or] at hPj1
        rcases hPj1 with ⟨d₀, hd₀_le, hd₀_ne⟩
        have hls_le : (ls (j + 1) (by omega)).headD 0 ≤ (ls j (by omega)).headD 0 + 1 :=
          ibmStep_headD_le_succ hls_desc (w ⟨j, by omega⟩)
        have hls_ge : (ls j (by omega)).headD 0 ≤ (ls (j + 1) (by omega)).headD 0 := by
          change _ ≤ (ibmStep _ _).headD 0; unfold ibmStep; rw [insertDesc_headD]; exact le_max_right _ _
        by_cases hadv : (ls (j + 1) (by omega)).headD 0 = (ls j (by omega)).headD 0 + 1
        · have hadv_t : (ts (j + 1) (by omega)).headD 0 = (ts j (by omega)).headD 0 + 1 := by
            dsimp only [fl, ft] at hfl_j hfl_j1; omega
          have hpl_eq : pl = (ls j (by omega)).headD 0 + 1 := by
            have := insertDesc_headD (x := pl) (l := ls j (by omega))
            change (ls (j + 1) (by omega)).headD 0 = _ at this; omega
          have hpt_eq : pt = (ts j (by omega)).headD 0 + 1 := by
            have := insertDesc_headD (x := pt) (l := ts j (by omega))
            change (ts (j + 1) (by omega)).headD 0 = _ at this; omega
          cases d₀ with
          | zero =>
            dsimp only [cntl, cntt] at hd₀_ne
            rw [hadv, hadv_t, Nat.sub_zero, Nat.sub_zero] at hd₀_ne
            change (insertDesc pl (ls j (by omega))).count _ ≠ (insertDesc pt (ts j (by omega))).count _ at hd₀_ne
            rw [insertDesc_count, insertDesc_count, hpl_eq, hpt_eq] at hd₀_ne
            have h1 : (ls j (by omega)).headD 0 + 1 ∉ ls j (by omega) := fun hm => by
              have := isDesc_mem_le_headD hls_desc hm; omega
            have h2 : (ts j (by omega)).headD 0 + 1 ∉ ts j (by omega) := fun hm => by
              have := isDesc_mem_le_headD hts_desc hm; omega
            rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2] at hd₀_ne
            simp at hd₀_ne
          | succ d' =>
            dsimp only [cntl, cntt] at hd₀_ne
            rw [hadv, hadv_t] at hd₀_ne
            have hs1 : (ls j (by omega)).headD 0 + 1 - (d' + 1) = (ls j (by omega)).headD 0 - d' := by omega
            have hs2 : (ts j (by omega)).headD 0 + 1 - (d' + 1) = (ts j (by omega)).headD 0 - d' := by omega
            rw [hs1, hs2] at hd₀_ne
            change (insertDesc pl (ls j (by omega))).count _ ≠ (insertDesc pt (ts j (by omega))).count _ at hd₀_ne
            rw [insertDesc_count, insertDesc_count] at hd₀_ne
            have hne1 : pl ≠ (ls j (by omega)).headD 0 - d' := by omega
            have hne2 : pt ≠ (ts j (by omega)).headD 0 - d' := by omega
            simp only [hne1, hne2, ↓reduceIte, Nat.add_zero] at hd₀_ne
            exact hd₀_ne (hcnt_j d' (by omega))
        · have hls_stay : (ls (j + 1) (by omega)).headD 0 = (ls j (by omega)).headD 0 := by omega
          have hts_M1 : Mt ≤ (ts (j + 1) (by omega)).headD 0 := nbinIter_headD_mono N t₀ (j + 1) _
          have hts_stay : (ts (j + 1) (by omega)).headD 0 = (ts j (by omega)).headD 0 := by
            dsimp only [fl, ft] at hfl_j hfl_j1; omega
          dsimp only [cntl, cntt] at hd₀_ne
          rw [hls_stay, hts_stay] at hd₀_ne
          change (insertDesc pl (ls j (by omega))).count _ ≠ (insertDesc pt (ts j (by omega))).count _ at hd₀_ne
          rw [insertDesc_count, insertDesc_count] at hd₀_ne
          have hNk_le : N - k ≤ N - 1 := Nat.sub_le_sub_left hk_ge1 N
          have hd₀_l : d₀ ≤ (ls j (by omega)).headD 0 :=
            le_trans hd₀_le (le_trans hNk_le (le_trans (Nat.sub_le N 1) (le_trans hMl hls_M)))
          have hd₀_t : d₀ ≤ (ts j (by omega)).headD 0 :=
            le_trans hd₀_le (le_trans hNk_le (le_trans hMt hts_M))
          have hiff : pl = (ls j (by omega)).headD 0 - d₀ ↔ pt = (ts j (by omega)).headD 0 - d₀ := by
            dsimp only [fl, ft] at hfl_j; omega
          have heq0 := hcnt_j d₀ hd₀_le
          dsimp only [cntl, cntt] at heq0
          by_cases hp : pl = (ls j (by omega)).headD 0 - d₀
          · have hp' := hiff.mp hp
            simp only [hp, hp', ↓reduceIte] at hd₀_ne
            exact hd₀_ne (by rw [heq0])
          · have hp' : ¬ pt = (ts j (by omega)).headD 0 - d₀ := fun h => hp (hiff.mpr h)
            simp only [hp, hp', ↓reduceIte] at hd₀_ne
            exact hd₀_ne (by rw [heq0])
      -- Package the extended index map idx' for k .. N + 1
      let idx' : (r : ℕ) → k ≤ r → r ≤ N + 1 → Fin L := fun r hr1 hr2 =>
        if h : r = k then ⟨j, by omega⟩ else idx r (by omega) hr2
      refine ⟨idx', ?_, ?_, ?_, ?_, ?_⟩
      · intro r1 h1a h1b r2 h2a h2b hlt
        dsimp only [idx']
        split_ifs with h1 h2
        · omega
        · have hlt1 : (⟨j, by omega⟩ : Fin L) < idx k_prev (le_refl k_prev) (by omega) :=
            Fin.lt_def.mpr (by exact hj)
          by_cases hr2 : r2 = k_prev
          · subst hr2; exact hlt1
          · exact lt_trans hlt1 (hidx_mono k_prev (le_refl _) (by omega) r2 (by omega) h2b (by omega))
        · omega
        · exact hidx_mono r1 (by omega) h1b r2 (by omega) h2b hlt
      · intro r ha hb
        dsimp only [idx']
        split_ifs with h1
        · subst h1; exact hwj
        · exact hidx_w r (by omega) hb
      · intro s hs
        have hidx_k : idx' k (le_refl k) (by omega) = ⟨j, by omega⟩ := by
          dsimp only [idx']; simp
        rw [hidx_k] at hs
        exact hmin_k s hs
      · have hidx_k : idx' k (le_refl k) (by omega) = ⟨j, by omega⟩ := by
          dsimp only [idx']; simp
        have hP_congr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ L) (hb : b ≤ L),
            P k a ha ↔ P k b hb := by
          intro a b hab _ _; subst hab; exact Iff.rfl
        exact (hP_congr (by rw [hidx_k]) (by omega) (by omega)).mpr hPk_j1
      · intro _
        have hidx_k : idx' k (le_refl k) (by omega) = ⟨j, by omega⟩ := by
          dsimp only [idx']; simp
        have hfl_congr : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ L) (hb : b ≤ L),
            (fl a ha = ft a ha) ↔ (fl b hb = ft b hb) := by
          intro a b hab _ _; subst hab; exact Iff.rfl
        exact (hfl_congr (by rw [hidx_k]) (by omega) (by omega)).mpr hfl_j1
  -- Apply hdesc_ind at m = N (so k = 1)!
  rcases hdesc_ind N (le_refl N) with ⟨idx, hidx_mono, hidx_w, _, _, _⟩
  have hk1 : N + 1 - N = 1 := by omega
  let f : Fin (N + 1) → Fin L := fun r => idx (r.val + 1) (by omega) (by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hab (ne_of_lt (hidx_mono _ (by omega) (by omega) _ (by omega) (by omega)
        (by have := Fin.lt_def.mp hlt; omega)))
    · exact absurd hab (ne_of_gt (hidx_mono _ (by omega) (by omega) _ (by omega) (by omega)
        (by have := Fin.lt_def.mp hgt; omega)))
  have hsum_ge : ∑ r : Fin (N + 1), w (f r) ≤ ∑ s : Fin L, w s := by
    rw [← Finset.sum_image (f := w) (g := f) (fun a _ b _ h => hf_inj h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum_lb : ∑ r : Fin (N + 1), (N + 1 - r.val) ≤ ∑ r : Fin (N + 1), w (f r) := by
    apply Finset.sum_le_sum
    intro r _
    have := hidx_w (r.val + 1) (by omega) (by omega)
    have heq : N + 2 - (r.val + 1) = N + 1 - r.val := by omega
    rw [heq] at this
    exact this
  have htri : ∑ r : Fin (N + 1), (N + 1 - r.val) = (N + 1) * (N + 2) / 2 := by
    have hrev : ∑ r : Fin (N + 1), (N + 1 - r.val) = ∑ k ∈ Finset.range (N + 1), (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => N + 1 - k)]
      rw [← Finset.sum_range_reflect (fun k => k + 1) (N + 1)]
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk; omega
    rw [hrev]
    have hsum_range : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k + 1) = (n + 1) * (n + 2) / 2 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hmul : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    exact hsum_range N
  omega

/-! ### Part 3c: Stopped zero-run blocks and expectation bound for `nbin - ibm` -/

private def stopLenAux (N : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | z, x :: xs =>
    if x = 0 then
      if z + 1 = N + 1 then 1 else 1 + stopLenAux N (z + 1) xs
    else
      1 + stopLenAux N 0 xs

private lemma stopLenAux_le_length (N z : ℕ) (l : List ℕ) :
    stopLenAux N z l ≤ l.length := by
  induction l generalizing z with
  | nil => exact le_refl 0
  | cons x xs ih =>
    unfold stopLenAux
    split_ifs
    · simp
    · simp only [List.length_cons]; have := ih (z + 1); omega
    · simp only [List.length_cons]; have := ih 0; omega

private lemma stopLenAux_pos (N z : ℕ) {l : List ℕ} (hl : l ≠ []) :
    1 ≤ stopLenAux N z l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    unfold stopLenAux
    split_ifs <;> omega

private lemma stopLenAux_antitone_z (N : ℕ) {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) (hz2 : z₂ ≤ N) (l : List ℕ) :
    stopLenAux N z₂ l ≤ stopLenAux N z₁ l := by
  induction l generalizing z₁ z₂ with
  | nil => exact le_refl 0
  | cons x xs ih =>
    unfold stopLenAux
    split_ifs with hx h2 h1 h1'
    · exact le_refl 1
    · omega
    · omega
    · have := ih (z₁ := z₁ + 1) (z₂ := z₂ + 1) (by omega) (by omega); omega
    · exact le_refl _

private lemma stopLenAux_append_le (N : ℕ) (a b : List ℕ) :
    stopLenAux N 0 (a ++ b) ≤ a.length + stopLenAux N 0 b := by
  have hgen : ∀ z ≤ N, stopLenAux N z (a ++ b) ≤ a.length + stopLenAux N 0 b := by
    induction a with
    | nil =>
      intro z hz
      simp only [List.nil_append, List.length_nil, zero_add]
      exact stopLenAux_antitone_z N (Nat.zero_le z) hz b
    | cons x xs ih =>
      intro z hz
      simp only [List.cons_append, List.length_cons]
      rw [stopLenAux]
      split_ifs with hx hz1
      · omega
      · have := ih (z + 1) (by omega); omega
      · have := ih 0 (Nat.zero_le N); omega
  exact hgen 0 (Nat.zero_le N)

private lemma stopLenAux_of_zeros (N : ℕ) (b : List ℕ) :
    stopLenAux N 0 (List.replicate (N + 1) 0 ++ b) = N + 1 := by
  have hgen' : ∀ k ≤ N, stopLenAux N (N - k) (List.replicate (k + 1) 0 ++ b) = k + 1 := by
    intro k hk
    induction k with
    | zero =>
      simp [stopLenAux]
    | succ k' ih =>
      have hstep : stopLenAux N (N - (k' + 1)) (List.replicate (k' + 1 + 1) 0 ++ b) =
          1 + stopLenAux N (N - k') (List.replicate (k' + 1) 0 ++ b) := by
        rw [List.replicate_succ, List.cons_append, stopLenAux]
        have hne : N - (k' + 1) + 1 ≠ N + 1 := by omega
        have heq : N - (k' + 1) + 1 = N - k' := by omega
        rw [if_pos rfl, if_neg hne, heq]
      rw [hstep, ih (by omega)]
      omega
  simpa using hgen' N (le_refl N)

private lemma stopLenAux_take_eq (N : ℕ) (l : List ℕ) :
    stopLenAux N 0 (l.take (stopLenAux N 0 l)) = stopLenAux N 0 l := by
  have hgen : ∀ z ≤ N, stopLenAux N z (l.take (stopLenAux N z l)) = stopLenAux N z l := by
    induction l with
    | nil => intro z _; rfl
    | cons x xs ih =>
      intro z hz
      conv_lhs => arg 3; arg 1; rw [stopLenAux]
      conv_rhs => rw [stopLenAux]
      split_ifs with hx hz1
      · simp [stopLenAux, hx, hz1]
      · rw [Nat.add_comm 1 _, List.take_succ_cons, stopLenAux]
        simp only [hx, hz1, ↓reduceIte]
        rw [ih (z + 1) (by omega), Nat.add_comm]
      · rw [Nat.add_comm 1 _, List.take_succ_cons, stopLenAux]
        simp only [hx, ↓reduceIte]
        rw [ih 0 (Nat.zero_le N), Nat.add_comm]
  exact hgen 0 (Nat.zero_le N)

/-- If `stopLenAux N 0 l < l.length`, then `l.take (stopLenAux N 0 l)` ends in `N + 1` zeros. -/
private lemma stopLenAux_lt_zeros (N : ℕ) (l : List ℕ)
    (hlt : stopLenAux N 0 l < l.length) :
    N + 1 ≤ stopLenAux N 0 l ∧
    ∀ r < N + 1, l[stopLenAux N 0 l - 1 - r]? = some 0 := by
  have hgen : ∀ l : List ℕ, ∀ z ≤ N, stopLenAux N z l < l.length →
      N + 1 - z ≤ stopLenAux N z l ∧
      ∀ r < N + 1, r < stopLenAux N z l → l[stopLenAux N z l - 1 - r]? = some 0 := by
    intro l
    induction l with
    | nil => intro z _ h; simp [stopLenAux] at h
    | cons x xs ih =>
      intro z hz h
      rw [stopLenAux] at h ⊢
      split_ifs at h ⊢ with hx hz1
      · refine ⟨by omega, fun r _ hr => ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0; subst hx; simp
      · simp only [List.length_cons] at h
        have hih := ih (z + 1) (by omega) (by omega)
        refine ⟨by omega, fun r hrN hr => ?_⟩
        by_cases htop : r < stopLenAux N (z + 1) xs
        · have hidx : 1 + stopLenAux N (z + 1) xs - 1 - r = (stopLenAux N (z + 1) xs - 1 - r) + 1 := by omega
          rw [hidx, List.getElem?_cons_succ]
          exact hih.2 r hrN htop
        · have hidx : 1 + stopLenAux N (z + 1) xs - 1 - r = 0 := by omega
          rw [hidx, List.getElem?_cons_zero, hx]
      · simp only [List.length_cons] at h
        have hih := ih 0 (Nat.zero_le N) (by omega)
        refine ⟨by omega, fun r hrN _ => ?_⟩
        have hidx : 1 + stopLenAux N 0 xs - 1 - r = (stopLenAux N 0 xs - 1 - r) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact hih.2 r hrN (by omega)
  have h := hgen l 0 (Nat.zero_le N) hlt
  exact ⟨by omega, fun r hr => h.2 r hr (by omega)⟩

/-- Length of a stopped word is bounded by `(N + 1) * (u.sum + 1)`. -/
private lemma stopLenAux_le_sum (N : ℕ) (u : List ℕ) :
    stopLenAux N 0 u ≤ (N + 1) * ((u.take (stopLenAux N 0 u)).sum + 1) := by
  have hgen : ∀ z ≤ N, stopLenAux N z u ≤ (N + 1 - z) + (N + 1) * (u.take (stopLenAux N z u)).sum := by
    induction u with
    | nil => intro z _; simp [stopLenAux]
    | cons x xs ih =>
      intro z hz
      rw [stopLenAux]
      split_ifs with hx hz1
      · simp; omega
      · rw [Nat.add_comm 1 _, List.take_succ_cons, List.sum_cons, hx, zero_add]
        have := ih (z + 1) (by omega)
        omega
      · rw [Nat.add_comm 1 _, List.take_succ_cons, List.sum_cons]
        have := ih 0 (Nat.zero_le N)
        have hx1 : 1 ≤ x := by omega
        have hmul : (N + 1) * (x + (xs.take (stopLenAux N 0 xs)).sum) =
            (N + 1) * x + (N + 1) * (xs.take (stopLenAux N 0 xs)).sum := Nat.mul_add _ _ _
        have hNx : N + 1 ≤ (N + 1) * x := Nat.le_mul_of_pos_right (N + 1) (by omega)
        omega
  have := hgen 0 (Nat.zero_le N)
  have hmul : (N + 1) * ((u.take (stopLenAux N 0 u)).sum + 1) =
      (N + 1) + (N + 1) * (u.take (stopLenAux N 0 u)).sum := by ring
  omega

/-- Deterministic block decomposition of `(nbinListRun N T ξ).headD 0 - (N - 1) - (ibmRun T ξ).headD 0`. -/
private lemma nbin_minus_ibm_det_bound {N T : ℕ} (hN : 1 ≤ N) (ξ : Fin T → ℕ) :
    let suf : (t : ℕ) → List ℕ := fun t => List.ofFn (fun i : Fin (T - t) => ξ ⟨t + i.val, by omega⟩)
    (nbinListRun N T ξ).headD 0 ≤
      (ibmRun T ξ).headD 0 + (N - 1) + stopLenAux N 0 (suf 0) +
      ∑ t₀ : Fin T,
        if (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
        then stopLenAux N 0 (suf t₀.val) else 0 := by
  intro suf
  -- Helper: from any reset time t ≤ T, bound the remaining gap between nbin and ibm on [t, T]
  have hfrom_reset : ∀ d, ∀ t, (ht : t ≤ T) → T - t = d →
      ((htlt : t < T) → N + 1 ≤ t ∧ ∀ r < N + 1, ξ ⟨t - 1 - r, by omega⟩ = 0) →
      (nbinListRun N T ξ).headD 0 - (nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
        ((ibmRun T ξ).headD 0 - (ibmRun t (fun i => ξ ⟨i.val, by omega⟩)).headD 0) +
        ∑ t₀ : Fin T, if t ≤ t₀.val ∧
          (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
          then stopLenAux N 0 (suf t₀.val) else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t ht hd hres
      by_cases htT : t = T
      · subst htT
        have h1 : nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩) = nbinListRun N t ξ := rfl
        rw [h1, Nat.sub_self]; exact Nat.zero_le _
      · have ht_lt : t < T := by omega
        have hres_t := hres ht_lt
        let L := stopLenAux N 0 (suf t)
        have hsuf_len : (suf t).length = T - t := List.length_ofFn
        have hL_pos : 1 ≤ L := stopLenAux_pos N 0 (by intro h; rw [h] at hsuf_len; simp at hsuf_len; omega)
        have hL_le : L ≤ T - t := by rw [← hsuf_len]; exact stopLenAux_le_length N 0 (suf t)
        set t₁ := t + L
        have ht₁_le : t₁ ≤ T := by omega
        -- Bound the single block [t, t₁] using block_diff_implies_height_ge!
        let w : Fin L → ℕ := fun i => ξ ⟨t + i.val, by omega⟩
        have hibm_split := ibmRun_split_add T t L ht₁_le ξ
        have hnbin_split := nbinListRun_split_add N T t L ht₁_le ξ
        have hibm_res := ibmRun_at_reset hN ξ t hres_t.1 (le_of_lt ht_lt) hres_t.2
        have hnbin_res := nbinListRun_at_reset hN ξ t hres_t.1 (le_of_lt ht_lt) hres_t.2
        have hblock_gap :
            (nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 -
              (nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
            ((ibmRun t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 -
              (ibmRun t (fun i => ξ ⟨i.val, by omega⟩)).headD 0) +
            (if (N + 1) * (N + 2) / 2 ≤ ((suf t).take L).sum then L else 0) := by
          rw [hibm_split, hnbin_split]
          by_cases hlt :
              (ibmIter (ibmRun t (fun i => ξ ⟨i.val, by omega⟩)) L w).headD 0 -
                (ibmRun t (fun i => ξ ⟨i.val, by omega⟩)).headD 0 <
              (nbinIter N (nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)) L w).headD 0 -
                (nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)).headD 0
          · have hheight := block_diff_implies_height_ge hN
              (ibmRun_isDesc t _) (nbinListRun_isDesc N t _)
              hibm_res.1 (nbinListRun_headD_ge hN t _)
              hibm_res.2 hnbin_res L w hlt
            have hsum_eq : ((suf t).take L).sum = ∑ s : Fin L, w s := by
              have htake : (suf t).take L = List.ofFn w := by
                apply List.ext_getElem
                · simp [hsuf_len, hL_le]
                · intro i hi1 hi2
                  simp only [List.getElem_take, List.getElem_ofFn, suf, w]
              rw [htake, List.sum_ofFn]
            rw [hsum_eq, if_pos hheight]
            have hle_L := nbinIter_headD_le_add (N := N) (nbinListRun_isDesc N t (fun i => ξ ⟨i.val, by omega⟩)) L w
            dsimp only [w] at hle_L
            omega
          · dsimp only [w] at hlt
            split_ifs <;> omega
        -- Check whether t₁ < T; if so, t₁ is also a reset time!
        have hres_t₁ : (ht₁_lt : t₁ < T) → N + 1 ≤ t₁ ∧ ∀ r < N + 1, ξ ⟨t₁ - 1 - r, by omega⟩ = 0 := by
          intro ht₁_lt
          have hL_lt : L < (suf t).length := by omega
          have hz := stopLenAux_lt_zeros N (suf t) hL_lt
          refine ⟨by omega, fun r hr => ?_⟩
          have hget := hz.2 r hr
          have hidx_lt : L - 1 - r < T - t := by omega
          have hget2 : (suf t)[L - 1 - r]? = some (ξ ⟨t + (L - 1 - r), by omega⟩) := by
            simp [suf, hidx_lt]
          rw [hget2, Option.some.injEq] at hget
          have hfin_eq : (⟨t₁ - 1 - r, by omega⟩ : Fin T) = ⟨t + (L - 1 - r), by omega⟩ := by
            ext; dsimp [t₁]; omega
          rw [hfin_eq]; exact hget
        have hih := ih (T - t₁) (by omega) t₁ ht₁_le rfl hres_t₁
        -- Combine block [t, t₁] and tail [t₁, T]!
        have hmono_ibm1 : (ibmRun t (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
            (ibmRun t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 := by
          rw [hibm_split]; exact ibmIter_headD_mono _ L w
        have hmono_ibm2 : (ibmRun t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
            (ibmRun T ξ).headD 0 := by
          have hsp := ibmRun_split T t₁ T ht₁_le (le_refl T) ξ
          have heqT : ibmRun T (fun i => ξ ⟨i.val, by omega⟩) = ibmRun T ξ := rfl
          rw [← heqT, hsp]; exact ibmIter_headD_mono _ _ _
        have hmono_nbin1 : (nbinListRun N t (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
            (nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 := by
          rw [hnbin_split]; exact nbinIter_headD_mono N _ L w
        have hmono_nbin2 : (nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤
            (nbinListRun N T ξ).headD 0 := by
          have hsp := nbinListRun_split N T t₁ T ht₁_le (le_refl T) ξ
          have heqT : nbinListRun N T (fun i => ξ ⟨i.val, by omega⟩) = nbinListRun N T ξ := rfl
          rw [← heqT, hsp]; exact nbinIter_headD_mono N _ _ _
        -- Split the sum at t₀ = ⟨t, ht_lt⟩ and t₀ ≥ t₁
        have hsum_split :
            (if (N + 1) * (N + 2) / 2 ≤ ((suf t).take L).sum then L else 0) +
            ∑ t₀ : Fin T, (if t₁ ≤ t₀.val ∧
              (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
              then stopLenAux N 0 (suf t₀.val) else 0) ≤
            ∑ t₀ : Fin T, (if t ≤ t₀.val ∧
              (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
              then stopLenAux N 0 (suf t₀.val) else 0) := by
          let f : Fin T → ℕ := fun t₀ =>
            if t ≤ t₀.val ∧
              (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
            then stopLenAux N 0 (suf t₀.val) else 0
          have hterm_t : (if (N + 1) * (N + 2) / 2 ≤ ((suf t).take L).sum then L else 0) =
              f ⟨t, ht_lt⟩ := by
            simp [f, L]
          rw [hterm_t, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨t, ht_lt⟩)]
          apply Nat.add_le_add_left
          have hsub : ∑ t₀ : Fin T, (if t₁ ≤ t₀.val ∧
              (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
              then stopLenAux N 0 (suf t₀.val) else 0) =
              ∑ t₀ ∈ Finset.univ.erase (⟨t, ht_lt⟩ : Fin T), (if t₁ ≤ t₀.val ∧
                (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
                then stopLenAux N 0 (suf t₀.val) else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, ht_lt⟩ : Fin T))]
            have h0 : ¬ (t₁ ≤ (⟨t, ht_lt⟩ : Fin T).val) := by dsimp [t₁]; omega
            simp [h0]
          rw [hsub]
          apply Finset.sum_le_sum
          intro t₀ _
          dsimp only [f]
          split_ifs with h1 h2 <;> omega
        omega
  -- Now apply hfrom_reset starting at t₁ = stopLenAux N 0 (suf 0)!
  let t₁ := stopLenAux N 0 (suf 0)
  have hsuf0_len : (suf 0).length = T := by simp [suf]
  have ht₁_le : t₁ ≤ T := by rw [← hsuf0_len]; exact stopLenAux_le_length N 0 (suf 0)
  have hres₁ : (ht₁_lt : t₁ < T) → N + 1 ≤ t₁ ∧ ∀ r < N + 1, ξ ⟨t₁ - 1 - r, by omega⟩ = 0 := by
    intro ht₁_lt
    have hlt : t₁ < (suf 0).length := by omega
    have hz := stopLenAux_lt_zeros N (suf 0) hlt
    refine ⟨hz.1, fun r hr => ?_⟩
    have hget := hz.2 r hr
    have hidx_lt : t₁ - 1 - r < T := by omega
    have hget2 : (suf 0)[t₁ - 1 - r]? = some (ξ ⟨t₁ - 1 - r, hidx_lt⟩) := by
      simp [suf, hidx_lt]
    rw [hget2, Option.some.injEq] at hget
    exact hget
  have htail := hfrom_reset (T - t₁) t₁ ht₁_le rfl hres₁
  have hfirst_nbin : (nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤ (N - 1) + t₁ := by
    have hsp := nbinListRun_split_add N T 0 t₁ (by omega) ξ
    have h0 : nbinListRun N 0 (fun i => ξ ⟨i.val, by omega⟩) = nbinInitList N := rfl
    have hcongr : nbinListRun N (0 + t₁) (fun i => ξ ⟨i.val, by omega⟩) =
        nbinListRun N t₁ (fun i => ξ ⟨i.val, by omega⟩) := by
      have : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ T) (hb : b ≤ T),
          nbinListRun N a (fun i => ξ ⟨i.val, by omega⟩) =
          nbinListRun N b (fun i => ξ ⟨i.val, by omega⟩) := by
        intro a b hab _ _; subst hab; rfl
      exact this (Nat.zero_add t₁) (by omega) ht₁_le
    rw [← hcongr, hsp, h0]
    have hle := nbinIter_headD_le_add (N := N) (nbinInitList_isDesc N) t₁ (fun i => ξ ⟨0 + i.val, by omega⟩)
    rw [nbinInitList_headD hN] at hle
    exact hle
  have hmono_ibm : (ibmRun t₁ (fun i => ξ ⟨i.val, by omega⟩)).headD 0 ≤ (ibmRun T ξ).headD 0 := by
    have hsp := ibmRun_split T t₁ T ht₁_le (le_refl T) ξ
    have heqT : ibmRun T (fun i => ξ ⟨i.val, by omega⟩) = ibmRun T ξ := rfl
    rw [← heqT, hsp]; exact ibmIter_headD_mono _ _ _
  have hsum_le : ∑ t₀ : Fin T, (if t₁ ≤ t₀.val ∧
      (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
      then stopLenAux N 0 (suf t₀.val) else 0) ≤
      ∑ t₀ : Fin T, (if (N + 1) * (N + 2) / 2 ≤ ((suf t₀.val).take (stopLenAux N 0 (suf t₀.val))).sum
      then stopLenAux N 0 (suf t₀.val) else 0) := by
    apply Finset.sum_le_sum; intro t₀ _; split_ifs <;> omega
  omega

/-- Expectation of `stopLenAux N 0` is at most `2 * (N + 1)` when `0 ≤ q ≤ 1 / (2 * (N + 2))`. -/
private lemma exp_stopLenAux_le (N B : ℕ) (hN : 1 ≤ N) (hB : 1 ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / (2 * (N + 2 : ℝ))) :
    ∀ T : ℕ,
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
        (stopLenAux N 0 (List.ofFn (fun i : Fin T => (ξ i).val)) : ℝ) ≤ 2 * (N + 1 : ℝ) := by
  have hq_lt1 : q ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * (N + 2 : ℝ) := by positivity
    have : 1 / (2 * (N + 2 : ℝ)) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - q) ^ (N + 1) := by
    have h1 := one_add_mul_le_pow (a := -q) (by linarith) (N + 1)
    have h2 : (1 + (N + 1 : ℕ) * (-q) : ℝ) = 1 - (N + 1 : ℝ) * q := by push_cast; ring
    have h3 : (N + 1 : ℝ) * q ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 2 * (N + 2 : ℝ) := by positivity
      calc (N + 1 : ℝ) * q ≤ (N + 1 : ℝ) * (1 / (2 * (N + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = (N + 1 : ℝ) / (2 * (N + 2 : ℝ)) := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have h1' : (1 + -q : ℝ) = 1 - q := by ring
    rw [h1'] at h1
    linarith [h1, h2, h3]
  intro T
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hT : T < N + 1
    · calc ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
            (stopLenAux N 0 (List.ofFn (fun i : Fin T => (ξ i).val)) : ℝ)
          ≤ ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ * (N + 1 : ℝ) := by
            apply Finset.sum_le_sum; intro ξ _
            apply mul_le_mul_of_nonneg_left _ (truncGeomProdProb_nonneg B T hq0 hq_lt1 ξ)
            have hle : stopLenAux N 0 (List.ofFn (fun i : Fin T => (ξ i).val)) ≤ N + 1 :=
              le_trans (stopLenAux_le_length N 0 _) (by rw [List.length_ofFn]; omega)
            exact_mod_cast hle
        _ = (N + 1 : ℝ) := by rw [← Finset.sum_mul, sum_truncGeomProdProb, one_mul]
        _ ≤ 2 * (N + 1 : ℝ) := by linarith
    · -- T ≥ N + 1: split Fin T into Fin (N + 1) and Fin (T - (N + 1))
      have hTge : N + 1 ≤ T := by omega
      let eqv : (Fin T → Fin (B + 1)) ≃ (Fin (N + 1) → Fin (B + 1)) × (Fin (T - (N + 1)) → Fin (B + 1)) :=
        { toFun := fun ξ => (fun i => ξ ⟨i.val, by omega⟩, fun j => ξ ⟨N + 1 + j.val, by omega⟩)
          invFun := fun p t => if h : t.val < N + 1 then p.1 ⟨t.val, h⟩
            else p.2 ⟨t.val - (N + 1), by omega⟩
          left_inv := fun ξ => by
            funext t; dsimp; split_ifs with h
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨a, b⟩ => by
            apply Prod.ext
            · funext i; dsimp; rw [dif_pos i.isLt]
            · funext i; dsimp
              have hi : ¬ (N + 1 + i.val < N + 1) := by omega
              rw [dif_neg hi]; congr 1; ext; dsimp; omega }
      rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      have hprob_split : ∀ (a : Fin (N + 1) → Fin (B + 1)) (b : Fin (T - (N + 1)) → Fin (B + 1)),
          truncGeomProdProb B T q (eqv.symm (a, b)) =
          truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b := by
        intro a b
        unfold truncGeomProdProb
        let eFin : Fin T ≃ Fin (N + 1) ⊕ Fin (T - (N + 1)) :=
          { toFun := fun t => if h : t.val < N + 1 then Sum.inl ⟨t.val, h⟩
              else Sum.inr ⟨t.val - (N + 1), by omega⟩
            invFun := fun s => match s with
              | Sum.inl i => ⟨i.val, by omega⟩
              | Sum.inr j => ⟨N + 1 + j.val, by omega⟩
            left_inv := fun t => by
              dsimp; by_cases h : t.val < N + 1
              · rw [dif_pos h]
              · rw [dif_neg h]; ext; dsimp; omega
            right_inv := fun s => by
              rcases s with i | j
              · dsimp; rw [dif_pos i.isLt]
              · dsimp; have hj : ¬ (N + 1 + j.val < N + 1) := by omega
                rw [dif_neg hj]; congr 1; ext; dsimp; omega }
        rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
        congr 1
        · apply Finset.prod_congr rfl; intro i _
          dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]
          rw [dif_pos i.isLt]
        · apply Finset.prod_congr rfl; intro j _
          dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]
          have hj : ¬ (N + 1 + j.val < N + 1) := by omega
          rw [dif_neg hj]; congr 2; ext; dsimp; omega
      have hlist_split : ∀ (a : Fin (N + 1) → Fin (B + 1)) (b : Fin (T - (N + 1)) → Fin (B + 1)),
          List.ofFn (fun i : Fin T => (eqv.symm (a, b) i).val) =
          List.ofFn (fun i : Fin (N + 1) => (a i).val) ++
          List.ofFn (fun j : Fin (T - (N + 1)) => (b j).val) := by
        intro a b
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.getElem_ofFn]
          dsimp only [eqv, Equiv.coe_fn_symm_mk]
          by_cases h : i < N + 1
          · rw [dif_pos h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
          · rw [dif_neg h, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            simp only [List.length_ofFn]
      simp_rw [hprob_split, hlist_split]
      -- Bound each (a, b) term:
      -- If a = 0 (all zeros): stopLenAux = N + 1; else: stopLenAux ≤ N + 1 + stopLenAux b
      have hterm_le : ∀ (a : Fin (N + 1) → Fin (B + 1)) (b : Fin (T - (N + 1)) → Fin (B + 1)),
          truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
            (stopLenAux N 0 (List.ofFn (fun i => (a i).val) ++ List.ofFn (fun j => (b j).val)) : ℝ) ≤
          truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
            ((N + 1 : ℝ) + if a = (fun _ => 0) then 0
              else (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) := by
        intro a b
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (truncGeomProdProb_nonneg B _ hq0 hq_lt1 a)
          (truncGeomProdProb_nonneg B _ hq0 hq_lt1 b))
        by_cases ha : a = (fun _ => 0)
        · subst ha
          have hrep : List.ofFn (fun _ : Fin (N + 1) => ((0 : Fin (B + 1))).val) = List.replicate (N + 1) 0 := by
            have haux : ∀ m : ℕ, List.ofFn (fun _ : Fin m => (0 : ℕ)) = List.replicate m 0 := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm => rw [List.ofFn_succ, List.replicate_succ, ihm]
            exact haux (N + 1)
          rw [hrep, stopLenAux_of_zeros]
          simp
        · simp only [ha, ↓reduceIte]
          have hle := stopLenAux_append_le N (List.ofFn (fun i : Fin (N + 1) => (a i).val))
            (List.ofFn (fun j : Fin (T - (N + 1)) => (b j).val))
          rw [List.length_ofFn] at hle
          exact_mod_cast hle
      calc ∑ a, ∑ b, truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
              (stopLenAux N 0 (List.ofFn (fun i => (a i).val) ++ List.ofFn (fun j => (b j).val)) : ℝ)
          ≤ ∑ a, ∑ b, truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
              ((N + 1 : ℝ) + if a = (fun _ => 0) then 0
                else (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) := by
            apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _; exact hterm_le a b
        _ = (N + 1 : ℝ) + (1 - truncGeomProdProb B (N + 1) q (fun _ => 0)) *
              (∑ b : Fin (T - (N + 1)) → Fin (B + 1), truncGeomProdProb B (T - (N + 1)) q b *
                (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) := by
            have h1 : ∀ a : Fin (N + 1) → Fin (B + 1),
                ∑ b : Fin (T - (N + 1)) → Fin (B + 1),
                  truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
                    ((N + 1 : ℝ) + if a = (fun _ => 0) then 0
                      else (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) =
                truncGeomProdProb B (N + 1) q a * (N + 1 : ℝ) +
                (if a = (fun _ => 0) then 0 else truncGeomProdProb B (N + 1) q a) *
                  (∑ b, truncGeomProdProb B (T - (N + 1)) q b *
                    (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) := by
              intro a
              by_cases ha : a = (fun _ => 0)
              · simp only [ha, ↓reduceIte, add_zero, zero_mul]
                have h2 : ∀ b, truncGeomProdProb B (N + 1) q (fun _ => 0) * truncGeomProdProb B (T - (N + 1)) q b * (N + 1 : ℝ) =
                    truncGeomProdProb B (T - (N + 1)) q b * (truncGeomProdProb B (N + 1) q (fun _ => 0) * (N + 1 : ℝ)) := fun _ => by ring
                simp_rw [h2, ← Finset.sum_mul, sum_truncGeomProdProb, one_mul]
              · simp only [ha, ↓reduceIte]
                have h2 : ∀ b, truncGeomProdProb B (N + 1) q a * truncGeomProdProb B (T - (N + 1)) q b *
                    ((N + 1 : ℝ) + (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) =
                    truncGeomProdProb B (T - (N + 1)) q b * (truncGeomProdProb B (N + 1) q a * (N + 1 : ℝ)) +
                    truncGeomProdProb B (N + 1) q a * (truncGeomProdProb B (T - (N + 1)) q b *
                      (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ)) := fun _ => by ring
                simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, sum_truncGeomProdProb, one_mul,
                  ← Finset.mul_sum]
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_truncGeomProdProb, one_mul]
            congr 1
            have hzero_sum : ∑ a : Fin (N + 1) → Fin (B + 1),
                (if a = (fun _ => 0) then (0 : ℝ) else truncGeomProdProb B (N + 1) q a) =
                1 - truncGeomProdProb B (N + 1) q (fun _ => 0) := by
              have htot := sum_truncGeomProdProb B (N + 1) q
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (N + 1) => (0 : Fin (B + 1))))] at htot ⊢
              simp only [↓reduceIte, zero_add]
              have heq : ∑ x ∈ Finset.univ.erase (fun _ : Fin (N + 1) => (0 : Fin (B + 1))),
                  (if x = (fun _ => 0) then (0 : ℝ) else truncGeomProdProb B (N + 1) q x) =
                  ∑ x ∈ Finset.univ.erase (fun _ : Fin (N + 1) => (0 : Fin (B + 1))),
                    truncGeomProdProb B (N + 1) q x := by
                apply Finset.sum_congr rfl; intro x hx
                have hne : x ≠ (fun _ => 0) := (Finset.mem_erase.mp hx).1
                simp [hne]
              rw [heq]; linarith
            rw [hzero_sum]
        _ ≤ (N + 1 : ℝ) + (1 / 2 : ℝ) * (2 * (N + 1 : ℝ)) := by
            have hp0 : truncGeomProdProb B (N + 1) q (fun _ => 0) = (1 - q) ^ (N + 1) := by
              unfold truncGeomProdProb truncGeomProb
              have h0B : 0 < B := by omega
              simp only [Fin.val_zero, h0B, ↓reduceIte, pow_zero, mul_one, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
            have hprob_le : 1 - truncGeomProdProb B (N + 1) q (fun _ => 0) ≤ 1 / 2 := by
              rw [hp0]; linarith
            have hprob_nn : 0 ≤ 1 - truncGeomProdProb B (N + 1) q (fun _ => 0) := by
              rw [hp0]
              have hle1 : (1 - q) ^ (N + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              linarith
            have hih := ih (T - (N + 1)) (by omega)
            have hih_nn : 0 ≤ ∑ b : Fin (T - (N + 1)) → Fin (B + 1), truncGeomProdProb B (T - (N + 1)) q b *
                (stopLenAux N 0 (List.ofFn (fun j => (b j).val)) : ℝ) :=
              Finset.sum_nonneg fun b _ => mul_nonneg (truncGeomProdProb_nonneg B _ hq0 hq_lt1 b) (Nat.cast_nonneg _)
            nlinarith
        _ = 2 * (N + 1 : ℝ) := by ring

/-- Counting stopped words of sum `H`: any `Finset` of lists `u` satisfying `stopLenAux N 0 u = u.length`
and `u.sum = H` has cardinality at most `(N + 2) ^ (H + 1)`. -/
private lemma card_valid_stopped_words_le (N : ℕ) :
    ∀ H : ℕ, ∀ S : Finset (List ℕ),
      (∀ u ∈ S, stopLenAux N 0 u = u.length ∧ u.sum = H) →
      S.card ≤ (N + 2) ^ (H + 1) := by
  intro H
  induction H using Nat.strong_induction_on with
  | h H ih =>
    intro S hS
    cases H with
    | zero =>
      -- Every u ∈ S has u.sum = 0 (all zeros) and u.length = stopLenAux N 0 u ≤ N + 1!
      have hinj : ∀ u ∈ S, u = List.replicate u.length 0 ∧ u.length < N + 2 := by
        intro u hu
        rcases hS u hu with ⟨hlen, hsum⟩
        have hall0 : ∀ x ∈ u, x = 0 := by
          clear hlen hu S hS
          induction u with
          | nil => intro x hx; cases hx
          | cons a as iha =>
            simp only [List.sum_cons] at hsum
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · omega
            · exact iha (by omega) x hmem
        have hrep : u = List.replicate u.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
        have hle : u.length ≤ N + 1 := by
          have := stopLenAux_le_sum N u
          rw [hlen, List.take_length, hsum] at this
          omega
        exact ⟨hrep, by omega⟩
      have hsub : S ⊆ (Finset.range (N + 2)).image (fun k => List.replicate k 0) := by
        intro u hu
        rcases hinj u hu with ⟨hrep, hlt⟩
        exact Finset.mem_image.mpr ⟨u.length, Finset.mem_range.mpr hlt, hrep.symm⟩
      calc S.card ≤ ((Finset.range (N + 2)).image (fun k => List.replicate k 0)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (N + 2)).card := Finset.card_image_le
        _ = N + 2 := Finset.card_range _
        _ = (N + 2) ^ 1 := by ring
    | succ H' =>
      -- Every u ∈ S has sum H' + 1 ≥ 1, so split at its first nonzero entry:
      -- u = replicate j 0 ++ (k :: u') with j ≤ N, 1 ≤ k ≤ H' + 1, u'.sum = H' + 1 - k ≤ H',
      -- and stopLenAux N 0 u' = u'.length!
      let splitFirst : List ℕ → ℕ × ℕ × List ℕ := fun u =>
        let j := (u.takeWhile (· == 0)).length
        match u.drop j with
        | [] => (0, 0, [])
        | k :: rest => (j, k, rest)
      have hsplit_ok : ∀ u ∈ S,
          let (j, k, rest) := splitFirst u
          j < N + 1 ∧ 1 ≤ k ∧ k ≤ H' + 1 ∧
          stopLenAux N 0 rest = rest.length ∧ rest.sum = H' + 1 - k ∧
          u = List.replicate j 0 ++ k :: rest := by
        intro u hu
        rcases hS u hu with ⟨hlen, hsum⟩
        set pfx := u.takeWhile (· == 0)
        set sfx := u.drop pfx.length
        have happ : u = pfx ++ sfx := by
          have h := List.takeWhile_append_dropWhile (p := (· == 0)) (l := u)
          have hlen_tw : sfx = u.dropWhile (· == 0) := by
            dsimp only [sfx, pfx]
            conv_lhs => arg 2; rw [← h]
            rw [List.drop_left]
          rw [hlen_tw]; exact h.symm
        have hpfx_zero : ∀ x ∈ pfx, x = 0 := by
          intro x hx
          have hmem : ∀ l : List ℕ, x ∈ l.takeWhile (· == 0) → x = 0 := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a as ihl =>
              rw [List.takeWhile_cons]
              cases ha : (a == 0)
              · simp
              · simp only [↓reduceIte, List.mem_cons]
                rintro (rfl | hrest)
                · exact beq_iff_eq.mp ha
                · exact ihl hrest
          exact hmem u hx
        have hpfx_rep : pfx = List.replicate pfx.length 0 :=
          List.eq_replicate_iff.mpr ⟨rfl, hpfx_zero⟩
        have hsfx_ne : sfx ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at happ
          have h0 : u.sum = 0 := by rw [happ, hpfx_rep, List.sum_replicate, smul_eq_mul, mul_zero]
          omega
        rcases List.exists_cons_of_ne_nil hsfx_ne with ⟨k, rest, hsfx_eq⟩
        have hk_ne : k ≠ 0 := by
          have hfalse : (k == 0) = false := by
            have hdw2 : u.dropWhile (· == 0) = k :: rest := by
              have h := List.takeWhile_append_dropWhile (p := (· == 0)) (l := u)
              have hlen_tw : sfx = u.dropWhile (· == 0) := by
                dsimp only [sfx, pfx]
                conv_lhs => arg 2; rw [← h]
                rw [List.drop_left]
              rw [← hlen_tw, hsfx_eq]
            clear hsfx_ne hpfx_rep hpfx_zero happ hlen hsum hsfx_eq hu S hS
            induction u with
            | nil => simp at hdw2
            | cons a as ihu =>
              rw [List.dropWhile_cons] at hdw2
              cases ha : (a == 0)
              · rw [ha] at hdw2; simp only [Bool.false_eq_true, ↓reduceIte] at hdw2
                injection hdw2 with hak _; subst hak; exact ha
              · rw [ha] at hdw2; simp only [↓reduceIte] at hdw2
                exact ihu hdw2
          exact fun hk0 => by simp [hk0] at hfalse
        have hu_eq : u = List.replicate pfx.length 0 ++ k :: rest := by
          calc u = pfx ++ sfx := happ
            _ = List.replicate pfx.length 0 ++ k :: rest := by rw [← hpfx_rep, hsfx_eq]
        -- Check pfx.length < N + 1: if pfx.length ≥ N + 1, then stopLenAux N 0 u = N + 1 < u.length!
        have hpfx_lt : pfx.length < N + 1 := by
          by_contra hge
          have hge' : N + 1 ≤ pfx.length := by omega
          have hrep_split : List.replicate pfx.length 0 =
              List.replicate (N + 1) 0 ++ List.replicate (pfx.length - (N + 1)) 0 := by
            rw [← List.replicate_add]; congr 1; omega
          have hu_pref : u = List.replicate (N + 1) 0 ++ (List.replicate (pfx.length - (N + 1)) 0 ++ k :: rest) := by
            rw [hu_eq, hrep_split, List.append_assoc]
          have hst : stopLenAux N 0 u = N + 1 := by rw [hu_pref]; exact stopLenAux_of_zeros N _
          have hulen : u.length = pfx.length + 1 + rest.length := by rw [hu_eq]; simp; omega
          omega
        -- Check stopLenAux N 0 rest = rest.length:
        -- Leading j ≤ N zeros followed by k ≠ 0 advances stopLenAux by j + 1 and resets z to 0!
        have hst_eq : stopLenAux N 0 (List.replicate pfx.length 0 ++ k :: rest) =
            pfx.length + 1 + stopLenAux N 0 rest := by
          have haux : ∀ j z, j + z ≤ N →
              stopLenAux N z (List.replicate j 0 ++ k :: rest) = j + 1 + stopLenAux N 0 rest := by
            intro j
            induction j with
            | zero =>
              intro z _
              simp only [List.replicate_zero, List.nil_append, zero_add]
              rw [stopLenAux]
              simp only [hk_ne, ↓reduceIte]
            | succ j' ihj =>
              intro z hzj
              rw [List.replicate_succ, List.cons_append, stopLenAux]
              have hne : z + 1 ≠ N + 1 := by omega
              simp only [↓reduceIte, hne]
              rw [ihj (z + 1) (by omega)]
              omega
          exact haux pfx.length 0 (by omega)
        have hrest_st : stopLenAux N 0 rest = rest.length := by
          rw [hu_eq] at hlen
          rw [hst_eq] at hlen
          simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
          omega
        have hsum_eq : u.sum = k + rest.sum := by
          rw [hu_eq, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, zero_add, List.sum_cons]
        have hsf : splitFirst u = (pfx.length, k, rest) := by
          dsimp only [splitFirst]
          change (match sfx with | [] => (0, 0, []) | k' :: r' => (pfx.length, k', r')) = _
          rw [hsfx_eq]
        rw [hsf]
        exact ⟨hpfx_lt, by omega, by omega, hrest_st, by omega, hu_eq⟩
      -- Group S by (j, h) where h = rest.sum ∈ Finset.range (H' + 1) (so k = H' + 1 - h)!
      let bucket : ℕ → ℕ → Finset (List ℕ) := fun j h =>
        S.filter (fun u => (splitFirst u).1 = j ∧ (splitFirst u).2.2.sum = h)
      have hS_sub : S ⊆ (Finset.range (N + 1)).biUnion (fun j =>
          (Finset.range (H' + 1)).biUnion (fun h => bucket j h)) := by
        intro u hu
        have hok := hsplit_ok u hu
        rcases hsp : splitFirst u with ⟨j, k, rest⟩
        rw [hsp] at hok
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hok.1, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨rest.sum, Finset.mem_range.mpr (by omega), ?_⟩
        simp [bucket, hu, hsp]
      have hbucket_le : ∀ j < N + 1, ∀ h < H' + 1, (bucket j h).card ≤ (N + 2) ^ (h + 1) := by
        intro j _ h hh
        let proj : List ℕ → List ℕ := fun u => (splitFirst u).2.2
        have hinj : Set.InjOn proj (bucket j h : Set (List ℕ)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁S : u₁ ∈ S := (Finset.mem_filter.mp hu₁).1
          have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂).1
          have h1 := hsplit_ok u₁ hu₁S
          have h2 := hsplit_ok u₂ hu₂S
          rcases hs1 : splitFirst u₁ with ⟨j₁, k₁, r₁⟩
          rcases hs2 : splitFirst u₂ with ⟨j₂, k₂, r₂⟩
          rw [hs1] at h1; rw [hs2] at h2
          have hj1 : j₁ = j := by have := (Finset.mem_filter.mp hu₁).2.1; simpa [hs1] using this
          have hj2 : j₂ = j := by have := (Finset.mem_filter.mp hu₂).2.1; simpa [hs2] using this
          have hr1 : r₁.sum = h := by have := (Finset.mem_filter.mp hu₁).2.2; simpa [hs1] using this
          have hr2 : r₂.sum = h := by have := (Finset.mem_filter.mp hu₂).2.2; simpa [hs2] using this
          have hreq : r₁ = r₂ := by simpa [proj, hs1, hs2] using heq
          have hk12 : k₁ = k₂ := by omega
          rw [h1.2.2.2.2.2, h2.2.2.2.2.2, hj1, hj2, hk12, hreq]
        rw [← Finset.card_image_of_injOn hinj]
        apply ih h hh ((bucket j h).image proj)
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
        have huS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hok := hsplit_ok u huS
        rcases hs : splitFirst u with ⟨j₁, k₁, r₁⟩
        rw [hs] at hok
        have hrsum : r₁.sum = h := by have := (Finset.mem_filter.mp hu).2.2; simpa [hs] using this
        simpa [proj, hs] using ⟨hok.2.2.2.1, hrsum⟩
      have hcard_le : S.card ≤ ∑ j ∈ Finset.range (N + 1), ∑ h ∈ Finset.range (H' + 1), (N + 2) ^ (h + 1) := by
        calc S.card
            ≤ ((Finset.range (N + 1)).biUnion (fun j =>
                (Finset.range (H' + 1)).biUnion (fun h => bucket j h))).card := Finset.card_le_card hS_sub
          _ ≤ ∑ j ∈ Finset.range (N + 1),
                ((Finset.range (H' + 1)).biUnion (fun h => bucket j h)).card := Finset.card_biUnion_le
          _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ h ∈ Finset.range (H' + 1), (bucket j h).card := by
              apply Finset.sum_le_sum; intro j _; exact Finset.card_biUnion_le
          _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ h ∈ Finset.range (H' + 1), (N + 2) ^ (h + 1) := by
              apply Finset.sum_le_sum; intro j hj
              apply Finset.sum_le_sum; intro h hh
              exact hbucket_le j (Finset.mem_range.mp hj) h (Finset.mem_range.mp hh)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcard_le
      -- (N + 1) * ∑_{h=0}^{H'} (N + 2)^(h + 1) ≤ (N + 2)^(H' + 2)
      have hgeom : ∀ m : ℕ, (N + 1) * ∑ h ∈ Finset.range m, (N + 2) ^ (h + 1) + (N + 2) = (N + 2) ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [Finset.sum_range_succ, mul_add]
          have : (N + 1) * (N + 2) ^ (m' + 1) + (N + 2) ^ (m' + 1) = (N + 2) ^ (m' + 1 + 1) := by ring
          omega
      have hg := hgeom (H' + 1)
      omega

/-- Prefix probability bound: the probability that `List.ofFn w` starts with `u` is at most `q ^ u.sum`. -/
private lemma prob_prefix_le_pow (B L : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (u : List ℕ)
    (hu_le : u.length ≤ L) :
    ∑ w : Fin L → Fin (B + 1),
      (if (List.ofFn (fun i : Fin L => (w i).val)).take u.length = u
        then truncGeomProdProb B L q w else 0) ≤ q ^ u.sum := by
  let k := u.length
  let eqv : (Fin L → Fin (B + 1)) ≃ (Fin k → Fin (B + 1)) × (Fin (L - k) → Fin (B + 1)) :=
    { toFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨k + j.val, by omega⟩)
      invFun := fun p t => if h : t.val < k then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val - k, by omega⟩
      left_inv := fun w => by funext t; dsimp; split_ifs with h; rfl; congr 1; ext; dsimp; omega
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext i; dsimp; rw [dif_pos i.isLt]
        · funext i; dsimp; have hi : ¬ (k + i.val < k) := by omega
          rw [dif_neg hi]; congr 1; ext; dsimp; omega }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  have hprob : ∀ (a : Fin k → Fin (B + 1)) (b : Fin (L - k) → Fin (B + 1)),
      truncGeomProdProb B L q (eqv.symm (a, b)) =
      truncGeomProdProb B k q a * truncGeomProdProb B (L - k) q b := by
    intro a b
    unfold truncGeomProdProb
    let eFin : Fin L ≃ Fin k ⊕ Fin (L - k) :=
      { toFun := fun t => if h : t.val < k then Sum.inl ⟨t.val, h⟩ else Sum.inr ⟨t.val - k, by omega⟩
        invFun := fun s => match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr j => ⟨k + j.val, by omega⟩
        left_inv := fun t => by
          dsimp; by_cases h : t.val < k
          · rw [dif_pos h]
          · rw [dif_neg h]; ext; dsimp; omega
        right_inv := fun s => by
          rcases s with i | j
          · dsimp; rw [dif_pos i.isLt]
          · dsimp; have hj : ¬ (k + j.val < k) := by omega
            rw [dif_neg hj]; congr 1; ext; dsimp; omega }
    rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]; rw [dif_pos i.isLt]
    · apply Finset.prod_congr rfl; intro j _
      dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]
      have hj : ¬ (k + j.val < k) := by omega
      rw [dif_neg hj]; congr 2; ext; dsimp; omega
  have htake : ∀ (a : Fin k → Fin (B + 1)) (b : Fin (L - k) → Fin (B + 1)),
      (List.ofFn (fun i : Fin L => (eqv.symm (a, b) i).val)).take u.length =
      List.ofFn (fun i : Fin k => (a i).val) := by
    intro a b
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]
      exact min_eq_left hu_le
    · intro i hi1 hi2
      have hik : i < k := by simp only [List.length_ofFn] at hi2; exact hi2
      simp only [List.getElem_take, List.getElem_ofFn]
      dsimp only [eqv, Equiv.coe_fn_symm_mk]
      rw [dif_pos hik]
  simp_rw [hprob, htake]
  have hinner : ∀ a : Fin k → Fin (B + 1),
      ∑ b : Fin (L - k) → Fin (B + 1),
        (if List.ofFn (fun i : Fin k => (a i).val) = u then
          truncGeomProdProb B k q a * truncGeomProdProb B (L - k) q b else 0) =
      if List.ofFn (fun i : Fin k => (a i).val) = u then truncGeomProdProb B k q a else 0 := by
    intro a
    split_ifs
    · rw [← Finset.mul_sum, sum_truncGeomProdProb, mul_one]
    · simp
  simp_rw [hinner]
  -- At most one `a : Fin k → Fin (B + 1)` has `List.ofFn (fun i => (a i).val) = u`!
  by_cases hex : ∃ a : Fin k → Fin (B + 1), List.ofFn (fun i : Fin k => (a i).val) = u
  · rcases hex with ⟨a₀, ha₀⟩
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos ha₀]
      have hprod_le : truncGeomProdProb B k q a₀ ≤ ∏ i : Fin k, q ^ (a₀ i).val := by
        unfold truncGeomProdProb
        apply Finset.prod_le_prod
        · intro i _; exact truncGeomProb_nonneg B hq0 hq1 (a₀ i)
        · intro i _; exact truncGeomProb_le_pow B hq0 hq1 (a₀ i)
      refine le_trans hprod_le ?_
      rw [Finset.prod_pow_eq_pow_sum]
      have hsum_a : ∑ i : Fin k, (a₀ i).val = u.sum := by
        rw [← ha₀, List.sum_ofFn]
      rw [hsum_a]
    · intro a _ hne
      have hneq : List.ofFn (fun i : Fin k => (a i).val) ≠ u := by
        intro heq; apply hne; funext i
        have := congrArg (fun l => l[i.val]?) (heq.trans ha₀.symm)
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at this
        exact Fin.ext this
      rw [if_neg hneq]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · push Not at hex
    have h0 : ∑ a : Fin k → Fin (B + 1),
        (if List.ofFn (fun i : Fin k => (a i).val) = u then truncGeomProdProb B k q a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => if_neg (hex a)
    rw [h0]; exact pow_nonneg hq0 _

/-- Elementary half-geometric series bounds: `∑_{j=0}^{n-1} (M + 1 + j) (1/2)^j ≤ 2 M + 4`. -/
private lemma sum_linear_half_le (M n : ℕ) :
    ∑ j ∈ Finset.range n, ((M + 1 + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * (M : ℝ) + 4 := by
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro m
    have heq : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m' ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]
  have h2 : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro m
    have heq : ∑ j ∈ Finset.range m, (j : ℝ) * (1 / 2 : ℝ) ^ j =
        2 - 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        push_cast; ring
    have hnn : 0 ≤ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hsplit : ∑ j ∈ Finset.range n, ((M + 1 + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j =
      ((M : ℝ) + 1) * (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) +
      ∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    push_cast; ring
  rw [hsplit]
  nlinarith [h1 n, h2 n]

/-- Expected length of a single stopped block restricted to height `≥ M` is `O(q^M)`. -/
private lemma exp_high_block_le (N B L M : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / (2 * (N + 2 : ℝ))) :
    ∑ w : Fin L → Fin (B + 1),
      truncGeomProdProb B L q w *
        (if M ≤ ((List.ofFn (fun i : Fin L => (w i).val)).take
            (stopLenAux N 0 (List.ofFn (fun i : Fin L => (w i).val)))).sum
          then (stopLenAux N 0 (List.ofFn (fun i : Fin L => (w i).val)) : ℝ) else 0) ≤
      (N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M := by
  have hq_le1 : q ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * (N + 2 : ℝ) := by positivity
    have : 1 / (2 * (N + 2 : ℝ)) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  let sp : (Fin L → Fin (B + 1)) → List ℕ := fun w =>
    let l := List.ofFn (fun i : Fin L => (w i).val)
    l.take (stopLenAux N 0 l)
  let U : Finset (List ℕ) := (Finset.univ.image sp).filter (fun u => M ≤ u.sum)
  -- Partition the sum over w by u = sp w ∈ U
  have hpart :
      ∑ w : Fin L → Fin (B + 1),
        truncGeomProdProb B L q w *
          (if M ≤ (sp w).sum then (stopLenAux N 0 (List.ofFn (fun i : Fin L => (w i).val)) : ℝ) else 0) =
      ∑ u ∈ U, (u.length : ℝ) *
        ∑ w : Fin L → Fin (B + 1), (if sp w = u then truncGeomProdProb B L q w else 0) := by
    have hlen_sp : ∀ w : Fin L → Fin (B + 1),
        (sp w).length = stopLenAux N 0 (List.ofFn (fun i : Fin L => (w i).val)) := by
      intro w
      dsimp only [sp]
      rw [List.length_take, min_eq_left (stopLenAux_le_length N 0 _)]
    calc ∑ w : Fin L → Fin (B + 1),
            truncGeomProdProb B L q w *
              (if M ≤ (sp w).sum then (stopLenAux N 0 (List.ofFn (fun i : Fin L => (w i).val)) : ℝ) else 0)
        = ∑ w : Fin L → Fin (B + 1),
            ∑ u ∈ U, (if sp w = u then (u.length : ℝ) * truncGeomProdProb B L q w else 0) := by
          apply Finset.sum_congr rfl; intro w _
          by_cases hM : M ≤ (sp w).sum
          · have hmem : sp w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hM⟩
            rw [Finset.sum_eq_single (sp w)]
            · rw [if_pos rfl, if_pos hM, hlen_sp w, mul_comm]
            · intro u _ hne; exact if_neg (Ne.symm hne)
            · intro h; exact absurd hmem h
          · rw [if_neg hM, mul_zero]
            symm; apply Finset.sum_eq_zero; intro u hu
            have hne : sp w ≠ u := fun heq => hM (heq ▸ (Finset.mem_filter.mp hu).2)
            exact if_neg hne
      _ = ∑ u ∈ U, ∑ w : Fin L → Fin (B + 1),
            (if sp w = u then (u.length : ℝ) * truncGeomProdProb B L q w else 0) := Finset.sum_comm
      _ = ∑ u ∈ U, (u.length : ℝ) *
            ∑ w : Fin L → Fin (B + 1), (if sp w = u then truncGeomProdProb B L q w else 0) := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _
          split_ifs <;> ring
  change ∑ w, truncGeomProdProb B L q w * (if M ≤ (sp w).sum then _ else 0) ≤ _
  rw [hpart]
  -- Bound each u ∈ U: u.length ≤ (N + 1) * (u.sum + 1), and inner sum ≤ q ^ u.sum!
  have hu_bound : ∀ u ∈ U,
      (u.length : ℝ) *
        (∑ w : Fin L → Fin (B + 1), (if sp w = u then truncGeomProdProb B L q w else 0)) ≤
      ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨w₀, _, rfl⟩
    have hulen : (sp w₀).length ≤ L := by
      dsimp only [sp]; rw [List.length_take]; exact le_trans (min_le_right _ _) (by simp)
    have hst_len : (sp w₀).length = stopLenAux N 0 (List.ofFn (fun i : Fin L => (w₀ i).val)) := by
      dsimp only [sp]; rw [List.length_take, min_eq_left (stopLenAux_le_length N 0 _)]
    have hlen_le : (sp w₀).length ≤ (N + 1) * ((sp w₀).sum + 1) := by
      rw [hst_len]; exact stopLenAux_le_sum N _
    have hprob_le : ∑ w : Fin L → Fin (B + 1), (if sp w = sp w₀ then truncGeomProdProb B L q w else 0) ≤
        q ^ (sp w₀).sum := by
      refine le_trans ?_ (prob_prefix_le_pow B L hq0 hq_le1 (sp w₀) hulen)
      apply Finset.sum_le_sum; intro w _
      by_cases hsp : sp w = sp w₀
      · have htake : (List.ofFn (fun i : Fin L => (w i).val)).take (sp w₀).length = sp w₀ := by
          rw [← hsp]; dsimp only [sp]
          rw [List.length_take, min_eq_left (stopLenAux_le_length N 0 _)]
        rw [if_pos hsp, if_pos htake]
      · rw [if_neg hsp]
        split_ifs
        · exact truncGeomProdProb_nonneg B L hq0 hq_le1 w
        · exact le_refl 0
    have hnn_prob : 0 ≤ ∑ w : Fin L → Fin (B + 1), (if sp w = sp w₀ then truncGeomProdProb B L q w else 0) :=
      Finset.sum_nonneg fun w _ => by split_ifs; exact truncGeomProdProb_nonneg B L hq0 hq_le1 w; exact le_refl 0
    calc ((sp w₀).length : ℝ) * _
        ≤ ((N + 1 : ℝ) * (((sp w₀).sum : ℝ) + 1)) *
            (∑ w, if sp w = sp w₀ then truncGeomProdProb B L q w else 0) := by
          apply mul_le_mul_of_nonneg_right _ hnn_prob
          exact_mod_cast hlen_le
      _ ≤ ((N + 1 : ℝ) * (((sp w₀).sum : ℝ) + 1)) * q ^ (sp w₀).sum :=
          mul_le_mul_of_nonneg_left hprob_le (by positivity)
  -- Group U by H = u.sum ∈ [M, M + D] where D = L * B + 1
  let D := L * B + 1
  have hsum_lt : ∀ u ∈ U, u.sum < M + D := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨w₀, _, rfl⟩
    have h1 : (sp w₀).sum ≤ (List.ofFn (fun i : Fin L => (w₀ i).val)).sum := by
      dsimp only [sp]
      have := List.sum_take_add_sum_drop (List.ofFn (fun i : Fin L => (w₀ i).val))
        (stopLenAux N 0 (List.ofFn (fun i : Fin L => (w₀ i).val)))
      omega
    have h2 : (List.ofFn (fun i : Fin L => (w₀ i).val)).sum ≤ L * B := by
      rw [List.sum_ofFn]
      calc ∑ i : Fin L, (w₀ i).val ≤ ∑ _i : Fin L, B :=
            Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (w₀ i).isLt
        _ = L * B := by simp
    omega
  have hU_group : ∑ u ∈ U, ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum ≤
      ∑ j ∈ Finset.range D,
        ((N + 2 : ℝ) ^ (M + j + 1)) * (((N + 1 : ℝ) * ((M + j : ℕ) + 1 : ℝ)) * q ^ (M + j)) := by
    have hsplit : ∑ u ∈ U, ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum =
        ∑ j ∈ Finset.range D, ∑ u ∈ U.filter (fun u => u.sum = M + j),
          ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hu
          have hge : M ≤ u.sum := (Finset.mem_filter.mp hu).2
          have hlt := hsum_lt u hu
          exact ⟨u.sum - M, by omega, hu, by omega⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro u hu₁ hu₂
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        omega
    rw [hsplit]
    apply Finset.sum_le_sum; intro j _
    have hconst : ∑ u ∈ U.filter (fun u => u.sum = M + j),
        ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum =
        ((U.filter (fun u => u.sum = M + j)).card : ℝ) *
          (((N + 1 : ℝ) * (((M + j : ℕ) : ℝ) + 1)) * q ^ (M + j)) := by
      have h1 : ∀ u ∈ U.filter (fun u => u.sum = M + j),
          ((N + 1 : ℝ) * ((u.sum : ℝ) + 1)) * q ^ u.sum =
          ((N + 1 : ℝ) * (((M + j : ℕ) : ℝ) + 1)) * q ^ (M + j) := by
        intro u hu; rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard : (U.filter (fun u => u.sum = M + j)).card ≤ (N + 2) ^ (M + j + 1) := by
      apply card_valid_stopped_words_le N (M + j)
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hsum_u : u.sum = M + j := (Finset.mem_filter.mp hu).2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp huU).1 with ⟨w₀, _, rfl⟩
      refine ⟨?_, hsum_u⟩
      dsimp only [sp]
      rw [stopLenAux_take_eq, List.length_take, min_eq_left (stopLenAux_le_length N 0 _)]
    exact_mod_cast hcard
  have hfactor :
      ∑ j ∈ Finset.range D,
        ((N + 2 : ℝ) ^ (M + j + 1)) * (((N + 1 : ℝ) * (((M + j : ℕ) : ℝ) + 1)) * q ^ (M + j)) ≤
      (N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M := by
    have hnq : (N + 2 : ℝ) * q ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 2 * (N + 2 : ℝ) := by positivity
      calc (N + 2 : ℝ) * q ≤ (N + 2 : ℝ) * (1 / (2 * (N + 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 1 / 2 := by field_simp
    have hterm : ∀ j ∈ Finset.range D,
        ((N + 2 : ℝ) ^ (M + j + 1)) * (((N + 1 : ℝ) * (((M + j : ℕ) : ℝ) + 1)) * q ^ (M + j)) ≤
        ((N + 1 : ℝ) * (N + 2 : ℝ) * (N + 2 : ℝ) ^ M * q ^ M) *
          (((M + 1 + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
      intro j _
      have heq : ((N + 2 : ℝ) ^ (M + j + 1)) * (((N + 1 : ℝ) * (((M + j : ℕ) : ℝ) + 1)) * q ^ (M + j)) =
          ((N + 1 : ℝ) * (N + 2 : ℝ) * (N + 2 : ℝ) ^ M * q ^ M) *
            (((M + 1 + j : ℕ) : ℝ) * ((N + 2 : ℝ) * q) ^ j) := by
        rw [mul_pow, pow_add, pow_add, pow_one]
        push_cast; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hnq j
    calc ∑ j ∈ Finset.range D, _
        ≤ ∑ j ∈ Finset.range D,
            ((N + 1 : ℝ) * (N + 2 : ℝ) * (N + 2 : ℝ) ^ M * q ^ M) *
              (((M + 1 + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := Finset.sum_le_sum hterm
      _ = ((N + 1 : ℝ) * (N + 2 : ℝ) * (N + 2 : ℝ) ^ M * q ^ M) *
            ∑ j ∈ Finset.range D, ((M + 1 + j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ ((N + 1 : ℝ) * (N + 2 : ℝ) * (N + 2 : ℝ) ^ M * q ^ M) * (2 * (M : ℝ) + 4) :=
            mul_le_mul_of_nonneg_left (sum_linear_half_le M D) (by positivity)
      _ = (N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M := by ring
  exact le_trans (Finset.sum_le_sum hu_bound) (le_trans hU_group hfactor)

/-- Master Part 3 theorem: comparing `expectedLongestPath T (1 - q)` with `nbinListRun N T`. -/
private lemma nbin_ibm_expectation_bounds (N T B : ℕ) (hN : 1 ≤ N) (hB : T ≤ B) (hB1 : 1 ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / (2 * (N + 2 : ℝ))) :
    let nbinExp : ℝ :=
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
        (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ)
    let M : ℕ := (N + 1) * (N + 2) / 2
    expectedLongestPath T (1 - q) ≤ nbinExp + (N - 1 : ℝ) ∧
    nbinExp - expectedLongestPath T (1 - q) ≤
      2 * (N + 1 : ℝ) +
      (T : ℝ) * ((N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M) := by
  intro nbinExp M
  have hq_le1 : q ≤ 1 := by
    have hpos : (0 : ℝ) < 2 * (N + 2 : ℝ) := by positivity
    have : 1 / (2 * (N + 2 : ℝ)) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  rw [expectedLongestPath_eq_ibm T B hB q]
  constructor
  · -- Upper bound: ibm ≤ nbin + (N - 1)
    have hsum1 : nbinExp + (N - 1 : ℝ) =
        ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
          ((nbinListRun N T (fun t => (ξ t).val)).headD 0 : ℝ) := by
      have hge : ∀ ξ : Fin T → Fin (B + 1),
          ((((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) + (N - 1 : ℝ)) =
          ((nbinListRun N T (fun t => (ξ t).val)).headD 0 : ℝ) := by
        intro ξ
        have h := nbinListRun_headD_ge hN T (fun t => (ξ t).val)
        have h1 : (N - 1 : ℕ) ≤ (nbinListRun N T (fun t => (ξ t).val)).headD 0 := h
        have h2 : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN]; simp
        rw [Nat.cast_sub h1, h2]; ring
      calc nbinExp + (N - 1 : ℝ)
          = nbinExp + (∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ) * (N - 1 : ℝ) := by
              rw [sum_truncGeomProdProb, one_mul]
        _ = ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
              ((((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) + (N - 1 : ℝ)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro ξ _; ring
        _ = _ := Finset.sum_congr rfl fun ξ _ => by rw [hge ξ]
    rw [hsum1]
    apply Finset.sum_le_sum; intro ξ _
    apply mul_le_mul_of_nonneg_left _ (truncGeomProdProb_nonneg B T hq0 hq_le1 ξ)
    exact_mod_cast ibmRun_headD_le_nbinListRun_headD hN T (fun t => (ξ t).val)
  · -- Lower bound: nbinExp - ibmExp ≤ 2(N+1) + T * C_N * q^M
    let suf : (Fin T → Fin (B + 1)) → ℕ → List ℕ := fun ξ t =>
      List.ofFn (fun i : Fin (T - t) => (ξ ⟨t + i.val, by omega⟩).val)
    have hdet_real : ∀ ξ : Fin T → Fin (B + 1),
        (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) -
          ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ) ≤
        (stopLenAux N 0 (suf ξ 0) : ℝ) +
        ∑ t₀ : Fin T, (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
          then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0) := by
      intro ξ
      have hdet := nbin_minus_ibm_det_bound hN (fun t => (ξ t).val)
      have hge := nbinListRun_headD_ge hN T (fun t => (ξ t).val)
      have hdet' : (nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) ≤
          (ibmRun T (fun t => (ξ t).val)).headD 0 + stopLenAux N 0 (suf ξ 0) +
          ∑ t₀ : Fin T, (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
            then stopLenAux N 0 (suf ξ t₀.val) else 0) := by
        dsimp only at hdet
        dsimp only [M, suf]
        omega
      have hcast : (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) ≤
          ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ) + (stopLenAux N 0 (suf ξ 0) : ℝ) +
          ∑ t₀ : Fin T, (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
            then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hdet'
        push_cast at h
        have hif : (∑ t₀ : Fin T, ((if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
            then stopLenAux N 0 (suf ξ t₀.val) else 0 : ℕ) : ℝ)) =
            ∑ t₀ : Fin T, (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
              then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro t₀ _; split_ifs <;> simp
        linarith
      linarith
    have hdiff_le :
        nbinExp - ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
          ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ) ≤
        (∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ * (stopLenAux N 0 (suf ξ 0) : ℝ)) +
        ∑ t₀ : Fin T, ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
          (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
            then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0) := by
      have h1 : nbinExp - ∑ ξ, truncGeomProdProb B T q ξ * ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ) =
          ∑ ξ, truncGeomProdProb B T q ξ *
            ((((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) -
              ((ibmRun T (fun t => (ξ t).val)).headD 0 : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ξ _; ring
      rw [h1]
      calc ∑ ξ, truncGeomProdProb B T q ξ * _
          ≤ ∑ ξ, truncGeomProdProb B T q ξ *
              ((stopLenAux N 0 (suf ξ 0) : ℝ) +
                ∑ t₀ : Fin T, (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
                  then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0)) :=
            Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_left (hdet_real ξ) (truncGeomProdProb_nonneg B T hq0 hq_le1 ξ)
        _ = (∑ ξ, truncGeomProdProb B T q ξ * (stopLenAux N 0 (suf ξ 0) : ℝ)) +
            ∑ ξ, ∑ t₀ : Fin T, truncGeomProdProb B T q ξ *
              (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
                then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        _ = _ := by rw [Finset.sum_comm]
    refine le_trans hdiff_le (add_le_add ?_ ?_)
    · -- First term: exp_stopLenAux_le
      have heq0 : ∀ ξ : Fin T → Fin (B + 1),
          suf ξ 0 = List.ofFn (fun i : Fin T => (ξ i).val) := by
        intro ξ; apply List.ext_getElem <;> simp [suf]
      simp_rw [heq0]
      exact exp_stopLenAux_le N B hN hB1 hq0 hq1 T
    · -- Second term: each t₀ ∈ Fin T is bounded by exp_high_block_le!
      calc ∑ t₀ : Fin T, ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
              (if M ≤ ((suf ξ t₀.val).take (stopLenAux N 0 (suf ξ t₀.val))).sum
                then (stopLenAux N 0 (suf ξ t₀.val) : ℝ) else 0)
          ≤ ∑ _t₀ : Fin T, ((N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M) := by
            apply Finset.sum_le_sum; intro t₀ _
            -- Marginalize over prefix Fin t₀.val!
            let L := T - t₀.val
            let eqv : (Fin T → Fin (B + 1)) ≃ (Fin t₀.val → Fin (B + 1)) × (Fin L → Fin (B + 1)) :=
              { toFun := fun ξ => (fun i => ξ ⟨i.val, by omega⟩, fun j => ξ ⟨t₀.val + j.val, by omega⟩)
                invFun := fun p t => if h : t.val < t₀.val then p.1 ⟨t.val, h⟩
                  else p.2 ⟨t.val - t₀.val, by omega⟩
                left_inv := fun ξ => by funext t; dsimp; split_ifs with h; rfl; congr 1; ext; dsimp; omega
                right_inv := fun ⟨a, b⟩ => by
                  apply Prod.ext
                  · funext i; dsimp; rw [dif_pos i.isLt]
                  · funext i; dsimp; have hi : ¬ (t₀.val + i.val < t₀.val) := by omega
                    rw [dif_neg hi]; congr 1; ext; dsimp; omega }
            rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
            have hprob : ∀ (a : Fin t₀.val → Fin (B + 1)) (b : Fin L → Fin (B + 1)),
                truncGeomProdProb B T q (eqv.symm (a, b)) =
                truncGeomProdProb B t₀.val q a * truncGeomProdProb B L q b := by
              intro a b
              unfold truncGeomProdProb
              let eFin : Fin T ≃ Fin t₀.val ⊕ Fin L :=
                { toFun := fun t => if h : t.val < t₀.val then Sum.inl ⟨t.val, h⟩
                    else Sum.inr ⟨t.val - t₀.val, by omega⟩
                  invFun := fun s => match s with
                    | Sum.inl i => ⟨i.val, by omega⟩
                    | Sum.inr j => ⟨t₀.val + j.val, by omega⟩
                  left_inv := fun t => by
                    dsimp; by_cases h : t.val < t₀.val
                    · rw [dif_pos h]
                    · rw [dif_neg h]; ext; dsimp; omega
                  right_inv := fun s => by
                    rcases s with i | j
                    · dsimp; rw [dif_pos i.isLt]
                    · dsimp; have hj : ¬ (t₀.val + j.val < t₀.val) := by omega
                      rw [dif_neg hj]; congr 1; ext; dsimp; omega }
              rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
              congr 1
              · apply Finset.prod_congr rfl; intro i _
                dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]; rw [dif_pos i.isLt]
              · apply Finset.prod_congr rfl; intro j _
                dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]
                have hj : ¬ (t₀.val + j.val < t₀.val) := by omega
                rw [dif_neg hj]; congr 2; ext; dsimp; omega
            have hsuf_eq : ∀ (a : Fin t₀.val → Fin (B + 1)) (b : Fin L → Fin (B + 1)),
                suf (eqv.symm (a, b)) t₀.val = List.ofFn (fun j : Fin L => (b j).val) := by
              intro a b
              apply List.ext_getElem
              · simp [suf, L]
              · intro i hi1 hi2
                simp only [List.getElem_ofFn, suf]
                dsimp only [eqv, Equiv.coe_fn_symm_mk]
                have hnot : ¬ (t₀.val + i < t₀.val) := by omega
                rw [dif_neg hnot]
                congr 2; ext; dsimp; omega
            simp_rw [hprob, hsuf_eq]
            have hmarg : ∑ a : Fin t₀.val → Fin (B + 1), ∑ b : Fin L → Fin (B + 1),
                truncGeomProdProb B t₀.val q a * truncGeomProdProb B L q b *
                  (if M ≤ ((List.ofFn (fun j : Fin L => (b j).val)).take
                      (stopLenAux N 0 (List.ofFn (fun j : Fin L => (b j).val)))).sum
                    then (stopLenAux N 0 (List.ofFn (fun j : Fin L => (b j).val)) : ℝ) else 0) =
                ∑ b : Fin L → Fin (B + 1), truncGeomProdProb B L q b *
                  (if M ≤ ((List.ofFn (fun j : Fin L => (b j).val)).take
                      (stopLenAux N 0 (List.ofFn (fun j : Fin L => (b j).val)))).sum
                    then (stopLenAux N 0 (List.ofFn (fun j : Fin L => (b j).val)) : ℝ) else 0) := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_truncGeomProdProb, one_mul]
            rw [hmarg]
            exact exp_high_block_le N B L M hq0 hq1
        _ = (T : ℝ) * ((N + 1 : ℝ) * (N + 2 : ℝ) * (2 * (M : ℝ) + 4) * (N + 2 : ℝ) ^ M * q ^ M) := by
            simp
/-! ## Part 4: `N`-bin Markov projection, one-step generator identity, and finite-time `g_T` recursion -/

private def tailSum {N : ℕ} (y : Fin N → ℕ) (k : Fin N) : ℕ :=
  ∑ r : Fin N, if k ≤ r then y r else 0

private lemma tailSum_last {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℕ) :
    tailSum y ⟨N - 1, by omega⟩ = y ⟨N - 1, by omega⟩ := by
  unfold tailSum
  rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
  · simp
  · intro r _ hne
    have hnot : ¬ (⟨N - 1, by omega⟩ : Fin N) ≤ r := by
      intro hle
      apply hne
      ext; dsimp
      have hr := r.isLt
      have hle' : N - 1 ≤ r.val := by simpa using Fin.le_def.mp hle
      omega
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tailSum_step {N : ℕ} (y : Fin N → ℕ) (k : Fin N) (hk : k.val + 1 < N) :
    tailSum y k = y k + tailSum y ⟨k.val + 1, hk⟩ := by
  unfold tailSum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [le_refl, ↓reduceIte]
  congr 1
  have hzero : (if (⟨k.val + 1, hk⟩ : Fin N) ≤ k then y k else 0) = 0 := by
    have hnot : ¬ (⟨k.val + 1, hk⟩ : Fin N) ≤ k := by
      intro hle; have hle' : k.val + 1 ≤ k.val := hle; omega
    simp [hnot]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hzero, zero_add]
  apply Finset.sum_congr rfl
  intro r hr
  have hne : r ≠ k := (Finset.mem_erase.mp hr).1
  have hiff : k ≤ r ↔ (⟨k.val + 1, hk⟩ : Fin N) ≤ r := by
    constructor
    · intro hle
      have hle' : k.val ≤ r.val := hle
      have hne' : r.val ≠ k.val := fun h => hne (Fin.ext h)
      show k.val + 1 ≤ r.val; omega
    · intro hle
      have hle' : k.val + 1 ≤ r.val := hle
      show k.val ≤ r.val; omega
  by_cases hkr : k ≤ r
  · rw [if_pos hkr, if_pos (hiff.mp hkr)]
  · rw [if_neg hkr, if_neg (fun h => hkr (hiff.mpr h))]

private lemma tailSum_antitone {N : ℕ} (y : Fin N → ℕ) {a b : Fin N} (hab : a ≤ b) :
    tailSum y b ≤ tailSum y a := by
  unfold tailSum
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hb ha
  · exact le_refl _
  · exact absurd (le_trans hab hb) ha
  · exact Nat.zero_le _
  · exact le_refl 0

private lemma tailSum_ge_rem {N : ℕ} {y : Fin N → ℕ} (hy : ∀ i : Fin N, 1 ≤ y i) (k : Fin N) :
    N - k.val ≤ tailSum y k := by
  unfold tailSum
  have h1 : ∑ r : Fin N, (if k ≤ r then (1 : ℕ) else 0) ≤ ∑ r : Fin N, if k ≤ r then y r else 0 := by
    apply Finset.sum_le_sum; intro r _
    split_ifs
    · exact hy r
    · exact le_refl 0
  have h2 : ∑ r : Fin N, (if k ≤ r then (1 : ℕ) else 0) = N - k.val := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun r : Fin N => k ≤ r)).card = N - k.val := by
      let f : Fin (N - k.val) → Fin N := fun j => ⟨k.val + j.val, by omega⟩
      have heq : Finset.univ.filter (fun r : Fin N => k ≤ r) = Finset.univ.image f := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hle
          have hle' : k.val ≤ r.val := hle
          refine ⟨⟨r.val - k.val, by omega⟩, ?_⟩
          ext; dsimp [f]; omega
        · rintro ⟨j, rfl⟩
          show k.val ≤ k.val + j.val; omega
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; have := congrArg Fin.val hab; dsimp [f] at this; omega
    exact hcard
  omega

private def binsOf (N : ℕ) (l : List ℕ) : Fin N → ℕ :=
  fun i => l.count (l.headD 0 + 1 + i.val - N)

private lemma binsOf_init {N : ℕ} (hN : 1 ≤ N) :
    binsOf N (nbinInitList N) = fun _ => 1 := by
  funext i
  unfold binsOf
  rw [nbinInitList_headD hN]
  have heq : N - 1 + 1 + i.val - N = N - 1 - (N - 1 - i.val) := by
    have := i.isLt; omega
  rw [heq]
  exact nbinInitList_count hN (N - 1 - i.val) (by have := i.isLt; omega)

private lemma tailSum_binsOf {N : ℕ} (hN : 1 ≤ N) {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hge : N - 1 ≤ l.headD 0) (k : Fin N) :
    tailSum (binsOf N l) k = countGe l (l.headD 0 + 1 + k.val - N) := by
  have haux : ∀ d, ∀ (k : Fin N), N - 1 - k.val = d →
      tailSum (binsOf N l) k = countGe l (l.headD 0 + 1 + k.val - N) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_eq : k = ⟨N - 1, by omega⟩ := by ext; dsimp; have := k.isLt; omega
      rw [hk_eq, tailSum_last hN]
      unfold binsOf
      have hval : l.headD 0 + 1 + (N - 1) - N = l.headD 0 := by omega
      dsimp only
      rw [hval, countGe_eq_sum_count_add]
      have hzero : countGe l (l.headD 0 + 1) = 0 := by
        apply countGe_eq_zero_of_forall_lt
        intro v hv
        have := isDesc_mem_le_headD hl hv
        omega
      omega
    | succ d ih =>
      intro k hk
      have hk1 : k.val + 1 < N := by have := k.isLt; omega
      rw [tailSum_step _ k hk1, ih ⟨k.val + 1, hk1⟩ (by dsimp; omega)]
      unfold binsOf
      have hsucc : l.headD 0 + 1 + (k.val + 1) - N = (l.headD 0 + 1 + k.val - N) + 1 := by omega
      dsimp only
      rw [hsucc, ← countGe_eq_sum_count_add]
  exact haux (N - 1 - k.val) k rfl

private lemma tailSum_binsOf_le_length {N : ℕ} (hN : 1 ≤ N) {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (hge : N - 1 ≤ l.headD 0) :
    tailSum (binsOf N l) ⟨0, by omega⟩ ≤ l.length := by
  rw [tailSum_binsOf hN hl hge]
  exact countGe_le_length l _

private def nbinStateStep (N : ℕ) (hN : 1 ≤ N) (y : Fin N → ℕ) (ξ : ℕ) : Fin N → ℕ :=
  if ξ < y ⟨N - 1, by omega⟩ then
    fun i => if h : i.val + 1 < N then y ⟨i.val + 1, h⟩ else 1
  else
    fun i => y i +
      if (i.val = 0 ∧ tailSum y ⟨0, by omega⟩ ≤ ξ) ∨
         (1 ≤ i.val ∧ tailSum y i ≤ ξ ∧ ξ < tailSum y ⟨i.val - 1, by omega⟩)
      then 1 else 0

private def nbinStateRun (N : ℕ) (hN : 1 ≤ N) : (t : ℕ) → (Fin t → ℕ) → (Fin N → ℕ)
  | 0, _ => fun _ => 1
  | t + 1, ξ => nbinStateStep N hN (nbinStateRun N hN t (fun i => ξ i.castSucc)) (ξ (Fin.last t))

private lemma nbinStateStep_pos {N : ℕ} (hN : 1 ≤ N) {y : Fin N → ℕ}
    (hy : ∀ i : Fin N, 1 ≤ y i) (ξ : ℕ) :
    ∀ i : Fin N, 1 ≤ nbinStateStep N hN y ξ i := by
  intro i
  unfold nbinStateStep
  split_ifs with h
  · dsimp only
    split_ifs
    · exact hy _
    · exact le_refl 1
  · dsimp only
    have := hy i
    split_ifs <;> omega

private lemma nbinStateRun_pos {N : ℕ} (hN : 1 ≤ N) (t : ℕ) (ξ : Fin t → ℕ) :
    ∀ i : Fin N, 1 ≤ nbinStateRun N hN t ξ i := by
  induction t with
  | zero => intro i; exact le_refl 1
  | succ t ih => exact nbinStateStep_pos hN (ih _) _

private lemma binsOf_nbinListStep {N : ℕ} (hN : 1 ≤ N) {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (hge : N - 1 ≤ l.headD 0)
    (_hy : ∀ i : Fin N, 1 ≤ binsOf N l i) (ξ : ℕ) :
    binsOf N (nbinListStep N l ξ) = nbinStateStep N hN (binsOf N l) ξ ∧
    (nbinListStep N l ξ).headD 0 = l.headD 0 + if ξ < binsOf N l ⟨N - 1, by omega⟩ then 1 else 0 := by
  set M := l.headD 0
  have hS : ∀ k : Fin N, tailSum (binsOf N l) k = countGe l (M + 1 + k.val - N) :=
    fun k => tailSum_binsOf hN hl hge k
  have hS_last : countGe l M = binsOf N l ⟨N - 1, by omega⟩ := by
    have h := hS ⟨N - 1, by omega⟩
    rw [tailSum_last hN] at h
    have hval : M + 1 + (N - 1) - N = M := by omega
    rw [hval] at h
    exact h.symm
  have hcount_ins : ∀ x v : ℕ, (insertDesc x l).count v = l.count v + if x = v then 1 else 0 := by
    intro x v
    rw [(insertDesc_perm x l).count_eq, List.count_cons]
    by_cases h : x = v <;> simp [h, beq_iff_eq]
  have hcount_gt : ∀ v : ℕ, M < v → l.count v = 0 := by
    intro v hv
    rw [List.count_eq_zero]
    intro hmem
    have := isDesc_mem_le_headD hl hmem
    omega
  by_cases hadv : ξ < binsOf N l ⟨N - 1, by omega⟩
  · -- Advance case: nbinNextVal = M + 1
    have hltM : ξ < countGe l M := by omega
    rcases (isDesc_getElem_ge_iff_lt_countGe hl M ξ).mpr hltM with ⟨v, hv, hMv⟩
    have hv_le : v ≤ M := isDesc_mem_le_headD hl (List.mem_of_getElem? hv)
    have hv_eq : v = M := by omega
    have hnext : nbinNextVal N l ξ = M + 1 := by
      unfold nbinNextVal ibmNextVal
      rw [hv, hv_eq]; dsimp
      exact max_eq_left (by omega)
    have hhead : (nbinListStep N l ξ).headD 0 = M + 1 := by
      unfold nbinListStep
      rw [hnext, insertDesc_headD]
      exact max_eq_left (by omega)
    refine ⟨?_, by rw [hhead, if_pos hadv]⟩
    funext i
    unfold nbinStateStep
    rw [if_pos hadv]
    unfold binsOf
    rw [hhead]
    unfold nbinListStep
    rw [hnext, hcount_ins]
    by_cases hi : i.val + 1 < N
    · rw [dif_pos hi]
      have hval : M + 1 + 1 + i.val - N = M + 1 + (i.val + 1) - N := by omega
      have hne : M + 1 ≠ M + 1 + (i.val + 1) - N := by omega
      rw [hval, if_neg hne, Nat.add_zero]
    · rw [dif_neg hi]
      have hi_eq : i.val = N - 1 := by have := i.isLt; omega
      have hval : M + 1 + 1 + i.val - N = M + 1 := by omega
      rw [hval, if_pos rfl, hcount_gt (M + 1) (by omega), zero_add]
  · -- Non-advance case: nbinNextVal ≤ M, so headD stays M
    have hge_last : countGe l M ≤ ξ := by omega
    have hnext_le : nbinNextVal N l ξ ≤ M := by
      unfold nbinNextVal
      apply max_le _ (by omega)
      unfold ibmNextVal
      cases hget : l[ξ]? with
      | none => exact Nat.zero_le _
      | some v =>
        dsimp
        have hv_lt : v < M := by
          by_contra hnot
          have hlt := (isDesc_getElem_ge_iff_lt_countGe hl M ξ).mp ⟨v, hget, by omega⟩
          omega
        omega
    have hhead : (nbinListStep N l ξ).headD 0 = M := by
      unfold nbinListStep
      rw [insertDesc_headD]
      exact max_eq_right hnext_le
    refine ⟨?_, by rw [hhead, if_neg hadv, Nat.add_zero]⟩
    funext i
    unfold nbinStateStep
    rw [if_neg hadv]
    unfold binsOf
    rw [hhead]
    unfold nbinListStep
    rw [hcount_ins]
    congr 1
    -- Show: nbinNextVal N l ξ = M + 1 + i.val - N ↔ condition(i)
    have hiff : nbinNextVal N l ξ = M + 1 + i.val - N ↔
        (i.val = 0 ∧ tailSum (binsOf N l) ⟨0, by omega⟩ ≤ ξ) ∨
        (1 ≤ i.val ∧ tailSum (binsOf N l) i ≤ ξ ∧ ξ < tailSum (binsOf N l) ⟨i.val - 1, by omega⟩) := by
      by_cases hi0 : i.val = 0
      · -- Floor bin i = 0
        have hval0 : M + 1 + i.val - N = M + 1 - N := by omega
        have hnot1 : ¬ (1 ≤ i.val ∧ tailSum (binsOf N l) i ≤ ξ ∧ ξ < tailSum (binsOf N l) ⟨i.val - 1, by omega⟩) :=
          fun h => by omega
        rw [hval0, or_iff_left hnot1]
        simp only [hi0, true_and]
        rw [hS ⟨0, by omega⟩]
        have hfloor : M + 1 + 0 - N = M + 1 - N := by omega
        dsimp only
        rw [hfloor]
        constructor
        · intro heq
          by_contra hlt
          push Not at hlt
          rcases (isDesc_getElem_ge_iff_lt_countGe hl (M + 1 - N) ξ).mpr hlt with ⟨v, hv, hvge⟩
          have : nbinNextVal N l ξ = max (v + 1) (M + 1 - N) := by
            unfold nbinNextVal ibmNextVal; rw [hv]
          omega
        · intro hge0
          unfold nbinNextVal
          apply max_eq_right
          unfold ibmNextVal
          cases hget : l[ξ]? with
          | none => exact Nat.zero_le _
          | some v =>
            dsimp
            have hv_lt : v < M + 1 - N := by
              by_contra hnot
              have hlt := (isDesc_getElem_ge_iff_lt_countGe hl (M + 1 - N) ξ).mp ⟨v, hget, by omega⟩
              omega
            omega
      · -- Non-floor bin 1 ≤ i.val < N
        have hi1 : 1 ≤ i.val := by omega
        simp only [hi0, false_and, hi1, true_and, false_or]
        rw [hS i, hS ⟨i.val - 1, by omega⟩]
        dsimp only
        have htarget : M + 1 + i.val - N = (M + 1 + (i.val - 1) - N) + 1 := by omega
        constructor
        · intro heq
          have hge_floor : M + 1 - N < M + 1 + i.val - N := by omega
          have hibm_eq : ibmNextVal l ξ = M + 1 + i.val - N := by
            unfold nbinNextVal at heq; omega
          unfold ibmNextVal at hibm_eq
          cases hget : l[ξ]? with
          | none => simp [hget] at hibm_eq; omega
          | some v =>
            simp only [hget] at hibm_eq
            have hv_eq : v = M + 1 + (i.val - 1) - N := by omega
            have hlt_prev : ξ < countGe l (M + 1 + (i.val - 1) - N) :=
              (isDesc_getElem_ge_iff_lt_countGe hl _ ξ).mp ⟨v, hget, by omega⟩
            have hge_cur : countGe l (M + 1 + i.val - N) ≤ ξ := by
              by_contra hlt_cur
              push Not at hlt_cur
              rcases (isDesc_getElem_ge_iff_lt_countGe hl (M + 1 + i.val - N) ξ).mpr hlt_cur with ⟨w, hw, hwge⟩
              rw [hget, Option.some.injEq] at hw
              omega
            exact ⟨hge_cur, hlt_prev⟩
        · rintro ⟨hge_cur, hlt_prev⟩
          rcases (isDesc_getElem_ge_iff_lt_countGe hl (M + 1 + (i.val - 1) - N) ξ).mpr hlt_prev with ⟨v, hv, hvge⟩
          have hv_lt : v < M + 1 + i.val - N := by
            by_contra hnot
            have hlt := (isDesc_getElem_ge_iff_lt_countGe hl (M + 1 + i.val - N) ξ).mp ⟨v, hv, by omega⟩
            omega
          have hv_eq : v = M + 1 + (i.val - 1) - N := by omega
          unfold nbinNextVal ibmNextVal
          rw [hv, hv_eq]; dsimp
          rw [← htarget]
          exact max_eq_left (by omega)
    change (if nbinNextVal N l ξ = M + 1 + i.val - N then 1 else 0) =
      (if (i.val = 0 ∧ tailSum (binsOf N l) ⟨0, by omega⟩ ≤ ξ) ∨
        (1 ≤ i.val ∧ tailSum (binsOf N l) i ≤ ξ ∧ ξ < tailSum (binsOf N l) ⟨i.val - 1, by omega⟩)
      then 1 else 0)
    by_cases hcond : nbinNextVal N l ξ = M + 1 + i.val - N
    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
    · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]

private lemma binsOf_nbinListRun {N : ℕ} (hN : 1 ≤ N) (t : ℕ) (ξ : Fin t → ℕ) :
    binsOf N (nbinListRun N t ξ) = nbinStateRun N hN t ξ := by
  induction t with
  | zero =>
    simp only [nbinListRun, nbinStateRun]
    exact binsOf_init hN
  | succ t ih =>
    simp only [nbinListRun, nbinStateRun]
    have hprev := ih (fun i => ξ i.castSucc)
    have hpos : ∀ i : Fin N, 1 ≤ binsOf N (nbinListRun N t (fun i => ξ i.castSucc)) i := by
      rw [hprev]; exact nbinStateRun_pos hN t _
    have hstep := binsOf_nbinListStep hN (nbinListRun_isDesc N t _)
      (nbinListRun_headD_ge hN t _) hpos (ξ (Fin.last t))
    rw [hstep.1, hprev]

private lemma nbinStateRun_tailSum_le {N : ℕ} (hN : 1 ≤ N) (t : ℕ) (ξ : Fin t → ℕ) :
    tailSum (nbinStateRun N hN t ξ) ⟨0, by omega⟩ ≤ N + t := by
  rw [← binsOf_nbinListRun hN t ξ]
  have h1 := tailSum_binsOf_le_length hN (nbinListRun_isDesc N t ξ) (nbinListRun_headD_ge hN t ξ)
  rw [nbinListRun_length] at h1
  exact h1

private lemma nbinListRun_headD_sub_eq_sum {N : ℕ} (hN : 1 ≤ N) (T : ℕ) (ξ : Fin T → ℕ) :
    (nbinListRun N T ξ).headD 0 - (N - 1) =
    ∑ t : Fin T, if ξ t < nbinStateRun N hN t.val (fun i => ξ ⟨i.val, by omega⟩) ⟨N - 1, by omega⟩
      then 1 else 0 := by
  induction T with
  | zero =>
    simp only [nbinListRun, nbinInitList_headD hN, Nat.sub_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [nbinListRun]
    have hprev_pos : ∀ i : Fin N, 1 ≤ binsOf N (nbinListRun N T (fun i => ξ i.castSucc)) i := by
      rw [binsOf_nbinListRun hN T]; exact nbinStateRun_pos hN T _
    have hstep := binsOf_nbinListStep hN (nbinListRun_isDesc N T _)
      (nbinListRun_headD_ge hN T _) hprev_pos (ξ (Fin.last T))
    have hge := nbinListRun_headD_ge hN T (fun i => ξ i.castSucc)
    have hsub : (nbinListStep N (nbinListRun N T (fun i => ξ i.castSucc)) (ξ (Fin.last T))).headD 0 - (N - 1) =
        ((nbinListRun N T (fun i => ξ i.castSucc)).headD 0 - (N - 1)) +
        if ξ (Fin.last T) < binsOf N (nbinListRun N T (fun i => ξ i.castSucc)) ⟨N - 1, by omega⟩
        then 1 else 0 := by
      rw [hstep.2]; omega
    rw [hsub, ih (fun i => ξ i.castSucc), binsOf_nbinListRun hN T]
    congr 1

/-! ### Part 4b: Test functions `phi`, exact one-step expectation identity, and `N`-fold unrolled equation -/

private def phi {N : ℕ} (q : ℝ) (n : Fin N → ℕ) (y : Fin N → ℕ) : ℝ :=
  ∏ k : Fin N, q ^ (n k * (tailSum y k - (N - k.val)))

private lemma phi_nonneg {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (n y : Fin N → ℕ) :
    0 ≤ phi q n y :=
  Finset.prod_nonneg fun _ _ => pow_nonneg hq0 _

private lemma phi_le_one {N : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n y : Fin N → ℕ) :
    phi q n y ≤ 1 :=
  Finset.prod_le_one (fun _ _ => pow_nonneg hq0 _) (fun _ _ => pow_le_one₀ hq0 hq1)

private lemma phi_zero {N : ℕ} (q : ℝ) (y : Fin N → ℕ) :
    phi q (fun _ => 0) y = 1 := by
  unfold phi; simp

private def addE {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : Fin N → ℕ :=
  fun k => n k + if k = i then 1 else 0

private def eUnit {N : ℕ} (i : Fin N) : Fin N → ℕ :=
  fun k => if k = i then 1 else 0

private def sigma0 {N : ℕ} (n : Fin N → ℕ) : Fin N → ℕ :=
  fun k => if h : 1 ≤ k.val then n ⟨k.val - 1, by omega⟩ else 0

private def sigma0Pow {N : ℕ} (n : Fin N → ℕ) (j : ℕ) : Fin N → ℕ :=
  fun k => if h : j ≤ k.val then n ⟨k.val - j, by omega⟩ else 0

private lemma sigma0Pow_zero {N : ℕ} (n : Fin N → ℕ) : sigma0Pow n 0 = n := by
  funext k; unfold sigma0Pow; simp

private lemma sigma0Pow_succ {N : ℕ} (n : Fin N → ℕ) (j : ℕ) :
    sigma0Pow n (j + 1) = sigma0 (sigma0Pow n j) := by
  funext k
  unfold sigma0Pow sigma0
  by_cases h1 : 1 ≤ k.val
  · rw [dif_pos h1]
    dsimp only
    by_cases h2 : j ≤ k.val - 1
    · have h3 : j + 1 ≤ k.val := by omega
      rw [dif_pos h3, dif_pos h2]
      congr 1; ext; dsimp; omega
    · have h3 : ¬ (j + 1 ≤ k.val) := by omega
      rw [dif_neg h3, dif_neg h2]
  · have h3 : ¬ (j + 1 ≤ k.val) := by omega
    rw [dif_neg h3, dif_neg h1]

private lemma sigma0Pow_self {N : ℕ} (n : Fin N → ℕ) :
    sigma0Pow n N = fun _ => 0 := by
  funext k; unfold sigma0Pow
  have h : ¬ (N ≤ k.val) := by have := k.isLt; omega
  rw [dif_neg h]

private lemma phi_addE {N : ℕ} (q : ℝ) (n y : Fin N → ℕ) (i : Fin N) :
    phi q (addE n i) y = q ^ (tailSum y i - (N - i.val)) * phi q n y := by
  unfold phi addE
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : q ^ ((n i + if i = i then 1 else 0) * (tailSum y i - (N - i.val))) =
      q ^ (tailSum y i - (N - i.val)) * q ^ (n i * (tailSum y i - (N - i.val))) := by
    simp only [↓reduceIte, Nat.add_mul, one_mul, pow_add, mul_comm]
  rw [hi, mul_assoc]
  congr 1; congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hne : k ≠ i := (Finset.mem_erase.mp hk).1
  simp [hne]

private lemma phi_eLast_mul_q {N : ℕ} (hN : 1 ≤ N) (q : ℝ) {y : Fin N → ℕ}
    (hy : ∀ i : Fin N, 1 ≤ y i) :
    q * phi q (eUnit ⟨N - 1, by omega⟩) y = q ^ (y ⟨N - 1, by omega⟩) := by
  have he : eUnit (⟨N - 1, by omega⟩ : Fin N) = addE (fun _ => 0) ⟨N - 1, by omega⟩ := by
    funext k; unfold eUnit addE; simp
  rw [he, phi_addE, phi_zero, mul_one, tailSum_last hN]
  have h1 : 1 ≤ y ⟨N - 1, by omega⟩ := hy ⟨N - 1, by omega⟩
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub, ← pow_succ']
  congr 1; omega

private lemma phi_shift {N : ℕ} (hN : 1 ≤ N) (q : ℝ) (n : Fin N → ℕ)
    {y : Fin N → ℕ} (hy : ∀ i : Fin N, 1 ≤ y i) :
    phi q n (fun i => if h : i.val + 1 < N then y ⟨i.val + 1, h⟩ else 1) =
    phi q (sigma0 n) y := by
  set y' : Fin N → ℕ := fun i => if h : i.val + 1 < N then y ⟨i.val + 1, h⟩ else 1
  have hts : ∀ k : Fin N,
      tailSum y' k - (N - k.val) =
      if h : k.val + 1 < N then tailSum y ⟨k.val + 1, h⟩ - (N - (k.val + 1)) else 0 := by
    intro k
    by_cases hk : k.val + 1 < N
    · rw [dif_pos hk]
      have hsum : tailSum y' k = tailSum y ⟨k.val + 1, hk⟩ + 1 := by
        -- Prove by reverse induction on N - 1 - k.val
        have haux : ∀ d, ∀ (j : Fin N) (hj : j.val + 1 < N), N - 2 - j.val = d →
            tailSum y' j = tailSum y ⟨j.val + 1, hj⟩ + 1 := by
          intro d
          induction d with
          | zero =>
            intro j hj hjd
            have hj1 : j.val + 1 = N - 1 := by omega
            rw [tailSum_step y' j hj]
            have hlast : (⟨j.val + 1, hj⟩ : Fin N) = ⟨N - 1, by omega⟩ := by ext; exact hj1
            rw [hlast, tailSum_last hN, tailSum_last hN]
            have hyj : y' j = y ⟨N - 1, by omega⟩ := by
              dsimp only [y']; rw [dif_pos hj]; congr 1
            have hyl : y' ⟨N - 1, by omega⟩ = 1 := by
              dsimp only [y']; rw [dif_neg (by omega)]
            rw [hyj, hyl]
          | succ d ih =>
            intro j hj hjd
            have hj2 : j.val + 1 + 1 < N := by omega
            rw [tailSum_step y' j hj, ih ⟨j.val + 1, hj⟩ hj2 (by dsimp; omega)]
            rw [tailSum_step y ⟨j.val + 1, hj⟩ hj2]
            have hyj : y' j = y ⟨j.val + 1, hj⟩ := by
              dsimp only [y']; rw [dif_pos hj]
            rw [hyj]; omega
        exact haux (N - 2 - k.val) k hk rfl
      rw [hsum]
      have hge := tailSum_ge_rem hy ⟨k.val + 1, hk⟩
      dsimp at hge
      omega
    · rw [dif_neg hk]
      have hk_eq : k = ⟨N - 1, by omega⟩ := by ext; dsimp; have := k.isLt; omega
      rw [hk_eq, tailSum_last hN]
      have hyl : y' ⟨N - 1, by omega⟩ = 1 := by dsimp only [y']; rw [dif_neg (by omega)]
      rw [hyl]; dsimp only; omega
  unfold phi
  simp_rw [hts]
  -- Reindex product: factor out k = N - 1 on LHS (= 1) and k = 0 on RHS (= 1)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
  rw [dif_neg (by dsimp; omega), Nat.mul_zero, pow_zero, one_mul]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  have hsig0 : sigma0 n ⟨0, by omega⟩ = 0 := by unfold sigma0; rw [dif_neg (by dsimp; omega)]
  rw [hsig0, zero_mul, pow_zero, one_mul]
  -- Bijection between erase (N-1) and erase 0 via k ↦ k + 1
  refine Finset.prod_bij (fun k hk => ⟨k.val + 1, by
      have hne : k ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hk).1
      have hlt := k.isLt
      have : k.val ≠ N - 1 := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0; have := congrArg Fin.val h0; dsimp at this; omega
  · intro a _ b _ hab
    ext; have := congrArg Fin.val hab; dsimp at this; omega
  · intro b hb
    have hne : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
    have hbpos : 1 ≤ b.val := by
      have : b.val ≠ 0 := fun h => hne (Fin.ext h); omega
    refine ⟨⟨b.val - 1, by have := b.isLt; omega⟩, ?_, ?_⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hlast; have := congrArg Fin.val hlast; dsimp at this; have := b.isLt; omega
    · ext; dsimp; omega
  · intro k hk
    have hne : k ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hk).1
    have hlt : k.val + 1 < N := by
      have := k.isLt; have : k.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
    rw [dif_pos hlt]
    unfold sigma0
    dsimp only
    rw [dif_pos (show 1 ≤ k.val + 1 by omega)]
    have hsub : (⟨k.val + 1 - 1, by omega⟩ : Fin N) = k := by ext; dsimp
    rw [hsub]

private lemma phi_addBin {N : ℕ} (q : ℝ) (n : Fin N → ℕ)
    {y : Fin N → ℕ} (hy : ∀ i : Fin N, 1 ≤ y i) (r : Fin N) :
    phi q n (addE y r) = q ^ (∑ k : Fin N, if k ≤ r then n k else 0) * phi q n y := by
  have hts : ∀ k : Fin N, tailSum (addE y r) k = tailSum y k + if k ≤ r then 1 else 0 := by
    intro k
    unfold tailSum addE
    have hsplit : ∀ j : Fin N, (if k ≤ j then y j + (if j = r then 1 else 0) else 0) =
        (if k ≤ j then y j else 0) + (if j = r then (if k ≤ r then 1 else 0) else 0) := by
      intro j
      by_cases hjr : j = r
      · subst hjr; split_ifs <;> omega
      · simp [hjr]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  unfold phi
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [hts k]
  have hge := tailSum_ge_rem hy k
  by_cases hkr : k ≤ r
  · rw [if_pos hkr, if_pos hkr]
    have hsub : tailSum y k + 1 - (N - k.val) = (tailSum y k - (N - k.val)) + 1 := by omega
    rw [hsub, Nat.mul_add, mul_one, pow_add, mul_comm]
  · rw [if_neg hkr, if_neg hkr, Nat.add_zero, pow_zero, one_mul]

/-- Exact one-step kernel identity for `phi`. -/
private lemma oneStep_phi_eq {N B : ℕ} (hN : 1 ≤ N) (q : ℝ) (n : Fin N → ℕ)
    {y : Fin N → ℕ} (hy : ∀ i : Fin N, 1 ≤ y i)
    (hB : tailSum y ⟨0, by omega⟩ ≤ B) :
    ∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q n (nbinStateStep N hN y ξ.val) =
    phi q (sigma0 n) y - q * phi q (addE (sigma0 n) ⟨N - 1, by omega⟩) y +
    (∑ i : Fin N, if h : i.val + 1 < N then
      q ^ ((∑ r : Fin N, if r ≤ i then n r else 0) + (N - i.val)) *
        (1 - q ^ (n ⟨i.val + 1, h⟩)) * phi q (addE n i) y
      else 0) +
    q ^ ((∑ r : Fin N, n r) + 1) * phi q (addE n ⟨N - 1, by omega⟩) y := by
  let S : Fin N → ℕ := tailSum y
  have hS_strict : ∀ i : Fin N, (hi : i.val + 1 < N) → S ⟨i.val + 1, hi⟩ < S i := by
    intro i hi
    have hstep := tailSum_step y i hi
    have hyi := hy i
    dsimp only [S]; omega
  have hS_anti : ∀ {a b : Fin N}, a ≤ b → S b ≤ S a := fun hab => tailSum_antitone y hab
  have hS_le0 : ∀ i : Fin N, S i ≤ S ⟨0, by omega⟩ := fun i => hS_anti (show (⟨0, by omega⟩ : Fin N) ≤ i from Nat.zero_le _)
  have hS_leB : ∀ i : Fin N, S i ≤ B := fun i => le_trans (hS_le0 i) hB
  -- Prefix sums of n
  let P : Fin N → ℕ := fun i => ∑ r : Fin N, if r ≤ i then n r else 0
  have hP_last : P ⟨N - 1, by omega⟩ = ∑ r : Fin N, n r := by
    dsimp only [P]; apply Finset.sum_congr rfl; intro r _
    have hle : r ≤ ⟨N - 1, by omega⟩ := by show r.val ≤ N - 1; have := r.isLt; omega
    simp [hle]
  have hP_step : ∀ i : Fin N, (hi : i.val + 1 < N) →
      P ⟨i.val + 1, hi⟩ = P i + n ⟨i.val + 1, hi⟩ := by
    intro i hi
    dsimp only [P]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i.val + 1, hi⟩ : Fin N))]
    simp only [le_refl, ↓reduceIte]
    rw [Nat.add_comm]
    congr 1
    have h0 : (if (⟨i.val + 1, hi⟩ : Fin N) ≤ i then n ⟨i.val + 1, hi⟩ else 0) = 0 := by
      have : ¬ (⟨i.val + 1, hi⟩ : Fin N) ≤ i := by
        intro h; have h' : i.val + 1 ≤ i.val := h; omega
      simp [this]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨i.val + 1, hi⟩ : Fin N)), h0, zero_add]
    apply Finset.sum_congr rfl
    intro r hr
    have hne : r ≠ ⟨i.val + 1, hi⟩ := (Finset.mem_erase.mp hr).1
    have hiff : r ≤ ⟨i.val + 1, hi⟩ ↔ r ≤ i := by
      constructor
      · intro hle; have hle' : r.val ≤ i.val + 1 := hle
        have hne' : r.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
        show r.val ≤ i.val; omega
      · intro hle; have hle' : r.val ≤ i.val := hle
        show r.val ≤ i.val + 1; omega
    by_cases hri : r ≤ i
    · rw [if_pos (hiff.mpr hri), if_pos hri]
    · rw [if_neg (fun h => hri (hiff.mp h)), if_neg hri]
  -- Partition Fin (B + 1) into advance [0, S_{N-1}), bin i [S_i, S_{i-1}) for 1 ≤ i < N, and floor [S_0, B]
  have hpoint : ∀ ξ : Fin (B + 1),
      truncGeomProb B q ξ * phi q n (nbinStateStep N hN y ξ.val) =
      (if ξ.val < S ⟨N - 1, by omega⟩ then truncGeomProb B q ξ * phi q (sigma0 n) y else 0) +
      (if S ⟨0, by omega⟩ ≤ ξ.val then truncGeomProb B q ξ * (q ^ P ⟨0, by omega⟩ * phi q n y) else 0) +
      ∑ i : Fin N,
        if hi : 1 ≤ i.val then
          if S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩ then
            truncGeomProb B q ξ * (q ^ P i * phi q n y)
          else 0
        else 0 := by
    intro ξ
    by_cases hadv : ξ.val < S ⟨N - 1, by omega⟩
    · have hadv' : ξ.val < y ⟨N - 1, by omega⟩ := by rwa [← tailSum_last hN y]
      have hstep : nbinStateStep N hN y ξ.val = fun i => if h : i.val + 1 < N then y ⟨i.val + 1, h⟩ else 1 := by
        unfold nbinStateStep; rw [if_pos hadv']
      rw [hstep, phi_shift hN q n hy, if_pos hadv]
      have hnot0 : ¬ (S ⟨0, by omega⟩ ≤ ξ.val) := by
        have := hS_le0 ⟨N - 1, by omega⟩; omega
      rw [if_neg hnot0, add_zero]
      have hsum0 : ∑ i : Fin N, (if hi : 1 ≤ i.val then
          if S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩ then
            truncGeomProb B q ξ * (q ^ P i * phi q n y)
          else 0 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : 1 ≤ i.val
        · rw [dif_pos hi]
          have hle : S ⟨N - 1, by omega⟩ ≤ S i := hS_anti (by show i.val ≤ N - 1; have := i.isLt; omega)
          rw [if_neg (by omega)]
        · rw [dif_neg hi]
      rw [hsum0, add_zero]
    · by_cases hfl : S ⟨0, by omega⟩ ≤ ξ.val
      · have hadv' : ¬ (ξ.val < y ⟨N - 1, by omega⟩) := by rwa [← tailSum_last hN y]
        have hstep : nbinStateStep N hN y ξ.val = addE y ⟨0, by omega⟩ := by
          funext j
          unfold nbinStateStep addE
          rw [if_neg hadv']
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [if_pos (Or.inl ⟨hj0, hfl⟩), if_pos hjeq]
          · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
            have hnot : ¬ ((j.val = 0 ∧ S ⟨0, by omega⟩ ≤ ξ.val) ∨
                (1 ≤ j.val ∧ S j ≤ ξ.val ∧ ξ.val < S ⟨j.val - 1, by omega⟩)) := by
              rintro (⟨h0, _⟩ | ⟨_, _, hlt⟩)
              · exact hj0 h0
              · have := hS_le0 ⟨j.val - 1, by omega⟩; omega
            rw [if_neg hnot, if_neg hjne]
        rw [hstep, phi_addBin q n hy ⟨0, by omega⟩, if_neg hadv, zero_add, if_pos hfl]
        have hsum0 : ∑ i : Fin N, (if hi : 1 ≤ i.val then
            if S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩ then
              truncGeomProb B q ξ * (q ^ P i * phi q n y)
            else 0 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          by_cases hi : 1 ≤ i.val
          · rw [dif_pos hi]
            have := hS_le0 ⟨i.val - 1, by omega⟩
            rw [if_neg (by omega)]
          · rw [dif_neg hi]
        rw [hsum0, add_zero]
      · -- Intermediate bin: find unique r with 1 ≤ r.val and S r ≤ ξ < S (r - 1)
        have hex : ∃ r : Fin N, 1 ≤ r.val ∧ S r ≤ ξ.val ∧ ξ.val < S ⟨r.val - 1, by omega⟩ := by
          have hge : S ⟨N - 1, by omega⟩ ≤ ξ.val := by omega
          have hlt0 : ξ.val < S ⟨0, by omega⟩ := by omega
          have hexm : ∃ m : ℕ, ∃ (hm : m < N), S ⟨m, hm⟩ ≤ ξ.val := ⟨N - 1, by omega, hge⟩
          classical
          let m := Nat.find hexm
          have hm_spec := Nat.find_spec hexm
          rcases hm_spec with ⟨hm_lt, hm_le⟩
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have hm0' : m = 0 := by omega
            have h0eq : (⟨m, hm_lt⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext hm0'
            rw [h0eq] at hm_le
            omega
          have hm_prev : ξ.val < S ⟨m - 1, by omega⟩ := by
            by_contra hnot
            push Not at hnot
            have hmin := Nat.find_min hexm (show m - 1 < m by omega)
            exact hmin ⟨by omega, hnot⟩
          exact ⟨⟨m, hm_lt⟩, hm_pos, hm_le, hm_prev⟩
        rcases hex with ⟨r, hr1, hrle, hrlt⟩
        have hadv' : ¬ (ξ.val < y ⟨N - 1, by omega⟩) := by rwa [← tailSum_last hN y]
        have hstep : nbinStateStep N hN y ξ.val = addE y r := by
          funext j
          unfold nbinStateStep addE
          rw [if_neg hadv']
          by_cases hjr : j = r
          · subst hjr
            rw [if_pos (Or.inr ⟨hr1, hrle, hrlt⟩), if_pos rfl]
          · have hnot : ¬ ((j.val = 0 ∧ S ⟨0, by omega⟩ ≤ ξ.val) ∨
                (1 ≤ j.val ∧ S j ≤ ξ.val ∧ ξ.val < S ⟨j.val - 1, by omega⟩)) := by
              rintro (⟨_, h0⟩ | ⟨hj1, hjle, hjlt⟩)
              · exact hfl h0
              · have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                by_cases hlt : j.val < r.val
                · have : S ⟨r.val - 1, by omega⟩ ≤ S j := hS_anti (by show j.val ≤ r.val - 1; omega)
                  omega
                · have : S ⟨j.val - 1, by omega⟩ ≤ S r := hS_anti (by show r.val ≤ j.val - 1; omega)
                  omega
            rw [if_neg hnot, if_neg hjr]
        rw [hstep, phi_addBin q n hy r, if_neg hadv, if_neg hfl, zero_add, zero_add]
        symm
        rw [Finset.sum_eq_single r]
        · rw [dif_pos hr1, if_pos ⟨hrle, hrlt⟩]
        · intro i _ hir
          by_cases hi1 : 1 ≤ i.val
          · rw [dif_pos hi1]
            have hnot : ¬ (S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩) := by
              rintro ⟨hile, hilt⟩
              have hne : i.val ≠ r.val := fun h => hir (Fin.ext h)
              by_cases hlt : i.val < r.val
              · have : S ⟨r.val - 1, by omega⟩ ≤ S i := hS_anti (by show i.val ≤ r.val - 1; omega)
                omega
              · have : S ⟨i.val - 1, by omega⟩ ≤ S r := hS_anti (by show r.val ≤ i.val - 1; omega)
                omega
            rw [if_neg hnot]
          · rw [dif_neg hi1]
        · intro h; exact absurd (Finset.mem_univ r) h
  -- Sum hpoint over ξ : Fin (B + 1)
  have hsum : ∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q n (nbinStateStep N hN y ξ.val) =
      (1 - q ^ S ⟨N - 1, by omega⟩) * phi q (sigma0 n) y +
      q ^ S ⟨0, by omega⟩ * (q ^ P ⟨0, by omega⟩ * phi q n y) +
      ∑ i : Fin N, if hi : 1 ≤ i.val then
        (q ^ S i - q ^ S ⟨i.val - 1, by omega⟩) * (q ^ P i * phi q n y) else 0 := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · have h1 : ∑ ξ : Fin (B + 1), (if ξ.val < S ⟨N - 1, by omega⟩ then truncGeomProb B q ξ * phi q (sigma0 n) y else 0) =
            (∑ ξ : Fin (B + 1), if 0 ≤ ξ.val ∧ ξ.val < S ⟨N - 1, by omega⟩ then truncGeomProb B q ξ else 0) * phi q (sigma0 n) y := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _
          simp only [Nat.zero_le, true_and]; split_ifs <;> ring
        rw [h1, sum_truncGeomProb_Ico B q (Nat.zero_le _) (hS_leB _), pow_zero]
      · have h2 : ∑ ξ : Fin (B + 1), (if S ⟨0, by omega⟩ ≤ ξ.val then truncGeomProb B q ξ * (q ^ P ⟨0, by omega⟩ * phi q n y) else 0) =
            (∑ ξ : Fin (B + 1), if S ⟨0, by omega⟩ ≤ ξ.val then truncGeomProb B q ξ else 0) * (q ^ P ⟨0, by omega⟩ * phi q n y) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _; split_ifs <;> ring
        rw [h2, sum_truncGeomProb_ge B q (S ⟨0, by omega⟩) hB]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : 1 ≤ i.val
      · simp only [dif_pos hi]
        have h3 : ∑ ξ : Fin (B + 1), (if S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩ then
              truncGeomProb B q ξ * (q ^ P i * phi q n y) else 0) =
            (∑ ξ : Fin (B + 1), if S i ≤ ξ.val ∧ ξ.val < S ⟨i.val - 1, by omega⟩ then truncGeomProb B q ξ else 0) *
              (q ^ P i * phi q n y) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ _; split_ifs <;> ring
        rw [h3, sum_truncGeomProb_Ico B q (hS_anti (by show i.val - 1 ≤ i.val; omega)) (hS_leB _)]
      · simp [dif_neg hi]
  rw [hsum]
  -- Now simplify the first term using phi_addE and phi_eLast_mul_q, and Abel-sum the rest!
  have hfirst : (1 - q ^ S ⟨N - 1, by omega⟩) * phi q (sigma0 n) y =
      phi q (sigma0 n) y - q * phi q (addE (sigma0 n) ⟨N - 1, by omega⟩) y := by
    rw [phi_addE]
    have hSlast : S ⟨N - 1, by omega⟩ = (tailSum y ⟨N - 1, by omega⟩ - (N - (N - 1))) + 1 := by
      have hge := tailSum_ge_rem hy ⟨N - 1, by omega⟩
      dsimp only [S] at *
      omega
    rw [hSlast, pow_succ]
    ring
  -- Abel summation on the non-advance terms:
  have habel :
      q ^ S ⟨0, by omega⟩ * (q ^ P ⟨0, by omega⟩ * phi q n y) +
      (∑ i : Fin N, if hi : 1 ≤ i.val then
        (q ^ S i - q ^ S ⟨i.val - 1, by omega⟩) * (q ^ P i * phi q n y) else 0) =
      (∑ i : Fin N, if hi : i.val + 1 < N then
        q ^ S i * (q ^ P i - q ^ P ⟨i.val + 1, hi⟩) * phi q n y else 0) +
      q ^ S ⟨N - 1, by omega⟩ * q ^ P ⟨N - 1, by omega⟩ * phi q n y := by
    -- Split ∑_{i ≥ 1} (a_i - b_{i-1}) into ∑_{i ≥ 1} a_i - ∑_{i ≥ 1} b_{i-1}
    have hsplit : ∑ i : Fin N, (if hi : 1 ≤ i.val then
          (q ^ S i - q ^ S ⟨i.val - 1, by omega⟩) * (q ^ P i * phi q n y) else 0) =
        (∑ i : Fin N, if 1 ≤ i.val then q ^ S i * q ^ P i * phi q n y else 0) -
        (∑ i : Fin N, if hi : 1 ≤ i.val then q ^ S ⟨i.val - 1, by omega⟩ * q ^ P i * phi q n y else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : 1 ≤ i.val
      · simp only [hi, ↓reduceDIte, ↓reduceIte]; ring
      · simp [hi]
    rw [hsplit]
    have hpos_sum : q ^ S ⟨0, by omega⟩ * (q ^ P ⟨0, by omega⟩ * phi q n y) +
        (∑ i : Fin N, if 1 ≤ i.val then q ^ S i * q ^ P i * phi q n y else 0) =
        ∑ i : Fin N, q ^ S i * q ^ P i * phi q n y := by
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      conv_lhs => arg 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      have hnot0 : ¬ (1 ≤ (⟨0, by omega⟩ : Fin N).val) := by dsimp; omega
      rw [if_neg hnot0, zero_add]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hi1 : 1 ≤ i.val := by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega
        simp [hi1]
    have hneg_sum : (∑ i : Fin N, if hi : 1 ≤ i.val then q ^ S ⟨i.val - 1, by omega⟩ * q ^ P i * phi q n y else 0) =
        ∑ i : Fin N, if hi : i.val + 1 < N then q ^ S i * q ^ P ⟨i.val + 1, hi⟩ * phi q n y else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
      rw [dif_neg (by dsimp; omega), zero_add]
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
      rw [dif_neg (by dsimp; omega), zero_add]
      refine Finset.sum_bij (fun i hi => ⟨i.val + 1, by
          have hne : i ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
          have := i.isLt; have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        intro h0; have := congrArg Fin.val h0; dsimp at this; omega
      · intro a _ b _ hab; ext; have := congrArg Fin.val hab; dsimp at this; omega
      · intro b hb
        have hne : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
        have hb1 : 1 ≤ b.val := by have : b.val ≠ 0 := fun h => hne (Fin.ext h); omega
        refine ⟨⟨b.val - 1, by have := b.isLt; omega⟩, ?_, ?_⟩
        · rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
          intro hlast; have := congrArg Fin.val hlast; dsimp at this; have := b.isLt; omega
        · ext; dsimp; omega
      · intro i hi
        have hne : i ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hlt : i.val + 1 < N := by
          have := i.isLt; have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
        rw [dif_pos hlt, dif_pos (show 1 ≤ i.val + 1 by omega)]
        have hsub : (⟨i.val + 1 - 1, by omega⟩ : Fin N) = i := by ext; dsimp
        rw [hsub]
    have hsplit_all : ∑ i : Fin N, q ^ S i * q ^ P i * phi q n y =
        (∑ i : Fin N, if i.val + 1 < N then q ^ S i * q ^ P i * phi q n y else 0) +
        q ^ S ⟨N - 1, by omega⟩ * q ^ P ⟨N - 1, by omega⟩ * phi q n y := by
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
      conv_rhs => arg 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
      have hnotN : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N) := by dsimp; omega
      rw [if_neg hnotN, zero_add, add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hlt : i.val + 1 < N := by
        have := i.isLt; have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
      simp [hlt]
    have hdiff : (∑ i : Fin N, if i.val + 1 < N then q ^ S i * q ^ P i * phi q n y else 0) -
        (∑ i : Fin N, if hi : i.val + 1 < N then q ^ S i * q ^ P ⟨i.val + 1, hi⟩ * phi q n y else 0) =
        ∑ i : Fin N, if hi : i.val + 1 < N then q ^ S i * (q ^ P i - q ^ P ⟨i.val + 1, hi⟩) * phi q n y else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val + 1 < N
      · simp only [hi, ↓reduceIte, ↓reduceDIte]; ring
      · simp [hi]
    linarith
  -- Convert q ^ S i * phi q n y = q ^ (N - i.val) * phi q (addE n i) y
  have hS_phi : ∀ i : Fin N, q ^ S i * phi q n y = q ^ (N - i.val) * phi q (addE n i) y := by
    intro i
    rw [phi_addE]
    have hge := tailSum_ge_rem hy i
    have hadd : S i = (N - i.val) + (tailSum y i - (N - i.val)) := by dsimp only [S]; omega
    rw [hadd, pow_add, mul_assoc]
  have hterm_i : ∀ i : Fin N,
      (if hi : i.val + 1 < N then q ^ S i * (q ^ P i - q ^ P ⟨i.val + 1, hi⟩) * phi q n y else 0) =
      (if hi : i.val + 1 < N then
        q ^ (P i + (N - i.val)) * (1 - q ^ (n ⟨i.val + 1, hi⟩)) * phi q (addE n i) y else 0) := by
    intro i
    by_cases hi : i.val + 1 < N
    · rw [dif_pos hi, dif_pos hi, hP_step i hi, pow_add]
      have h1 := hS_phi i
      calc q ^ S i * (q ^ P i - q ^ P i * q ^ n ⟨i.val + 1, hi⟩) * phi q n y
          = (q ^ P i * (1 - q ^ n ⟨i.val + 1, hi⟩)) * (q ^ S i * phi q n y) := by ring
        _ = (q ^ P i * (1 - q ^ n ⟨i.val + 1, hi⟩)) * (q ^ (N - i.val) * phi q (addE n i) y) := by rw [h1]
        _ = q ^ (P i + (N - i.val)) * (1 - q ^ n ⟨i.val + 1, hi⟩) * phi q (addE n i) y := by
            rw [pow_add]; ring
    · rw [dif_neg hi, dif_neg hi]
  have hlast_term : q ^ S ⟨N - 1, by omega⟩ * q ^ P ⟨N - 1, by omega⟩ * phi q n y =
      q ^ ((∑ r : Fin N, n r) + 1) * phi q (addE n ⟨N - 1, by omega⟩) y := by
    rw [hP_last]
    have h1 := hS_phi ⟨N - 1, by omega⟩
    have hsub : N - (N - 1) = 1 := by omega
    rw [hsub, pow_one] at h1
    calc q ^ S ⟨N - 1, by omega⟩ * q ^ (∑ r : Fin N, n r) * phi q n y
        = q ^ (∑ r : Fin N, n r) * (q ^ S ⟨N - 1, by omega⟩ * phi q n y) := by ring
      _ = q ^ (∑ r : Fin N, n r) * (q * phi q (addE n ⟨N - 1, by omega⟩) y) := by rw [h1]
      _ = q ^ ((∑ r : Fin N, n r) + 1) * phi q (addE n ⟨N - 1, by omega⟩) y := by rw [pow_succ]; ring
  rw [hfirst, add_assoc, habel, hlast_term]
  simp_rw [hterm_i]
  ring

/-- Coefficient `p_{i,j}(n)(q)` in the `N`-fold unrolled recursion. -/
private def pCoeff (N : ℕ) (q : ℝ) (n : Fin N → ℕ) (j i : Fin N) : ℝ :=
  let b := sigma0Pow n j.val
  if hi : i.val + 1 < N then
    q ^ ((∑ r : Fin N, if r ≤ i then b r else 0) + (N - i.val)) * (1 - q ^ (b ⟨i.val + 1, hi⟩))
  else if j.val = 0 then
    q ^ ((∑ r : Fin N, b r) + 1)
  else
    -q * (1 - q ^ (∑ r : Fin N, b r))

/-- Pointwise `N`-fold unrolled recursion identity. -/
private lemma unrolled_phi_eq {N B : ℕ} (hN : 1 ≤ N) (q : ℝ) (n : Fin N → ℕ)
    {y : Fin N → ℕ} (hy : ∀ i : Fin N, 1 ≤ y i)
    (hB : tailSum y ⟨0, by omega⟩ ≤ B) :
    phi q n y +
    ∑ j : Fin N,
      ((∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
        phi q (sigma0Pow n j.val) y) =
    (1 - q * phi q (eUnit ⟨N - 1, by omega⟩) y) +
    ∑ j : Fin N, ∑ i : Fin N, pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) y := by
  -- First rewrite LHS using telescoping of phi q (sigma0Pow n j) - phi q (sigma0Pow n (j+1))
  have htel : phi q n y - 1 =
      ∑ j : Fin N, (phi q (sigma0Pow n j.val) y - phi q (sigma0Pow n (j.val + 1)) y) := by
    have haux : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (phi q (sigma0Pow n j) y - phi q (sigma0Pow n (j + 1)) y) =
        phi q n y - phi q (sigma0Pow n m) y := by
      intro m
      induction m with
      | zero => simp [sigma0Pow_zero]
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hN' := haux N
    rw [sigma0Pow_self, phi_zero] at hN'
    rw [Fin.sum_univ_eq_sum_range (fun j => phi q (sigma0Pow n j) y - phi q (sigma0Pow n (j + 1)) y), hN']
  have hlhs :
      phi q n y +
      ∑ j : Fin N,
        ((∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
          phi q (sigma0Pow n j.val) y) =
      1 + ∑ j : Fin N,
        ((∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
          phi q (sigma0Pow n (j.val + 1)) y) := by
    have hsub : ∑ j : Fin N,
        ((∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
          phi q (sigma0Pow n (j.val + 1)) y) =
      (∑ j : Fin N,
        ((∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
          phi q (sigma0Pow n j.val) y)) +
      ∑ j : Fin N, (phi q (sigma0Pow n j.val) y - phi q (sigma0Pow n (j.val + 1)) y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  rw [hlhs]
  -- Substitute oneStep_phi_eq for each j
  have hstep_j : ∀ j : Fin N,
      (∑ ξ : Fin (B + 1), truncGeomProb B q ξ * phi q (sigma0Pow n j.val) (nbinStateStep N hN y ξ.val)) -
        phi q (sigma0Pow n (j.val + 1)) y =
      - q * phi q (addE (sigma0Pow n (j.val + 1)) ⟨N - 1, by omega⟩) y +
      (∑ i : Fin N, if h : i.val + 1 < N then
        q ^ ((∑ r : Fin N, if r ≤ i then sigma0Pow n j.val r else 0) + (N - i.val)) *
          (1 - q ^ (sigma0Pow n j.val ⟨i.val + 1, h⟩)) * phi q (addE (sigma0Pow n j.val) i) y
        else 0) +
      q ^ ((∑ r : Fin N, sigma0Pow n j.val r) + 1) * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y := by
    intro j
    rw [oneStep_phi_eq hN q (sigma0Pow n j.val) hy hB, ← sigma0Pow_succ]
    ring
  simp_rw [hstep_j, Finset.sum_add_distrib]
  -- Reindex ∑ j, -q * phi (addE (sigma0Pow n (j + 1)) last)
  have hreindex :
      ∑ j : Fin N, (- q * phi q (addE (sigma0Pow n (j.val + 1)) ⟨N - 1, by omega⟩) y) =
      - q * phi q (eUnit ⟨N - 1, by omega⟩) y +
      ∑ j : Fin N, if j.val = 0 then 0 else - q * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
    have hlast_e : addE (sigma0Pow n (N - 1 + 1)) ⟨N - 1, by omega⟩ = eUnit ⟨N - 1, by omega⟩ := by
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1, sigma0Pow_self]
      funext k; unfold addE eUnit; simp
    dsimp only
    rw [hlast_e]
    congr 1
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
        have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
        have := j.isLt; have : j.val ≠ 0 := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
      have hj1 : 1 ≤ j.val := by have : j.val ≠ 0 := fun h => hne (Fin.ext h); omega
      rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
      intro hlast; have := congrArg Fin.val hlast; dsimp at this; have := j.isLt; omega
    · intro a ha b hb hab
      have ha1 : 1 ≤ a.val := by
        have hne : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
        have : a.val ≠ 0 := fun h => hne (Fin.ext h); omega
      have hb1 : 1 ≤ b.val := by
        have hne : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
        have : b.val ≠ 0 := fun h => hne (Fin.ext h); omega
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro b hb
      have hne : b ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hb).1
      have hblt : b.val + 1 < N := by
        have := b.isLt; have : b.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
      refine ⟨⟨b.val + 1, hblt⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        intro h0; have := congrArg Fin.val h0; dsimp at this; omega
      · ext; dsimp
    · intro j hj
      have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
      have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [if_neg hj0]
      have hadd : j.val - 1 + 1 = j.val := by omega
      dsimp only
      rw [hadd]
  -- Split RHS double sum into i < N - 1 and i = N - 1
  have hrhs_split :
      ∑ j : Fin N, ∑ i : Fin N, pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) y =
      (∑ j : Fin N, ∑ i : Fin N, if h : i.val + 1 < N then
        q ^ ((∑ r : Fin N, if r ≤ i then sigma0Pow n j.val r else 0) + (N - i.val)) *
          (1 - q ^ (sigma0Pow n j.val ⟨i.val + 1, h⟩)) * phi q (addE (sigma0Pow n j.val) i) y
        else 0) +
      (∑ j : Fin N, if j.val = 0 then 0 else - q * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y) +
      ∑ j : Fin N, q ^ ((∑ r : Fin N, sigma0Pow n j.val r) + 1) * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y := by
    have hinner : ∀ j : Fin N,
        ∑ i : Fin N, pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) y =
        (∑ i : Fin N, if h : i.val + 1 < N then
          q ^ ((∑ r : Fin N, if r ≤ i then sigma0Pow n j.val r else 0) + (N - i.val)) *
            (1 - q ^ (sigma0Pow n j.val ⟨i.val + 1, h⟩)) * phi q (addE (sigma0Pow n j.val) i) y
          else 0) +
        ((if j.val = 0 then 0 else - q * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y) +
          q ^ ((∑ r : Fin N, sigma0Pow n j.val r) + 1) * phi q (addE (sigma0Pow n j.val) ⟨N - 1, by omega⟩) y) := by
      intro j
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
      conv_rhs => arg 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
      rw [dif_neg (by dsimp; omega), zero_add, add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
        have hlt : i.val + 1 < N := by
          have := i.isLt; have : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
        unfold pCoeff
        rw [dif_pos hlt, dif_pos hlt]
      · unfold pCoeff
        rw [dif_neg (by dsimp; omega)]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · rw [if_neg hj0, if_neg hj0, pow_succ']
          ring
    simp_rw [hinner, Finset.sum_add_distrib]
    ring
  rw [hreindex, hrhs_split]
  ring

/-! ### Part 4c: Finite-time Cesàro averages `gT` and `CT` -/

private def stateExp (N : ℕ) (hN : 1 ≤ N) (t B : ℕ) (q : ℝ) (f : (Fin N → ℕ) → ℝ) : ℝ :=
  ∑ ξ : Fin t → Fin (B + 1), truncGeomProdProb B t q ξ *
    f (nbinStateRun N hN t (fun i => (ξ i).val))

private lemma stateExp_succ (N : ℕ) (hN : 1 ≤ N) (t B : ℕ) (q : ℝ) (f : (Fin N → ℕ) → ℝ) :
    stateExp N hN (t + 1) B q f =
    stateExp N hN t B q (fun y => ∑ k : Fin (B + 1), truncGeomProb B q k * f (nbinStateStep N hN y k.val)) := by
  unfold stateExp
  let eqv : (Fin (t + 1) → Fin (B + 1)) ≃ (Fin t → Fin (B + 1)) × Fin (B + 1) :=
    { toFun := fun ξ => (fun i => ξ i.castSucc, ξ (Fin.last t))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ξ => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc]
      right_inv := fun ⟨a, k⟩ => by
        apply Prod.ext
        · funext i; simp [Fin.snoc]
        · simp [Fin.snoc] }
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have hprob : truncGeomProdProb B (t + 1) q (Fin.snoc a k) =
      truncGeomProdProb B t q a * truncGeomProb B q k := by
    unfold truncGeomProdProb
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc]
  have hrun : nbinStateRun N hN (t + 1) (fun i => (Fin.snoc (α := fun _ => Fin (B + 1)) a k i).val) =
      nbinStateStep N hN (nbinStateRun N hN t (fun i => (a i).val)) k.val := by
    simp only [nbinStateRun, Fin.snoc_last, Fin.snoc_castSucc]
  dsimp only [eqv, Equiv.coe_fn_symm_mk]
  rw [hprob, hrun, mul_assoc]

private lemma stateExp_abs_le (N : ℕ) (hN : 1 ≤ N) (t B : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : (Fin N → ℕ) → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) :
    |stateExp N hN t B q f| ≤ M := by
  unfold stateExp
  calc |∑ ξ : Fin t → Fin (B + 1), truncGeomProdProb B t q ξ * f (nbinStateRun N hN t (fun i => (ξ i).val))|
      ≤ ∑ ξ : Fin t → Fin (B + 1), |truncGeomProdProb B t q ξ * f (nbinStateRun N hN t (fun i => (ξ i).val))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ξ : Fin t → Fin (B + 1), truncGeomProdProb B t q ξ * M := by
        apply Finset.sum_le_sum; intro ξ _
        rw [abs_mul, abs_of_nonneg (truncGeomProdProb_nonneg B t hq0 hq1 ξ)]
        exact mul_le_mul_of_nonneg_left (hf _) (truncGeomProdProb_nonneg B t hq0 hq1 ξ)
    _ = M := by rw [← Finset.sum_mul, sum_truncGeomProdProb, one_mul]

private noncomputable def gT (N : ℕ) (hN : 1 ≤ N) (T B : ℕ) (q : ℝ) (n : Fin N → ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, stateExp N hN t.val B q (phi q n)

private noncomputable def CT (N : ℕ) (hN : 1 ≤ N) (T B : ℕ) (q : ℝ) : ℝ :=
  1 - q * gT N hN T B q (eUnit ⟨N - 1, by omega⟩)

private lemma gT_nonneg (N : ℕ) (hN : 1 ≤ N) (T B : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Fin N → ℕ) :
    0 ≤ gT N hN T B q n := by
  unfold gT stateExp
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro t _
  apply Finset.sum_nonneg; intro ξ _
  exact mul_nonneg (truncGeomProdProb_nonneg B t.val hq0 hq1 ξ) (phi_nonneg hq0 _ _)

private lemma gT_le_one (N : ℕ) (hN : 1 ≤ N) {T : ℕ} (hT : 1 ≤ T) (B : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Fin N → ℕ) :
    gT N hN T B q n ≤ 1 := by
  unfold gT
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  calc (1 / (T : ℝ)) * ∑ t : Fin T, stateExp N hN t.val B q (phi q n)
      ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro t _
        have h := stateExp_abs_le N hN t.val B hq0 hq1 (f := phi q n) (M := 1)
          (fun y => by rw [abs_of_nonneg (phi_nonneg hq0 n y)]; exact phi_le_one hq0 hq1 n y)
        exact le_trans (le_abs_self _) h
    _ = 1 := by simp; field_simp

private lemma CT_eq_nbinExp_div (N : ℕ) (hN : 1 ≤ N) {T B : ℕ} (hT : 1 ≤ T)
    (hB : N + T ≤ B) (q : ℝ) :
    CT N hN T B q =
    (1 / (T : ℝ)) *
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
        (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) := by
  have hTpos : (T : ℝ) ≠ 0 := by positivity
  -- Expand nbinListRun_headD_sub_eq_sum and marginalize each step t : Fin T
  have hsum_eq :
      ∑ ξ : Fin T → Fin (B + 1), truncGeomProdProb B T q ξ *
        (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) =
      ∑ t : Fin T, stateExp N hN t.val B q (fun y => 1 - q * phi q (eUnit ⟨N - 1, by omega⟩) y) := by
    have hpt : ∀ ξ : Fin T → Fin (B + 1),
        (((nbinListRun N T (fun t => (ξ t).val)).headD 0 - (N - 1) : ℕ) : ℝ) =
        ∑ t : Fin T, if (ξ t).val < nbinStateRun N hN t.val (fun i => (ξ ⟨i.val, by omega⟩).val) ⟨N - 1, by omega⟩
          then (1 : ℝ) else 0 := by
      intro ξ
      rw [nbinListRun_headD_sub_eq_sum hN T (fun t => (ξ t).val)]
      push_cast
      apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    -- Marginalize ξ : Fin T → Fin (B + 1) into (prefix : Fin t, cur : Fin (B+1), suffix : Fin (T - t - 1))
    let eqv : (Fin T → Fin (B + 1)) ≃
        ((Fin t.val → Fin (B + 1)) × Fin (B + 1)) × (Fin (T - (t.val + 1)) → Fin (B + 1)) :=
      { toFun := fun ξ => ((fun i => ξ ⟨i.val, by omega⟩, ξ t), fun j => ξ ⟨t.val + 1 + j.val, by omega⟩)
        invFun := fun p s =>
          if h1 : s.val < t.val then p.1.1 ⟨s.val, h1⟩
          else if h2 : s.val = t.val then p.1.2
          else p.2 ⟨s.val - (t.val + 1), by omega⟩
        left_inv := fun ξ => by
          funext s; dsimp
          by_cases h1 : s.val < t.val
          · rw [dif_pos h1]
          · rw [dif_neg h1]
            by_cases h2 : s.val = t.val
            · rw [dif_pos h2]; congr 1; exact Fin.ext h2.symm
            · rw [dif_neg h2]; congr 1; ext; dsimp; omega
        right_inv := fun ⟨⟨a, k⟩, b⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · funext i; dsimp; rw [dif_pos i.isLt]
            · dsimp; rw [dif_neg (lt_irrefl _), dif_pos rfl]
          · funext j; dsimp
            rw [dif_neg (by omega), dif_neg (by omega)]
            congr 1; ext; dsimp; omega }
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hprob : ∀ p : (Fin t.val → Fin (B + 1)) × Fin (B + 1),
        ∀ b : Fin (T - (t.val + 1)) → Fin (B + 1),
        truncGeomProdProb B T q (eqv.symm (p, b)) =
        (truncGeomProdProb B t.val q p.1 * truncGeomProb B q p.2) *
          truncGeomProdProb B (T - (t.val + 1)) q b := by
      intro ⟨a, k⟩ b
      unfold truncGeomProdProb
      let eFin : Fin T ≃ (Fin t.val ⊕ Unit) ⊕ Fin (T - (t.val + 1)) :=
        { toFun := fun s =>
            if h1 : s.val < t.val then Sum.inl (Sum.inl ⟨s.val, h1⟩)
            else if h2 : s.val = t.val then Sum.inl (Sum.inr ())
            else Sum.inr ⟨s.val - (t.val + 1), by omega⟩
          invFun := fun x => match x with
            | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
            | Sum.inl (Sum.inr ()) => t
            | Sum.inr j => ⟨t.val + 1 + j.val, by omega⟩
          left_inv := fun s => by
            dsimp
            by_cases h1 : s.val < t.val
            · rw [dif_pos h1]
            · rw [dif_neg h1]
              by_cases h2 : s.val = t.val
              · rw [dif_pos h2]; exact Fin.ext h2.symm
              · rw [dif_neg h2]; ext; dsimp; omega
          right_inv := fun x => by
            rcases x with (i | ⟨⟩) | j
            · dsimp; rw [dif_pos i.isLt]
            · dsimp; rw [dif_neg (lt_irrefl _), dif_pos rfl]
            · dsimp; rw [dif_neg (by omega), dif_neg (by omega)]
              congr 1; ext; dsimp; omega }
      rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      congr 1
      · congr 1
        · apply Finset.prod_congr rfl; intro i _
          dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]; rw [dif_pos i.isLt]
        · dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]; rw [dif_neg (lt_irrefl _), dif_pos rfl]
      · apply Finset.prod_congr rfl; intro j _
        dsimp only [eFin, eqv, Equiv.coe_fn_symm_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 2; ext; dsimp; omega
    have hval_eq : ∀ (a : Fin t.val → Fin (B + 1)) (k : Fin (B + 1))
        (b : Fin (T - (t.val + 1)) → Fin (B + 1)),
        (eqv.symm ((a, k), b) t).val = k.val ∧
        (fun i : Fin t.val => (eqv.symm ((a, k), b) ⟨i.val, by omega⟩).val) = fun i => (a i).val := by
      intro a k b
      constructor
      · dsimp only [eqv, Equiv.coe_fn_symm_mk]; rw [dif_neg (lt_irrefl _), dif_pos rfl]
      · funext i; dsimp only [eqv, Equiv.coe_fn_symm_mk]; rw [dif_pos i.isLt]
    -- Sum out b first, then k!
    have hmarg_b : ∀ p : (Fin t.val → Fin (B + 1)) × Fin (B + 1),
        ∑ b : Fin (T - (t.val + 1)) → Fin (B + 1),
          truncGeomProdProb B T q (eqv.symm (p, b)) *
            (if (eqv.symm (p, b) t).val <
              nbinStateRun N hN t.val (fun i => (eqv.symm (p, b) ⟨i.val, by omega⟩).val) ⟨N - 1, by omega⟩
              then (1 : ℝ) else 0) =
        truncGeomProdProb B t.val q p.1 * truncGeomProb B q p.2 *
          (if p.2.val < nbinStateRun N hN t.val (fun i => (p.1 i).val) ⟨N - 1, by omega⟩
            then (1 : ℝ) else 0) := by
      intro ⟨a, k⟩
      have hterm : ∀ b,
          truncGeomProdProb B T q (eqv.symm ((a, k), b)) *
            (if (eqv.symm ((a, k), b) t).val <
              nbinStateRun N hN t.val (fun i => (eqv.symm ((a, k), b) ⟨i.val, by omega⟩).val) ⟨N - 1, by omega⟩
              then (1 : ℝ) else 0) =
          truncGeomProdProb B (T - (t.val + 1)) q b *
            (truncGeomProdProb B t.val q a * truncGeomProb B q k *
              (if k.val < nbinStateRun N hN t.val (fun i => (a i).val) ⟨N - 1, by omega⟩ then (1 : ℝ) else 0)) := by
        intro b
        rw [hprob (a, k) b, (hval_eq a k b).1, (hval_eq a k b).2]; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_truncGeomProdProb, one_mul]
    simp_rw [hmarg_b]
    rw [Fintype.sum_prod_type]
    unfold stateExp
    apply Finset.sum_congr rfl; intro a _
    set y := nbinStateRun N hN t.val (fun i => (a i).val)
    have hyle : y ⟨N - 1, by omega⟩ ≤ B := by
      have h1 : tailSum y ⟨0, by omega⟩ ≤ N + t.val := nbinStateRun_tailSum_le hN t.val (fun i => (a i).val)
      have h2 := tailSum_antitone y (show (⟨0, by omega⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from Nat.zero_le _)
      rw [tailSum_last hN] at h2
      have := t.isLt; omega
    have hsum_k :
        ∑ k : Fin (B + 1), truncGeomProdProb B t.val q a * truncGeomProb B q k *
          (if k.val < y ⟨N - 1, by omega⟩ then (1 : ℝ) else 0) =
        truncGeomProdProb B t.val q a *
          ∑ k : Fin (B + 1), if 0 ≤ k.val ∧ k.val < y ⟨N - 1, by omega⟩ then truncGeomProb B q k else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      simp only [Nat.zero_le, true_and]; split_ifs <;> ring
    rw [hsum_k, sum_truncGeomProb_Ico B q (Nat.zero_le _) hyle, pow_zero]
    dsimp only
    rw [phi_eLast_mul_q hN q (nbinStateRun_pos hN t.val _)]
  rw [hsum_eq]
  unfold CT gT
  have hlin : (1 / (T : ℝ)) *
      ∑ t : Fin T, stateExp N hN t.val B q (fun y => 1 - q * phi q (eUnit ⟨N - 1, by omega⟩) y) =
      1 - q * ((1 / (T : ℝ)) * ∑ t : Fin T, stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) := by
    have h1 : ∀ t : Fin T,
        stateExp N hN t.val B q (fun y => 1 - q * phi q (eUnit ⟨N - 1, by omega⟩) y) =
        1 - q * stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩)) := by
      intro t
      unfold stateExp
      have hsub : ∀ ξ : Fin t.val → Fin (B + 1),
          truncGeomProdProb B t.val q ξ * (1 - q * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) =
          truncGeomProdProb B t.val q ξ -
            q * (truncGeomProdProb B t.val q ξ * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) := fun _ => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, sum_truncGeomProdProb, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  exact hlin.symm

/-- Master Part 4 theorem: the finite-time Cesàro average `gT` satisfies the `N`-fold unrolled
recursion up to an error bounded by `N / T`. -/
private lemma gT_recursion_bound (N : ℕ) (hN : 1 ≤ N) {T B : ℕ} (hT : 1 ≤ T)
    (hB : N + T ≤ B) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Fin N → ℕ) :
    |gT N hN T B q n -
      (CT N hN T B q +
        ∑ j : Fin N, ∑ i : Fin N, pCoeff N q n j i * gT N hN T B q (addE (sigma0Pow n j.val) i))| ≤
    (N : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  -- Average unrolled_phi_eq over t : Fin T and ξ : Fin t.val → Fin (B + 1)
  have hstep_t : ∀ t : Fin T,
      stateExp N hN t.val B q (phi q n) +
      ∑ j : Fin N,
        (stateExp N hN (t.val + 1) B q (phi q (sigma0Pow n j.val)) -
          stateExp N hN t.val B q (phi q (sigma0Pow n j.val))) =
      (1 - q * stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) +
      ∑ j : Fin N, ∑ i : Fin N,
        pCoeff N q n j i * stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) := by
    intro t
    have hpt : ∀ ξ : Fin t.val → Fin (B + 1),
        let y := nbinStateRun N hN t.val (fun i => (ξ i).val)
        phi q n y +
        ∑ j : Fin N,
          ((∑ k : Fin (B + 1), truncGeomProb B q k * phi q (sigma0Pow n j.val) (nbinStateStep N hN y k.val)) -
            phi q (sigma0Pow n j.val) y) =
        (1 - q * phi q (eUnit ⟨N - 1, by omega⟩) y) +
        ∑ j : Fin N, ∑ i : Fin N, pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) y := by
      intro ξ
      apply unrolled_phi_eq hN q n (nbinStateRun_pos hN t.val _)
      have h1 := nbinStateRun_tailSum_le hN t.val (fun i => (ξ i).val)
      have := t.isLt; omega
    have havg : ∑ ξ : Fin t.val → Fin (B + 1), truncGeomProdProb B t.val q ξ *
        (phi q n (nbinStateRun N hN t.val (fun i => (ξ i).val)) +
        ∑ j : Fin N,
          ((∑ k : Fin (B + 1), truncGeomProb B q k *
              phi q (sigma0Pow n j.val) (nbinStateStep N hN (nbinStateRun N hN t.val (fun i => (ξ i).val)) k.val)) -
            phi q (sigma0Pow n j.val) (nbinStateRun N hN t.val (fun i => (ξ i).val)))) =
        ∑ ξ : Fin t.val → Fin (B + 1), truncGeomProdProb B t.val q ξ *
          ((1 - q * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) +
          ∑ j : Fin N, ∑ i : Fin N,
            pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) (nbinStateRun N hN t.val (fun i => (ξ i).val))) :=
      Finset.sum_congr rfl fun ξ _ => congrArg (truncGeomProdProb B t.val q ξ * ·) (hpt ξ)
    -- Expand both sides of havg into stateExp
    have hlhs :
        ∑ ξ : Fin t.val → Fin (B + 1), truncGeomProdProb B t.val q ξ *
          (phi q n (nbinStateRun N hN t.val (fun i => (ξ i).val)) +
          ∑ j : Fin N,
            ((∑ k : Fin (B + 1), truncGeomProb B q k *
                phi q (sigma0Pow n j.val) (nbinStateStep N hN (nbinStateRun N hN t.val (fun i => (ξ i).val)) k.val)) -
              phi q (sigma0Pow n j.val) (nbinStateRun N hN t.val (fun i => (ξ i).val)))) =
        stateExp N hN t.val B q (phi q n) +
        ∑ j : Fin N,
          (stateExp N hN (t.val + 1) B q (phi q (sigma0Pow n j.val)) -
            stateExp N hN t.val B q (phi q (sigma0Pow n j.val))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum, mul_sub]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_sub_distrib, stateExp_succ]
      rfl
    have hrhs :
        ∑ ξ : Fin t.val → Fin (B + 1), truncGeomProdProb B t.val q ξ *
          ((1 - q * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) +
          ∑ j : Fin N, ∑ i : Fin N,
            pCoeff N q n j i * phi q (addE (sigma0Pow n j.val) i) (nbinStateRun N hN t.val (fun i => (ξ i).val))) =
        (1 - q * stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) +
        ∑ j : Fin N, ∑ i : Fin N,
          pCoeff N q n j i * stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · have hsub : ∀ ξ : Fin t.val → Fin (B + 1),
            truncGeomProdProb B t.val q ξ * (1 - q * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) =
            truncGeomProdProb B t.val q ξ -
              q * (truncGeomProdProb B t.val q ξ * phi q (eUnit ⟨N - 1, by omega⟩) (nbinStateRun N hN t.val (fun i => (ξ i).val))) := fun _ => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, sum_truncGeomProdProb, ← Finset.mul_sum]
        rfl
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        unfold stateExp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ξ _; ring
    linarith
  -- Sum hstep_t over t : Fin T and divide by T
  have hsum_T :
      (∑ t : Fin T, stateExp N hN t.val B q (phi q n)) +
      ∑ j : Fin N, (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
        stateExp N hN 0 B q (phi q (sigma0Pow n j.val))) =
      ((T : ℝ) - q * ∑ t : Fin T, stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) +
      ∑ j : Fin N, ∑ i : Fin N,
        pCoeff N q n j i * ∑ t : Fin T, stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) := by
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin T))) rfl fun t _ => hstep_t t
    simp_rw [Finset.sum_add_distrib] at htot
    have htel_j :
        ∑ t : Fin T, ∑ j : Fin N,
          (stateExp N hN (t.val + 1) B q (phi q (sigma0Pow n j.val)) -
            stateExp N hN t.val B q (phi q (sigma0Pow n j.val))) =
        ∑ j : Fin N, (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
          stateExp N hN 0 B q (phi q (sigma0Pow n j.val))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.sum_univ_eq_sum_range (fun t => stateExp N hN (t + 1) B q (phi q (sigma0Pow n j.val)) -
          stateExp N hN t B q (phi q (sigma0Pow n j.val)))]
      exact Finset.sum_range_sub (fun t => stateExp N hN t B q (phi q (sigma0Pow n j.val))) T
    have hconst : ∑ t : Fin T, (1 - q * stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) =
        (T : ℝ) - q * ∑ t : Fin T, stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have hcomm : ∑ t : Fin T, ∑ j : Fin N, ∑ i : Fin N,
          pCoeff N q n j i * stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) =
        ∑ j : Fin N, ∑ i : Fin N,
          pCoeff N q n j i * ∑ t : Fin T, stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    rw [htel_j, hconst, hcomm] at htot
    exact htot
  -- Express the difference in terms of the telescoping boundary sum
  have hdiff_eq :
      gT N hN T B q n -
        (CT N hN T B q +
          ∑ j : Fin N, ∑ i : Fin N, pCoeff N q n j i * gT N hN T B q (addE (sigma0Pow n j.val) i)) =
      - (1 / (T : ℝ)) * ∑ j : Fin N,
        (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
          stateExp N hN 0 B q (phi q (sigma0Pow n j.val))) := by
    unfold CT gT
    have hmul : (1 / (T : ℝ)) *
        ((∑ t : Fin T, stateExp N hN t.val B q (phi q n)) +
          ∑ j : Fin N, (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
            stateExp N hN 0 B q (phi q (sigma0Pow n j.val)))) =
        (1 / (T : ℝ)) *
        (((T : ℝ) - q * ∑ t : Fin T, stateExp N hN t.val B q (phi q (eUnit ⟨N - 1, by omega⟩))) +
          ∑ j : Fin N, ∑ i : Fin N,
            pCoeff N q n j i * ∑ t : Fin T, stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i))) :=
      congrArg ((1 / (T : ℝ)) * ·) hsum_T
    have hmul_sum :
        (1 / (T : ℝ)) * ∑ j : Fin N, ∑ i : Fin N,
          pCoeff N q n j i * ∑ t : Fin T, stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i)) =
        ∑ j : Fin N, ∑ i : Fin N,
          pCoeff N q n j i * ((1 / (T : ℝ)) * ∑ t : Fin T, stateExp N hN t.val B q (phi q (addE (sigma0Pow n j.val) i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hTcancel : (1 / (T : ℝ)) * (T : ℝ) = 1 := by field_simp
    rw [mul_add, mul_add, mul_sub, hTcancel, hmul_sum] at hmul
    linarith
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)]
  have hbound :
      |∑ j : Fin N, (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
        stateExp N hN 0 B q (phi q (sigma0Pow n j.val)))| ≤ (N : ℝ) := by
    calc |∑ j : Fin N, (stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
            stateExp N hN 0 B q (phi q (sigma0Pow n j.val)))|
        ≤ ∑ j : Fin N, |stateExp N hN T B q (phi q (sigma0Pow n j.val)) -
            stateExp N hN 0 B q (phi q (sigma0Pow n j.val))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          have h0_nn : 0 ≤ stateExp N hN 0 B q (phi q (sigma0Pow n j.val)) := by
            unfold stateExp; apply Finset.sum_nonneg; intro ξ _
            exact mul_nonneg (truncGeomProdProb_nonneg B 0 hq0 hq1 ξ) (phi_nonneg hq0 _ _)
          have h0_le : stateExp N hN 0 B q (phi q (sigma0Pow n j.val)) ≤ 1 := by
            have := stateExp_abs_le N hN 0 B hq0 hq1 (f := phi q (sigma0Pow n j.val)) (M := 1)
              (fun y => by rw [abs_of_nonneg (phi_nonneg hq0 _ y)]; exact phi_le_one hq0 hq1 _ y)
            exact le_trans (le_abs_self _) this
          have hT_nn : 0 ≤ stateExp N hN T B q (phi q (sigma0Pow n j.val)) := by
            unfold stateExp; apply Finset.sum_nonneg; intro ξ _
            exact mul_nonneg (truncGeomProdProb_nonneg B T hq0 hq1 ξ) (phi_nonneg hq0 _ _)
          have hT_le : stateExp N hN T B q (phi q (sigma0Pow n j.val)) ≤ 1 := by
            have := stateExp_abs_le N hN T B hq0 hq1 (f := phi q (sigma0Pow n j.val)) (M := 1)
              (fun y => by rw [abs_of_nonneg (phi_nonneg hq0 _ y)]; exact phi_le_one hq0 hq1 _ y)
            exact le_trans (le_abs_self _) this
          rw [abs_le]; constructor <;> linarith
      _ = (N : ℝ) := by simp
  calc (1 / (T : ℝ)) * |∑ j : Fin N, _|
      ≤ (1 / (T : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (N : ℝ) / (T : ℝ) := by ring
/-! ## Part 5a: `N = 7, K = 27` 231-state certificate data and kernel checks -/

private structure Vec7 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  deriving DecidableEq

private def Vec7.get (v : Vec7) (i : ℕ) : ℕ :=
  match i with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5 | _ => v.v6

private def Vec7.toFin7 (v : Vec7) : Fin 7 → ℕ := fun i => v.get i.val

private def Vec7.sigma0Pow (v : Vec7) (j : ℕ) : Vec7 :=
  match j with
  | 0 => v
  | 1 => ⟨0, v.v0, v.v1, v.v2, v.v3, v.v4, v.v5⟩
  | 2 => ⟨0, 0, v.v0, v.v1, v.v2, v.v3, v.v4⟩
  | 3 => ⟨0, 0, 0, v.v0, v.v1, v.v2, v.v3⟩
  | 4 => ⟨0, 0, 0, 0, v.v0, v.v1, v.v2⟩
  | 5 => ⟨0, 0, 0, 0, 0, v.v0, v.v1⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, v.v0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def Vec7.addE (v : Vec7) (i : ℕ) : Vec7 :=
  match i with
  | 0 => ⟨v.v0 + 1, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6⟩
  | 1 => ⟨v.v0, v.v1 + 1, v.v2, v.v3, v.v4, v.v5, v.v6⟩
  | 2 => ⟨v.v0, v.v1, v.v2 + 1, v.v3, v.v4, v.v5, v.v6⟩
  | 3 => ⟨v.v0, v.v1, v.v2, v.v3 + 1, v.v4, v.v5, v.v6⟩
  | 4 => ⟨v.v0, v.v1, v.v2, v.v3, v.v4 + 1, v.v5, v.v6⟩
  | 5 => ⟨v.v0, v.v1, v.v2, v.v3, v.v4, v.v5 + 1, v.v6⟩
  | _ => ⟨v.v0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6 + 1⟩

private def Vec7.sumPrefix (v : Vec7) (i : ℕ) : ℕ :=
  match i with
  | 0 => v.v0
  | 1 => v.v0 + v.v1
  | 2 => v.v0 + v.v1 + v.v2
  | 3 => v.v0 + v.v1 + v.v2 + v.v3
  | 4 => v.v0 + v.v1 + v.v2 + v.v3 + v.v4
  | 5 => v.v0 + v.v1 + v.v2 + v.v3 + v.v4 + v.v5
  | _ => v.v0 + v.v1 + v.v2 + v.v3 + v.v4 + v.v5 + v.v6

private def stateVec (u : ℕ) : Vec7 :=
  (if u < 115 then (if u < 57 then (if u < 28 then (if u < 14 then (if u < 7 then (if u < 3 then (if u < 1 then ⟨0,0,0,0,0,0,1⟩ else (if u < 2 then ⟨0,0,0,0,0,0,2⟩ else ⟨0,0,0,0,0,1,1⟩)) else (if u < 5 then (if u < 4 then ⟨0,0,0,0,0,1,2⟩ else ⟨0,0,0,0,0,0,3⟩) else (if u < 6 then ⟨0,0,0,0,0,2,1⟩ else ⟨0,0,0,0,1,1,1⟩))) else (if u < 10 then (if u < 8 then ⟨0,0,0,0,0,1,3⟩ else (if u < 9 then ⟨0,0,0,0,0,2,2⟩ else ⟨0,0,0,0,1,1,2⟩)) else (if u < 12 then (if u < 11 then ⟨0,0,0,0,1,2,1⟩ else ⟨0,0,0,0,0,0,4⟩) else (if u < 13 then ⟨0,0,0,0,0,3,1⟩ else ⟨0,0,0,0,2,1,1⟩)))) else (if u < 21 then (if u < 17 then (if u < 15 then ⟨0,0,0,1,1,1,1⟩ else (if u < 16 then ⟨0,0,0,0,0,2,3⟩ else ⟨0,0,0,0,1,1,3⟩)) else (if u < 19 then (if u < 18 then ⟨0,0,0,0,1,2,2⟩ else ⟨0,0,0,0,0,1,4⟩) else (if u < 20 then ⟨0,0,0,0,0,3,2⟩ else ⟨0,0,0,0,2,1,2⟩))) else (if u < 24 then (if u < 22 then ⟨0,0,0,1,1,1,2⟩ else (if u < 23 then ⟨0,0,0,0,1,3,1⟩ else ⟨0,0,0,0,2,2,1⟩)) else (if u < 26 then (if u < 25 then ⟨0,0,0,1,1,2,1⟩ else ⟨0,0,0,0,1,2,3⟩) else (if u < 27 then ⟨0,0,0,1,2,1,1⟩ else ⟨0,0,0,0,0,0,5⟩))))) else (if u < 42 then (if u < 35 then (if u < 31 then (if u < 29 then ⟨0,0,0,0,0,2,4⟩ else (if u < 30 then ⟨0,0,0,0,0,3,3⟩ else ⟨0,0,0,0,0,4,1⟩)) else (if u < 33 then (if u < 32 then ⟨0,0,0,0,1,1,4⟩ else ⟨0,0,0,0,1,3,2⟩) else (if u < 34 then ⟨0,0,0,0,2,1,3⟩ else ⟨0,0,0,0,2,2,2⟩))) else (if u < 38 then (if u < 36 then ⟨0,0,0,0,3,1,1⟩ else (if u < 37 then ⟨0,0,0,1,1,1,3⟩ else ⟨0,0,0,1,1,2,2⟩)) else (if u < 40 then (if u < 39 then ⟨0,0,0,2,1,1,1⟩ else ⟨0,0,1,1,1,1,1⟩) else (if u < 41 then ⟨0,0,0,1,2,1,2⟩ else ⟨0,0,0,0,0,1,5⟩)))) else (if u < 49 then (if u < 45 then (if u < 43 then ⟨0,0,0,0,0,4,2⟩ else (if u < 44 then ⟨0,0,0,0,2,3,1⟩ else ⟨0,0,0,0,3,1,2⟩)) else (if u < 47 then (if u < 46 then ⟨0,0,0,1,1,3,1⟩ else ⟨0,0,0,1,2,2,1⟩) else (if u < 48 then ⟨0,0,0,2,1,1,2⟩ else ⟨0,0,1,1,1,1,2⟩))) else (if u < 53 then (if u < 51 then (if u < 50 then ⟨0,0,0,0,1,2,4⟩ else ⟨0,0,0,0,1,3,3⟩) else (if u < 52 then ⟨0,0,0,0,1,4,1⟩ else ⟨0,0,0,0,2,2,3⟩)) else (if u < 55 then (if u < 54 then ⟨0,0,0,0,3,2,1⟩ else ⟨0,0,0,1,1,2,3⟩) else (if u < 56 then ⟨0,0,0,2,1,2,1⟩ else ⟨0,0,1,1,1,2,1⟩)))))) else (if u < 86 then (if u < 71 then (if u < 64 then (if u < 60 then (if u < 58 then ⟨0,0,0,0,0,3,4⟩ else (if u < 59 then ⟨0,0,0,0,2,1,4⟩ else ⟨0,0,0,0,2,3,2⟩)) else (if u < 62 then (if u < 61 then ⟨0,0,0,1,1,1,4⟩ else ⟨0,0,0,1,1,3,2⟩) else (if u < 63 then ⟨0,0,0,1,2,1,3⟩ else ⟨0,0,0,1,2,2,2⟩))) else (if u < 67 then (if u < 65 then ⟨0,0,0,1,3,1,1⟩ else (if u < 66 then ⟨0,0,0,2,2,1,1⟩ else ⟨0,0,1,1,2,1,1⟩)) else (if u < 69 then (if u < 68 then ⟨0,0,0,0,0,2,5⟩ else ⟨0,0,0,0,0,4,3⟩) else (if u < 70 then ⟨0,0,0,0,1,1,5⟩ else ⟨0,0,0,0,1,4,2⟩)))) else (if u < 78 then (if u < 74 then (if u < 72 then ⟨0,0,0,0,3,1,3⟩ else (if u < 73 then ⟨0,0,0,0,3,2,2⟩ else ⟨0,0,0,2,1,1,3⟩)) else (if u < 76 then (if u < 75 then ⟨0,0,0,2,1,2,2⟩ else ⟨0,0,1,1,1,1,3⟩) else (if u < 77 then ⟨0,0,1,1,1,2,2⟩ else ⟨0,0,1,2,1,1,1⟩))) else (if u < 82 then (if u < 80 then (if u < 79 then ⟨0,0,0,0,0,0,6⟩ else ⟨0,0,0,0,0,5,1⟩) else (if u < 81 then ⟨0,0,0,0,4,1,1⟩ else ⟨0,0,0,1,2,3,1⟩)) else (if u < 84 then (if u < 83 then ⟨0,0,0,1,3,1,2⟩ else ⟨0,0,0,2,2,1,2⟩) else (if u < 85 then ⟨0,0,0,3,1,1,1⟩ else ⟨0,0,1,1,2,1,2⟩))))) else (if u < 100 then (if u < 93 then (if u < 89 then (if u < 87 then ⟨0,0,2,1,1,1,1⟩ else (if u < 88 then ⟨0,1,1,1,1,1,1⟩ else ⟨0,0,0,0,1,3,4⟩)) else (if u < 91 then (if u < 90 then ⟨0,0,0,0,2,2,4⟩ else ⟨0,0,0,0,2,3,3⟩) else (if u < 92 then ⟨0,0,0,0,2,4,1⟩ else ⟨0,0,0,0,3,3,1⟩))) else (if u < 96 then (if u < 94 then ⟨0,0,0,1,1,2,4⟩ else (if u < 95 then ⟨0,0,0,1,1,3,3⟩ else ⟨0,0,0,1,1,4,1⟩)) else (if u < 98 then (if u < 97 then ⟨0,0,0,1,2,2,3⟩ else ⟨0,0,0,1,3,2,1⟩) else (if u < 99 then ⟨0,0,0,2,1,3,1⟩ else ⟨0,0,0,2,2,2,1⟩)))) else (if u < 107 then (if u < 103 then (if u < 101 then ⟨0,0,1,1,1,3,1⟩ else (if u < 102 then ⟨0,0,1,1,2,2,1⟩ else ⟨0,0,1,2,1,1,2⟩)) else (if u < 105 then (if u < 104 then ⟨0,0,0,0,0,1,6⟩ else ⟨0,0,0,0,0,5,2⟩) else (if u < 106 then ⟨0,0,0,0,1,2,5⟩ else ⟨0,0,0,0,1,4,3⟩))) else (if u < 111 then (if u < 109 then (if u < 108 then ⟨0,0,0,0,3,2,3⟩ else ⟨0,0,0,0,4,1,2⟩) else (if u < 110 then ⟨0,0,0,1,2,1,4⟩ else ⟨0,0,0,1,2,3,2⟩)) else (if u < 113 then (if u < 112 then ⟨0,0,0,2,1,2,3⟩ else ⟨0,0,0,3,1,1,2⟩) else (if u < 114 then ⟨0,0,1,1,1,2,3⟩ else ⟨0,0,1,2,1,2,1⟩))))))) else (if u < 173 then (if u < 144 then (if u < 129 then (if u < 122 then (if u < 118 then (if u < 116 then ⟨0,0,2,1,1,1,2⟩ else (if u < 117 then ⟨0,1,1,1,1,1,2⟩ else ⟨0,0,0,0,0,3,5⟩)) else (if u < 120 then (if u < 119 then ⟨0,0,0,0,0,4,4⟩ else ⟨0,0,0,0,1,5,1⟩) else (if u < 121 then ⟨0,0,0,0,2,1,5⟩ else ⟨0,0,0,0,2,4,2⟩))) else (if u < 125 then (if u < 123 then ⟨0,0,0,0,3,1,4⟩ else (if u < 124 then ⟨0,0,0,0,3,3,2⟩ else ⟨0,0,0,0,4,2,1⟩)) else (if u < 127 then (if u < 126 then ⟨0,0,0,1,1,1,5⟩ else ⟨0,0,0,1,1,4,2⟩) else (if u < 128 then ⟨0,0,0,1,3,1,3⟩ else ⟨0,0,0,1,3,2,2⟩)))) else (if u < 136 then (if u < 132 then (if u < 130 then ⟨0,0,0,2,1,1,4⟩ else (if u < 131 then ⟨0,0,0,2,1,3,2⟩ else ⟨0,0,0,2,2,1,3⟩)) else (if u < 134 then (if u < 133 then ⟨0,0,0,2,2,2,2⟩ else ⟨0,0,0,2,3,1,1⟩) else (if u < 135 then ⟨0,0,0,3,1,2,1⟩ else ⟨0,0,1,1,1,1,4⟩))) else (if u < 140 then (if u < 138 then (if u < 137 then ⟨0,0,1,1,1,3,2⟩ else ⟨0,0,1,1,2,1,3⟩) else (if u < 139 then ⟨0,0,1,1,2,2,2⟩ else ⟨0,0,1,1,3,1,1⟩)) else (if u < 142 then (if u < 141 then ⟨0,0,1,2,2,1,1⟩ else ⟨0,0,2,1,1,2,1⟩) else (if u < 143 then ⟨0,1,1,1,1,2,1⟩ else ⟨0,0,0,1,4,1,1⟩))))) else (if u < 158 then (if u < 151 then (if u < 147 then (if u < 145 then ⟨0,0,0,3,2,1,1⟩ else (if u < 146 then ⟨0,0,1,2,1,1,3⟩ else ⟨0,0,1,2,1,2,2⟩)) else (if u < 149 then (if u < 148 then ⟨0,0,2,1,2,1,1⟩ else ⟨0,1,1,1,2,1,1⟩) else (if u < 150 then ⟨0,0,0,0,0,2,6⟩ else ⟨0,0,0,0,0,5,3⟩))) else (if u < 154 then (if u < 152 then ⟨0,0,0,0,1,1,6⟩ else (if u < 153 then ⟨0,0,0,0,1,5,2⟩ else ⟨0,0,0,0,2,3,4⟩)) else (if u < 156 then (if u < 155 then ⟨0,0,0,0,4,1,3⟩ else ⟨0,0,0,0,4,2,2⟩) else (if u < 157 then ⟨0,0,0,1,1,3,4⟩ else ⟨0,0,0,1,2,2,4⟩)))) else (if u < 165 then (if u < 161 then (if u < 159 then ⟨0,0,0,1,2,3,3⟩ else (if u < 160 then ⟨0,0,0,1,2,4,1⟩ else ⟨0,0,0,1,3,3,1⟩)) else (if u < 163 then (if u < 162 then ⟨0,0,0,2,2,3,1⟩ else ⟨0,0,0,2,3,1,2⟩) else (if u < 164 then ⟨0,0,0,3,1,1,3⟩ else ⟨0,0,0,3,1,2,2⟩))) else (if u < 169 then (if u < 167 then (if u < 166 then ⟨0,0,1,1,2,3,1⟩ else ⟨0,0,1,1,3,1,2⟩) else (if u < 168 then ⟨0,0,1,2,2,1,2⟩ else ⟨0,0,1,3,1,1,1⟩)) else (if u < 171 then (if u < 170 then ⟨0,0,2,1,1,1,3⟩ else ⟨0,0,2,1,1,2,2⟩) else (if u < 172 then ⟨0,0,2,2,1,1,1⟩ else ⟨0,1,1,1,1,1,3⟩)))))) else (if u < 202 then (if u < 187 then (if u < 180 then (if u < 176 then (if u < 174 then ⟨0,1,1,1,1,2,2⟩ else (if u < 175 then ⟨0,1,1,2,1,1,1⟩ else ⟨0,0,0,0,1,3,5⟩)) else (if u < 178 then (if u < 177 then ⟨0,0,0,0,1,4,4⟩ else ⟨0,0,0,0,2,2,5⟩) else (if u < 179 then ⟨0,0,0,0,2,4,3⟩ else ⟨0,0,0,0,3,2,4⟩))) else (if u < 183 then (if u < 181 then ⟨0,0,0,0,3,3,3⟩ else (if u < 182 then ⟨0,0,0,0,3,4,1⟩ else ⟨0,0,0,1,1,2,5⟩)) else (if u < 185 then (if u < 184 then ⟨0,0,0,1,1,4,3⟩ else ⟨0,0,0,1,3,2,3⟩) else (if u < 186 then ⟨0,0,0,1,4,1,2⟩ else ⟨0,0,0,2,1,2,4⟩)))) else (if u < 194 then (if u < 190 then (if u < 188 then ⟨0,0,0,2,1,3,3⟩ else (if u < 189 then ⟨0,0,0,2,1,4,1⟩ else ⟨0,0,0,2,2,2,3⟩)) else (if u < 192 then (if u < 191 then ⟨0,0,0,2,3,2,1⟩ else ⟨0,0,0,3,2,1,2⟩) else (if u < 193 then ⟨0,0,1,1,1,2,4⟩ else ⟨0,0,1,1,1,3,3⟩))) else (if u < 198 then (if u < 196 then (if u < 195 then ⟨0,0,1,1,1,4,1⟩ else ⟨0,0,1,1,2,2,3⟩) else (if u < 197 then ⟨0,0,1,1,3,2,1⟩ else ⟨0,0,1,2,1,3,1⟩)) else (if u < 200 then (if u < 199 then ⟨0,0,1,2,2,2,1⟩ else ⟨0,0,2,1,2,1,2⟩) else (if u < 201 then ⟨0,1,1,1,2,1,2⟩ else ⟨0,1,2,1,1,1,1⟩))))) else (if u < 216 then (if u < 209 then (if u < 205 then (if u < 203 then ⟨0,0,0,0,0,0,7⟩ else (if u < 204 then ⟨0,0,0,0,0,6,1⟩ else ⟨0,0,0,0,2,5,1⟩)) else (if u < 207 then (if u < 206 then ⟨0,0,0,0,4,3,1⟩ else ⟨0,0,0,0,5,1,1⟩) else (if u < 208 then ⟨0,0,0,1,1,5,1⟩ else ⟨0,0,0,1,2,1,5⟩))) else (if u < 212 then (if u < 210 then ⟨0,0,0,1,2,4,2⟩ else (if u < 211 then ⟨0,0,0,1,3,1,4⟩ else ⟨0,0,0,1,3,3,2⟩)) else (if u < 214 then (if u < 213 then ⟨0,0,0,1,4,2,1⟩ else ⟨0,0,0,2,2,1,4⟩) else (if u < 215 then ⟨0,0,0,2,2,3,2⟩ else ⟨0,0,0,3,1,3,1⟩)))) else (if u < 223 then (if u < 219 then (if u < 217 then ⟨0,0,0,3,2,2,1⟩ else (if u < 218 then ⟨0,0,0,4,1,1,1⟩ else ⟨0,0,1,1,2,1,4⟩)) else (if u < 221 then (if u < 220 then ⟨0,0,1,1,2,3,2⟩ else ⟨0,0,1,2,1,2,3⟩) else (if u < 222 then ⟨0,0,1,3,1,1,2⟩ else ⟨0,0,2,1,1,3,1⟩))) else (if u < 227 then (if u < 225 then (if u < 224 then ⟨0,0,2,1,2,2,1⟩ else ⟨0,0,2,2,1,1,2⟩) else (if u < 226 then ⟨0,0,3,1,1,1,1⟩ else ⟨0,1,1,1,1,3,1⟩)) else (if u < 229 then (if u < 228 then ⟨0,1,1,1,2,2,1⟩ else ⟨0,1,1,2,1,1,2⟩) else (if u < 230 then ⟨0,2,1,1,1,1,1⟩ else ⟨1,1,1,1,1,1,1⟩))))))))

private def stateDist (u : ℕ) : ℕ :=
  (if u < 115 then (if u < 57 then (if u < 28 then (if u < 14 then (if u < 7 then (if u < 3 then (if u < 1 then 0 else (if u < 2 then 2 else 2)) else (if u < 5 then (if u < 4 then 4 else 5) else (if u < 6 then 5 else 5))) else (if u < 10 then (if u < 8 then 7 else (if u < 9 then 7 else 7)) else (if u < 12 then (if u < 11 then 8 else 9) else (if u < 13 then 9 else 9)))) else (if u < 21 then (if u < 17 then (if u < 15 then 9 else (if u < 16 then 10 else 10)) else (if u < 19 then (if u < 18 then 10 else 11) else (if u < 20 then 11 else 11))) else (if u < 24 then (if u < 22 then 11 else (if u < 23 then 12 else 12)) else (if u < 26 then (if u < 25 then 12 else 13) else (if u < 27 then 13 else 14))))) else (if u < 42 then (if u < 35 then (if u < 31 then (if u < 29 then 14 else (if u < 30 then 14 else 14)) else (if u < 33 then (if u < 32 then 14 else 14) else (if u < 34 then 14 else 14))) else (if u < 38 then (if u < 36 then 14 else (if u < 37 then 14 else 14)) else (if u < 40 then (if u < 39 then 14 else 14) else (if u < 41 then 15 else 16)))) else (if u < 49 then (if u < 45 then (if u < 43 then 16 else (if u < 44 then 16 else 16)) else (if u < 47 then (if u < 46 then 16 else 16) else (if u < 48 then 16 else 16))) else (if u < 53 then (if u < 51 then (if u < 50 then 17 else 17) else (if u < 52 then 17 else 17)) else (if u < 55 then (if u < 54 then 17 else 17) else (if u < 56 then 17 else 17)))))) else (if u < 86 then (if u < 71 then (if u < 64 then (if u < 60 then (if u < 58 then 18 else (if u < 59 then 18 else 18)) else (if u < 62 then (if u < 61 then 18 else 18) else (if u < 63 then 18 else 18))) else (if u < 67 then (if u < 65 then 18 else (if u < 66 then 18 else 18)) else (if u < 69 then (if u < 68 then 19 else 19) else (if u < 70 then 19 else 19)))) else (if u < 78 then (if u < 74 then (if u < 72 then 19 else (if u < 73 then 19 else 19)) else (if u < 76 then (if u < 75 then 19 else 19) else (if u < 77 then 19 else 19))) else (if u < 82 then (if u < 80 then (if u < 79 then 20 else 20) else (if u < 81 then 20 else 20)) else (if u < 84 then (if u < 83 then 20 else 20) else (if u < 85 then 20 else 20))))) else (if u < 100 then (if u < 93 then (if u < 89 then (if u < 87 then 20 else (if u < 88 then 20 else 21)) else (if u < 91 then (if u < 90 then 21 else 21) else (if u < 92 then 21 else 21))) else (if u < 96 then (if u < 94 then 21 else (if u < 95 then 21 else 21)) else (if u < 98 then (if u < 97 then 21 else 21) else (if u < 99 then 21 else 21)))) else (if u < 107 then (if u < 103 then (if u < 101 then 21 else (if u < 102 then 21 else 21)) else (if u < 105 then (if u < 104 then 22 else 22) else (if u < 106 then 22 else 22))) else (if u < 111 then (if u < 109 then (if u < 108 then 22 else 22) else (if u < 110 then 22 else 22)) else (if u < 113 then (if u < 112 then 22 else 22) else (if u < 114 then 22 else 22))))))) else (if u < 173 then (if u < 144 then (if u < 129 then (if u < 122 then (if u < 118 then (if u < 116 then 22 else (if u < 117 then 22 else 23)) else (if u < 120 then (if u < 119 then 23 else 23) else (if u < 121 then 23 else 23))) else (if u < 125 then (if u < 123 then 23 else (if u < 124 then 23 else 23)) else (if u < 127 then (if u < 126 then 23 else 23) else (if u < 128 then 23 else 23)))) else (if u < 136 then (if u < 132 then (if u < 130 then 23 else (if u < 131 then 23 else 23)) else (if u < 134 then (if u < 133 then 23 else 23) else (if u < 135 then 23 else 23))) else (if u < 140 then (if u < 138 then (if u < 137 then 23 else 23) else (if u < 139 then 23 else 23)) else (if u < 142 then (if u < 141 then 23 else 23) else (if u < 143 then 23 else 24))))) else (if u < 158 then (if u < 151 then (if u < 147 then (if u < 145 then 24 else (if u < 146 then 24 else 24)) else (if u < 149 then (if u < 148 then 24 else 24) else (if u < 150 then 25 else 25))) else (if u < 154 then (if u < 152 then 25 else (if u < 153 then 25 else 25)) else (if u < 156 then (if u < 155 then 25 else 25) else (if u < 157 then 25 else 25)))) else (if u < 165 then (if u < 161 then (if u < 159 then 25 else (if u < 160 then 25 else 25)) else (if u < 163 then (if u < 162 then 25 else 25) else (if u < 164 then 25 else 25))) else (if u < 169 then (if u < 167 then (if u < 166 then 25 else 25) else (if u < 168 then 25 else 25)) else (if u < 171 then (if u < 170 then 25 else 25) else (if u < 172 then 25 else 25)))))) else (if u < 202 then (if u < 187 then (if u < 180 then (if u < 176 then (if u < 174 then 25 else (if u < 175 then 25 else 26)) else (if u < 178 then (if u < 177 then 26 else 26) else (if u < 179 then 26 else 26))) else (if u < 183 then (if u < 181 then 26 else (if u < 182 then 26 else 26)) else (if u < 185 then (if u < 184 then 26 else 26) else (if u < 186 then 26 else 26)))) else (if u < 194 then (if u < 190 then (if u < 188 then 26 else (if u < 189 then 26 else 26)) else (if u < 192 then (if u < 191 then 26 else 26) else (if u < 193 then 26 else 26))) else (if u < 198 then (if u < 196 then (if u < 195 then 26 else 26) else (if u < 197 then 26 else 26)) else (if u < 200 then (if u < 199 then 26 else 26) else (if u < 201 then 26 else 26))))) else (if u < 216 then (if u < 209 then (if u < 205 then (if u < 203 then 27 else (if u < 204 then 27 else 27)) else (if u < 207 then (if u < 206 then 27 else 27) else (if u < 208 then 27 else 27))) else (if u < 212 then (if u < 210 then 27 else (if u < 211 then 27 else 27)) else (if u < 214 then (if u < 213 then 27 else 27) else (if u < 215 then 27 else 27)))) else (if u < 223 then (if u < 219 then (if u < 217 then 27 else (if u < 218 then 27 else 27)) else (if u < 221 then (if u < 220 then 27 else 27) else (if u < 222 then 27 else 27))) else (if u < 227 then (if u < 225 then (if u < 224 then 27 else 27) else (if u < 226 then 27 else 27)) else (if u < 229 then (if u < 228 then 27 else 27) else (if u < 230 then 27 else 27))))))))

private def statePoly (u : ℕ) : List ℤ :=
  (if u < 115 then (if u < 57 then (if u < 28 then (if u < 14 then (if u < 7 then (if u < 3 then (if u < 1 then [1,0,2,-2,4,-2,-1,9,-17,33,-62,109,-151,166,-123,-50,517,-1457,3013,-5254,8038,-10693,11575,-7131,-9019,46100,-115871,231186] else (if u < 2 then [1,0,1,0,1,1,-2,5,-7,15,-22,26,-25,13,47,-160,341,-673,1142,-1538,1830,-1768,45,4603,-12935,27986] else [1,-1,2,0,-2,6,-9,19,-36,58,-71,69,-29,-92,378,-919,1753,-2828,4068,-5087,4658,-705,-9769,31728,-71208,131992])) else (if u < 5 then (if u < 4 then [1,-1,2,-1,1,1,-4,14,-27,46,-71,95,-89,39,114,-492,1154,-2118,3581,-5389,6546,-5922,1472,12081] else [1,0,1,-1,3,-2,2,1,-6,19,-36,65,-104,138,-142,102,88,-597,1503,-2920,5136,-7861,9983]) else (if u < 6 then [1,-1,1,0,2,-3,2,2,-4,12,-24,40,-70,104,-82,23,66,-403,1087,-1895,3141,-5086,6280] else [1,-2,3,-2,3,-7,10,2,-27,59,-117,238,-385,478,-480,289,401,-1930,4817,-9924,17398,-26039,34080]))) else (if u < 10 then (if u < 8 then [1,-1,2,-1,0,4,-9,19,-31,51,-76,90,-64,-19,240,-723,1506,-2606,4111,-5601,5942] else (if u < 9 then [1,-1,1,0,1,0,-2,5,-8,19,-28,34,-50,50,32,-159,339,-775,1436,-2029,2776] else [1,-2,3,-2,2,-3,2,12,-37,68,-115,196,-267,258,-125,-261,1162,-2758,5352,-9376,14142])) else (if u < 12 then (if u < 11 then [1,-2,3,-3,4,-3,-4,22,-46,79,-132,199,-239,226,-72,-455,1550,-3365,6346,-10533] else [1,0,1,-1,2,0,-1,5,-9,17,-27,45,-62,62,-22,-74,302,-754,1435]) else (if u < 13 then [1,-1,1,-1,2,1,-5,10,-19,35,-48,66,-84,57,54,-263,699,-1504,2602] else [1,-2,2,-1,3,-4,-2,11,-15,33,-73,114,-164,223,-170,-44,390,-1218,2912])))) else (if u < 21 then (if u < 17 then (if u < 15 then [1,-3,5,-5,5,-4,-7,40,-90,150,-237,371,-490,452,-101,-839,2911,-6596,12138] else (if u < 16 then [1,-1,1,0,1,-1,1,1,-5,15,-20,26,-50,67,-21,-51,161,-489] else [1,-2,3,-2,2,-4,6,4,-27,58,-105,193,-298,363,-336,89,609,-1961])) else (if u < 19 then (if u < 18 then [1,-2,3,-3,4,-4,0,14,-35,66,-120,199,-271,313,-242,-149,1030,-2594] else [1,-1,2,-1,0,3,-6,14,-26,47,-70,81,-62,1,181,-596,1275]) else (if u < 20 then [1,-1,1,-1,2,0,-2,6,-15,29,-40,59,-80,66,12,-173,534] else [1,-2,2,-1,3,-5,2,4,-8,26,-63,105,-163,230,-203,64,175]))) else (if u < 24 then (if u < 22 then [1,-3,5,-5,5,-5,-2,28,-72,130,-218,358,-499,516,-277,-454,2169] else (if u < 23 then [1,-2,3,-3,3,-2,0,8,-24,55,-108,179,-252,315,-278,-31] else [1,-2,2,-1,2,-3,3,-3,-1,22,-51,80,-130,184,-171,105])) else (if u < 26 then (if u < 25 then [1,-3,5,-5,4,-2,-4,22,-56,109,-191,311,-423,434,-246,-365] else [1,-2,3,-3,4,-4,-1,18,-43,77,-133,211,-270,276,-144]) else (if u < 27 then [1,-3,5,-6,7,-5,-5,26,-57,104,-182,299,-424,497,-384] else [1,0,1,-1,2,-1,1,2,-5,14,-28,51,-77,98]))))) else (if u < 42 then (if u < 35 then (if u < 31 then (if u < 29 then [1,-1,1,0,1,-1,0,4,-9,18,-24,34,-57,63] else (if u < 30 then [1,-1,1,-1,2,0,-3,9,-19,33,-46,67,-86,66] else [1,-1,1,-1,1,1,-1,3,-9,17,-23,32,-36,22])) else (if u < 33 then (if u < 32 then [1,-2,3,-2,2,-4,5,8,-35,68,-115,203,-300,327] else [1,-2,3,-3,3,-2,-1,12,-32,66,-120,188,-249,281]) else (if u < 34 then [1,-2,2,-1,3,-5,1,8,-15,33,-70,115,-171,226] else [1,-2,2,-1,2,-3,2,1,-8,29,-57,87,-137,185]))) else (if u < 38 then (if u < 36 then [1,-2,2,-2,4,-4,3,-3,-6,32,-62,109,-192,274] else (if u < 37 then [1,-3,5,-5,5,-5,-3,33,-84,148,-238,377,-511,501] else [1,-3,5,-5,4,-2,-5,27,-68,127,-210,326,-430,420])) else (if u < 40 then (if u < 39 then [1,-3,4,-3,4,-6,3,1,-1,21,-73,129,-200,309] else [1,-4,8,-10,10,-9,4,12,-46,113,-242,464,-755,1005]) else (if u < 41 then [1,-3,5,-6,7,-5,-6,31,-69,123,-206,324,-438] else [1,-1,2,-1,0,3,-7,17,-31,52,-74,87])))) else (if u < 49 then (if u < 45 then (if u < 43 then [1,-1,1,-1,1,1,-2,6,-13,21,-28,38] else (if u < 44 then [1,-2,2,-1,2,-4,4,2,-15,36,-60,97] else [1,-2,2,-2,4,-4,2,1,-13,40,-72,122])) else (if u < 47 then (if u < 46 then [1,-3,5,-5,4,-3,-2,25,-74,143,-230,350] else [1,-3,5,-6,7,-6,-3,29,-74,137,-229,360]) else (if u < 48 then [1,-3,4,-3,4,-6,2,6,-12,35,-87,146] else [1,-4,8,-10,10,-9,3,18,-63,143,-280,503]))) else (if u < 53 then (if u < 51 then (if u < 50 then [1,-2,3,-3,4,-4,-1,17,-39,69,-122] else [1,-2,3,-3,3,-2,-1,11,-28,58,-109]) else (if u < 52 then [1,-2,3,-3,3,-3,1,12,-38,77,-130] else [1,-2,2,-1,2,-3,2,0,-4,22,-50])) else (if u < 55 then (if u < 54 then [1,-2,2,-2,4,-5,4,2,-19,46,-79] else [1,-3,5,-5,4,-2,-5,26,-63,115,-192]) else (if u < 56 then [1,-3,4,-3,4,-7,5,5,-20,49,-98] else [1,-4,8,-10,10,-10,7,13,-67,165,-317])))))) else (if u < 86 then (if u < 71 then (if u < 64 then (if u < 60 then (if u < 58 then [1,-1,1,-1,2,0,-3,8,-16,29] else (if u < 59 then [1,-2,2,-1,3,-5,1,7,-11,26] else [1,-2,2,-1,2,-4,4,1,-11,29])) else (if u < 62 then (if u < 61 then [1,-3,5,-5,5,-5,-3,32,-79,136] else [1,-3,5,-5,4,-3,-2,24,-69,131]) else (if u < 63 then [1,-3,5,-6,7,-5,-6,30,-64,111] else [1,-3,5,-6,7,-6,-3,28,-69,125]))) else (if u < 67 then (if u < 65 then [1,-3,5,-6,6,-3,-6,28,-69,133] else (if u < 66 then [1,-3,4,-3,3,-4,3,2,-17,52] else [1,-4,8,-10,9,-6,1,15,-62,158])) else (if u < 69 then (if u < 68 then [1,-1,1,0,1,-1,0,3,-6] else [1,-1,1,-1,1,1,-2,5,-10]) else (if u < 70 then [1,-2,3,-2,2,-4,5,7,-31] else [1,-2,3,-3,3,-3,1,11,-34])))) else (if u < 78 then (if u < 74 then (if u < 72 then [1,-2,2,-2,4,-4,2,0,-9] else (if u < 73 then [1,-2,2,-2,4,-5,4,1,-15] else [1,-3,4,-3,4,-6,2,5,-7])) else (if u < 76 then (if u < 75 then [1,-3,4,-3,4,-7,5,4,-15] else [1,-4,8,-10,10,-9,3,17,-57]) else (if u < 77 then [1,-4,8,-10,10,-10,7,12,-61] else [1,-4,8,-11,13,-12,2,26,-84]))) else (if u < 82 then (if u < 80 then (if u < 79 then [1,0,1,-1,2,-1,0,4] else [1,-1,1,-1,1,0,-1,7]) else (if u < 81 then [1,-2,2,-2,3,-3,3,2] else [1,-3,5,-6,7,-6,-4,31])) else (if u < 84 then (if u < 83 then [1,-3,5,-6,6,-3,-6,27] else [1,-3,4,-3,3,-4,3,1]) else (if u < 85 then [1,-3,4,-4,6,-7,3,7] else [1,-4,8,-10,9,-6,1,14]))))) else (if u < 100 then (if u < 93 then (if u < 89 then (if u < 87 then [1,-4,7,-7,7,-10,10,-1] else (if u < 88 then [1,-5,12,-18,20,-19,13,16] else [1,-2,3,-3,3,-2,-1])) else (if u < 91 then (if u < 90 then [1,-2,2,-1,2,-3,2] else [1,-2,2,-1,2,-4,4]) else (if u < 92 then [1,-2,2,-1,2,-4,3] else [1,-2,2,-2,4,-5,3]))) else (if u < 96 then (if u < 94 then [1,-3,5,-5,4,-2,-5] else (if u < 95 then [1,-3,5,-5,4,-3,-2] else [1,-3,5,-5,4,-3,-3])) else (if u < 98 then (if u < 97 then [1,-3,5,-6,7,-6,-3] else [1,-3,5,-6,6,-3,-7]) else (if u < 99 then [1,-3,4,-3,4,-7,4] else [1,-3,4,-3,3,-4,2])))) else (if u < 107 then (if u < 103 then (if u < 101 then [1,-4,8,-10,10,-10,6] else (if u < 102 then [1,-4,8,-10,9,-6,0] else [1,-4,8,-11,13,-12,2])) else (if u < 105 then (if u < 104 then [1,-1,2,-1,0,3] else [1,-1,1,-1,1,0]) else (if u < 106 then [1,-2,3,-3,4,-4] else [1,-2,3,-3,3,-3]))) else (if u < 111 then (if u < 109 then (if u < 108 then [1,-2,2,-2,4,-5] else [1,-2,2,-2,3,-3]) else (if u < 110 then [1,-3,5,-6,7,-5] else [1,-3,5,-6,7,-6])) else (if u < 113 then (if u < 112 then [1,-3,4,-3,4,-7] else [1,-3,4,-4,6,-7]) else (if u < 114 then [1,-4,8,-10,10,-10] else [1,-4,8,-11,13,-12]))))))) else (if u < 173 then (if u < 144 then (if u < 129 then (if u < 122 then (if u < 118 then (if u < 116 then [1,-4,7,-7,7,-10] else (if u < 117 then [1,-5,12,-18,20,-19] else [1,-1,1,-1,2])) else (if u < 120 then (if u < 119 then [1,-1,1,-1,1] else [1,-2,3,-3,3]) else (if u < 121 then [1,-2,2,-1,3] else [1,-2,2,-1,2]))) else (if u < 125 then (if u < 123 then [1,-2,2,-2,4] else (if u < 124 then [1,-2,2,-2,4] else [1,-2,2,-2,3])) else (if u < 127 then (if u < 126 then [1,-3,5,-5,5] else [1,-3,5,-5,4]) else (if u < 128 then [1,-3,5,-6,6] else [1,-3,5,-6,6])))) else (if u < 136 then (if u < 132 then (if u < 130 then [1,-3,4,-3,4] else (if u < 131 then [1,-3,4,-3,4] else [1,-3,4,-3,3])) else (if u < 134 then (if u < 133 then [1,-3,4,-3,3] else [1,-3,4,-3,3]) else (if u < 135 then [1,-3,4,-4,6] else [1,-4,8,-10,10]))) else (if u < 140 then (if u < 138 then (if u < 137 then [1,-4,8,-10,10] else [1,-4,8,-10,9]) else (if u < 139 then [1,-4,8,-10,9] else [1,-4,8,-10,9])) else (if u < 142 then (if u < 141 then [1,-4,8,-11,13] else [1,-4,7,-7,7]) else (if u < 143 then [1,-5,12,-18,20] else [1,-3,5,-6]))))) else (if u < 158 then (if u < 151 then (if u < 147 then (if u < 145 then [1,-3,4,-4] else (if u < 146 then [1,-4,8,-11] else [1,-4,8,-11])) else (if u < 149 then (if u < 148 then [1,-4,7,-7] else [1,-5,12,-18]) else (if u < 150 then [1,-1,1] else [1,-1,1]))) else (if u < 154 then (if u < 152 then [1,-2,3] else (if u < 153 then [1,-2,3] else [1,-2,2])) else (if u < 156 then (if u < 155 then [1,-2,2] else [1,-2,2]) else (if u < 157 then [1,-3,5] else [1,-3,5])))) else (if u < 165 then (if u < 161 then (if u < 159 then [1,-3,5] else (if u < 160 then [1,-3,5] else [1,-3,5])) else (if u < 163 then (if u < 162 then [1,-3,4] else [1,-3,4]) else (if u < 164 then [1,-3,4] else [1,-3,4]))) else (if u < 169 then (if u < 167 then (if u < 166 then [1,-4,8] else [1,-4,8]) else (if u < 168 then [1,-4,8] else [1,-4,8])) else (if u < 171 then (if u < 170 then [1,-4,7] else [1,-4,7]) else (if u < 172 then [1,-4,7] else [1,-5,12])))))) else (if u < 202 then (if u < 187 then (if u < 180 then (if u < 176 then (if u < 174 then [1,-5,12] else (if u < 175 then [1,-5,12] else [1,-2])) else (if u < 178 then (if u < 177 then [1,-2] else [1,-2]) else (if u < 179 then [1,-2] else [1,-2]))) else (if u < 183 then (if u < 181 then [1,-2] else (if u < 182 then [1,-2] else [1,-3])) else (if u < 185 then (if u < 184 then [1,-3] else [1,-3]) else (if u < 186 then [1,-3] else [1,-3])))) else (if u < 194 then (if u < 190 then (if u < 188 then [1,-3] else (if u < 189 then [1,-3] else [1,-3])) else (if u < 192 then (if u < 191 then [1,-3] else [1,-3]) else (if u < 193 then [1,-4] else [1,-4]))) else (if u < 198 then (if u < 196 then (if u < 195 then [1,-4] else [1,-4]) else (if u < 197 then [1,-4] else [1,-4])) else (if u < 200 then (if u < 199 then [1,-4] else [1,-4]) else (if u < 201 then [1,-5] else [1,-5]))))) else (if u < 216 then (if u < 209 then (if u < 205 then (if u < 203 then [1] else (if u < 204 then [1] else [1])) else (if u < 207 then (if u < 206 then [1] else [1]) else (if u < 208 then [1] else [1]))) else (if u < 212 then (if u < 210 then [1] else (if u < 211 then [1] else [1])) else (if u < 214 then (if u < 213 then [1] else [1]) else (if u < 215 then [1] else [1])))) else (if u < 223 then (if u < 219 then (if u < 217 then [1] else (if u < 218 then [1] else [1])) else (if u < 221 then (if u < 220 then [1] else [1]) else (if u < 222 then [1] else [1]))) else (if u < 227 then (if u < 225 then (if u < 224 then [1] else [1]) else (if u < 226 then [1] else [1])) else (if u < 229 then (if u < 228 then [1] else [1]) else (if u < 230 then [1] else [1]))))))))

private def stateEdges (u : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if u < 115 then (if u < 57 then (if u < 28 then (if u < 14 then (if u < 7 then (if u < 3 then (if u < 1 then [(0,5,2),(0,6,1)] else (if u < 2 then [(0,5,3),(0,6,4)] else [(0,4,6),(0,5,5),(0,6,3),(1,5,2),(1,6,1)])) else (if u < 5 then (if u < 4 then [(0,4,9),(0,5,8),(0,6,7),(1,5,2),(1,6,1)] else [(0,5,7),(0,6,11)]) else (if u < 6 then [(0,4,10),(0,5,12),(0,6,8),(1,5,3),(1,6,4)] else [(0,3,14),(0,4,13),(0,5,10),(0,6,9),(1,4,6),(1,5,5),(1,6,3),(2,5,2),(2,6,1)]))) else (if u < 10 then (if u < 8 then [(0,4,16),(0,5,15),(0,6,18),(1,5,2),(1,6,1)] else (if u < 9 then [(0,4,17),(0,5,19),(0,6,15),(1,5,3),(1,6,4)] else [(0,3,21),(0,4,20),(0,5,17),(0,6,16),(1,4,6),(1,5,5),(1,6,3),(2,5,2),(2,6,1)])) else (if u < 12 then (if u < 11 then [(0,3,24),(0,4,23),(0,5,22),(0,6,17),(1,4,9),(1,5,8),(1,6,7),(2,5,2),(2,6,1)] else [(0,5,18),(0,6,27)]) else (if u < 13 then [(0,4,22),(0,5,30),(0,6,19),(1,5,7),(1,6,11)] else [(0,3,26),(0,4,35),(0,5,23),(0,6,20),(1,4,10),(1,5,12),(1,6,8),(2,5,3),(2,6,4)])))) else (if u < 21 then (if u < 17 then (if u < 15 then [(0,2,39),(0,3,38),(0,4,26),(0,5,24),(0,6,21),(1,3,14),(1,4,13),(1,5,10),(1,6,9),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else (if u < 16 then [(0,4,25),(0,5,29),(0,6,28),(1,5,3),(1,6,4)] else [(0,3,36),(0,4,33),(0,5,25),(0,6,31),(1,4,6),(1,5,5),(1,6,3),(2,5,2),(2,6,1)])) else (if u < 19 then (if u < 18 then [(0,3,37),(0,4,34),(0,5,32),(0,6,25),(1,4,9),(1,5,8),(1,6,7),(2,5,2),(2,6,1)] else [(0,4,31),(0,5,28),(0,6,41),(1,5,2),(1,6,1)]) else (if u < 20 then [(0,4,32),(0,5,42),(0,6,29),(1,5,7),(1,6,11)] else [(0,3,40),(0,4,44),(0,5,34),(0,6,33),(1,4,10),(1,5,12),(1,6,8),(2,5,3),(2,6,4)]))) else (if u < 24 then (if u < 22 then [(0,2,48),(0,3,47),(0,4,40),(0,5,37),(0,6,36),(1,3,14),(1,4,13),(1,5,10),(1,6,9),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else (if u < 23 then [(0,3,45),(0,4,43),(0,5,51),(0,6,32),(1,4,16),(1,5,15),(1,6,18),(2,5,2),(2,6,1)] else [(0,3,46),(0,4,53),(0,5,43),(0,6,34),(1,4,17),(1,5,19),(1,6,15),(2,5,3),(2,6,4)])) else (if u < 26 then (if u < 25 then [(0,2,56),(0,3,55),(0,4,46),(0,5,45),(0,6,37),(1,3,21),(1,4,20),(1,5,17),(1,6,16),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(0,3,54),(0,4,52),(0,5,50),(0,6,49),(1,4,9),(1,5,8),(1,6,7),(2,5,2),(2,6,1)]) else (if u < 27 then [(0,2,66),(0,3,65),(0,4,64),(0,5,46),(0,6,40),(1,3,24),(1,4,23),(1,5,22),(1,6,17),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)] else [(0,5,41),(0,6,78)]))))) else (if u < 42 then (if u < 35 then (if u < 31 then (if u < 29 then [(0,4,49),(0,5,57),(0,6,67),(1,5,3),(1,6,4)] else (if u < 30 then [(0,4,50),(0,5,68),(0,6,57),(1,5,7),(1,6,11)] else [(0,4,51),(0,5,79),(0,6,42),(1,5,18),(1,6,27)])) else (if u < 33 then (if u < 32 then [(0,3,60),(0,4,58),(0,5,49),(0,6,69),(1,4,6),(1,5,5),(1,6,3),(2,5,2),(2,6,1)] else [(0,3,61),(0,4,59),(0,5,70),(0,6,50),(1,4,16),(1,5,15),(1,6,18),(2,5,2),(2,6,1)]) else (if u < 34 then [(0,3,62),(0,4,71),(0,5,52),(0,6,58),(1,4,10),(1,5,12),(1,6,8),(2,5,3),(2,6,4)] else [(0,3,63),(0,4,72),(0,5,59),(0,6,52),(1,4,17),(1,5,19),(1,6,15),(2,5,3),(2,6,4)]))) else (if u < 38 then (if u < 36 then [(0,3,64),(0,4,80),(0,5,53),(0,6,44),(1,4,22),(1,5,30),(1,6,19),(2,5,7),(2,6,11)] else (if u < 37 then [(0,2,75),(0,3,73),(0,4,62),(0,5,54),(0,6,60),(1,3,14),(1,4,13),(1,5,10),(1,6,9),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(0,2,76),(0,3,74),(0,4,63),(0,5,61),(0,6,54),(1,3,21),(1,4,20),(1,5,17),(1,6,16),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)])) else (if u < 40 then (if u < 39 then [(0,2,77),(0,3,84),(0,4,65),(0,5,55),(0,6,47),(1,3,26),(1,4,35),(1,5,23),(1,6,20),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,1,87),(0,2,86),(0,3,77),(0,4,66),(0,5,56),(0,6,48),(1,2,39),(1,3,38),(1,4,26),(1,5,24),(1,6,21),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]) else (if u < 41 then [(0,2,85),(0,3,83),(0,4,82),(0,5,63),(0,6,62),(1,3,24),(1,4,23),(1,5,22),(1,6,17),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)] else [(0,4,69),(0,5,67),(0,6,103),(1,5,2),(1,6,1)])))) else (if u < 49 then (if u < 45 then (if u < 43 then [(0,4,70),(0,5,104),(0,6,68),(1,5,18),(1,6,27)] else (if u < 44 then [(0,3,81),(0,4,92),(0,5,91),(0,6,59),(1,4,25),(1,5,29),(1,6,28),(2,5,3),(2,6,4)] else [(0,3,82),(0,4,108),(0,5,72),(0,6,71),(1,4,22),(1,5,30),(1,6,19),(2,5,7),(2,6,11)])) else (if u < 47 then (if u < 46 then [(0,2,100),(0,3,98),(0,4,81),(0,5,95),(0,6,61),(1,3,36),(1,4,33),(1,5,25),(1,6,31),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(0,2,101),(0,3,99),(0,4,97),(0,5,81),(0,6,63),(1,3,37),(1,4,34),(1,5,32),(1,6,25),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)]) else (if u < 48 then [(0,2,102),(0,3,112),(0,4,83),(0,5,74),(0,6,73),(1,3,26),(1,4,35),(1,5,23),(1,6,20),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,1,116),(0,2,115),(0,3,102),(0,4,85),(0,5,76),(0,6,75),(1,2,39),(1,3,38),(1,4,26),(1,5,24),(1,6,21),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]))) else (if u < 53 then (if u < 51 then (if u < 50 then [(0,3,93),(0,4,89),(0,5,88),(0,6,105),(1,4,9),(1,5,8),(1,6,7),(2,5,2),(2,6,1)] else [(0,3,94),(0,4,90),(0,5,106),(0,6,88),(1,4,16),(1,5,15),(1,6,18),(2,5,2),(2,6,1)]) else (if u < 52 then [(0,3,95),(0,4,91),(0,5,119),(0,6,70),(1,4,31),(1,5,28),(1,6,41),(2,5,2),(2,6,1)] else [(0,3,96),(0,4,107),(0,5,90),(0,6,89),(1,4,17),(1,5,19),(1,6,15),(2,5,3),(2,6,4)])) else (if u < 55 then (if u < 54 then [(0,3,97),(0,4,124),(0,5,92),(0,6,72),(1,4,32),(1,5,42),(1,6,29),(2,5,7),(2,6,11)] else [(0,2,113),(0,3,111),(0,4,96),(0,5,94),(0,6,93),(1,3,21),(1,4,20),(1,5,17),(1,6,16),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)]) else (if u < 56 then [(0,2,114),(0,3,134),(0,4,99),(0,5,98),(0,6,74),(1,3,40),(1,4,44),(1,5,34),(1,6,33),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,1,142),(0,2,141),(0,3,114),(0,4,101),(0,5,100),(0,6,76),(1,2,48),(1,3,47),(1,4,40),(1,5,37),(1,6,36),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)])))))) else (if u < 86 then (if u < 71 then (if u < 64 then (if u < 60 then (if u < 58 then [(0,4,88),(0,5,118),(0,6,117),(1,5,7),(1,6,11)] else (if u < 59 then [(0,3,109),(0,4,122),(0,5,89),(0,6,120),(1,4,10),(1,5,12),(1,6,8),(2,5,3),(2,6,4)] else [(0,3,110),(0,4,123),(0,5,121),(0,6,90),(1,4,25),(1,5,29),(1,6,28),(2,5,3),(2,6,4)])) else (if u < 62 then (if u < 61 then [(0,2,135),(0,3,129),(0,4,109),(0,5,93),(0,6,125),(1,3,14),(1,4,13),(1,5,10),(1,6,9),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(0,2,136),(0,3,130),(0,4,110),(0,5,126),(0,6,94),(1,3,36),(1,4,33),(1,5,25),(1,6,31),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)]) else (if u < 63 then [(0,2,137),(0,3,131),(0,4,127),(0,5,96),(0,6,109),(1,3,24),(1,4,23),(1,5,22),(1,6,17),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)] else [(0,2,138),(0,3,132),(0,4,128),(0,5,110),(0,6,96),(1,3,37),(1,4,34),(1,5,32),(1,6,25),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)]))) else (if u < 67 then (if u < 65 then [(0,2,139),(0,3,133),(0,4,143),(0,5,97),(0,6,82),(1,3,45),(1,4,43),(1,5,51),(1,6,32),(2,4,16),(2,5,15),(2,6,18),(3,5,2),(3,6,1)] else (if u < 66 then [(0,2,140),(0,3,144),(0,4,133),(0,5,99),(0,6,83),(1,3,46),(1,4,53),(1,5,43),(1,6,34),(2,4,17),(2,5,19),(2,6,15),(3,5,3),(3,6,4)] else [(0,1,148),(0,2,147),(0,3,140),(0,4,139),(0,5,101),(0,6,85),(1,2,56),(1,3,55),(1,4,46),(1,5,45),(1,6,37),(2,3,21),(2,4,20),(2,5,17),(2,6,16),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)])) else (if u < 69 then (if u < 68 then [(0,4,105),(0,5,117),(0,6,149),(1,5,3),(1,6,4)] else [(0,4,106),(0,5,150),(0,6,118),(1,5,18),(1,6,27)]) else (if u < 70 then [(0,3,125),(0,4,120),(0,5,105),(0,6,151),(1,4,6),(1,5,5),(1,6,3),(2,5,2),(2,6,1)] else [(0,3,126),(0,4,121),(0,5,152),(0,6,106),(1,4,31),(1,5,28),(1,6,41),(2,5,2),(2,6,1)])))) else (if u < 78 then (if u < 74 then (if u < 72 then [(0,3,127),(0,4,154),(0,5,107),(0,6,122),(1,4,22),(1,5,30),(1,6,19),(2,5,7),(2,6,11)] else (if u < 73 then [(0,3,128),(0,4,155),(0,5,123),(0,6,107),(1,4,32),(1,5,42),(1,6,29),(2,5,7),(2,6,11)] else [(0,2,145),(0,3,163),(0,4,131),(0,5,111),(0,6,129),(1,3,26),(1,4,35),(1,5,23),(1,6,20),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)])) else (if u < 76 then (if u < 75 then [(0,2,146),(0,3,164),(0,4,132),(0,5,130),(0,6,111),(1,3,40),(1,4,44),(1,5,34),(1,6,33),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,1,172),(0,2,169),(0,3,145),(0,4,137),(0,5,113),(0,6,135),(1,2,39),(1,3,38),(1,4,26),(1,5,24),(1,6,21),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]) else (if u < 77 then [(0,1,173),(0,2,170),(0,3,146),(0,4,138),(0,5,136),(0,6,113),(1,2,48),(1,3,47),(1,4,40),(1,5,37),(1,6,36),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else [(0,1,174),(0,2,171),(0,3,168),(0,4,140),(0,5,114),(0,6,102),(1,2,66),(1,3,65),(1,4,64),(1,5,46),(1,6,40),(2,3,24),(2,4,23),(2,5,22),(2,6,17),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)]))) else (if u < 82 then (if u < 80 then (if u < 79 then [(0,5,103),(0,6,202)] else [(0,4,119),(0,5,203),(0,6,104),(1,5,41),(1,6,78)]) else (if u < 81 then [(0,3,143),(0,4,206),(0,5,124),(0,6,108),(1,4,51),(1,5,79),(1,6,42),(2,5,18),(2,6,27)] else [(0,2,165),(0,3,161),(0,4,160),(1,3,54),(1,4,52),(1,5,50),(1,6,49),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)])) else (if u < 84 then (if u < 83 then [(0,2,166),(0,3,162),(0,4,185),(0,5,128),(1,3,45),(1,4,43),(1,5,51),(1,6,32),(2,4,16),(2,5,15),(2,6,18),(3,5,2),(3,6,1)] else [(0,2,167),(0,3,191),(0,4,162),(0,5,132),(1,3,46),(1,4,53),(1,5,43),(1,6,34),(2,4,17),(2,5,19),(2,6,15),(3,5,3),(3,6,4)]) else (if u < 85 then [(0,2,168),(0,3,217),(0,4,144),(0,5,134),(0,6,112),(1,3,64),(1,4,80),(1,5,53),(1,6,44),(2,4,22),(2,5,30),(2,6,19),(3,5,7),(3,6,11)] else [(0,1,200),(0,2,199),(0,3,167),(0,4,166),(0,5,138),(1,2,56),(1,3,55),(1,4,46),(1,5,45),(1,6,37),(2,3,21),(2,4,20),(2,5,17),(2,6,16),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]))))) else (if u < 100 then (if u < 93 then (if u < 89 then (if u < 87 then [(0,1,201),(0,2,225),(0,3,171),(0,4,147),(0,5,141),(0,6,115),(1,2,77),(1,3,84),(1,4,65),(1,5,55),(1,6,47),(2,3,26),(2,4,35),(2,5,23),(2,6,20),(3,4,10),(3,5,12),(3,6,8),(4,5,3),(4,6,4)] else (if u < 88 then [(0,0,230),(0,1,229),(0,2,201),(0,3,174),(0,4,148),(0,5,142),(0,6,116),(1,1,87),(1,2,86),(1,3,77),(1,4,66),(1,5,56),(1,6,48),(2,2,39),(2,3,38),(2,4,26),(2,5,24),(2,6,21),(3,3,14),(3,4,13),(3,5,10),(3,6,9),(4,4,6),(4,5,5),(4,6,3),(5,5,2),(5,6,1)] else [(0,3,156),(0,4,153),(0,5,176),(1,4,16),(1,5,15),(1,6,18),(2,5,2),(2,6,1)])) else (if u < 91 then (if u < 90 then [(0,3,157),(0,4,179),(0,5,153),(1,4,17),(1,5,19),(1,6,15),(2,5,3),(2,6,4)] else [(0,3,158),(0,4,180),(1,4,25),(1,5,29),(1,6,28),(2,5,3),(2,6,4)]) else (if u < 92 then [(0,3,159),(0,4,181),(1,4,49),(1,5,57),(1,6,67),(2,5,3),(2,6,4)] else [(0,3,160),(0,4,205),(1,4,50),(1,5,68),(1,6,57),(2,5,7),(2,6,11)]))) else (if u < 96 then (if u < 94 then [(0,2,192),(0,3,186),(0,4,157),(0,5,156),(1,3,21),(1,4,20),(1,5,17),(1,6,16),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else (if u < 95 then [(0,2,193),(0,3,187),(0,4,158),(1,3,36),(1,4,33),(1,5,25),(1,6,31),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(0,2,194),(0,3,188),(0,4,159),(1,3,60),(1,4,58),(1,5,49),(1,6,69),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)])) else (if u < 98 then (if u < 97 then [(0,2,195),(0,3,189),(0,4,184),(1,3,37),(1,4,34),(1,5,32),(1,6,25),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)] else [(0,2,196),(0,3,190),(1,3,61),(1,4,59),(1,5,70),(1,6,50),(2,4,16),(2,5,15),(2,6,18),(3,5,2),(3,6,1)]) else (if u < 99 then [(0,2,197),(0,3,215),(0,4,161),(1,3,62),(1,4,71),(1,5,52),(1,6,58),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,2,198),(0,3,216),(1,3,63),(1,4,72),(1,5,59),(1,6,52),(2,4,17),(2,5,19),(2,6,15),(3,5,3),(3,6,4)])))) else (if u < 107 then (if u < 103 then (if u < 101 then [(0,1,226),(0,2,222),(0,3,197),(0,4,165),(1,2,75),(1,3,73),(1,4,62),(1,5,54),(1,6,60),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else (if u < 102 then [(0,1,227),(0,2,223),(0,3,198),(1,2,76),(1,3,74),(1,4,63),(1,5,61),(1,6,54),(2,3,21),(2,4,20),(2,5,17),(2,6,16),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else [(0,1,228),(0,2,224),(1,2,66),(1,3,65),(1,4,64),(1,5,46),(1,6,40),(2,3,24),(2,4,23),(2,5,22),(2,6,17),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)])) else (if u < 105 then (if u < 104 then [(0,4,151),(0,5,149),(1,5,2),(1,6,1)] else [(0,4,152),(1,5,41),(1,6,78)]) else (if u < 106 then [(0,3,182),(0,4,177),(0,5,175),(1,4,9),(1,5,8),(1,6,7),(2,5,2),(2,6,1)] else [(0,3,183),(0,4,178),(1,4,31),(1,5,28),(1,6,41),(2,5,2),(2,6,1)]))) else (if u < 111 then (if u < 109 then (if u < 108 then [(0,3,184),(1,4,32),(1,5,42),(1,6,29),(2,5,7),(2,6,11)] else [(0,3,185),(1,4,51),(1,6,42),(2,5,18),(2,6,27)]) else (if u < 110 then [(0,2,218),(0,3,213),(1,3,24),(1,4,23),(1,5,22),(1,6,17),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)] else [(0,2,219),(0,3,214),(1,3,54),(1,4,52),(1,5,50),(1,6,49),(2,4,9),(2,5,8),(2,6,7),(3,5,2),(3,6,1)])) else (if u < 113 then (if u < 112 then [(0,2,220),(1,3,40),(1,4,44),(1,5,34),(1,6,33),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(0,2,221),(1,3,64),(1,6,44),(2,4,22),(2,5,30),(2,6,19),(3,5,7),(3,6,11)]) else (if u < 114 then [(1,2,48),(1,3,47),(1,4,40),(1,5,37),(1,6,36),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else [(1,2,85),(1,3,83),(1,6,62),(2,3,24),(2,4,23),(2,5,22),(2,6,17),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)]))))))) else (if u < 173 then (if u < 144 then (if u < 129 then (if u < 122 then (if u < 118 then (if u < 116 then [(1,2,77),(1,6,47),(2,3,26),(2,4,35),(2,5,23),(2,6,20),(3,4,10),(3,5,12),(3,6,8),(4,5,3),(4,6,4)] else (if u < 117 then [(1,6,48),(2,2,39),(2,3,38),(2,4,26),(2,5,24),(2,6,21),(3,3,14),(3,4,13),(3,5,10),(3,6,9),(4,4,6),(4,5,5),(4,6,3),(5,5,2),(5,6,1)] else [(0,4,175),(1,5,7),(1,6,11)])) else (if u < 120 then (if u < 119 then [(0,4,176),(1,5,18),(1,6,27)] else [(0,3,207),(0,4,204),(1,4,69),(1,5,67),(1,6,103),(2,5,2),(2,6,1)]) else (if u < 121 then [(0,3,208),(1,4,10),(1,5,12),(1,6,8),(2,5,3),(2,6,4)] else [(0,3,209),(1,4,49),(1,5,57),(1,6,67),(2,5,3),(2,6,4)]))) else (if u < 125 then (if u < 123 then [(0,3,210),(1,4,22),(1,6,19),(2,5,7),(2,6,11)] else (if u < 124 then [(0,3,211),(1,4,50),(1,6,57),(2,5,7),(2,6,11)] else [(0,3,212),(1,4,70),(1,6,68),(2,5,18),(2,6,27)])) else (if u < 127 then (if u < 126 then [(1,3,14),(1,4,13),(1,5,10),(1,6,9),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)] else [(1,3,60),(1,4,58),(1,5,49),(1,6,69),(2,4,6),(2,5,5),(2,6,3),(3,5,2),(3,6,1)]) else (if u < 128 then [(1,3,45),(1,4,43),(1,6,32),(2,4,16),(2,5,15),(2,6,18),(3,5,2),(3,6,1)] else [(1,3,61),(1,4,59),(1,6,50),(2,4,16),(2,5,15),(2,6,18),(3,5,2),(3,6,1)])))) else (if u < 136 then (if u < 132 then (if u < 130 then [(1,3,26),(1,6,20),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else (if u < 131 then [(1,3,62),(1,6,58),(2,4,10),(2,5,12),(2,6,8),(3,5,3),(3,6,4)] else [(1,3,46),(1,6,34),(2,4,17),(2,5,19),(2,6,15),(3,5,3),(3,6,4)])) else (if u < 134 then (if u < 133 then [(1,3,63),(1,6,52),(2,4,17),(2,5,19),(2,6,15),(3,5,3),(3,6,4)] else [(1,3,81),(1,6,59),(2,4,25),(2,5,29),(2,6,28),(3,5,3),(3,6,4)]) else (if u < 135 then [(1,3,82),(1,6,71),(2,4,22),(2,6,19),(3,5,7),(3,6,11)] else [(1,6,21),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]))) else (if u < 140 then (if u < 138 then (if u < 137 then [(1,6,60),(2,3,14),(2,4,13),(2,5,10),(2,6,9),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else [(1,6,37),(2,3,21),(2,4,20),(2,5,17),(2,6,16),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)]) else (if u < 139 then [(1,6,54),(2,3,21),(2,4,20),(2,5,17),(2,6,16),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)] else [(1,6,61),(2,3,36),(2,4,33),(2,5,25),(2,6,31),(3,4,6),(3,5,5),(3,6,3),(4,5,2),(4,6,1)])) else (if u < 142 then (if u < 141 then [(1,6,63),(2,3,37),(2,4,34),(2,6,25),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)] else [(1,6,73),(2,3,26),(2,6,20),(3,4,10),(3,5,12),(3,6,8),(4,5,3),(4,6,4)]) else (if u < 143 then [(1,6,75),(2,6,21),(3,3,14),(3,4,13),(3,5,10),(3,6,9),(4,4,6),(4,5,5),(4,6,3),(5,5,2),(5,6,1)] else [(1,6,70),(2,4,31),(2,5,28),(2,6,41),(3,5,2),(3,6,1)]))))) else (if u < 158 then (if u < 151 then (if u < 147 then (if u < 145 then [(1,6,72),(2,4,32),(2,6,29),(3,5,7),(3,6,11)] else (if u < 146 then [(1,6,40),(2,6,17),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)] else [(1,6,62),(2,6,17),(3,4,9),(3,5,8),(3,6,7),(4,5,2),(4,6,1)])) else (if u < 149 then (if u < 148 then [(1,6,74),(2,6,33),(3,4,10),(3,6,8),(4,5,3),(4,6,4)] else [(1,6,76),(2,6,36),(3,6,9),(4,4,6),(4,5,5),(4,6,3),(5,5,2),(5,6,1)]) else (if u < 150 then [(1,5,3),(1,6,4)] else [(1,5,41),(1,6,78)]))) else (if u < 154 then (if u < 152 then [(1,6,3),(2,5,2),(2,6,1)] else (if u < 153 then [(1,6,103),(2,5,2),(2,6,1)] else [(1,6,28),(2,5,3),(2,6,4)])) else (if u < 156 then (if u < 155 then [(1,6,42),(2,5,18),(2,6,27)] else [(1,6,68),(2,5,18),(2,6,27)]) else (if u < 157 then [(1,6,31),(2,6,3),(3,5,2),(3,6,1)] else [(1,6,25),(2,6,7),(3,5,2),(3,6,1)])))) else (if u < 165 then (if u < 161 then (if u < 159 then [(1,6,49),(2,6,7),(3,5,2),(3,6,1)] else (if u < 160 then [(1,6,105),(2,6,7),(3,5,2),(3,6,1)] else [(1,6,88),(2,6,18),(3,5,2),(3,6,1)])) else (if u < 163 then (if u < 162 then [(1,6,89),(2,6,15),(3,5,3),(3,6,4)] else [(1,6,59),(2,6,28),(3,5,3),(3,6,4)]) else (if u < 164 then [(1,6,44),(2,6,19),(3,5,7),(3,6,11)] else [(1,6,71),(2,6,19),(3,5,7),(3,6,11)]))) else (if u < 169 then (if u < 167 then (if u < 166 then [(1,6,93),(2,6,16),(3,6,3),(4,5,2),(4,6,1)] else [(1,6,61),(2,6,31),(3,6,3),(4,5,2),(4,6,1)]) else (if u < 168 then [(1,6,63),(2,6,25),(3,6,7),(4,5,2),(4,6,1)] else [(1,6,82),(2,6,32),(3,6,18),(4,5,2),(4,6,1)])) else (if u < 171 then (if u < 170 then [(1,6,47),(2,6,20),(3,6,8),(4,5,3),(4,6,4)] else [(1,6,73),(2,6,20),(3,6,8),(4,5,3),(4,6,4)]) else (if u < 172 then [(1,6,83),(2,6,34),(3,6,15),(4,5,3),(4,6,4)] else [(1,6,48),(2,6,21),(3,6,9),(4,6,3),(5,5,2),(5,6,1)])))))) else (if u < 202 then (if u < 187 then (if u < 180 then (if u < 176 then (if u < 174 then [(1,6,75),(2,6,21),(3,6,9),(4,6,3),(5,5,2),(5,6,1)] else (if u < 175 then [(1,6,85),(2,6,37),(3,6,16),(4,6,3),(5,5,2),(5,6,1)] else [(1,6,18),(2,6,1)])) else (if u < 178 then (if u < 177 then [(1,6,41),(2,6,1)] else [(1,6,15),(2,6,4)]) else (if u < 179 then [(1,6,67),(2,6,4)] else [(1,6,29),(2,6,11)]))) else (if u < 183 then (if u < 181 then [(1,6,57),(2,6,11)] else (if u < 182 then [(1,6,117),(2,6,11)] else [(1,6,16),(2,6,3),(3,6,1)])) else (if u < 185 then (if u < 184 then [(1,6,69),(2,6,3),(3,6,1)] else [(1,6,50),(2,6,18),(3,6,1)]) else (if u < 186 then [(1,6,70),(2,6,41),(3,6,1)] else [(1,6,33),(2,6,8),(3,6,4)])))) else (if u < 194 then (if u < 190 then (if u < 188 then [(1,6,58),(2,6,8),(3,6,4)] else (if u < 189 then [(1,6,120),(2,6,8),(3,6,4)] else [(1,6,52),(2,6,15),(3,6,4)])) else (if u < 192 then (if u < 191 then [(1,6,90),(2,6,28),(3,6,4)] else [(1,6,72),(2,6,29),(3,6,11)]) else (if u < 193 then [(1,6,36),(2,6,9),(3,6,3),(4,6,1)] else [(1,6,60),(2,6,9),(3,6,3),(4,6,1)]))) else (if u < 198 then (if u < 196 then (if u < 195 then [(1,6,125),(2,6,9),(3,6,3),(4,6,1)] else [(1,6,54),(2,6,16),(3,6,3),(4,6,1)]) else (if u < 197 then [(1,6,94),(2,6,31),(3,6,3),(4,6,1)] else [(1,6,109),(2,6,17),(3,6,7),(4,6,1)])) else (if u < 200 then (if u < 199 then [(1,6,96),(2,6,25),(3,6,7),(4,6,1)] else [(1,6,74),(2,6,33),(3,6,8),(4,6,4)]) else (if u < 201 then [(1,6,76),(2,6,36),(3,6,9),(4,6,3),(5,6,1)] else [(1,6,102),(2,6,40),(3,6,17),(4,6,7),(5,6,1)]))))) else (if u < 216 then (if u < 209 then (if u < 205 then (if u < 203 then [] else (if u < 204 then [] else [])) else (if u < 207 then (if u < 206 then [] else []) else (if u < 208 then [] else []))) else (if u < 212 then (if u < 210 then [] else (if u < 211 then [] else [])) else (if u < 214 then (if u < 213 then [] else []) else (if u < 215 then [] else [])))) else (if u < 223 then (if u < 219 then (if u < 217 then [] else (if u < 218 then [] else [])) else (if u < 221 then (if u < 220 then [] else []) else (if u < 222 then [] else []))) else (if u < 227 then (if u < 225 then (if u < 224 then [] else []) else (if u < 226 then [] else [])) else (if u < 229 then (if u < 228 then [] else []) else (if u < 230 then [] else []))))))))

private def bCert : List ℤ :=
  [1,-1,1,-3,7,-15,29,-54,102,-197,375,-687,1226,-2182,3885,-6828,11767,-19971,33519,-55525,90293,-143350,221149,-329472,467362,-611441,683794,-487644,-425932]

private def listGetInt (l : List ℤ) (k : ℕ) : ℤ :=
  match l, k with
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, k + 1 => listGetInt t k

private def findTarget (u j i : ℕ) : Option ℕ :=
  (stateEdges u).find? (fun e => e.1 == j && e.2.1 == i) |>.map (fun e => e.2.2)

private def edgeMinExp (v : Vec7) (j i : ℕ) : Option ℕ :=
  let b := v.sigma0Pow j
  if i < 6 then
    let nxt := b.get (i + 1)
    if nxt == 0 then none else some (b.sumPrefix i + (7 - i))
  else if j == 0 then
    some (b.sumPrefix 6 + 1)
  else
    let s := b.sumPrefix 6
    if s == 0 then none else some 1

private def edgesStrictlySortedAux : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | prev, e :: rest =>
    let key := 7 * e.1 + e.2.1
    prev < key && edgesStrictlySortedAux key rest

private def edgesStrictlySorted : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | e :: rest => edgesStrictlySortedAux (7 * e.1 + e.2.1) rest

private def checkEdgesFor (u : ℕ) : Bool :=
  let v := stateVec u
  let du := stateDist u
  let es := stateEdges u
  du ≤ 27 &&
  edgesStrictlySorted es &&
  es.all (fun e =>
    e.1 < 7 && e.2.1 < 7 && e.2.2 < 231 &&
    match edgeMinExp v e.1 e.2.1 with
    | none => false
    | some e1 =>
      du + e1 ≤ 27 &&
      stateVec e.2.2 == (v.sigma0Pow e.1).addE e.2.1 &&
      stateDist e.2.2 ≤ du + e1) &&
  (List.range 7).all (fun j =>
    (List.range 7).all (fun i =>
      match edgeMinExp v j i with
      | none => true
      | some e1 =>
        if du + e1 ≤ 27 then (findTarget u j i).isSome else true))

private def edgeContrib (v : Vec7) (j i : ℕ) (pw : List ℤ) (m : ℕ) : ℤ :=
  let b := v.sigma0Pow j
  if i < 6 then
    let nxt := b.get (i + 1)
    if nxt == 0 then 0
    else
      let e1 := b.sumPrefix i + (7 - i)
      let e2 := e1 + nxt
      (if e1 ≤ m then listGetInt pw (m - e1) else 0) -
      (if e2 ≤ m then listGetInt pw (m - e2) else 0)
  else if j == 0 then
    let e1 := b.sumPrefix 6 + 1
    if e1 ≤ m then listGetInt pw (m - e1) else 0
  else
    let s := b.sumPrefix 6
    if s == 0 then 0
    else
      let e2 := 1 + s
      (if 1 ≤ m then -(listGetInt pw (m - 1)) else 0) +
      (if e2 ≤ m then listGetInt pw (m - e2) else 0)

private def checkPolyFor (u : ℕ) : Bool :=
  let v := stateVec u
  let du := stateDist u
  let pu := statePoly u
  pu.length == 28 - du &&
  (List.range (28 - du)).all (fun m =>
    let lhs := listGetInt pu m
    let rhs := (if m == 0 then (1 : ℤ) else 0) +
      (stateEdges u).foldl (fun acc e => acc + edgeContrib v e.1 e.2.1 (statePoly e.2.2) m) 0
    lhs == rhs)

private def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun k => checkEdgesFor (lo + k) && checkPolyFor (lo + k))

private def checkInverse : Bool :=
  bCert.length == 29 &&
  listGetInt bCert 28 == -425932 &&
  (List.range 29).all (fun m =>
    let s := (List.range (m + 1)).foldl (fun acc k =>
      acc + (if k == 0 then (1 : ℤ) else listGetInt (statePoly 0) (k - 1)) * listGetInt bCert (m - k)) 0
    s == (if m == 0 then 1 else 0))

private lemma cert_0 : checkRange 0 60 = true := by decide
private lemma cert_1 : checkRange 60 120 = true := by decide
private lemma cert_2 : checkRange 120 180 = true := by decide
private lemma cert_3 : checkRange 180 231 = true := by decide
private lemma cert_inv : checkInverse = true := by decide
/-! ## Part 5b: Certificate unpacking, polynomial residual bounds, and finite-maximum contraction -/

private lemma listGetInt_eq_zero_of_ge (l : List ℤ) {k : ℕ} (hk : l.length ≤ k) :
    listGetInt l k = 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk
      exact ih (by omega)

private lemma cert_all (u : ℕ) (hu : u < 231) :
    checkEdgesFor u = true ∧ checkPolyFor u = true := by
  have hrange : ∀ lo hi : ℕ, checkRange lo hi = true → lo ≤ u → u < hi →
      checkEdgesFor u = true ∧ checkPolyFor u = true := by
    intro lo hi hc hlo hhi
    unfold checkRange at hc
    rw [List.all_eq_true] at hc
    have hmem : u - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
    have h := hc (u - lo) hmem
    have heq : lo + (u - lo) = u := by omega
    rw [heq, Bool.and_eq_true] at h
    exact h
  by_cases h1 : u < 60
  · exact hrange 0 60 cert_0 (Nat.zero_le u) h1
  · by_cases h2 : u < 120
    · exact hrange 60 120 cert_1 (by omega) h2
    · by_cases h3 : u < 180
      · exact hrange 120 180 cert_2 (by omega) h3
      · exact hrange 180 231 cert_3 (by omega) hu

private lemma edgesStrictlySortedAux_gt :
    ∀ (prev : ℕ) (es : List (ℕ × ℕ × ℕ)),
      edgesStrictlySortedAux prev es = true →
      ∀ e ∈ es, prev < 7 * e.1 + e.2.1 := by
  intro prev es
  induction es generalizing prev with
  | nil => intro _ e he; cases he
  | cons a rest ih =>
    intro h e he
    unfold edgesStrictlySortedAux at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (ih (7 * a.1 + a.2.1) h.2 e hmem)

private lemma edgesStrictlySorted_pairwise :
    ∀ es : List (ℕ × ℕ × ℕ),
      edgesStrictlySorted es = true →
      es.Pairwise (fun a b => 7 * a.1 + a.2.1 < 7 * b.1 + b.2.1) := by
  intro es
  induction es with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
    intro h
    unfold edgesStrictlySorted at h
    rw [List.pairwise_cons]
    refine ⟨edgesStrictlySortedAux_gt (7 * a.1 + a.2.1) rest h, ?_⟩
    cases rest with
    | nil => exact List.Pairwise.nil
    | cons b rest' =>
      apply ih
      unfold edgesStrictlySortedAux at h
      rw [Bool.and_eq_true] at h
      exact h.2

private lemma edgesStrictlySorted_nodup {es : List (ℕ × ℕ × ℕ)}
    (hs : edgesStrictlySorted es = true) : es.Nodup :=
  (edgesStrictlySorted_pairwise es hs).imp fun h hEq => by rw [hEq] at h; exact lt_irrefl _ h

private lemma edgesStrictlySorted_unique_ji {es : List (ℕ × ℕ × ℕ)}
    (hs : edgesStrictlySorted es = true) {a b : ℕ × ℕ × ℕ}
    (ha : a ∈ es) (hb : b ∈ es) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  have haux : ∀ l : List (ℕ × ℕ × ℕ),
      l.Pairwise (fun x y => 7 * x.1 + x.2.1 < 7 * y.1 + y.2.1) →
      ∀ {x y : ℕ × ℕ × ℕ}, x ∈ l → y ∈ l → x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
    intro l
    induction l with
    | nil => intro _ _ _ hx; cases hx
    | cons z zs ih =>
      intro hp x y hx hy h1' h2'
      rw [List.pairwise_cons] at hp
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · rfl
      · have hlt := hp.1 y hy'; rw [h1', h2'] at hlt; omega
      · have hlt := hp.1 x hx'; rw [h1', h2'] at hlt; omega
      · exact ih hp.2 hx' hy' h1' h2'
  exact haux es (edgesStrictlySorted_pairwise es hs) ha hb h1 h2

private lemma cert_dist_le (u : ℕ) (hu : u < 231) : stateDist u ≤ 27 := by
  have h := (cert_all u hu).1
  unfold checkEdgesFor at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private lemma cert_edges_sorted (u : ℕ) (hu : u < 231) :
    edgesStrictlySorted (stateEdges u) = true := by
  have h := (cert_all u hu).1
  unfold checkEdgesFor at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

private lemma cert_edge_ok (u : ℕ) (hu : u < 231) {e : ℕ × ℕ × ℕ} (he : e ∈ stateEdges u) :
    e.1 < 7 ∧ e.2.1 < 7 ∧ e.2.2 < 231 ∧
    ∃ e1 : ℕ, edgeMinExp (stateVec u) e.1 e.2.1 = some e1 ∧
      stateDist u + e1 ≤ 27 ∧
      stateVec e.2.2 = ((stateVec u).sigma0Pow e.1).addE e.2.1 ∧
      stateDist e.2.2 ≤ stateDist u + e1 := by
  have h := (cert_all u hu).1
  unfold checkEdgesFor at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.2 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨h1, h2⟩, h3⟩, hm⟩
  refine ⟨h1, h2, h3, ?_⟩
  cases hexp : edgeMinExp (stateVec u) e.1 e.2.1 with
  | none => rw [hexp] at hm; simp at hm
  | some e1 =>
    rw [hexp] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    exact ⟨e1, rfl, hm.1.1, hm.1.2, hm.2⟩

private lemma cert_edge_complete (u : ℕ) (hu : u < 231) {j i e1 : ℕ} (hj : j < 7) (hi : i < 7)
    (hexp : edgeMinExp (stateVec u) j i = some e1) (hle : stateDist u + e1 ≤ 27) :
    ∃ w : ℕ, (j, i, w) ∈ stateEdges u := by
  have h := (cert_all u hu).1
  unfold checkEdgesFor at h
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  rw [hexp] at h2
  simp only [hle, ↓reduceIte] at h2
  unfold findTarget at h2
  cases hf : (stateEdges u).find? (fun e => e.1 == j && e.2.1 == i) with
  | none => rw [hf] at h2; simp at h2
  | some e =>
    have hmem : e ∈ stateEdges u := List.mem_of_find?_eq_some hf
    have hpred : (e.1 == j && e.2.1 == i) = true :=
      List.find?_some (p := fun e : ℕ × ℕ × ℕ => e.1 == j && e.2.1 == i) hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases e with ⟨ej, ei, ew⟩
    dsimp only at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact ⟨ew, hmem⟩

private lemma cert_poly_len (u : ℕ) (hu : u < 231) :
    (statePoly u).length = 28 - stateDist u := by
  have h := (cert_all u hu).2
  unfold checkPolyFor at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private lemma cert_poly_coeff (u : ℕ) (hu : u < 231) {m : ℕ} (hm : m < 28 - stateDist u) :
    listGetInt (statePoly u) m =
    (if m = 0 then (1 : ℤ) else 0) +
      (stateEdges u).foldl (fun acc e => acc + edgeContrib (stateVec u) e.1 e.2.1 (statePoly e.2.2) m) 0 := by
  have h := (cert_all u hu).2
  unfold checkPolyFor at h
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 m (List.mem_range.mpr hm)
  simp only [beq_iff_eq] at h1
  by_cases hm0 : m = 0
  · subst hm0; simpa using h1
  · have hbeq : (m == 0) = false := beq_false_of_ne hm0
    simpa [hm0, hbeq] using h1

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma cert_bCert_len : bCert.length = 29 := by
  have h := cert_inv
  unfold checkInverse at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

private lemma cert_bCert_28 : listGetInt bCert 28 = -425932 := by
  have h := cert_inv
  unfold checkInverse at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private lemma list_range_map_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma cert_inv_coeff {m : ℕ} (hm : m < 29) :
    ∑ k ∈ Finset.range (m + 1),
      (if k = 0 then (1 : ℤ) else listGetInt (statePoly 0) (k - 1)) * listGetInt bCert (m - k) =
    if m = 0 then (1 : ℤ) else 0 := by
  have h := cert_inv
  unfold checkInverse at h
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 m (List.mem_range.mpr hm)
  rw [foldl_add_eq_sum, zero_add] at h1
  simp only [beq_iff_eq] at h1
  have hsum : ((List.range (m + 1)).map (fun k =>
      (if (k == 0) = true then (1 : ℤ) else listGetInt (statePoly 0) (k - 1)) * listGetInt bCert (m - k))).sum =
      ∑ k ∈ Finset.range (m + 1),
        (if k = 0 then (1 : ℤ) else listGetInt (statePoly 0) (k - 1)) * listGetInt bCert (m - k) := by
    rw [list_range_map_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0 <;> simp [hk]
  rw [← hsum]
  by_cases hm0 : m = 0
  · subst hm0; simpa using h1
  · have hbeq : (m == 0) = false := beq_false_of_ne hm0
    simpa [hm0, hbeq] using h1

/-! ### Bridge between `Vec7` and `Fin 7 → ℕ` -/

private lemma toFin7_sigma0Pow (v : Vec7) (j : Fin 7) :
    (v.sigma0Pow j.val).toFin7 = sigma0Pow v.toFin7 j.val := by
  funext k
  fin_cases j <;> fin_cases k <;> rfl

private lemma toFin7_addE (v : Vec7) (i : Fin 7) :
    (v.addE i.val).toFin7 = addE v.toFin7 i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

private lemma Vec7.sumPrefix_eq (v : Vec7) (i : Fin 7) :
    v.sumPrefix i.val = ∑ r : Fin 7, if r ≤ i then v.toFin7 r else 0 := by
  fin_cases i <;> simp [Vec7.sumPrefix, Vec7.toFin7, Vec7.get, Fin.sum_univ_succ] <;> omega

private lemma Vec7.sumPrefix_six (v : Vec7) :
    v.sumPrefix 6 = ∑ r : Fin 7, v.toFin7 r := by
  simp [Vec7.sumPrefix, Vec7.toFin7, Vec7.get, Fin.sum_univ_succ]; omega

private lemma Vec7.sumPrefix_sigma0Pow_le (v : Vec7) (j i : Fin 7) :
    (v.sigma0Pow j.val).sumPrefix i.val ≤ v.sumPrefix 6 := by
  fin_cases j <;> fin_cases i <;> simp [Vec7.sigma0Pow, Vec7.sumPrefix] <;> omega

private lemma stateVec_zero_toFin7 :
    (stateVec 0).toFin7 = eUnit (⟨6, by omega⟩ : Fin 7) := by
  funext k; fin_cases k <;> rfl

private lemma stateDist_zero : stateDist 0 = 0 := by decide

private lemma pCoeff_eq_zero_of_none (v : Vec7) (j i : Fin 7) (q : ℝ)
    (hnone : edgeMinExp v j.val i.val = none) :
    pCoeff 7 q v.toFin7 j i = 0 := by
  unfold pCoeff
  rw [← toFin7_sigma0Pow]
  unfold edgeMinExp at hnone
  by_cases hi : i.val + 1 < 7
  · have hi6 : i.val < 6 := by omega
    rw [dif_pos hi]
    simp only [hi6, ↓reduceIte] at hnone
    split_ifs at hnone with hnxt
    simp only [beq_iff_eq] at hnxt
    have hget : (v.sigma0Pow j.val).toFin7 ⟨i.val + 1, hi⟩ = 0 := hnxt
    rw [hget, pow_zero, sub_self, mul_zero]
  · have hi6 : ¬ (i.val < 6) := by omega
    rw [dif_neg hi]
    simp only [hi6, ↓reduceIte] at hnone
    by_cases hj0 : j.val = 0
    · simp [hj0] at hnone
    · have hjb : (j.val == 0) = false := beq_false_of_ne hj0
      simp only [hjb, Bool.false_eq_true, ↓reduceIte] at hnone
      split_ifs at hnone with hs
      simp only [beq_iff_eq] at hs
      rw [if_neg hj0, ← Vec7.sumPrefix_six, hs, pow_zero, sub_self, mul_zero]

private lemma edgeMinExp_pos (v : Vec7) (j i : Fin 7) {e1 : ℕ}
    (hsome : edgeMinExp v j.val i.val = some e1) : 1 ≤ e1 := by
  unfold edgeMinExp at hsome
  by_cases hi6 : i.val < 6
  · simp only [hi6, ↓reduceIte] at hsome
    split_ifs at hsome
    injection hsome with h; subst h; omega
  · simp only [hi6, ↓reduceIte] at hsome
    by_cases hj0 : j.val = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      omega
    · have hjb : (j.val == 0) = false := beq_false_of_ne hj0
      simp only [hjb, Bool.false_eq_true, ↓reduceIte] at hsome
      split_ifs at hsome
      injection hsome with h; subst h; omega

private lemma abs_pCoeff_le (v : Vec7) (j i : Fin 7) {e1 : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsome : edgeMinExp v j.val i.val = some e1) :
    |pCoeff 7 q v.toFin7 j i| ≤ q ^ e1 := by
  unfold pCoeff
  rw [← toFin7_sigma0Pow]
  unfold edgeMinExp at hsome
  by_cases hi : i.val + 1 < 7
  · have hi6 : i.val < 6 := by omega
    rw [dif_pos hi, ← Vec7.sumPrefix_eq]
    simp only [hi6, ↓reduceIte] at hsome
    split_ifs at hsome
    injection hsome with he1
    subst he1
    have h1 : 0 ≤ 1 - q ^ (v.sigma0Pow j.val).toFin7 ⟨i.val + 1, hi⟩ := by
      have := pow_le_one₀ hq0 hq1 (n := (v.sigma0Pow j.val).toFin7 ⟨i.val + 1, hi⟩); linarith
    have h2 : 1 - q ^ (v.sigma0Pow j.val).toFin7 ⟨i.val + 1, hi⟩ ≤ 1 := by
      have := pow_nonneg hq0 ((v.sigma0Pow j.val).toFin7 ⟨i.val + 1, hi⟩); linarith
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 _), abs_of_nonneg h1]
    nlinarith [pow_nonneg hq0 ((v.sigma0Pow j.val).sumPrefix i.val + (7 - i.val))]
  · have hi6 : ¬ (i.val < 6) := by omega
    rw [dif_neg hi, ← Vec7.sumPrefix_six]
    simp only [hi6, ↓reduceIte] at hsome
    by_cases hj0 : j.val = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      rw [if_pos hj0, hj0, abs_of_nonneg (pow_nonneg hq0 _)]
    · have hjb : (j.val == 0) = false := beq_false_of_ne hj0
      simp only [hjb, Bool.false_eq_true, ↓reduceIte] at hsome
      split_ifs at hsome
      injection hsome with he1
      subst he1
      rw [if_neg hj0, pow_one, abs_mul, abs_neg, abs_of_nonneg hq0]
      have h1 : 0 ≤ 1 - q ^ (v.sigma0Pow j.val).sumPrefix 6 := by
        have := pow_le_one₀ hq0 hq1 (n := (v.sigma0Pow j.val).sumPrefix 6); linarith
      have h2 : 1 - q ^ (v.sigma0Pow j.val).sumPrefix 6 ≤ 1 := by
        have := pow_nonneg hq0 ((v.sigma0Pow j.val).sumPrefix 6); linarith
      rw [abs_of_nonneg h1]
      nlinarith

/-! ### Polynomial evaluation and residual bounds -/

private def polyEval (p : List ℤ) (q : ℝ) : ℝ :=
  ∑ m ∈ Finset.range p.length, (listGetInt p m : ℝ) * q ^ m

private lemma polyEval_eq_range (p : List ℤ) {M : ℕ} (hM : p.length ≤ M) (q : ℝ) :
    polyEval p q = ∑ m ∈ Finset.range M, (listGetInt p m : ℝ) * q ^ m := by
  unfold polyEval
  symm
  rw [← Finset.sum_subset (Finset.range_mono hM)]
  intro m hm hnot
  have hge : p.length ≤ m := by
    simp only [Finset.mem_range] at hnot; omega
  rw [listGetInt_eq_zero_of_ge p hge]
  simp

private lemma pow_mul_polyEval (p : List ℤ) (e M : ℕ) (hM : p.length + e ≤ M) (q : ℝ) :
    q ^ e * polyEval p q =
    ∑ m ∈ Finset.range M, (if e ≤ m then (listGetInt p (m - e) : ℝ) else 0) * q ^ m := by
  unfold polyEval
  rw [Finset.mul_sum]
  symm
  have hsub : (Finset.range p.length).image (fun k => k + e) ⊆ Finset.range M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    apply Finset.sum_congr rfl; intro k _
    have hle : e ≤ k + e := by omega
    rw [if_pos hle, Nat.add_sub_cancel, pow_add]; ring
  · intro m hm hnot
    by_cases hle : e ≤ m
    · have hge : p.length ≤ m - e := by
        by_contra hlt
        apply hnot
        exact Finset.mem_image.mpr ⟨m - e, Finset.mem_range.mpr (by omega), by omega⟩
      rw [if_pos hle, listGetInt_eq_zero_of_ge p hge]; simp
    · rw [if_neg hle, zero_mul]

private lemma pCoeff_mul_polyEval (v : Vec7) (j i : Fin 7) (pw : List ℤ) (M : ℕ)
    (hM : pw.length + v.sumPrefix 6 + 8 ≤ M) (q : ℝ) :
    pCoeff 7 q v.toFin7 j i * polyEval pw q =
    ∑ m ∈ Finset.range M, (edgeContrib v j.val i.val pw m : ℝ) * q ^ m := by
  unfold pCoeff edgeContrib
  rw [← toFin7_sigma0Pow]
  by_cases hi : i.val + 1 < 7
  · have hi6 : i.val < 6 := by omega
    rw [dif_pos hi, ← Vec7.sumPrefix_eq]
    simp only [hi6, ↓reduceIte]
    set b := v.sigma0Pow j.val
    set nxt := b.get (i.val + 1)
    have hnxt_eq : b.toFin7 ⟨i.val + 1, hi⟩ = nxt := rfl
    rw [hnxt_eq]
    by_cases hnxt0 : nxt = 0
    · simp [hnxt0]
    · have hbeq : (nxt == 0) = false := beq_false_of_ne hnxt0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      set e1 := b.sumPrefix i.val + (7 - i.val)
      set e2 := e1 + nxt
      have he2_le : e2 ≤ v.sumPrefix 6 + 7 := by
        have hpref : b.sumPrefix i.val + nxt = b.sumPrefix (i.val + 1) := by
          dsimp only [nxt]
          fin_cases i
          · simp [Vec7.sumPrefix, Vec7.get]
          · simp [Vec7.sumPrefix, Vec7.get]
          · simp [Vec7.sumPrefix, Vec7.get]
          · simp [Vec7.sumPrefix, Vec7.get]
          · simp [Vec7.sumPrefix, Vec7.get]
          · simp [Vec7.sumPrefix, Vec7.get]
          · exfalso; simp at hi6
        have hle6 : b.sumPrefix (i.val + 1) ≤ v.sumPrefix 6 :=
          Vec7.sumPrefix_sigma0Pow_le v j ⟨i.val + 1, hi⟩
        dsimp only [e2, e1]; omega
      have h1 : q ^ e1 * (1 - q ^ nxt) * polyEval pw q =
          q ^ e1 * polyEval pw q - q ^ e2 * polyEval pw q := by
        dsimp only [e2]; rw [pow_add]; ring
      rw [h1, pow_mul_polyEval pw e1 M (by omega) q, pow_mul_polyEval pw e2 M (by omega) q,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _
      push_cast; split_ifs <;> ring
  · have hi6 : ¬ (i.val < 6) := by omega
    rw [dif_neg hi, ← Vec7.sumPrefix_six]
    simp only [hi6, ↓reduceIte]
    set b := v.sigma0Pow j.val
    by_cases hj0 : j.val = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte]
      set e1 := b.sumPrefix 6 + 1
      have he1_le : e1 ≤ v.sumPrefix 6 + 1 := by
        have hle := Vec7.sumPrefix_sigma0Pow_le v j ⟨6, by omega⟩
        dsimp only [e1, b] at hle ⊢; omega
      rw [pow_mul_polyEval pw e1 M (by omega) q]
      apply Finset.sum_congr rfl; intro m _
      split_ifs <;> simp
    · have hjb : (j.val == 0) = false := beq_false_of_ne hj0
      simp only [hj0, hjb, Bool.false_eq_true, ↓reduceIte]
      set s := b.sumPrefix 6
      by_cases hs0 : s = 0
      · simp [hs0]
      · have hsb : (s == 0) = false := beq_false_of_ne hs0
        simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        have hs_le : s ≤ v.sumPrefix 6 := Vec7.sumPrefix_sigma0Pow_le v j ⟨6, by omega⟩
        have h1 : -q * (1 - q ^ s) * polyEval pw q =
            -(q ^ 1 * polyEval pw q) + q ^ (1 + s) * polyEval pw q := by
          rw [pow_add, pow_one]; ring
        rw [h1, pow_mul_polyEval pw 1 M (by omega) q, pow_mul_polyEval pw (1 + s) M (by omega) q,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _
        push_cast; split_ifs <;> ring

private lemma abs_poly_tail_le {M D : ℕ} (c : ℕ → ℝ) (hzero : ∀ m < D, c m = 0)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |∑ m ∈ Finset.range M, c m * q ^ m| ≤ (∑ m ∈ Finset.range M, |c m|) * q ^ D := by
  calc |∑ m ∈ Finset.range M, c m * q ^ m|
      ≤ ∑ m ∈ Finset.range M, |c m * q ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range M, |c m| * q ^ D := by
        apply Finset.sum_le_sum; intro m _
        by_cases hlt : m < D
        · rw [hzero m hlt]; simp
        · rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 m)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (abs_nonneg _)
    _ = (∑ m ∈ Finset.range M, |c m|) * q ^ D := by rw [← Finset.sum_mul]

/-- Residual bound for each certified state `u : Fin 231`. -/
private lemma cert_residual_bound :
    ∃ M_R : ℝ, 0 ≤ M_R ∧ ∀ (u : Fin 231) {q : ℝ}, 0 ≤ q → q ≤ 1 →
      |polyEval (statePoly u.val) q -
        (1 + ((stateEdges u.val).map (fun e =>
          if h : e.1 < 7 ∧ e.2.1 < 7 then
            pCoeff 7 q (stateVec u.val).toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
          else 0)).sum)| ≤
      M_R * q ^ (28 - stateDist u.val) := by
  let M_deg : Fin 231 → ℕ := fun u => 28 + (stateVec u.val).sumPrefix 6 + 8
  let diffCoeff : Fin 231 → ℕ → ℝ := fun u m =>
    (listGetInt (statePoly u.val) m : ℝ) -
      ((if m = 0 then (1 : ℝ) else 0) +
        (((stateEdges u.val).map (fun e => edgeContrib (stateVec u.val) e.1 e.2.1 (statePoly e.2.2) m)).sum : ℤ))
  let C_u : Fin 231 → ℝ := fun u => ∑ m ∈ Finset.range (M_deg u), |diffCoeff u m|
  refine ⟨∑ u : Fin 231, C_u u, Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun m _ => abs_nonneg _, ?_⟩
  intro u q hq0 hq1
  have hu : u.val < 231 := u.isLt
  have hlen_u : (statePoly u.val).length ≤ M_deg u := by
    rw [cert_poly_len u.val hu]; dsimp only [M_deg]; omega
  -- Rewrite the residual as ∑ m ∈ range (M_deg u), diffCoeff u m * q^m
  have h1 : polyEval (statePoly u.val) q =
      ∑ m ∈ Finset.range (M_deg u), (listGetInt (statePoly u.val) m : ℝ) * q ^ m :=
    polyEval_eq_range (statePoly u.val) hlen_u q
  have h2 : (1 : ℝ) = ∑ m ∈ Finset.range (M_deg u), (if m = 0 then (1 : ℝ) else 0) * q ^ m := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0; simp [hm0]
    · intro h0; exact absurd (Finset.mem_range.mpr (by dsimp only [M_deg]; omega)) h0
  have h3 : ((stateEdges u.val).map (fun e =>
        if h : e.1 < 7 ∧ e.2.1 < 7 then
          pCoeff 7 q (stateVec u.val).toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
        else 0)).sum =
      ∑ m ∈ Finset.range (M_deg u),
        ((((stateEdges u.val).map (fun e => edgeContrib (stateVec u.val) e.1 e.2.1 (statePoly e.2.2) m)).sum : ℤ) : ℝ) * q ^ m := by
    -- Induction on a sublist where every edge satisfies cert_edge_ok
    have haux : ∀ es : List (ℕ × ℕ × ℕ),
        (∀ e ∈ es, e.1 < 7 ∧ e.2.1 < 7 ∧ e.2.2 < 231) →
        (es.map (fun e =>
          if h : e.1 < 7 ∧ e.2.1 < 7 then
            pCoeff 7 q (stateVec u.val).toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
          else 0)).sum =
        ∑ m ∈ Finset.range (M_deg u),
          (((es.map (fun e => edgeContrib (stateVec u.val) e.1 e.2.1 (statePoly e.2.2) m)).sum : ℤ) : ℝ) * q ^ m := by
      intro es
      induction es with
      | nil => simp
      | cons e rest ih =>
        intro hok
        have he := hok e List.mem_cons_self
        have hrest : ∀ e' ∈ rest, e'.1 < 7 ∧ e'.2.1 < 7 ∧ e'.2.2 < 231 :=
          fun e' he' => hok e' (List.mem_cons_of_mem _ he')
        simp only [List.map_cons, List.sum_cons]
        rw [dif_pos ⟨he.1, he.2.1⟩, ih hrest]
        have hlen_w : (statePoly e.2.2).length ≤ 28 := by
          rw [cert_poly_len e.2.2 he.2.2]; omega
        rw [pCoeff_mul_polyEval (stateVec u.val) ⟨e.1, he.1⟩ ⟨e.2.1, he.2.1⟩ (statePoly e.2.2) (M_deg u)
          (by dsimp only [M_deg]; omega) q, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _
        push_cast; ring
    exact haux (stateEdges u.val) fun e he => by
      have hok := cert_edge_ok u.val hu he; exact ⟨hok.1, hok.2.1, hok.2.2.1⟩
  have hres_eq : polyEval (statePoly u.val) q -
      (1 + ((stateEdges u.val).map (fun e =>
        if h : e.1 < 7 ∧ e.2.1 < 7 then
          pCoeff 7 q (stateVec u.val).toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
        else 0)).sum) =
      ∑ m ∈ Finset.range (M_deg u), diffCoeff u m * q ^ m := by
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m _; dsimp only [diffCoeff]; ring
  have hzero : ∀ m < 28 - stateDist u.val, diffCoeff u m = 0 := by
    intro m hm
    have hc := cert_poly_coeff u.val hu hm
    rw [foldl_add_eq_sum, zero_add] at hc
    dsimp only [diffCoeff]
    have hcast : (listGetInt (statePoly u.val) m : ℝ) =
        ((if m = 0 then (1 : ℤ) else 0) : ℝ) +
        (((stateEdges u.val).map (fun e => edgeContrib (stateVec u.val) e.1 e.2.1 (statePoly e.2.2) m)).sum : ℝ) := by
      exact_mod_cast hc
    by_cases hm0 : m = 0 <;> simp [hm0] at hcast ⊢ <;> linarith
  rw [hres_eq]
  have hle := abs_poly_tail_le (M := M_deg u) (diffCoeff u) hzero hq0 hq1
  refine le_trans hle (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _))
  exact Finset.single_le_sum (f := C_u) (fun v _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ u)

/-- Inverse polynomial residual bound: `|(1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1| ≤ M_S * q^29`. -/
private lemma cert_inv_residual_bound :
    ∃ M_S M_Q : ℝ, 0 ≤ M_S ∧ 0 ≤ M_Q ∧ ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 →
      |polyEval bCert q| ≤ M_Q ∧
      |(1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1| ≤ M_S * q ^ 29 := by
  let d : ℕ → ℤ := fun k => if k = 0 then 1 else listGetInt (statePoly 0) (k - 1)
  let c : ℕ → ℝ := fun m =>
    (∑ k ∈ Finset.range (m + 1), (d k : ℝ) * (listGetInt bCert (m - k) : ℝ)) -
      if m = 0 then (1 : ℝ) else 0
  let M_Q : ℝ := ∑ m ∈ Finset.range 29, |(listGetInt bCert m : ℝ)|
  let M_S : ℝ := ∑ m ∈ Finset.range 58, |c m|
  refine ⟨M_S, M_Q, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro q hq0 hq1
  constructor
  · unfold polyEval
    rw [cert_bCert_len]
    calc |∑ m ∈ Finset.range 29, (listGetInt bCert m : ℝ) * q ^ m|
        ≤ ∑ m ∈ Finset.range 29, |(listGetInt bCert m : ℝ) * q ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range 29, |(listGetInt bCert m : ℝ)| := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 m)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hq0 hq1)
  · have hlen0 : (statePoly 0).length = 28 := by rw [cert_poly_len 0 (by omega), stateDist_zero]
    have hdenom : 1 + q * polyEval (statePoly 0) q = ∑ k ∈ Finset.range 29, (d k : ℝ) * q ^ k := by
      have h1 : q * polyEval (statePoly 0) q =
          ∑ k ∈ Finset.range 29, (if 1 ≤ k then (listGetInt (statePoly 0) (k - 1) : ℝ) else 0) * q ^ k := by
        have h := pow_mul_polyEval (statePoly 0) 1 29 (by omega) q
        rw [pow_one] at h
        exact h
      rw [h1, Finset.sum_range_succ']
      rw [if_neg (by omega), zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      dsimp only [d]
      rw [if_pos rfl, Int.cast_one, pow_zero, mul_one, add_comm]
      congr 1
    have hprod : (1 + q * polyEval (statePoly 0) q) * polyEval bCert q =
        ∑ m ∈ Finset.range 58,
          (∑ k ∈ Finset.range (m + 1), (d k : ℝ) * (listGetInt bCert (m - k) : ℝ)) * q ^ m := by
      rw [hdenom]
      unfold polyEval
      rw [cert_bCert_len, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      -- Expand double sum over k < 29, j < 29 and group by m = k + j < 58
      have hinner : ∀ m ∈ Finset.range 58,
          (∑ k ∈ Finset.range (m + 1), (d k : ℝ) * (listGetInt bCert (m - k) : ℝ)) * q ^ m =
          ∑ k ∈ Finset.range 29, ∑ j ∈ Finset.range 29,
            if k + j = m then ((d k : ℝ) * q ^ k) * ((listGetInt bCert j : ℝ) * q ^ j) else 0 := by
        intro m hm
        rw [Finset.sum_mul]
        have hsum_j : ∀ k ∈ Finset.range 29,
            ∑ j ∈ Finset.range 29,
              (if k + j = m then ((d k : ℝ) * q ^ k) * ((listGetInt bCert j : ℝ) * q ^ j) else 0) =
            if k ≤ m ∧ m - k < 29 then (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m else 0 := by
          intro k _
          by_cases hkj : k ≤ m ∧ m - k < 29
          · rw [if_pos hkj, Finset.sum_eq_single (m - k)]
            · have heq : k + (m - k) = m := by omega
              rw [if_pos heq]
              calc (d k : ℝ) * q ^ k * ((listGetInt bCert (m - k) : ℝ) * q ^ (m - k))
                  = (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * (q ^ k * q ^ (m - k)) := by ring
                _ = (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m := by rw [← pow_add, heq]
            · intro j _ hne; rw [if_neg (by omega)]
            · intro hnot; exact absurd (Finset.mem_range.mpr hkj.2) hnot
          · rw [if_neg hkj]
            apply Finset.sum_eq_zero; intro j hj
            rw [Finset.mem_range] at hj
            rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hsum_j]
        -- Now compare ∑ k < m + 1 with ∑ k < 29 (using d k = 0 for k ≥ 29 and bCert[m-k] = 0 for m - k ≥ 29)
        have hd0 : ∀ k, 29 ≤ k → d k = 0 := by
          intro k hk; dsimp only [d]; rw [if_neg (by omega)]
          exact listGetInt_eq_zero_of_ge (statePoly 0) (by omega)
        have hb0 : ∀ j, 29 ≤ j → listGetInt bCert j = 0 := fun j hj =>
          listGetInt_eq_zero_of_ge bCert (by rw [cert_bCert_len]; exact hj)
        have hext1 : ∑ k ∈ Finset.range (m + 1), (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m =
            ∑ k ∈ Finset.range 58,
              if k ≤ m ∧ m - k < 29 then (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m else 0 := by
          rw [Finset.mem_range] at hm
          rw [← Finset.sum_subset (Finset.range_mono (show m + 1 ≤ 58 by omega))]
          · apply Finset.sum_congr rfl; intro k hk
            rw [Finset.mem_range] at hk
            by_cases hlt : m - k < 29
            · rw [if_pos ⟨by omega, hlt⟩]
            · rw [if_neg (by omega), hb0 (m - k) (by omega)]; simp
          · intro k _ hnot
            rw [Finset.mem_range] at hnot
            rw [if_neg (by omega)]
        have hext2 : ∑ k ∈ Finset.range 29,
              (if k ≤ m ∧ m - k < 29 then (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m else 0) =
            ∑ k ∈ Finset.range 58,
              if k ≤ m ∧ m - k < 29 then (d k : ℝ) * (listGetInt bCert (m - k) : ℝ) * q ^ m else 0 := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : 29 ≤ 58))]
          intro k _ hnot
          rw [Finset.mem_range] at hnot
          split_ifs
          · rw [hd0 k (by omega)]; simp
          · rfl
        rw [hext1, ← hext2]
      rw [Finset.sum_congr rfl hinner]
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hk hj
      rw [Finset.sum_eq_single (k + j)]
      · rw [if_pos rfl]
      · intro m _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hdiff : (1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1 =
        ∑ m ∈ Finset.range 58, c m * q ^ m := by
      rw [hprod]
      have h1 : (1 : ℝ) = ∑ m ∈ Finset.range 58, (if m = 0 then (1 : ℝ) else 0) * q ^ m := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [hm0]
        · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
      conv_lhs => arg 2; rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; dsimp only [c]; ring
    have hzero : ∀ m < 29, c m = 0 := by
      intro m hm
      have hc := cert_inv_coeff hm
      dsimp only [c]
      have hcast : (∑ k ∈ Finset.range (m + 1), (d k : ℝ) * (listGetInt bCert (m - k) : ℝ)) =
          ((if m = 0 then (1 : ℤ) else 0) : ℝ) := by
        exact_mod_cast hc
      by_cases hm0 : m = 0 <;> simp [hm0] at hcast ⊢ <;> linarith
    rw [hdiff]
    exact abs_poly_tail_le c hzero hq0 hq1

/-! ### Part 5c: Finite-maximum contraction and `CT` approximation -/

private def hasEdge (u j i : ℕ) : Bool :=
  (stateEdges u).any (fun e => e.1 == j && e.2.1 == i)

private lemma hasEdge_iff (u j i : ℕ) :
    hasEdge u j i = true ↔ ∃ w, (j, i, w) ∈ stateEdges u := by
  unfold hasEdge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨ej, ei, ew⟩, hmem, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨ew, hmem⟩
  · rintro ⟨w, hmem⟩
    exact ⟨(j, i, w), hmem, by simp⟩

private lemma sum_edges_eq_double_sum (u : Fin 231) (f : Fin 7 → Fin 7 → ℝ) :
    ((stateEdges u.val).map (fun e =>
      if h : e.1 < 7 ∧ e.2.1 < 7 then f ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0)).sum =
    ∑ j : Fin 7, ∑ i : Fin 7,
      if hasEdge u.val j.val i.val = true then f j i else 0 := by
  have hu := u.isLt
  have hsorted := cert_edges_sorted u.val hu
  have hnodup := edgesStrictlySorted_nodup hsorted
  let esFin : Finset (ℕ × ℕ × ℕ) := (stateEdges u.val).toFinset
  have hlist_sum : ((stateEdges u.val).map (fun e =>
        if h : e.1 < 7 ∧ e.2.1 < 7 then f ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0)).sum =
      ∑ e ∈ esFin, if h : e.1 < 7 ∧ e.2.1 < 7 then f ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0 := by
    rw [List.sum_toFinset _ hnodup]
  rw [hlist_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_bij_ne_zero (fun e he _ =>
      ((⟨e.1, (cert_edge_ok u.val hu (List.mem_toFinset.mp he)).1⟩ : Fin 7),
       (⟨e.2.1, (cert_edge_ok u.val hu (List.mem_toFinset.mp he)).2.1⟩ : Fin 7))) ?_ ?_ ?_ ?_
  · intro e _ _; exact Finset.mem_univ _
  · intro a ha _ b hb _ hab
    have h1 : a.1 = b.1 := congrArg (fun p : Fin 7 × Fin 7 => p.1.val) hab
    have h2 : a.2.1 = b.2.1 := congrArg (fun p : Fin 7 × Fin 7 => p.2.val) hab
    exact edgesStrictlySorted_unique_ji hsorted (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) h1 h2
  · intro p _ hne
    have hhas : hasEdge u.val p.1.val p.2.val = true := by
      by_contra hnot; exact hne (if_neg hnot)
    rcases (hasEdge_iff u.val p.1.val p.2.val).mp hhas with ⟨w, hw⟩
    refine ⟨(p.1.val, p.2.val, w), List.mem_toFinset.mpr hw, ?_, ?_⟩
    · intro h0
      rw [dif_pos ⟨p.1.isLt, p.2.isLt⟩] at h0
      rw [if_pos hhas] at hne
      exact hne h0
    · rfl
  · intro e he _
    have hok := cert_edge_ok u.val hu (List.mem_toFinset.mp he)
    have hhas : hasEdge u.val e.1 e.2.1 = true :=
      (hasEdge_iff u.val e.1 e.2.1).mpr ⟨e.2.2, List.mem_toFinset.mp he⟩
    rw [dif_pos ⟨hok.1, hok.2.1⟩, if_pos hhas]

/-- Master Part 5 theorem: for `0 ≤ q ≤ 1 / 196` and `T ≥ 1`, `CT 7 _ T (7 + T) q` matches
`polyEval bCert q` up to `O(q ^ 29) + O(1 / T)`. -/
private lemma CT_approx_bCert :
    ∃ A₂ A₃ : ℝ, 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      ∀ (T : ℕ) (hT : 1 ≤ T) {q : ℝ}, 0 ≤ q → q ≤ 1 / 196 →
        |CT 7 (by omega) T (7 + T) q - polyEval bCert q| ≤ A₂ * q ^ 29 + A₃ / (T : ℝ) := by
  rcases cert_residual_bound with ⟨M_R, hMR_nn, hR⟩
  rcases cert_inv_residual_bound with ⟨M_S, M_Q, hMS_nn, hMQ_nn, hInv⟩
  let h7 : 1 ≤ 7 := by omega
  let A₁ : ℝ := 2 * (49 + M_R) * (98 : ℝ) ^ 28
  let A₂ : ℝ := A₁ * M_Q + M_S
  let A₃ : ℝ := 14 * M_Q
  refine ⟨A₂, A₃, by positivity, by positivity, ?_⟩
  intro T hT q hq0 hq196
  have hq1 : q ≤ 1 := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  let B := 7 + T
  let g := fun n : Fin 7 → ℕ => gT 7 h7 T B q n
  let cT := CT 7 h7 T B q
  have hcT_nn : 0 ≤ cT := by
    dsimp only [cT]; unfold CT
    have hg1 := gT_le_one 7 h7 hT B hq0 hq1 (eUnit ⟨6, by omega⟩)
    nlinarith
  have hcT_le1 : cT ≤ 1 := by
    dsimp only [cT]; unfold CT
    have hg0 := gT_nonneg 7 h7 T B hq0 hq1 (eUnit ⟨6, by omega⟩)
    nlinarith
  let r : ℝ := 98 * q
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by dsimp only [r]; linarith
  have hr1 : r ≤ 1 := by linarith
  have hqr : q ≤ r := by dsimp only [r]; linarith
  let E : Fin 231 → ℝ := fun u => g (stateVec u.val).toFin7 - cT * polyEval (statePoly u.val) q
  let wt : Fin 231 → ℝ := fun u => r ^ stateDist u.val * |E u|
  let W : ℝ := Finset.univ.sup' Finset.univ_nonempty wt
  have hW_ge : ∀ u : Fin 231, wt u ≤ W := fun u => Finset.le_sup' wt (Finset.mem_univ u)
  have hW_nn : 0 ≤ W := le_trans (mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _)) (hW_ge ⟨0, by omega⟩)
  -- Show wt u ≤ W / 2 + (49 + M_R) * r ^ 28 + 7 / T for every u : Fin 231!
  have hstep_u : ∀ u : Fin 231, wt u ≤ W / 2 + (49 + M_R) * r ^ 28 + 7 / (T : ℝ) := by
    intro u
    have hu := u.isLt
    let v := stateVec u.val
    let du := stateDist u.val
    have hdu_le : du ≤ 27 := cert_dist_le u.val hu
    have hrec := gT_recursion_bound 7 h7 hT (le_refl B) hq0 hq1 v.toFin7
    have hres := hR u hq0 hq1
    -- Split the (j, i) double sum into edges in stateEdges u.val and truncated edges
    let inEdge : Fin 7 → Fin 7 → Bool := fun j i => hasEdge u.val j.val i.val
    let polySum : ℝ := ((stateEdges u.val).map (fun e =>
      if h : e.1 < 7 ∧ e.2.1 < 7 then
        pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
      else 0)).sum
    -- Rewrite E u = (g_res) - cT * (poly_res) + ∑_{inEdge} pCoeff * E w + ∑_{¬inEdge} pCoeff * g(...)
    let errSum : ℝ := ((stateEdges u.val).map (fun e =>
      if h : e.1 < 7 ∧ e.2.1 < 7 then
        if hw : e.2.2 < 231 then
          pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * E ⟨e.2.2, hw⟩
        else 0
      else 0)).sum
    let truncSum : ℝ := ∑ j : Fin 7, ∑ i : Fin 7,
      if inEdge j i = true then 0 else pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)
    have hsplit_g :
        (∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)) -
          cT * polySum = errSum + truncSum := by
      -- Show that on inEdge, g(addE (sigma0Pow v j) i) - cT * polyEval (statePoly w) = E w!
      have hEdge_diff :
          (∑ j : Fin 7, ∑ i : Fin 7,
            if inEdge j i = true then pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i) else 0) -
          cT * polySum = errSum := by
        have h1 : (∑ j : Fin 7, ∑ i : Fin 7,
            if inEdge j i = true then pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i) else 0) =
            ((stateEdges u.val).map (fun e =>
              if h : e.1 < 7 ∧ e.2.1 < 7 then
                pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * g (addE (sigma0Pow v.toFin7 e.1) ⟨e.2.1, h.2⟩)
              else 0)).sum :=
          (sum_edges_eq_double_sum u (fun j i => pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))).symm
        rw [h1]
        -- Combine the two list sums term by term!
        have haux : ∀ es : List (ℕ × ℕ × ℕ), (∀ e ∈ es, e ∈ stateEdges u.val) →
            (es.map (fun e =>
              if h : e.1 < 7 ∧ e.2.1 < 7 then
                pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * g (addE (sigma0Pow v.toFin7 e.1) ⟨e.2.1, h.2⟩)
              else 0)).sum -
            cT * (es.map (fun e =>
              if h : e.1 < 7 ∧ e.2.1 < 7 then
                pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * polyEval (statePoly e.2.2) q
              else 0)).sum =
            (es.map (fun e =>
              if h : e.1 < 7 ∧ e.2.1 < 7 then
                if hw : e.2.2 < 231 then
                  pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * E ⟨e.2.2, hw⟩
                else 0
              else 0)).sum := by
          intro es
          induction es with
          | nil => intro _; simp
          | cons e rest ih =>
            intro hmem
            have hok := cert_edge_ok u.val hu (hmem e List.mem_cons_self)
            rcases hok with ⟨h1, h2, h3, e1, _, _, hvec, _⟩
            simp only [List.map_cons, List.sum_cons]
            rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h1, h2⟩, dif_pos ⟨h1, h2⟩, dif_pos h3]
            have hih := ih fun e' he' => hmem e' (List.mem_cons_of_mem _ he')
            have htoFin : (stateVec e.2.2).toFin7 = addE (sigma0Pow v.toFin7 e.1) ⟨e.2.1, h2⟩ := by
              dsimp only [v]
              rw [hvec, toFin7_addE ((stateVec u.val).sigma0Pow e.1) ⟨e.2.1, h2⟩,
                toFin7_sigma0Pow (stateVec u.val) ⟨e.1, h1⟩]
            dsimp only [E]
            rw [htoFin]
            linarith
        exact haux (stateEdges u.val) fun _ h => h
      have htot : ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i) =
          (∑ j : Fin 7, ∑ i : Fin 7,
            if inEdge j i = true then pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i) else 0) +
          truncSum := by
        dsimp only [truncSum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        by_cases h : inEdge j i = true <;> simp [h]
      linarith
    have hE_eq : E u =
        (g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))) -
        cT * (polyEval (statePoly u.val) q - (1 + polySum)) +
        errSum + truncSum := by
      dsimp only [E]; linarith
    -- Bound each of the 4 terms multiplied by r ^ du!
    have hterm1 : r ^ du * |g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7,
        pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))| ≤ 7 / (T : ℝ) := by
      calc r ^ du * |g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7,
              pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))|
          ≤ 1 * (7 / (T : ℝ)) :=
            mul_le_mul (pow_le_one₀ hr0 hr1) hrec (abs_nonneg _) (by positivity)
        _ = 7 / (T : ℝ) := one_mul _
    have hterm2 : r ^ du * |cT * (polyEval (statePoly u.val) q - (1 + polySum))| ≤ M_R * r ^ 28 := by
      rw [abs_mul, abs_of_nonneg hcT_nn]
      have hpow : r ^ du * q ^ (28 - du) ≤ r ^ 28 := by
        calc r ^ du * q ^ (28 - du) ≤ r ^ du * r ^ (28 - du) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqr _) (pow_nonneg hr0 _)
          _ = r ^ (du + (28 - du)) := (pow_add r du (28 - du)).symm
          _ = r ^ 28 := by congr 1; omega
      calc r ^ du * (cT * |polyEval (statePoly u.val) q - (1 + polySum)|)
          ≤ r ^ du * (1 * (M_R * q ^ (28 - du))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcT_le1 hres (abs_nonneg _) (by positivity)) (pow_nonneg hr0 _)
        _ = M_R * (r ^ du * q ^ (28 - du)) := by ring
        _ ≤ M_R * r ^ 28 := mul_le_mul_of_nonneg_left hpow hMR_nn
    have hterm3 : r ^ du * |errSum| ≤ W / 2 := by
      -- Bound errSum by summing over the Fin 7 × Fin 7 edges (at most 49 terms, each ≤ W / 98)!
      have hlen_es : (stateEdges u.val).length ≤ 49 := by
        have hnodup := edgesStrictlySorted_nodup (cert_edges_sorted u.val hu)
        have hsub : (stateEdges u.val).toFinset.image (fun e => (e.1, e.2.1)) ⊆
            (Finset.range 7) ×ˢ (Finset.range 7) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
          have hok := cert_edge_ok u.val hu (List.mem_toFinset.mp he)
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hok.1, Finset.mem_range.mpr hok.2.1⟩
        have hinj : Set.InjOn (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) ((stateEdges u.val).toFinset : Set (ℕ × ℕ × ℕ)) := by
          intro a ha b hb hab
          dsimp only at hab
          rcases Prod.mk.inj hab with ⟨h1, h2⟩
          exact edgesStrictlySorted_unique_ji (cert_edges_sorted u.val hu)
            (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) h1 h2
        calc (stateEdges u.val).length
            = (stateEdges u.val).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ = ((stateEdges u.val).toFinset.image (fun e => (e.1, e.2.1))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range 7) ×ˢ (Finset.range 7)).card := Finset.card_le_card hsub
          _ = 49 := by simp
      have hlist_bound : ∀ es : List (ℕ × ℕ × ℕ), (∀ e ∈ es, e ∈ stateEdges u.val) →
          r ^ du * |(es.map (fun e =>
            if h : e.1 < 7 ∧ e.2.1 < 7 then
              if hw : e.2.2 < 231 then
                pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * E ⟨e.2.2, hw⟩
              else 0
            else 0)).sum| ≤ (es.length : ℝ) * (W / 98) := by
        intro es
        induction es with
        | nil => intro _; simp
        | cons e rest ih =>
          intro hmem
          have hok := cert_edge_ok u.val hu (hmem e List.mem_cons_self)
          rcases hok with ⟨h1, h2, h3, e1, hexp, _, _, hdw⟩
          have he1_pos : 1 ≤ e1 := edgeMinExp_pos v ⟨e.1, h1⟩ ⟨e.2.1, h2⟩ hexp
          have hih := ih fun e' he' => hmem e' (List.mem_cons_of_mem _ he')
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [dif_pos ⟨h1, h2⟩, dif_pos h3]
          have hterm_e : r ^ du * |pCoeff 7 q v.toFin7 ⟨e.1, h1⟩ ⟨e.2.1, h2⟩ * E ⟨e.2.2, h3⟩| ≤ W / 98 := by
            rw [abs_mul]
            have hp_le := abs_pCoeff_le v ⟨e.1, h1⟩ ⟨e.2.1, h2⟩ hq0 hq1 hexp
            have hr_q : r ^ du * q ^ e1 ≤ (1 / 98 : ℝ) * r ^ stateDist e.2.2 := by
              have hq_eq : q = (1 / 98 : ℝ) * r := by dsimp only [r]; ring
              rw [hq_eq, mul_pow (1 / 98 : ℝ) r e1]
              have h98 : (1 / 98 : ℝ) ^ e1 ≤ (1 / 98 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) he1_pos
              rw [pow_one] at h98
              have hr_pow : r ^ (du + e1) ≤ r ^ stateDist e.2.2 :=
                pow_le_pow_of_le_one hr0 hr1 hdw
              calc r ^ du * ((1 / 98 : ℝ) ^ e1 * r ^ e1)
                  = (1 / 98 : ℝ) ^ e1 * r ^ (du + e1) := by rw [pow_add]; ring
                _ ≤ (1 / 98 : ℝ) * r ^ stateDist e.2.2 :=
                    mul_le_mul h98 hr_pow (pow_nonneg hr0 _) (by positivity)
            calc r ^ du * (|pCoeff 7 q v.toFin7 ⟨e.1, h1⟩ ⟨e.2.1, h2⟩| * |E ⟨e.2.2, h3⟩|)
                ≤ (r ^ du * q ^ e1) * |E ⟨e.2.2, h3⟩| := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hp_le (pow_nonneg hr0 _)) (abs_nonneg _)
              _ ≤ ((1 / 98 : ℝ) * r ^ stateDist e.2.2) * |E ⟨e.2.2, h3⟩| :=
                  mul_le_mul_of_nonneg_right hr_q (abs_nonneg _)
              _ = (1 / 98 : ℝ) * wt ⟨e.2.2, h3⟩ := by dsimp only [wt]; ring
              _ ≤ (1 / 98 : ℝ) * W := mul_le_mul_of_nonneg_left (hW_ge ⟨e.2.2, h3⟩) (by positivity)
              _ = W / 98 := by ring
          have htri := abs_add_le (pCoeff 7 q v.toFin7 ⟨e.1, h1⟩ ⟨e.2.1, h2⟩ * E ⟨e.2.2, h3⟩)
            ((rest.map (fun e => if h : e.1 < 7 ∧ e.2.1 < 7 then if hw : e.2.2 < 231 then
              pCoeff 7 q v.toFin7 ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ * E ⟨e.2.2, hw⟩ else 0 else 0)).sum)
          have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg hr0 du)
          push_cast
          linarith
      calc r ^ du * |errSum| ≤ ((stateEdges u.val).length : ℝ) * (W / 98) :=
            hlist_bound (stateEdges u.val) fun _ h => h
        _ ≤ (49 : ℝ) * (W / 98) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_es) (div_nonneg hW_nn (by norm_num))
        _ = W / 2 := by ring
    have hterm4 : r ^ du * |truncSum| ≤ 49 * r ^ 28 := by
      dsimp only [truncSum]
      calc r ^ du * |∑ j : Fin 7, ∑ i : Fin 7,
              if inEdge j i = true then 0 else pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)|
          ≤ r ^ du * ∑ j : Fin 7, ∑ i : Fin 7,
              |if inEdge j i = true then 0 else pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)| := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 du)
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ j : Fin 7, ∑ i : Fin 7,
              r ^ du * |if inEdge j i = true then 0 else pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)| := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
        _ ≤ ∑ _j : Fin 7, ∑ _i : Fin 7, r ^ 28 := by
            apply Finset.sum_le_sum; intro j _
            apply Finset.sum_le_sum; intro i _
            by_cases hin : inEdge j i = true
            · rw [if_pos hin, abs_zero, mul_zero]; exact pow_nonneg hr0 28
            · rw [if_neg hin]
              cases hexp : edgeMinExp v j.val i.val with
              | none =>
                rw [pCoeff_eq_zero_of_none v j i q hexp, zero_mul, abs_zero, mul_zero]
                exact pow_nonneg hr0 28
              | some e1 =>
                have hge28 : 28 ≤ du + e1 := by
                  by_contra hlt
                  have hle27 : du + e1 ≤ 27 := by omega
                  exact hin ((hasEdge_iff u.val j.val i.val).mpr (cert_edge_complete u.val hu j.isLt i.isLt hexp hle27))
                rw [abs_mul]
                have hg_nn := gT_nonneg 7 h7 T B hq0 hq1 (addE (sigma0Pow v.toFin7 j.val) i)
                have hg_le1 := gT_le_one 7 h7 hT B hq0 hq1 (addE (sigma0Pow v.toFin7 j.val) i)
                rw [abs_of_nonneg hg_nn]
                have hp_le := abs_pCoeff_le v j i hq0 hq1 hexp
                calc r ^ du * (|pCoeff 7 q v.toFin7 j i| * g (addE (sigma0Pow v.toFin7 j.val) i))
                    ≤ r ^ du * (q ^ e1 * 1) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul hp_le hg_le1 hg_nn (pow_nonneg hq0 _)) (pow_nonneg hr0 _)
                  _ = r ^ du * q ^ e1 := by ring
                  _ ≤ r ^ du * r ^ e1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqr e1) (pow_nonneg hr0 _)
                  _ = r ^ (du + e1) := (pow_add r du e1).symm
                  _ ≤ r ^ 28 := pow_le_pow_of_le_one hr0 hr1 hge28
        _ = 49 * r ^ 28 := by simp; ring
    -- Combine the 4 bounds via triangle inequality
    dsimp only [wt]
    have htri : |E u| ≤
        |g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))| +
        |cT * (polyEval (statePoly u.val) q - (1 + polySum))| + |errSum| + |truncSum| := by
      rw [hE_eq]
      have h1 := abs_add_le
        ((g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))) -
          cT * (polyEval (statePoly u.val) q - (1 + polySum)) + errSum) truncSum
      have h2 := abs_add_le
        ((g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i))) -
          cT * (polyEval (statePoly u.val) q - (1 + polySum))) errSum
      have h3 := abs_sub
        (g v.toFin7 - (cT + ∑ j : Fin 7, ∑ i : Fin 7, pCoeff 7 q v.toFin7 j i * g (addE (sigma0Pow v.toFin7 j.val) i)))
        (cT * (polyEval (statePoly u.val) q - (1 + polySum)))
      linarith
    have hmul := mul_le_mul_of_nonneg_left htri (pow_nonneg hr0 du)
    linarith
  -- Take supremum over u : Fin 231 to get W ≤ 2 * (49 + M_R) * r ^ 28 + 14 / T
  have hW_le : W ≤ W / 2 + (49 + M_R) * r ^ 28 + 7 / (T : ℝ) :=
    Finset.sup'_le _ _ fun u _ => hstep_u u
  have hW_bound : W ≤ 2 * (49 + M_R) * r ^ 28 + 14 / (T : ℝ) := by
    have h1 : 2 * ((49 + M_R) * r ^ 28) = 2 * (49 + M_R) * r ^ 28 := by ring
    have h2 : 2 * (7 / (T : ℝ)) = 14 / (T : ℝ) := by ring
    linarith
  -- Specialize to u = 0: |g e_6 - cT * P_0(q)| ≤ W
  have hE0 : |g (eUnit ⟨6, by omega⟩) - cT * polyEval (statePoly 0) q| ≤ W := by
    have h := hW_ge ⟨0, by omega⟩
    dsimp only [wt, E] at h
    rw [stateDist_zero, pow_zero, one_mul, stateVec_zero_toFin7] at h
    exact h
  -- Multiply by q and relate to cT * (1 + q * P_0(q)) - 1
  have hrel : cT * (1 + q * polyEval (statePoly 0) q) - 1 =
      - q * (g (eUnit ⟨6, by omega⟩) - cT * polyEval (statePoly 0) q) := by
    dsimp only [cT, g]; unfold CT; ring
  have hdenom_err : |cT * (1 + q * polyEval (statePoly 0) q) - 1| ≤ A₁ * q ^ 29 + 14 / (T : ℝ) := by
    rw [hrel, abs_mul, abs_neg, abs_of_nonneg hq0]
    have h1 : q * |g (eUnit ⟨6, by omega⟩) - cT * polyEval (statePoly 0) q| ≤
        q * (2 * (49 + M_R) * r ^ 28 + 14 / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans hE0 hW_bound) hq0
    have h2 : q * (2 * (49 + M_R) * r ^ 28) = A₁ * q ^ 29 := by
      dsimp only [A₁, r]; rw [mul_pow, pow_succ]; ring
    have h3 : q * (14 / (T : ℝ)) ≤ 14 / (T : ℝ) := by
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 14 by norm_num) (le_of_lt hTpos)]
    linarith
  -- Multiply by polyEval bCert q without any division!
  have hid : cT - polyEval bCert q =
      (cT * (1 + q * polyEval (statePoly 0) q) - 1) * polyEval bCert q -
      cT * ((1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1) := by ring
  have hInv_q := hInv hq0 hq1
  rw [hid]
  calc |(cT * (1 + q * polyEval (statePoly 0) q) - 1) * polyEval bCert q -
          cT * ((1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1)|
      ≤ |(cT * (1 + q * polyEval (statePoly 0) q) - 1) * polyEval bCert q| +
          |cT * ((1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1)| := abs_sub _ _
    _ = |cT * (1 + q * polyEval (statePoly 0) q) - 1| * |polyEval bCert q| +
          cT * |(1 + q * polyEval (statePoly 0) q) * polyEval bCert q - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcT_nn]
    _ ≤ (A₁ * q ^ 29 + 14 / (T : ℝ)) * M_Q + 1 * (M_S * q ^ 29) := by
        have hA₁_nn : 0 ≤ A₁ :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (by norm_num) 28)
        have hnum_nn : 0 ≤ A₁ * q ^ 29 + 14 / (T : ℝ) :=
          add_nonneg (mul_nonneg hA₁_nn (pow_nonneg hq0 29)) (div_nonneg (by norm_num) (le_of_lt hTpos))
        apply add_le_add
        · exact mul_le_mul hdenom_err hInv_q.1 (abs_nonneg _) hnum_nn
        · exact mul_le_mul hcT_le1 hInv_q.2 (abs_nonneg _) (by norm_num)
    _ = A₂ * q ^ 29 + A₃ / (T : ℝ) := by dsimp only [A₂, A₃]; ring
/-! ## Part 6: Limit `T → ∞`, power series coefficient uniqueness, and disproof -/

private lemma growthRate_approx_bCert :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {q : ℝ}, 0 < q → q ≤ 1 / 196 →
      |growthRate (1 - q) - polyEval bCert q| ≤ A * q ^ 29 := by
  rcases CT_approx_bCert with ⟨A₂, A₃, hA₂_nn, hA₃_nn, hCT⟩
  let C₇ : ℝ := (7 + 1 : ℝ) * (7 + 2 : ℝ) * (2 * (36 : ℝ) + 4) * (7 + 2 : ℝ) ^ 36
  refine ⟨A₂ + C₇, by positivity, ?_⟩
  intro q hq_pos hq196
  have hq0 : 0 ≤ q := le_of_lt hq_pos
  have hq1 : q ≤ 1 := by linarith
  have hq18 : q ≤ 1 / (2 * (7 + 2 : ℝ)) := by linarith
  have hp0 : 0 ≤ 1 - q := by linarith
  have hp1 : 1 - q ≤ 1 := by linarith
  have hT_bound : ∀ T : ℕ, 1 ≤ T →
      |expectedLongestPath T (1 - q) / (T : ℝ) - polyEval bCert q| ≤
      (A₂ + C₇) * q ^ 29 + (A₃ + 16) / (T : ℝ) := by
    intro T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hCT_T := hCT T hT hq0 hq196
    have hnb := nbin_ibm_expectation_bounds 7 T (7 + T) (by omega) (by omega) (by omega) hq0 hq18
    have hCT_eq := CT_eq_nbinExp_div 7 (by omega) hT (le_refl (7 + T)) q
    set nbinExp : ℝ := ∑ ξ : Fin T → Fin (7 + T + 1), truncGeomProdProb (7 + T) T q ξ *
      (((nbinListRun 7 T (fun t => (ξ t).val)).headD 0 - (7 - 1) : ℕ) : ℝ)
    have hCT_div : CT 7 (by omega) T (7 + T) q = nbinExp / (T : ℝ) := by
      rw [hCT_eq]; ring
    have hM36 : (7 + 1) * (7 + 2) / 2 = 36 := by decide
    have hnb1 : expectedLongestPath T (1 - q) ≤ nbinExp + 6 := by
      have h1 := hnb.1; norm_num at h1; linarith
    have hnb2 : nbinExp - expectedLongestPath T (1 - q) ≤ 16 + (T : ℝ) * (C₇ * q ^ 36) := by
      have h2 := hnb.2
      rw [hM36] at h2
      push_cast at h2
      have hCeq : (7 + 1 : ℝ) * (7 + 2 : ℝ) * (2 * (36 : ℝ) + 4) * (7 + 2 : ℝ) ^ 36 * q ^ 36 =
          C₇ * q ^ 36 := rfl
      rw [hCeq] at h2
      linarith
    have hq36_le : q ^ 36 ≤ q ^ 29 := pow_le_pow_of_le_one hq0 hq1 (by omega)
    have hdiff_CT : |expectedLongestPath T (1 - q) / (T : ℝ) - CT 7 (by omega) T (7 + T) q| ≤
        C₇ * q ^ 29 + 16 / (T : ℝ) := by
      rw [hCT_div, ← sub_div, abs_le]
      constructor
      · have h1 : -(16 + (T : ℝ) * (C₇ * q ^ 36)) ≤ expectedLongestPath T (1 - q) - nbinExp := by linarith
        have h2 : -(16 + (T : ℝ) * (C₇ * q ^ 36)) / (T : ℝ) ≤ (expectedLongestPath T (1 - q) - nbinExp) / (T : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hTpos)
        have h3 : -(16 + (T : ℝ) * (C₇ * q ^ 36)) / (T : ℝ) = -(C₇ * q ^ 36 + 16 / (T : ℝ)) := by
          field_simp; ring
        have hC₇_nn : 0 ≤ C₇ := by dsimp only [C₇]; positivity
        nlinarith
      · have h1 : expectedLongestPath T (1 - q) - nbinExp ≤ 6 := by linarith
        have h2 : (expectedLongestPath T (1 - q) - nbinExp) / (T : ℝ) ≤ 6 / (T : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hTpos)
        have hC₇_nn : 0 ≤ C₇ := by dsimp only [C₇]; positivity
        have h16 : 6 / (T : ℝ) ≤ 16 / (T : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hTpos)
        have hqnn : 0 ≤ C₇ * q ^ 29 := mul_nonneg hC₇_nn (pow_nonneg hq0 29)
        linarith
    have htri := abs_add_le
      (expectedLongestPath T (1 - q) / (T : ℝ) - CT 7 (by omega) T (7 + T) q)
      (CT 7 (by omega) T (7 + T) q - polyEval bCert q)
    have heq : (expectedLongestPath T (1 - q) / (T : ℝ) - CT 7 (by omega) T (7 + T) q) +
        (CT 7 (by omega) T (7 + T) q - polyEval bCert q) =
        expectedLongestPath T (1 - q) / (T : ℝ) - polyEval bCert q := by ring
    rw [heq] at htri
    have hadd_div : (A₃ + 16) / (T : ℝ) = A₃ / (T : ℝ) + 16 / (T : ℝ) := add_div _ _ _
    linarith
  have htend_lhs : Filter.Tendsto (fun T : ℕ => |expectedLongestPath T (1 - q) / (T : ℝ) - polyEval bCert q|)
      Filter.atTop (nhds |growthRate (1 - q) - polyEval bCert q|) :=
    ((tendsto_growthRate hp0 hp1).sub tendsto_const_nhds).abs
  have htend_rhs : Filter.Tendsto (fun T : ℕ => (A₂ + C₇) * q ^ 29 + (A₃ + 16) / (T : ℝ))
      Filter.atTop (nhds ((A₂ + C₇) * q ^ 29)) := by
    have hdiv : Filter.Tendsto (fun T : ℕ => (A₃ + 16) / (T : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (A₃ + 16)
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.eventually_atTop.mpr ⟨1, hT_bound⟩)

/-- Uniqueness of power series coefficients against `bCert` up to order 28. -/
private lemma power_series_coeff_eq_bCert (a : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r)
    (hsum : ∀ q ∈ Set.Ico (0 : ℝ) r,
      HasSum (fun n : ℕ => a n * (-q) ^ n) (growthRate (1 - q))) :
    ∀ m < 29, (-1 : ℝ) ^ m * a m = (listGetInt bCert m : ℝ) := by
  rcases growthRate_approx_bCert with ⟨A, hA_nn, happrox⟩
  let q₁ : ℝ := min (r / 2) (1 / 196)
  have hq₁_pos : 0 < q₁ := lt_min (by linarith) (by norm_num)
  have hq₁_lt_r : q₁ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hq₁_le196 : q₁ ≤ 1 / 196 := min_le_right _ _
  have hsummable_q₁ : Summable (fun n : ℕ => a n * (-q₁) ^ n) :=
    (hsum q₁ ⟨le_of_lt hq₁_pos, hq₁_lt_r⟩).summable
  have htend0 : Filter.Tendsto (fun n : ℕ => a n * (-q₁) ^ n) Filter.atTop (nhds 0) :=
    hsummable_q₁.tendsto_atTop_zero
  -- Uniform bound |a n * (-q₁)^n| ≤ M_a
  have hM_a : ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ n : ℕ, |a n * (-q₁) ^ n| ≤ M_a := by
    rcases Metric.tendsto_atTop.mp htend0 1 (by norm_num) with ⟨N₀, hN₀⟩
    refine ⟨1 + ∑ k ∈ Finset.range N₀, |a k * (-q₁) ^ k|,
      add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    intro n
    by_cases hn : n < N₀
    · have hle := Finset.single_le_sum (f := fun k => |a k * (-q₁) ^ k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have hdist := hN₀ n (by omega)
      rw [Real.dist_eq, sub_zero] at hdist
      have hnn : 0 ≤ ∑ k ∈ Finset.range N₀, |a k * (-q₁) ^ k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  rcases hM_a with ⟨M_a, hMa_nn, hMa⟩
  -- Power series tail bound for 0 < q ≤ q₁ / 2
  have htail : ∀ (K : ℕ) {q : ℝ}, 0 < q → q ≤ q₁ / 2 →
      |growthRate (1 - q) - ∑ n ∈ Finset.range K, a n * (-q) ^ n| ≤
      (2 * M_a / q₁ ^ K) * q ^ K := by
    intro K q hq_pos hq_half
    have hq_lt_r : q < r := by linarith
    have hhs := hsum q ⟨le_of_lt hq_pos, hq_lt_r⟩
    have hsplit := hhs.summable.sum_add_tsum_nat_add K
    rw [hhs.tsum_eq] at hsplit
    have hsub : growthRate (1 - q) - ∑ n ∈ Finset.range K, a n * (-q) ^ n =
        ∑' k : ℕ, a (k + K) * (-q) ^ (k + K) := by linarith
    rw [hsub]
    have hterm_le : ∀ k : ℕ, |a (k + K) * (-q) ^ (k + K)| ≤ M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k := by
      intro k
      have hq₁_ne : q₁ ≠ 0 := ne_of_gt hq₁_pos
      have heq : |a (k + K) * (-q) ^ (k + K)| = |a (k + K) * (-q₁) ^ (k + K)| * (q / q₁) ^ (k + K) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_neg, abs_of_pos hq_pos, abs_of_pos hq₁_pos,
          div_pow]
        field_simp
      rw [heq, pow_add (q / q₁) k K]
      have hdiv_le : q / q₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq₁_pos (by norm_num)]; linarith
      have hdiv_nn : 0 ≤ q / q₁ := div_nonneg (le_of_lt hq_pos) (le_of_lt hq₁_pos)
      calc |a (k + K) * (-q₁) ^ (k + K)| * ((q / q₁) ^ k * (q / q₁) ^ K)
          ≤ M_a * ((1 / 2 : ℝ) ^ k * (q / q₁) ^ K) := by
            apply mul_le_mul (hMa (k + K)) _ (by positivity) hMa_nn
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdiv_nn hdiv_le k) (by positivity)
        _ = M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k := by ring
    have hsumm_rhs : Summable (fun k : ℕ => M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsumm_norm : Summable (fun k : ℕ => ‖a (k + K) * (-q) ^ (k + K)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hterm_le k)
        hsumm_rhs
    have hnorm_le : |∑' k : ℕ, a (k + K) * (-q) ^ (k + K)| ≤ ∑' k : ℕ, M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k := by
      calc |∑' k : ℕ, a (k + K) * (-q) ^ (k + K)|
          = ‖∑' k : ℕ, a (k + K) * (-q) ^ (k + K)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖a (k + K) * (-q) ^ (k + K)‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' k : ℕ, M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k :=
            hsumm_norm.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm_le k) hsumm_rhs
    have htsum_rhs : ∑' k : ℕ, M_a * (q / q₁) ^ K * (1 / 2 : ℝ) ^ k = (2 * M_a / q₁ ^ K) * q ^ K := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), div_pow]
      ring
    linarith
  -- Strong induction on m < 29
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let B_cert : ℝ := ∑ n ∈ Finset.range 29, |(listGetInt bCert n : ℝ)|
    let C_all : ℝ := (2 * M_a / q₁ ^ (m + 1)) + A + B_cert
    have hCall_nn : 0 ≤ C_all := by
      dsimp only [C_all, B_cert]
      have h1 : 0 ≤ 2 * M_a / q₁ ^ (m + 1) := by positivity
      have h2 : 0 ≤ ∑ n ∈ Finset.range 29, |(listGetInt bCert n : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hbound_q : ∀ q : ℝ, 0 < q → q ≤ q₁ / 2 →
        |(-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)| ≤ C_all * q := by
      intro q hq_pos hq_half
      have hq196 : q ≤ 1 / 196 := by linarith
      have hq1 : q ≤ 1 := by linarith
      have h1 := htail (m + 1) hq_pos hq_half
      have h2 := happrox hq_pos hq196
      -- Split polyEval bCert q at m + 1
      have hpoly_split : polyEval bCert q =
          (∑ n ∈ Finset.range (m + 1), (listGetInt bCert n : ℝ) * q ^ n) +
          ∑ n ∈ Finset.range 29, if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0 := by
        unfold polyEval
        rw [cert_bCert_len]
        have hlow : ∑ n ∈ Finset.range (m + 1), (listGetInt bCert n : ℝ) * q ^ n =
            ∑ n ∈ Finset.range 29, if n < m + 1 then (listGetInt bCert n : ℝ) * q ^ n else 0 := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 29))]
          · apply Finset.sum_congr rfl; intro n hn; rw [if_pos (Finset.mem_range.mp hn)]
          · intro n _ hnot; rw [Finset.mem_range] at hnot; rw [if_neg hnot]
        rw [hlow, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro n _
        by_cases hlt : n < m + 1
        · rw [if_pos hlt, if_neg (by omega), add_zero]
        · rw [if_neg hlt, if_pos (by omega), zero_add]
      -- Bound the upper tail of polyEval bCert q
      have hpoly_tail : |∑ n ∈ Finset.range 29, if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0| ≤
          B_cert * q ^ (m + 1) := by
        calc |∑ n ∈ Finset.range 29, if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0|
            ≤ ∑ n ∈ Finset.range 29, |if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range 29, |(listGetInt bCert n : ℝ)| * q ^ (m + 1) := by
              apply Finset.sum_le_sum; intro n _
              by_cases hge : m + 1 ≤ n
              · rw [if_pos hge, abs_mul, abs_of_pos (pow_pos hq_pos n)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hq_pos) hq1 hge) (abs_nonneg _)
              · rw [if_neg hge, abs_zero]; positivity
          _ = B_cert * q ^ (m + 1) := by rw [← Finset.sum_mul]
      -- Cancel indices < m using IH!
      have hcancel : (∑ n ∈ Finset.range (m + 1), a n * (-q) ^ n) -
          (∑ n ∈ Finset.range (m + 1), (listGetInt bCert n : ℝ) * q ^ n) =
          ((-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)) * q ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ n ∈ Finset.range m, a n * (-q) ^ n =
            ∑ n ∈ Finset.range m, (listGetInt bCert n : ℝ) * q ^ n := by
          apply Finset.sum_congr rfl; intro j hj
          have hj_lt : j < m := Finset.mem_range.mp hj
          rw [← ih j hj_lt (by omega), show (-q) ^ j = (-1 : ℝ) ^ j * q ^ j by rw [← mul_pow]; ring]
          ring
        rw [hprev, show (-q) ^ m = (-1 : ℝ) ^ m * q ^ m by rw [← mul_pow]; ring]
        ring
      have hdiff_id : ((-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)) * q ^ m =
          -(growthRate (1 - q) - ∑ n ∈ Finset.range (m + 1), a n * (-q) ^ n) +
          (growthRate (1 - q) - polyEval bCert q) +
          (∑ n ∈ Finset.range 29, if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0) := by
        rw [← hcancel, hpoly_split]; ring
      have hq29_le : q ^ 29 ≤ q ^ (m + 1) := pow_le_pow_of_le_one (le_of_lt hq_pos) hq1 (by omega)
      have hmul_le : |(-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)| * q ^ m ≤ C_all * q ^ (m + 1) := by
        have h3 : |((-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)) * q ^ m| =
            |(-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)| * q ^ m := by
          rw [abs_mul, abs_of_pos (pow_pos hq_pos m)]
        rw [← h3, hdiff_id]
        have htri1 := abs_add_le
          (-(growthRate (1 - q) - ∑ n ∈ Finset.range (m + 1), a n * (-q) ^ n) +
            (growthRate (1 - q) - polyEval bCert q))
          (∑ n ∈ Finset.range 29, if m + 1 ≤ n then (listGetInt bCert n : ℝ) * q ^ n else 0)
        have htri2 := abs_add_le
          (-(growthRate (1 - q) - ∑ n ∈ Finset.range (m + 1), a n * (-q) ^ n))
          (growthRate (1 - q) - polyEval bCert q)
        rw [abs_neg] at htri2
        have hA_le : A * q ^ 29 ≤ A * q ^ (m + 1) := mul_le_mul_of_nonneg_left hq29_le hA_nn
        dsimp only [C_all]
        linarith
      rw [pow_succ] at hmul_le
      have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
      nlinarith
    by_contra hne
    have hd_pos : 0 < |(-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set d := |(-1 : ℝ) ^ m * a m - (listGetInt bCert m : ℝ)|
    let q : ℝ := min (q₁ / 2) (d / (2 * (C_all + 1)))
    have hq_pos : 0 < q := lt_min (by linarith) (div_pos hd_pos (by linarith))
    have hq_half : q ≤ q₁ / 2 := min_le_left _ _
    have hq_d : q ≤ d / (2 * (C_all + 1)) := min_le_right _ _
    have hle := hbound_q q hq_pos hq_half
    have hlt : C_all * (d / (2 * (C_all + 1))) < d := by
      have hden_pos : 0 < 2 * (C_all + 1) := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith
    have hle2 : C_all * q ≤ C_all * (d / (2 * (C_all + 1))) := mul_le_mul_of_nonneg_left hq_d hCall_nn
    linarith

private theorem main_disproof :
    ¬ (∃ a : ℕ → ℝ,
      (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q ∈ Set.Ico (0 : ℝ) r,
        HasSum (fun n : ℕ => a n * (-q) ^ n) (growthRate (1 - q))) ∧
      (∀ n : ℕ, 0 ≤ a n) ∧
      (∀ n : ℕ, 2 ≤ n → a n ≤ a (n + 1))) := by
  rintro ⟨a, ⟨r, hr0, _, hsum⟩, hnn, _⟩
  have h28 := power_series_coeff_eq_bCert a r hr0 hsum 28 (by omega)
  rw [cert_bCert_28] at h28
  have heven : (-1 : ℝ) ^ (28 : ℕ) = 1 := by norm_num
  rw [heven, one_mul] at h28
  have hnn28 := hnn 28
  norm_num at h28
  linarith

end OMA.P_oeis_a321309

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321309.main) :=
  OMA.P_oeis_a321309.main_disproof
