import OMAReductions.R_arxiv_2609_13666_R1

-- Step arxiv-2609.13666.R1.H2: hypothesis H2 of reduction arxiv-2609.13666.R1
-- Credit: @aren209

open scoped BigOperators

namespace H2Proof

private lemma card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (Finset.univ.filter (fun i : Fin k => i.val < r)).card = r := by
  have h : Finset.univ.filter (fun i : Fin k => i.val < r) =
      (Finset.univ : Finset (Fin r)).image (Fin.castLE hr) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have hinj : Function.Injective (Fin.castLE hr) := by
    intro a b hab
    simp only [Fin.ext_iff, Fin.val_castLE] at hab
    exact Fin.ext hab
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma sum_univ_split {n : ℕ} (K : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ v : Fin n, f v = (∑ v ∈ K, f v) + ∑ v ∈ Kᶜ, f v := by
  have h := Finset.sum_sdiff (Finset.subset_univ K) (f := f)
  rw [Finset.compl_eq_univ_sdiff K]
  linarith only [h]

private lemma sum_inter_sdiff {n : ℕ} (S T : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ v ∈ S ∩ T, f v) + ∑ v ∈ S \ T, f v = ∑ v ∈ S, f v := by
  have h1 : S ∩ T = S.filter (fun v => v ∈ T) := by
    ext v
    simp [Finset.mem_inter, Finset.mem_filter]
  have h2 : S \ T = S.filter (fun v => v ∉ T) := by
    ext v; simp [Finset.mem_sdiff, Finset.mem_filter]
  rw [h1, h2]
  exact Finset.sum_filter_add_sum_filter_not S (fun v => v ∈ T) f

private lemma spectralRadius_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddAbove {a : ℝ | ∃ x : V → ℝ, (∑ v : V, x v ^ 2) = 1 ∧
      a = dotProduct x ((G.adjMatrix ℝ).mulVec x)} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro a ⟨x, hx, rfl⟩
  simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
  calc ∑ u : V, x u * ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * x v
      = ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u : V, ∑ v : V, (x u ^ 2 + x v ^ 2) / 2 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · nlinarith only [sq_nonneg (x u - x v)]
        · positivity
    _ = (Fintype.card V : ℝ) := by
        have h1 : ∀ u : V, ∑ v : V, (x u ^ 2 + x v ^ 2) / 2 =
            (Fintype.card V : ℝ) * (x u ^ 2 / 2) + (∑ v : V, x v ^ 2) / 2 := by
          intro u
          simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.sum_div]
        simp_rw [h1, hx, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hx]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private lemma extremal_adj_inl_inl {k q r : ℕ} (i j : Fin k) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  simp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel_adj]

private lemma extremal_adj_inl_q {k q r : ℕ} (i : Fin k) (j : Fin q) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inl j)) := by
  simp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel_adj]

private lemma extremal_adj_inl_u {k q r : ℕ} (i : Fin k) (u : Unit) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inr u)) ↔
      i.val < r := by
  simp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel_adj]

private lemma extremal_not_adj_inr {k q r : ℕ} (a b : Fin q ⊕ Unit) :
    ¬ (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr a) (Sum.inr b) := by
  simp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel_adj]

private lemma spectralRadius_extremal_ge (k q r : ℕ) (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) :
    let alpha : ℝ := (k : ℝ) * (q : ℝ) + (r : ℝ) ^ 2 / (k : ℝ)
    let lam0 : ℝ := (((k : ℝ) - 1) + Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * alpha)) / 2
    lam0 ≤ OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) := by
  classical
  intro alpha lam0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have halpha_pos : 0 < alpha := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    positivity
  have hdisc_nonneg : 0 ≤ ((k : ℝ) - 1) ^ 2 + 4 * alpha := by positivity
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have hlam0_pos : 0 < lam0 := by
    have hsq : ((k : ℝ) - 1) < Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * alpha) := by
      have h1 : Real.sqrt (((k : ℝ) - 1) ^ 2) < Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * alpha) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [halpha_pos])
      rwa [Real.sqrt_sq hk1_nonneg] at h1
    dsimp only [lam0]
    linarith only [hk1_nonneg, hsq]
  have hlam0_eq : lam0 ^ 2 - ((k : ℝ) - 1) * lam0 = alpha := by
    have hsq : (Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * alpha)) ^ 2 = ((k : ℝ) - 1) ^ 2 + 4 * alpha :=
      Real.sq_sqrt hdisc_nonneg
    dsimp only [lam0]
    nlinarith only [hsq]
  let y : Fin k ⊕ (Fin q ⊕ Unit) → ℝ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => (k : ℝ) / lam0
    | Sum.inr (Sum.inr _) => (r : ℝ) / lam0
  let N : ℝ := ∑ v, y v ^ 2
  have hN_eq : N = (k : ℝ) + (q : ℝ) * ((k : ℝ) / lam0) ^ 2 + ((r : ℝ) / lam0) ^ 2 := by
    dsimp only [N]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp [y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hN_pos : 0 < N := by
    rw [hN_eq]
    positivity
  have hQ_eq : dotProduct y ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ |>.mulVec y) =
      (k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) ^ 2 * (q : ℝ) / lam0 + 2 * (r : ℝ) ^ 2 / lam0 := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    rw [Fintype.sum_sum_type]
    have hleft : ∑ i : Fin k, y (Sum.inl i) * ∑ v,
        (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) v then (1 : ℝ) else 0) * y v =
        (k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) ^ 2 * (q : ℝ) / lam0 + (r : ℝ) ^ 2 / lam0 := by
      have hinner : ∀ i : Fin k, ∑ v,
          (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) v then (1 : ℝ) else 0) * y v =
          ((k : ℝ) - 1) + (q : ℝ) * ((k : ℝ) / lam0) + if i.val < r then (r : ℝ) / lam0 else 0 := by
        intro i
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have s1 : ∑ j : Fin k, (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inl j)
            then (1 : ℝ) else 0) * y (Sum.inl j) = (k : ℝ) - 1 := by
          simp_rw [extremal_adj_inl_inl]
          have hfi : ∑ j : Fin k, (if i ≠ j then (1 : ℝ) else 0) * 1 =
              ((Finset.univ.filter (fun j : Fin k => i ≠ j)).card : ℝ) := by
            simp [Finset.sum_ite]
          change ∑ j : Fin k, (if i ≠ j then (1 : ℝ) else 0) * 1 = (k : ℝ) - 1
          rw [hfi]
          have hcard : (Finset.univ.filter (fun j : Fin k => i ≠ j)).card = k - 1 := by
            have hfe : Finset.univ.filter (fun j : Fin k => i ≠ j) = Finset.univ.erase i := by
              ext j; simp [ne_comm]
            rw [hfe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
        have s2 : ∑ j : Fin q, (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inl j))
            then (1 : ℝ) else 0) * y (Sum.inr (Sum.inl j)) = (q : ℝ) * ((k : ℝ) / lam0) := by
          have ha : ∀ j : Fin q, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inl j)) :=
            extremal_adj_inl_q i
          simp [ha, y]
        have s3 : (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inr ()))
            then (1 : ℝ) else 0) * y (Sum.inr (Sum.inr ())) = if i.val < r then (r : ℝ) / lam0 else 0 := by
          rw [if_congr (extremal_adj_inl_u i ()) rfl rfl]
          split_ifs <;> simp [y]
        rw [s1, s2, s3, add_assoc]
      simp_rw [hinner]
      have hy1 : ∀ i : Fin k, y (Sum.inl i) = 1 := fun _ => rfl
      simp_rw [hy1, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have s4 : ∑ i : Fin k, (if i.val < r then (r : ℝ) / lam0 else 0) = (r : ℝ) * ((r : ℝ) / lam0) := by
        rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt k r hrk.le, nsmul_eq_mul]
      rw [s4]
      ring
    have hright : ∑ a : Fin q ⊕ Unit, y (Sum.inr a) * ∑ v,
        (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr a) v then (1 : ℝ) else 0) * y v =
        (k : ℝ) ^ 2 * (q : ℝ) / lam0 + (r : ℝ) ^ 2 / lam0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      have hq : ∑ j : Fin q, y (Sum.inr (Sum.inl j)) * ∑ v,
          (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) v then (1 : ℝ) else 0) * y v =
          (k : ℝ) ^ 2 * (q : ℝ) / lam0 := by
        have hinner : ∀ j : Fin q, ∑ v,
            (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) v then (1 : ℝ) else 0) * y v =
            (k : ℝ) := by
          intro j
          rw [Fintype.sum_sum_type]
          have s1 : ∑ i : Fin k, (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inl i)
              then (1 : ℝ) else 0) * y (Sum.inl i) = (k : ℝ) := by
            have ha : ∀ i : Fin k, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inl i) :=
              fun i => (extremal_adj_inl_q i j).symm
            simp [ha, y]
          have s2 : ∑ b : Fin q ⊕ Unit,
              (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inr b)
              then (1 : ℝ) else 0) * y (Sum.inr b) = 0 := by
            have ha : ∀ b, ¬ (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl j)) (Sum.inr b) :=
              fun b => extremal_not_adj_inr _ _
            simp [ha]
          rw [s1, s2, add_zero]
        simp_rw [hinner]
        have hyq : ∀ j : Fin q, y (Sum.inr (Sum.inl j)) = (k : ℝ) / lam0 := fun _ => rfl
        simp_rw [hyq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      have hu : y (Sum.inr (Sum.inr ())) * ∑ v,
          (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) v then (1 : ℝ) else 0) * y v =
          (r : ℝ) ^ 2 / lam0 := by
        rw [Fintype.sum_sum_type]
        have s1 : ∑ i : Fin k, (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inl i)
            then (1 : ℝ) else 0) * y (Sum.inl i) = (r : ℝ) := by
          have ha : ∀ i : Fin k, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inl i) ↔
              i.val < r := fun i =>
            ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adj_comm _ _).trans (extremal_adj_inl_u i ())
          have hsum : ∑ i : Fin k, (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inl i)
              then (1 : ℝ) else 0) * y (Sum.inl i) =
              ∑ i : Fin k, if i.val < r then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [if_congr (ha i) rfl rfl]
            simp [y]
          rw [hsum, ← Finset.sum_filter, Finset.sum_const, card_fin_lt k r hrk.le, nsmul_eq_mul, mul_one]
        have s2 : ∑ b : Fin q ⊕ Unit,
            (if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inr b)
            then (1 : ℝ) else 0) * y (Sum.inr b) = 0 := by
          have ha : ∀ b, ¬ (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr ())) (Sum.inr b) :=
            fun b => extremal_not_adj_inr _ _
          simp [ha]
        rw [s1, s2, add_zero]
        change ((r : ℝ) / lam0) * (r : ℝ) = (r : ℝ) ^ 2 / lam0
        ring
      rw [hq, hu]
    rw [hleft, hright]
    ring
  have hQ_val : dotProduct y ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ |>.mulVec y) =
      lam0 * N := by
    rw [hQ_eq, hN_eq]
    have hlam0_ne : lam0 ≠ 0 := hlam0_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have h0 : (k : ℝ) * lam0 ^ 2 - (k : ℝ) * ((k : ℝ) - 1) * lam0 =
        (k : ℝ) ^ 2 * (q : ℝ) + (r : ℝ) ^ 2 := by
      have h := congrArg ((k : ℝ) * ·) hlam0_eq
      dsimp only [alpha] at h
      field_simp at h ⊢
      linarith only [h]
    field_simp
    linarith only [h0]
  let c : ℝ := (Real.sqrt N)⁻¹
  let yhat : Fin k ⊕ (Fin q ⊕ Unit) → ℝ := fun v => c * y v
  have hc_sq : c ^ 2 = N⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hN_pos.le]
  have hyhat_norm : ∑ v, yhat v ^ 2 = 1 := by
    have h1 : ∑ v, yhat v ^ 2 = c ^ 2 * N := by
      simp only [yhat, mul_pow, ← Finset.mul_sum]
      rfl
    rw [h1, hc_sq, inv_mul_cancel₀ hN_pos.ne']
  have hyhat_Q : dotProduct yhat ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ |>.mulVec yhat) =
      lam0 := by
    have h1 : dotProduct yhat ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ |>.mulVec yhat) =
        c ^ 2 * dotProduct y ((OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ |>.mulVec y) := by
      simp only [dotProduct, Matrix.mulVec, yhat]
      calc ∑ u, (c * y u) * ∑ v, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ u v * (c * y v)
          = ∑ u, c ^ 2 * (y u * ∑ v, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ u v * y v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hs : ∑ v, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ u v * (c * y v) =
                c * ∑ v, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ u v * y v := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
            rw [hs]
            ring
        _ = c ^ 2 * ∑ u, y u * ∑ v, (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).adjMatrix ℝ u v * y v := by
            rw [← Finset.mul_sum]
    rw [h1, hQ_val, hc_sq]
    field_simp [hN_pos.ne']
  unfold OMA.S_arxiv_2609_13666.spectralRadius
  exact le_csSup (spectralRadius_bddAbove _) ⟨yhat, hyhat_norm, hyhat_Q.symm⟩

private lemma exists_nonneg_eigenvector (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    let lam := OMA.S_arxiv_2609_13666.spectralRadius G
    ∃ x : Fin n → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v ^ 2 = 1) ∧
      dotProduct x ((G.adjMatrix ℝ).mulVec x) = lam ∧
      (∀ v, ((G.adjMatrix ℝ).mulVec x) v = lam * x v) := by
  intro lam
  let S : Set (Fin n → ℝ) := {x | ∑ v : Fin n, x v ^ 2 = 1}
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2) continuous_const
  have hsub : S ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
    intro x hx v _
    have hsq : x v ^ 2 ≤ 1 := by
      calc x v ^ 2 ≤ ∑ w : Fin n, x w ^ 2 :=
            Finset.single_le_sum (fun w _ => sq_nonneg (x w)) (Finset.mem_univ v)
        _ = 1 := hx
    exact ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hS_compact : IsCompact S := IsCompact.of_isClosed_subset hbox hclosed hsub
  have hS_ne : S.Nonempty := by
    refine ⟨fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0, ?_⟩
    change ∑ v : Fin n, (if v = ⟨0, hn⟩ then (1 : ℝ) else 0) ^ 2 = 1
    simp
  let Q : (Fin n → ℝ) → ℝ := fun x => dotProduct x ((G.adjMatrix ℝ).mulVec x)
  have hQ_cont : Continuous Q := by
    change Continuous fun x : Fin n → ℝ => ∑ u, x u * ∑ v, G.adjMatrix ℝ u v * x v
    refine continuous_finsetSum _ fun u _ =>
      (continuous_apply u).mul (continuous_finsetSum _ fun v _ =>
        continuous_const.mul (continuous_apply v))
  obtain ⟨x0, hx0_mem, hx0_max⟩ := hS_compact.exists_isMaxOn hS_ne hQ_cont.continuousOn
  have hadj : ∀ (d1 d2 : DecidableRel G.Adj),
      @SimpleGraph.adjMatrix ℝ (Fin n) G d1 Real.instZero Real.instOne =
        @SimpleGraph.adjMatrix ℝ (Fin n) G d2 Real.instZero Real.instOne :=
    fun d1 d2 => congrArg (fun d => @SimpleGraph.adjMatrix ℝ (Fin n) G d Real.instZero Real.instOne)
      (Subsingleton.elim d1 d2)
  have hlam_eq : lam = Q x0 := by
    dsimp only [lam, OMA.S_arxiv_2609_13666.spectralRadius]
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · obtain ⟨y, hy⟩ := hS_ne
        exact ⟨Q y, y, hy, by dsimp only [Q]; rw [hadj _ _]⟩
      · rintro a ⟨y, hy, rfl⟩
        have hmx := hx0_max hy
        dsimp only [Q] at hmx
        rwa [hadj _ _]
    · exact le_csSup (@spectralRadius_bddAbove (Fin n) _ G (fun a b => Classical.propDecidable (G.Adj a b)))
        ⟨x0, hx0_mem, by dsimp only [Q]; rw [hadj _ _]⟩
  let x : Fin n → ℝ := fun v => |x0 v|
  have hx_mem : x ∈ S := by
    change ∑ v : Fin n, |x0 v| ^ 2 = 1
    simp only [sq_abs]
    exact hx0_mem
  have hx_le : Q x ≤ lam := by
    rw [hlam_eq]
    exact hx0_max hx_mem
  have hQx0_le : Q x0 ≤ Q x := by
    simp only [Q, dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_le_sum fun u _ => ?_
    calc x0 u * ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * x0 v
        = ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (x0 u * x0 v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (|x0 u| * |x0 v|) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs
          · simpa only [one_mul, ← abs_mul] using le_abs_self (x0 u * x0 v)
          · simp
      _ = x u * ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * x v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by
            dsimp only [x]
            ring
  have hQx_eq : Q x = lam := le_antisymm hx_le (hlam_eq ▸ hQx0_le)
  have hQ_symm : ∀ w1 w2 : Fin n → ℝ,
      dotProduct w1 ((G.adjMatrix ℝ).mulVec w2) = dotProduct w2 ((G.adjMatrix ℝ).mulVec w1) := by
    intro w1 w2
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      simp [huv, hvu]
      ring
    · have hvu : ¬ G.Adj v u := fun h => huv h.symm
      simp [huv, hvu]
  have hQ_quad : ∀ w : Fin n → ℝ, ∀ t : ℝ,
      Q (fun v => x v + t * w v) =
        Q x + 2 * t * dotProduct w ((G.adjMatrix ℝ).mulVec x) + t ^ 2 * Q w := by
    intro w t
    have h1 : Q (fun v => x v + t * w v) =
        Q x + t * dotProduct x ((G.adjMatrix ℝ).mulVec w) +
          t * dotProduct w ((G.adjMatrix ℝ).mulVec x) + t ^ 2 * Q w := by
      simp only [Q, dotProduct, Matrix.mulVec]
      have hexp : ∀ u, (x u + t * w u) * ∑ v, G.adjMatrix ℝ u v * (x v + t * w v) =
          x u * ∑ v, G.adjMatrix ℝ u v * x v +
          t * (x u * ∑ v, G.adjMatrix ℝ u v * w v) +
          t * (w u * ∑ v, G.adjMatrix ℝ u v * x v) +
          t ^ 2 * (w u * ∑ v, G.adjMatrix ℝ u v * w v) := by
        intro u
        have hs : ∑ v, G.adjMatrix ℝ u v * (x v + t * w v) =
            (∑ v, G.adjMatrix ℝ u v * x v) + t * ∑ v, G.adjMatrix ℝ u v * w v := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hs]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hQ_symm x w]
    ring
  have hQ_bound : ∀ y : Fin n → ℝ, Q y ≤ lam * ∑ v, y v ^ 2 := by
    intro y
    by_cases hy0 : ∑ v, y v ^ 2 = 0
    · have hyz : ∀ v, y v = 0 := by
        intro v
        have hle : y v ^ 2 ≤ ∑ w, y w ^ 2 :=
          Finset.single_le_sum (fun w _ => sq_nonneg (y w)) (Finset.mem_univ v)
        nlinarith only [hle, hy0]
      have hQy0 : Q y = 0 := by
        simp [Q, dotProduct, Matrix.mulVec, hyz]
      rw [hQy0, hy0, mul_zero]
    · have hpos : 0 < ∑ v, y v ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun v _ => sq_nonneg (y v)) (Ne.symm hy0)
      let c := (Real.sqrt (∑ v, y v ^ 2))⁻¹
      let z := fun v => c * y v
      have hz_mem : z ∈ S := by
        change ∑ v, (c * y v) ^ 2 = 1
        simp only [mul_pow, ← Finset.mul_sum]
        have hcsq : c ^ 2 = (∑ v, y v ^ 2)⁻¹ := by
          dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
        rw [hcsq, inv_mul_cancel₀ hpos.ne']
      have hQz : Q z ≤ lam := hlam_eq ▸ hx0_max hz_mem
      have hQz_eq : Q z = c ^ 2 * Q y := by
        simp only [Q, dotProduct, Matrix.mulVec, z]
        calc ∑ u, (c * y u) * ∑ v, G.adjMatrix ℝ u v * (c * y v)
            = ∑ u, c ^ 2 * (y u * ∑ v, G.adjMatrix ℝ u v * y v) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hs : ∑ v, G.adjMatrix ℝ u v * (c * y v) =
                  c * ∑ v, G.adjMatrix ℝ u v * y v := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun v _ => by ring
              rw [hs]; ring
          _ = c ^ 2 * ∑ u, y u * ∑ v, G.adjMatrix ℝ u v * y v := by rw [← Finset.mul_sum]
      have hc_pos : 0 < c ^ 2 := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hpos.le]
        positivity
      rw [hQz_eq] at hQz
      have hmul := mul_le_mul_of_nonneg_left hQz (inv_nonneg.mpr hc_pos.le)
      have hcsq : c ^ 2 = (∑ v, y v ^ 2)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, hcsq, inv_inv] at hmul
      linarith only [hmul]
  have heig_dot : ∀ w : Fin n → ℝ,
      dotProduct w ((G.adjMatrix ℝ).mulVec x) = lam * dotProduct w x := by
    intro w
    let b := dotProduct w ((G.adjMatrix ℝ).mulVec x) - lam * dotProduct w x
    let a := Q w - lam * ∑ v, w v ^ 2
    have hpoly : ∀ t : ℝ, 2 * t * b + t ^ 2 * a ≤ 0 := by
      intro t
      have h1 := hQ_bound (fun v => x v + t * w v)
      rw [hQ_quad w t, hQx_eq] at h1
      have hnorm : ∑ v, (x v + t * w v) ^ 2 =
          1 + 2 * t * dotProduct w x + t ^ 2 * ∑ v, w v ^ 2 := by
        have hxnorm : ∑ v, x v ^ 2 = 1 := hx_mem
        have hexp : ∀ v, (x v + t * w v) ^ 2 = x v ^ 2 + 2 * t * (w v * x v) + t ^ 2 * w v ^ 2 := by
          intro v; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hxnorm]
        rfl
      rw [hnorm] at h1
      dsimp only [b, a]
      linarith only [h1]
    have hb0 : b = 0 := by
      by_contra hne
      let t := b / (2 * (|a| + 1))
      have hle := hpoly t
      have hden : 0 < |a| + 1 := by positivity
      have ha_le : -(|a| + 1) ≤ a := by
        have := neg_abs_le a; linarith only [this]
      have hval : 2 * t * b + t ^ 2 * a =
          b ^ 2 / (4 * (|a| + 1) ^ 2) * (4 * (|a| + 1) + a) := by
        dsimp only [t]; field_simp; ring
      have hpos1 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hpos2 : 0 < 4 * (|a| + 1) + a := by linarith only [ha_le, abs_nonneg a]
      have hpos3 : 0 < 4 * (|a| + 1) ^ 2 := by positivity
      rw [hval] at hle
      have hpos_all : 0 < b ^ 2 / (4 * (|a| + 1) ^ 2) * (4 * (|a| + 1) + a) := by positivity
      linarith only [hle, hpos_all]
    dsimp only [b] at hb0
    linarith only [hb0]
  refine ⟨x, fun v => abs_nonneg _, hx_mem, hQx_eq, fun v => ?_⟩
  have hv := heig_dot (Pi.single v 1)
  simpa [dotProduct, Pi.single_apply] using hv

private lemma spectralRadius_sq_le_two_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (hx : ∑ v, x v ^ 2 = 1) :
    (dotProduct x ((G.adjMatrix ℝ).mulVec x)) ^ 2 ≤ 2 * (G.edgeSet.ncard : ℝ) := by
  have hQ : dotProduct x ((G.adjMatrix ℝ).mulVec x) =
      ∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * (x p.1 * x p.2) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => if G.Adj p.1 p.2 then (1 : ℝ) else 0) (fun p => x p.1 * x p.2)
  have hA : ∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) ^ 2 =
      2 * (G.edgeSet.ncard : ℝ) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (1 : ℝ) else 0) ^ 2 =
        (G.degree u : ℝ) := by
      intro u
      have hf : ∑ v : Fin n, (if G.Adj u v then (1 : ℝ) else 0) ^ 2 =
          ∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> norm_num
      rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    have he : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [he, Nat.cast_mul, Nat.cast_two]
  have hx2 : ∑ p : Fin n × Fin n, (x p.1 * x p.2) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum, hx, mul_one]
    exact hx
  rw [hQ]
  calc (∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * (x p.1 * x p.2)) ^ 2
      ≤ (∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) ^ 2) *
          (∑ p : Fin n × Fin n, (x p.1 * x p.2) ^ 2) := hcs
    _ = 2 * (G.edgeSet.ncard : ℝ) := by rw [hA, hx2, mul_one]

private lemma no_deg_ge_k_of_wheelFree {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hfree : OMA.S_arxiv_2609_13666.IsWheelFree k G)
    (K : Finset (Fin n)) (T : Finset (Fin n)) (hTK : T ⊆ K)
    [DecidableRel G.Adj]
    (hVT : k ≤ (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = T)).card) :
    ∀ u ∈ T, (T.filter (fun t => G.Adj u t)).card ≤ k - 1 := by
  intro u hu
  by_contra hcon
  have hge : k ≤ (T.filter (fun t => G.Adj u t)).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hVT
  let fA : Fin k ↪ Fin n := (A.orderEmbOfFin hAcard).toEmbedding
  let fB : Fin k ↪ Fin n := (B.orderEmbOfFin hBcard).toEmbedding
  have hfAmem : ∀ i, fA i ∈ A := fun i => Finset.orderEmbOfFin_mem A hAcard i
  have hfBmem : ∀ i, fB i ∈ B := fun i => Finset.orderEmbOfFin_mem B hBcard i
  let col := SimpleGraph.cycleGraph.bicoloring_of_even (2 * k) (even_two_mul k)
  have hcol_iff : ∀ i : Fin (2 * k), col i = true ↔ i.val % 2 = 0 := by
    intro i
    change decide (i.val % 2 = 0) = true ↔ i.val % 2 = 0
    simp
  let g : Unit ⊕ Fin (2 * k) → Fin n := fun x =>
    match x with
    | Sum.inl _ => u
    | Sum.inr i =>
      if h : i.val % 2 = 0 then fA ⟨i.val / 2, by have := i.isLt; omega⟩
      else fB ⟨i.val / 2, by have := i.isLt; omega⟩
  have hfAT : ∀ i, fA i ∈ T := fun i => (Finset.mem_filter.mp (hAsub (hfAmem i))).1
  have hfAadj : ∀ i, G.Adj u (fA i) := fun i => (Finset.mem_filter.mp (hAsub (hfAmem i))).2
  have hfBnotin : ∀ i, fB i ∉ K :=
    fun i => Finset.mem_compl.mp (Finset.mem_filter.mp (hBsub (hfBmem i))).1
  have hfBadj : ∀ i, ∀ t ∈ T, G.Adj (fB i) t := by
    intro i t ht
    have hfilt := (Finset.mem_filter.mp (hBsub (hfBmem i))).2
    rw [← hfilt] at ht
    exact (Finset.mem_filter.mp ht).2
  have hinj : Function.Injective g := by
    rintro (a | i) (b | j) hab
    · rfl
    · dsimp only [g] at hab
      split_ifs at hab with hj
      · have hne := (hfAadj ⟨j.val / 2, by have := j.isLt; omega⟩).ne
        exact absurd hab hne
      · have huK : u ∈ K := hTK hu
        rw [hab] at huK
        exact absurd huK (hfBnotin _)
    · dsimp only [g] at hab
      split_ifs at hab with hi
      · have hne := (hfAadj ⟨i.val / 2, by have := i.isLt; omega⟩).ne
        exact absurd hab.symm hne
      · have huK : u ∈ K := hTK hu
        rw [← hab] at huK
        exact absurd huK (hfBnotin _)
    · dsimp only [g] at hab
      congr 1
      split_ifs at hab with hi hj
      · have hij := congrArg Fin.val (fA.injective hab)
        dsimp only at hij
        exact Fin.ext (by omega)
      · have hK : fA ⟨i.val / 2, by have := i.isLt; omega⟩ ∈ K := hTK (hfAT _)
        rw [hab] at hK
        exact absurd hK (hfBnotin _)
      · have hK : fA ⟨j.val / 2, by have := j.isLt; omega⟩ ∈ K := hTK (hfAT _)
        rw [← hab] at hK
        exact absurd hK (hfBnotin _)
      · have hij := congrArg Fin.val (fB.injective hab)
        dsimp only at hij
        exact Fin.ext (by omega)
  apply hfree
  refine ⟨⟨g, hinj⟩, ?_⟩
  intro x y hxy
  unfold OMA.S_arxiv_2609_13666.Wheel at hxy
  rw [SimpleGraph.fromRel_adj] at hxy
  rcases hxy with ⟨hne, hxy | hxy⟩
  · rcases x with _ | i <;> rcases y with _ | j
    · exact absurd rfl hne
    · change G.Adj (g (Sum.inl ())) (g (Sum.inr j))
      dsimp only [g]
      split_ifs with hj
      · exact hfAadj _
      · exact (hfBadj _ u hu).symm
    · exact (hxy : False).elim
    · have hvalid := col.valid hxy
      change G.Adj (g (Sum.inr i)) (g (Sum.inr j))
      dsimp only [g]
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · exfalso
        have ci : col i = true := (hcol_iff i).mpr hi
        have cj : col j = true := (hcol_iff j).mpr hj
        exact hvalid (ci.trans cj.symm)
      · rw [dif_pos hi, dif_neg hj]
        exact (hfBadj _ _ (hfAT _)).symm
      · rw [dif_neg hi, dif_pos hj]
        exact hfBadj _ _ (hfAT _)
      · exfalso
        have ci : col i = false := Bool.eq_false_iff.mpr fun hc => hi ((hcol_iff i).mp hc)
        have cj : col j = false := Bool.eq_false_iff.mpr fun hc => hj ((hcol_iff j).mp hc)
        exact hvalid (ci.trans cj.symm)
  · rcases x with _ | i <;> rcases y with _ | j
    · exact absurd rfl hne
    · exact (hxy : False).elim
    · change G.Adj (g (Sum.inr i)) (g (Sum.inl ()))
      dsimp only [g]
      split_ifs with hi
      · exact (hfAadj _).symm
      · exact hfBadj _ u hu
    · have hvalid := col.valid hxy
      change G.Adj (g (Sum.inr i)) (g (Sum.inr j))
      dsimp only [g]
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · exfalso
        have ci : col i = true := (hcol_iff i).mpr hi
        have cj : col j = true := (hcol_iff j).mpr hj
        exact hvalid (cj.trans ci.symm)
      · rw [dif_pos hi, dif_neg hj]
        exact (hfBadj _ _ (hfAT _)).symm
      · rw [dif_neg hi, dif_pos hj]
        exact hfBadj _ _ (hfAT _)
      · exfalso
        have ci : col i = false := Bool.eq_false_iff.mpr fun hc => hi ((hcol_iff i).mp hc)
        have cj : col j = false := Bool.eq_false_iff.mpr fun hc => hj ((hcol_iff j).mp hc)
        exact hvalid (cj.trans ci.symm)

private lemma sum_ncard_edges_within {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    2 * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S} =
      ∑ w ∈ S, ∑ t ∈ S, if G.Adj w t then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : {e : Sym2 (Fin n) | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ (∅ : Finset (Fin n))} = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hmem
        have hx := hmem x (Sym2.mem_mk_left x y)
        simp at hx
    rw [he, Set.ncard_empty, mul_zero, Finset.sum_empty]
  | insert a S ha ih =>
    have hsplit : {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ insert a S} =
        {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S} ∪
          (((S.filter (fun t => G.Adj a t)).image (fun t => s(a, t))) : Set (Sym2 (Fin n))) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Set.mem_union, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
        constructor
        · rintro ⟨hxy, hmem⟩
          have hx := hmem x (Sym2.mem_mk_left x y)
          have hy := hmem y (Sym2.mem_mk_right x y)
          rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
          · exact absurd rfl hxy.ne
          · exact Or.inr ⟨y, ⟨hyS, hxy⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨hxS, hxy.symm⟩, Sym2.eq_swap⟩
          · refine Or.inl ⟨hxy, fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        · rintro (⟨hxy, hmem⟩ | ⟨t, ⟨htS, hat⟩, hte⟩)
          · exact ⟨hxy, fun v hv => Or.inr (hmem v hv)⟩
          · rcases Sym2.eq_iff.mp hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hat, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr htS⟩
            · exact ⟨hat.symm, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact Or.inr htS
                · exact Or.inl rfl⟩
    have hdisj : Disjoint {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S}
        (((S.filter (fun t => G.Adj a t)).image (fun t => s(a, t))) : Set (Sym2 (Fin n))) := by
      rw [Set.disjoint_left]
      rintro e ⟨_, hmem⟩ he2
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at he2
      rcases he2 with ⟨t, _, rfl⟩
      exact ha (hmem a (Sym2.mem_mk_left a t))
    have hinj : Set.InjOn (fun t => s(a, t)) (S.filter (fun t => G.Adj a t)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      rcases Sym2.eq_iff.mp hxy with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (fun he => ha (he ▸ hy.1))
    rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    have hsum_ins : ∑ w ∈ insert a S, ∑ t ∈ insert a S, (if G.Adj w t then 1 else 0) =
        (∑ w ∈ S, ∑ t ∈ S, if G.Adj w t then 1 else 0) +
          2 * (S.filter (fun t => G.Adj a t)).card := by
      rw [Finset.sum_insert ha]
      have hrow : ∑ t ∈ insert a S, (if G.Adj a t then (1 : ℕ) else 0) =
          (S.filter (fun t => G.Adj a t)).card := by
        rw [Finset.sum_insert ha, if_neg (G.loopless.irrefl a), zero_add, ← Finset.sum_filter,
          Finset.sum_const, smul_eq_mul, mul_one]
      have hcol : ∑ w ∈ S, ∑ t ∈ insert a S, (if G.Adj w t then (1 : ℕ) else 0) =
          (∑ w ∈ S, ∑ t ∈ S, if G.Adj w t then 1 else 0) +
            (S.filter (fun t => G.Adj a t)).card := by
        have hstep : ∀ w ∈ S, ∑ t ∈ insert a S, (if G.Adj w t then (1 : ℕ) else 0) =
            (if G.Adj w a then 1 else 0) + ∑ t ∈ S, if G.Adj w t then 1 else 0 :=
          fun w _ => Finset.sum_insert ha
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have hcol1 : ∑ w ∈ S, (if G.Adj w a then (1 : ℕ) else 0) =
            (S.filter (fun t => G.Adj a t)).card := by
          have hs : ∑ w ∈ S, (if G.Adj w a then (1 : ℕ) else 0) =
              ∑ w ∈ S, if G.Adj a w then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [if_congr (G.adj_comm w a) rfl rfl]
          rw [hs, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hcol1, add_comm]
      rw [hrow, hcol]
      ring
    rw [mul_add, ih, hsum_ins]

private lemma edge_partition_cover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : Finset (Fin n)) (hKcov : ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K) :
    G.edgeSet.ncard = Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K} +
      ∑ S ∈ K.powerset, (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card * S.card := by
  have hunion : G.edgeSet = {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K} ∪
      {e | e ∈ G.edgeSet ∧ (∃ v ∈ e, v ∈ K) ∧ ∃ v ∈ e, v ∉ K} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Set.mem_union]
      constructor
      · intro hab
        by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
        · refine Or.inl ⟨hab, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        · exact Or.inr ⟨hab, ⟨a, Sym2.mem_mk_left a b, ha⟩, ⟨b, Sym2.mem_mk_right a b, hb⟩⟩
        · exact Or.inr ⟨hab, ⟨b, Sym2.mem_mk_right a b, hb⟩, ⟨a, Sym2.mem_mk_left a b, ha⟩⟩
        · exfalso
          rcases hKcov a b hab with h | h <;> contradiction
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K}
      {e | e ∈ G.edgeSet ∧ (∃ v ∈ e, v ∈ K) ∧ ∃ v ∈ e, v ∉ K} := by
    rw [Set.disjoint_left]
    rintro e ⟨_, h1⟩ ⟨_, _, ⟨w, hw, hwK⟩⟩
    exact hwK (h1 w hw)
  conv_lhs => rw [hunion]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    OMA.R_arxiv_2609_13666_R1.ncard_edges_cross G K]
  congr 1
  have hnbr : ∀ z, Set.ncard {t | t ∈ K ∧ G.Adj z t} = (K.filter (fun t => G.Adj z t)).card :=
    fun z => OMA.R_arxiv_2609_13666_R1.ncard_nbrs_eq G K z
  have hsum_nbr : ∑ z ∈ Kᶜ, Set.ncard {t | t ∈ K ∧ G.Adj z t} =
      ∑ z ∈ Kᶜ, (K.filter (fun t => G.Adj z t)).card :=
    Finset.sum_congr rfl fun z _ => hnbr z
  rw [hsum_nbr]
  have hmaps : ∀ z ∈ Kᶜ, K.filter (fun t => G.Adj z t) ∈ K.powerset :=
    fun z _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hconst : ∑ z ∈ Kᶜ.filter (fun z => K.filter (fun t => G.Adj z t) = S),
      (K.filter (fun t => G.Adj z t)).card =
      ∑ _z ∈ Kᶜ.filter (fun z => K.filter (fun t => G.Adj z t) = S), S.card := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.mp hz).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]

private lemma sum_edges_within_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K T : Finset (Fin n)) (hTK : T ⊆ K) :
    Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ T} +
      ∑ i ∈ K \ T, (T.filter (fun t => G.Adj i t)).card ≤
      Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K} := by
  have hsum : ∑ i ∈ K \ T, (T.filter (fun t => G.Adj i t)).card =
      (((K \ T) ×ˢ T).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2))
      ((((K \ T) ×ˢ T).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)) : Set (Fin n × Fin n)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_sdiff, Set.mem_ofPred_eq] at hab hcd
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hcd.1.2 hab.1.1.2
  rw [hsum, ← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  rw [← Set.ncard_union_eq]
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro e (⟨he, hT⟩ | he)
    · exact ⟨he, fun v hv => hTK (hT v hv)⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff] at he
      rcases he with ⟨⟨a, b⟩, ⟨⟨⟨haK, _⟩, hbT⟩, hab⟩, rfl⟩
      refine ⟨hab, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact haK
      · exact hTK hbT
  · rw [Set.disjoint_left]
    rintro e ⟨_, hT⟩ he2
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_sdiff] at he2
    rcases he2 with ⟨⟨a, b⟩, ⟨⟨⟨_, haT⟩, _⟩, _⟩, rfl⟩
    exact haT (hT a (Sym2.mem_mk_left a b))

private lemma sq_sum_diff_identity {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ) :
    2 * ((S.card : ℝ) * ∑ i ∈ S, u i ^ 2 - (∑ i ∈ S, u i) ^ 2) =
      ∑ a ∈ S, ∑ b ∈ S, (u a - u b) ^ 2 := by
  have hexp : ∀ a b : Fin n, (u a - u b) ^ 2 = u a ^ 2 - 2 * (u a * u b) + u b ^ 2 :=
    fun a b => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a ∈ S, ∑ _b ∈ S, u a ^ 2 = (S.card : ℝ) * ∑ a ∈ S, u a ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ a ∈ S, ∑ b ∈ S, 2 * (u a * u b) = 2 * (∑ a ∈ S, u a) ^ 2 := by
    calc ∑ a ∈ S, ∑ b ∈ S, 2 * (u a * u b)
        = ∑ a ∈ S, (2 * u a) * ∑ b ∈ S, u b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a ∈ S, 2 * u a) * ∑ b ∈ S, u b := by rw [← Finset.sum_mul]
      _ = 2 * (∑ a ∈ S, u a) ^ 2 := by rw [← Finset.mul_sum, sq]; ring
  have h3 : ∑ _a ∈ S, ∑ b ∈ S, u b ^ 2 = (S.card : ℝ) * ∑ b ∈ S, u b ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, h3]
  ring

private lemma subset_norm_defect {n : ℕ} (K S : Finset (Fin n)) (hSK : S ⊆ K) (u : Fin n → ℝ)
    (hu : ∑ i ∈ K, u i ^ 2 = 1) :
    (S.card : ℝ) - (∑ i ∈ S, u i) ^ 2 =
      (S.card : ℝ) * ∑ i ∈ K \ S, u i ^ 2 +
        (1 / 2 : ℝ) * ∑ a ∈ S, ∑ b ∈ S, (u a - u b) ^ 2 := by
  have hsplit : ∑ i ∈ K, u i ^ 2 = (∑ i ∈ S, u i ^ 2) + ∑ i ∈ K \ S, u i ^ 2 := by
    rw [← Finset.sum_sdiff hSK, add_comm]
  have h1 : (S.card : ℝ) = (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 + (S.card : ℝ) * ∑ i ∈ K \ S, u i ^ 2 := by
    calc (S.card : ℝ) = (S.card : ℝ) * ∑ i ∈ K, u i ^ 2 := by rw [hu, mul_one]
      _ = (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 + (S.card : ℝ) * ∑ i ∈ K \ S, u i ^ 2 := by
        rw [hsplit, mul_add]
  have hid := sq_sum_diff_identity S u
  linarith only [h1, hid]

private lemma eigen_core_identity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : Finset (Fin n)) (hKcov : ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K)
    (x : Fin n → ℝ) (hx_nonneg : ∀ v, 0 ≤ x v) (hx_norm : ∑ v, x v ^ 2 = 1)
    (lam : ℝ) (hlam_pos : 0 < lam)
    (heig : ∀ v, ((G.adjMatrix ℝ).mulVec x) v = lam * x v) :
    let sK := Real.sqrt (∑ v ∈ K, x v ^ 2)
    let u : Fin n → ℝ := fun v => x v / sK
    0 < sK ∧ (∀ v, 0 ≤ u v) ∧ (∑ v ∈ K, u v ^ 2 = 1) ∧
      (∀ i ∈ K, lam * u i = (∑ j ∈ K, if G.Adj i j then u j else 0) +
        (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * ∑ t ∈ S, u t) ∧
      (lam ^ 2 - lam * ∑ w ∈ K, ∑ t ∈ K, (if G.Adj w t then u w * u t else 0) =
        ∑ S ∈ K.powerset,
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) *
            (∑ t ∈ S, u t) ^ 2) := by
  intro sK u
  have hsumK_pos : 0 < ∑ v ∈ K, x v ^ 2 := by
    by_contra hle
    push Not at hle
    have hsumK0 : ∑ v ∈ K, x v ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun v _ => sq_nonneg (x v))
    have hxK0 : ∀ v ∈ K, x v = 0 := by
      intro v hv
      have hle2 : x v ^ 2 ≤ ∑ w ∈ K, x w ^ 2 :=
        Finset.single_le_sum (fun w _ => sq_nonneg (x w)) hv
      nlinarith only [hle2, hsumK0, sq_nonneg (x v)]
    have hxall0 : ∀ v, x v = 0 := by
      intro v
      by_cases hvK : v ∈ K
      · exact hxK0 v hvK
      · have he := heig v
        simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply] at he
        have hzero : ∑ w : Fin n, (if G.Adj v w then (1 : ℝ) else 0) * x w = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          split_ifs with hvw
          · have hwK : w ∈ K := (hKcov v w hvw).resolve_left hvK
            rw [hxK0 w hwK, mul_zero]
          · simp
        rw [hzero] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hlam_pos.ne'
    have hnorm0 : ∑ v : Fin n, x v ^ 2 = 0 := Finset.sum_eq_zero fun v _ => by simp [hxall0 v]
    linarith only [hx_norm, hnorm0]
  have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hsumK_pos
  have hu_nonneg : ∀ v, 0 ≤ u v := fun v => div_nonneg (hx_nonneg v) hsK_pos.le
  have hu_norm : ∑ v ∈ K, u v ^ 2 = 1 := by
    dsimp only [u]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hsumK_pos.le, div_self hsumK_pos.ne']
  have hv_out : ∀ v ∉ K, lam * u v = ∑ t ∈ K.filter (fun t => G.Adj v t), u t := by
    intro v hvK
    have he := heig v
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply] at he
    have hsplit : ∑ w : Fin n, (if G.Adj v w then (1 : ℝ) else 0) * x w =
        ∑ w ∈ K, if G.Adj v w then x w else 0 := by
      rw [sum_univ_split K]
      have hcomp : ∑ w ∈ Kᶜ, (if G.Adj v w then (1 : ℝ) else 0) * x w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        split_ifs with hvw
        · exfalso
          exact (Finset.mem_compl.mp hw) ((hKcov v w hvw).resolve_left hvK)
        · simp
      rw [hcomp, add_zero]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hsplit] at he
    have hdiv : lam * (x v / sK) = (∑ w ∈ K, if G.Adj v w then x w else 0) / sK := by
      rw [he]; ring
    dsimp only [u]
    rw [hdiv, Finset.sum_div]
    have hite : ∑ w ∈ K, (if G.Adj v w then x w else 0) / sK =
        ∑ w ∈ K, if G.Adj v w then x w / sK else 0 :=
      Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    rw [hite, ← Finset.sum_filter]
  have hmaps : ∀ v ∈ Kᶜ, K.filter (fun t => G.Adj v t) ∈ K.powerset :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have heig_K : ∀ i ∈ K, lam * u i = (∑ j ∈ K, if G.Adj i j then u j else 0) +
      (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
        ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * ∑ t ∈ S, u t := by
    intro i hiK
    have he := heig i
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply] at he
    have hdiv : lam * u i = ∑ w : Fin n, if G.Adj i w then u w else 0 := by
      have h1 : lam * (x i / sK) = (lam * x i) / sK := by ring
      dsimp only [u]
      rw [h1, ← he, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp [div_eq_mul_inv]
    rw [hdiv, sum_univ_split K]
    congr 1
    have hout : ∑ v ∈ Kᶜ, (if G.Adj i v then u v else 0) =
        (1 / lam) * ∑ v ∈ Kᶜ, if G.Adj i v then ∑ t ∈ K.filter (fun t => G.Adj v t), u t else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with hiv
      · have hlv := hv_out v (Finset.mem_compl.mp hv)
        have : u v = (1 / lam) * ∑ t ∈ K.filter (fun t => G.Adj v t), u t := by
          rw [← hlv]; field_simp [hlam_pos.ne']
        exact this
      · ring
    rw [hout]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h1 : ∑ S ∈ K.powerset with i ∈ S,
        ∑ v ∈ Kᶜ with K.filter (fun t => G.Adj v t) = S,
          (if G.Adj i v then ∑ t ∈ K.filter (fun t => G.Adj v t), u t else 0) =
        ∑ S ∈ K.powerset,
          ∑ v ∈ Kᶜ with K.filter (fun t => G.Adj v t) = S,
            (if G.Adj i v then ∑ t ∈ K.filter (fun t => G.Adj v t), u t else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not K.powerset (fun S => i ∈ S)]
      have h0 : ∑ S ∈ K.powerset.filter (fun S => i ∉ S),
          ∑ v ∈ Kᶜ with K.filter (fun t => G.Adj v t) = S,
            (if G.Adj i v then ∑ t ∈ K.filter (fun t => G.Adj v t), u t else 0) = 0 := by
        refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun v hv => ?_
        have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
        have hfv : K.filter (fun t => G.Adj v t) = S := (Finset.mem_filter.mp hv).2
        have hnot : ¬ G.Adj i v := by
          intro hiv
          apply hiS
          rw [← hfv]
          exact Finset.mem_filter.mpr ⟨hiK, hiv.symm⟩
        rw [if_neg hnot]
      rw [h0, add_zero]
    rw [← h1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    have hconst : ∑ v ∈ Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S),
        (if G.Adj i v then ∑ t ∈ K.filter (fun t => G.Adj v t), u t else 0) =
        ∑ _v ∈ Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S), ∑ t ∈ S, u t := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hfv : K.filter (fun t => G.Adj v t) = S := (Finset.mem_filter.mp hv).2
      have hiv : G.Adj i v := by
        have hiF : i ∈ K.filter (fun t => G.Adj v t) := hfv ▸ hiS
        exact (Finset.mem_filter.mp hiF).2.symm
      rw [if_pos hiv, hfv]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hid : lam ^ 2 - lam * ∑ w ∈ K, ∑ t ∈ K, (if G.Adj w t then u w * u t else 0) =
      ∑ S ∈ K.powerset,
        ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) *
          (∑ t ∈ S, u t) ^ 2 := by
    have hsum1 : ∑ i ∈ K, u i * (lam * u i) = lam := by
      calc ∑ i ∈ K, u i * (lam * u i) = lam * ∑ i ∈ K, u i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam := by rw [hu_norm, mul_one]
    have hsum2 : ∑ i ∈ K, u i * ((∑ j ∈ K, if G.Adj i j then u j else 0) +
        (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * ∑ t ∈ S, u t) =
        (∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0) +
          (1 / lam) * ∑ S ∈ K.powerset,
            ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) *
              (∑ t ∈ S, u t) ^ 2 := by
      have hexp1 : ∀ i ∈ K, u i * ((∑ j ∈ K, if G.Adj i j then u j else 0) +
          (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
            ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * ∑ t ∈ S, u t) =
          (∑ j ∈ K, if G.Adj i j then u i * u j else 0) +
          (1 / lam) * ∑ S ∈ K.powerset,
            if i ∈ S then
              ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * (u i * ∑ t ∈ S, u t)
            else 0 := by
        intro i _
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · rw [Finset.mul_sum]
          have hs : ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
              u i * (((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * ∑ t ∈ S, u t) =
              ∑ S ∈ K.powerset,
                if i ∈ S then
                  ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * (u i * ∑ t ∈ S, u t)
                else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => by ring
          rw [← hs, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
      rw [Finset.sum_congr rfl hexp1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSK : S ⊆ K := Finset.mem_powerset.mp hS
      have hsplit : ∑ i ∈ K, (if i ∈ S then
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * (u i * ∑ t ∈ S, u t)
          else 0) =
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) * (∑ t ∈ S, u t) ^ 2 := by
        rw [← Finset.sum_filter]
        have hf : K.filter (fun i => i ∈ S) = S := by
          ext v
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hv => hSK hv
        rw [hf, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      exact hsplit
    have heq : lam = (∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0) +
        (1 / lam) * ∑ S ∈ K.powerset,
          ((Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card : ℝ) *
            (∑ t ∈ S, u t) ^ 2 := by
      conv_lhs => rw [← hsum1]
      conv_rhs => rw [← hsum2]
      exact Finset.sum_congr rfl fun i hi => congrArg (u i * ·) (heig_K i hi)
    have hmul := congrArg (lam * ·) heq
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam_pos.ne', one_mul] at hmul
    have hlam2 : lam ^ 2 = lam * lam := sq lam
    linarith only [hmul, hlam2]
  exact ⟨hsK_pos, hu_nonneg, hu_norm, heig_K, hid⟩

private lemma stepA_regular_and_defect {n k C : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hKC_pos : 1 ≤ C)
    (K T : Finset (Fin n)) (hTK : T ⊆ K) (hKC : K.card ≤ C) (hT_pos : 1 ≤ T.card)
    (u : Fin n → ℝ) (hu_nn : ∀ v, 0 ≤ u v) (hu_norm : ∑ v ∈ K, u v ^ 2 = 1)
    (hdeg_T : ∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card ≤ k - 1)
    (hstepA : (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 +
        (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T, (u a - u b) ^ 2 ≤ (1 / (100 * ((C : ℝ) + 1) ^ 4)) ^ 2)
    (hquadK_ge : (k : ℝ) - 1 - 1 / (10 * (C : ℝ)) ≤
      ∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0) :
    let eT : ℕ := Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ T}
    2 * eT = T.card * (k - 1) ∧
      (∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card = k - 1) ∧
      k ≤ T.card ∧
      (∀ S ∈ K.powerset, S ≠ T → S ≠ ∅ → (1 / 3 : ℝ) ≤ (S.card : ℝ) - (∑ i ∈ S, u i) ^ 2) := by
  intro eT
  let CR : ℝ := (C : ℝ)
  let kR : ℝ := (k : ℝ)
  let eta : ℝ := 1 / (100 * (CR + 1) ^ 4)
  have hCR_ge : 1 ≤ CR := by dsimp only [CR]; exact_mod_cast hKC_pos
  have hkR_ge : 3 ≤ kR := by dsimp only [kR]; exact_mod_cast hk
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have heta_le_1 : eta ≤ 1 := by
    dsimp only [eta]
    rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ CR + 1 := by linarith only [hCR_ge]
    have h4 : (1 : ℝ) ≤ (CR + 1) ^ 4 := one_le_pow₀ h1
    linarith only [h4]
  have hT_card_le_C : T.card ≤ C := le_trans (Finset.card_le_card hTK) hKC
  have hTc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos
  have hTc_ge : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT_pos
  have hTc_le : (T.card : ℝ) ≤ CR := by dsimp only [CR]; exact_mod_cast hT_card_le_C
  have hR_sum_sq : ∑ i ∈ K \ T, u i ^ 2 ≤ eta ^ 2 := by
    have hnn1 : 0 ≤ ∑ i ∈ K \ T, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ a ∈ T, ∑ b ∈ T, (u a - u b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hstepA, hTc_ge, hnn1, hnn2]
  have hT_diff_sq : ∑ a ∈ T, ∑ b ∈ T, (u a - u b) ^ 2 ≤ 2 * eta ^ 2 := by
    have hnn1 : 0 ≤ (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hstepA, hnn1]
  have hu_out_le : ∀ i ∈ K \ T, u i ≤ eta := by
    intro i hi
    have hsq : u i ^ 2 ≤ eta ^ 2 := le_trans
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi) hR_sum_sq
    nlinarith only [hsq, hu_nn i, heta_pos]
  have hu_T_diff : ∀ a ∈ T, ∀ b ∈ T, |u a - u b| ≤ 2 * eta := by
    intro a ha b hb
    have h1 : (u a - u b) ^ 2 ≤ ∑ b' ∈ T, (u a - u b') ^ 2 :=
      Finset.single_le_sum (fun b' _ => sq_nonneg (u a - u b')) hb
    have h2 : ∑ b' ∈ T, (u a - u b') ^ 2 ≤ ∑ a' ∈ T, ∑ b' ∈ T, (u a' - u b') ^ 2 :=
      Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => sq_nonneg (u a' - u b')) ha
    have hsq : (u a - u b) ^ 2 ≤ (2 * eta) ^ 2 := by nlinarith only [h1, h2, hT_diff_sq, heta_pos]
    rw [abs_le]
    exact ⟨by nlinarith only [hsq, heta_pos], by nlinarith only [hsq, heta_pos]⟩
  have hu_le_1 : ∀ i ∈ K, u i ≤ 1 := by
    intro i hi
    have hsq : u i ^ 2 ≤ 1 := by
      calc u i ^ 2 ≤ ∑ j ∈ K, u j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi
        _ = 1 := hu_norm
    nlinarith only [hsq, hu_nn i]
  have hu_T_sq_close : ∀ a ∈ T, |u a ^ 2 - 1 / (T.card : ℝ)| ≤ 5 * CR * eta := by
    intro a ha
    let sT := ∑ b ∈ T, u b ^ 2
    have hsT_split : sT = 1 - ∑ i ∈ K \ T, u i ^ 2 := by
      have h := Finset.sum_sdiff hTK (f := fun i => u i ^ 2)
      rw [hu_norm] at h
      linarith only [h]
    have hsT_diff : |sT - 1| ≤ eta ^ 2 := by
      rw [hsT_split, abs_sub_comm]
      have hnn : 0 ≤ ∑ i ∈ K \ T, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
      rw [show (1 : ℝ) - (1 - ∑ i ∈ K \ T, u i ^ 2) = ∑ i ∈ K \ T, u i ^ 2 by ring, abs_of_nonneg hnn]
      exact hR_sum_sq
    have hT_diff_sum : |(T.card : ℝ) * u a ^ 2 - sT| ≤ 4 * CR * eta := by
      have heq : (T.card : ℝ) * u a ^ 2 - sT = ∑ b ∈ T, (u a ^ 2 - u b ^ 2) := by
        simp only [sT, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      calc |∑ b ∈ T, (u a ^ 2 - u b ^ 2)|
          ≤ ∑ b ∈ T, |u a ^ 2 - u b ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ T, (4 * eta) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hfac : u a ^ 2 - u b ^ 2 = (u a - u b) * (u a + u b) := by ring
            rw [hfac, abs_mul]
            have hsum2 : |u a + u b| ≤ 2 := by
              have ha1 := hu_le_1 a (hTK ha)
              have hb1 := hu_le_1 b (hTK hb)
              rw [abs_of_nonneg (add_nonneg (hu_nn a) (hu_nn b))]
              linarith only [ha1, hb1]
            calc |u a - u b| * |u a + u b|
                ≤ (2 * eta) * 2 :=
                  mul_le_mul (hu_T_diff a ha b hb) hsum2 (abs_nonneg _) (by positivity)
              _ = 4 * eta := by ring
        _ = (T.card : ℝ) * (4 * eta) := by simp [nsmul_eq_mul]
        _ ≤ CR * (4 * eta) := by nlinarith only [hTc_le, heta_pos]
        _ = 4 * CR * eta := by ring
    have hcomb : |(T.card : ℝ) * u a ^ 2 - 1| ≤ 4 * CR * eta + eta ^ 2 := by
      calc |(T.card : ℝ) * u a ^ 2 - 1|
          = |((T.card : ℝ) * u a ^ 2 - sT) + (sT - 1)| := by ring_nf
        _ ≤ |(T.card : ℝ) * u a ^ 2 - sT| + |sT - 1| := abs_add_le _ _
        _ ≤ 4 * CR * eta + eta ^ 2 := add_le_add hT_diff_sum hsT_diff
    have h5 : 4 * CR * eta + eta ^ 2 ≤ 5 * CR * eta := by nlinarith only [heta_le_1, heta_pos, hCR_ge]
    have hdiv : |u a ^ 2 - 1 / (T.card : ℝ)| = |(T.card : ℝ) * u a ^ 2 - 1| / (T.card : ℝ) := by
      have hfac : (T.card : ℝ) * u a ^ 2 - 1 = (T.card : ℝ) * (u a ^ 2 - 1 / (T.card : ℝ)) := by
        field_simp [hTc_pos.ne']
      rw [hfac, abs_mul, abs_of_nonneg hTc_pos.le]
      field_simp [hTc_pos.ne']
    rw [hdiv]
    calc |(T.card : ℝ) * u a ^ 2 - 1| / (T.card : ℝ)
        ≤ (5 * CR * eta) / 1 := div_le_div₀ (by positivity) (le_trans hcomb h5) (by norm_num) hTc_ge
      _ = 5 * CR * eta := div_one _
  have h2eT_eq : 2 * eT = ∑ a ∈ T, (T.filter (fun t => G.Adj a t)).card := by
    have h := sum_ncard_edges_within G T
    change 2 * eT = ∑ w ∈ T, ∑ t ∈ T, if G.Adj w t then 1 else 0 at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have h2eT_le : 2 * eT ≤ T.card * (k - 1) := by
    rw [h2eT_eq]
    calc ∑ a ∈ T, (T.filter (fun t => G.Adj a t)).card
        ≤ ∑ _a ∈ T, (k - 1) := Finset.sum_le_sum fun a ha => hdeg_T a ha
      _ = T.card * (k - 1) := by simp
  have h2eT_ge : T.card * (k - 1) ≤ 2 * eT := by
    let quadK : ℝ := ∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0
    let quadT : ℝ := ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0
    have hquadT_diff : quadT - 2 * (eT : ℝ) / (T.card : ℝ) ≤ 7 * CR ^ 3 * eta := by
      have h2eT_real : 2 * (eT : ℝ) = ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then (1 : ℝ) else 0 := by
        have := sum_ncard_edges_within G T
        change 2 * eT = ∑ w ∈ T, ∑ t ∈ T, if G.Adj w t then 1 else 0 at this
        exact_mod_cast this
      have hsum_eq : quadT - 2 * (eT : ℝ) / (T.card : ℝ) =
          ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then (u a * u b - 1 / (T.card : ℝ)) else 0 := by
        have h2 : 2 * (eT : ℝ) / (T.card : ℝ) =
            ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then 1 / (T.card : ℝ) else 0 := by
          rw [h2eT_real, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        rw [h2]
        dsimp only [quadT]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [hsum_eq]
      calc ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a * u b - 1 / (T.card : ℝ) else 0)
          ≤ ∑ a ∈ T, ∑ b ∈ T, (7 * CR * eta) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            split_ifs
            · have h1 : |u a * u b - 1 / (T.card : ℝ)| ≤ 7 * CR * eta := by
                calc |u a * u b - 1 / (T.card : ℝ)|
                    = |(u a - u b) * u b + (u b ^ 2 - 1 / (T.card : ℝ))| := by ring_nf
                  _ ≤ |(u a - u b) * u b| + |u b ^ 2 - 1 / (T.card : ℝ)| := abs_add_le _ _
                  _ = |u a - u b| * |u b| + |u b ^ 2 - 1 / (T.card : ℝ)| := by rw [abs_mul]
                  _ ≤ (2 * eta) * 1 + 5 * CR * eta := by
                      have hub1 : |u b| ≤ 1 := by
                        rw [abs_of_nonneg (hu_nn b)]; exact hu_le_1 b (hTK hb)
                      gcongr
                      · exact hu_T_diff a ha b hb
                      · exact hu_T_sq_close b hb
                  _ ≤ 7 * CR * eta := by nlinarith only [hCR_ge, heta_pos]
              exact (le_abs_self _).trans h1
            · positivity
        _ = (T.card : ℝ) ^ 2 * (7 * CR * eta) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ CR ^ 2 * (7 * CR * eta) := by
            have hsq : (T.card : ℝ) ^ 2 ≤ CR ^ 2 := by nlinarith only [hTc_pos, hTc_le]
            exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 7 * CR ^ 3 * eta := by ring
    have hquadK_split : quadK - quadT ≤ 3 * CR ^ 2 * eta := by
      have hsum_split : quadK - quadT =
          (∑ a ∈ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) +
          (∑ a ∈ K \ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
          (∑ a ∈ K \ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) := by
        dsimp only [quadK, quadT]
        have row_split : ∀ a : Fin n,
            ∑ b ∈ K, (if G.Adj a b then u a * u b else 0) =
              (∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
              (∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) :=
          fun a => (Finset.sum_sdiff hTK).symm.trans (add_comm _ _)
        calc (∑ a ∈ K, ∑ b ∈ K, (if G.Adj a b then u a * u b else 0)) -
              (∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0))
            = ((∑ a ∈ T, ∑ b ∈ K, (if G.Adj a b then u a * u b else 0)) +
                ∑ a ∈ K \ T, ∑ b ∈ K, (if G.Adj a b then u a * u b else 0)) -
                (∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0)) := by
              rw [← Finset.sum_sdiff hTK, add_comm]
          _ = ((∑ a ∈ T, ((∑ b ∈ T, (if G.Adj a b then u a * u b else 0)) +
                  ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0))) +
                ∑ a ∈ K \ T, ((∑ b ∈ T, (if G.Adj a b then u a * u b else 0)) +
                  ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0))) -
                (∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0)) := by
              simp_rw [row_split]
          _ = _ := by
              simp_rw [Finset.sum_add_distrib]
              ring
      rw [hsum_split]
      have hKT_le : ((K \ T).card : ℝ) ≤ CR := by
        dsimp only [CR]
        exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hKC
      have b1 : ∑ a ∈ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0) ≤ CR ^ 2 * eta := by
        calc ∑ a ∈ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0)
            ≤ ∑ _a ∈ T, ∑ _b ∈ K \ T, eta := by
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
              split_ifs
              · nlinarith only [hu_le_1 a (hTK ha), hu_out_le b hb, hu_nn a, hu_nn b]
              · exact heta_pos.le
          _ = (T.card : ℝ) * ((K \ T).card : ℝ) * eta := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ CR ^ 2 * eta := by
              have hprod : (T.card : ℝ) * ((K \ T).card : ℝ) ≤ CR ^ 2 := by
                rw [sq]
                exact mul_le_mul hTc_le hKT_le (Nat.cast_nonneg _) (by linarith only [hCR_ge])
              exact mul_le_mul_of_nonneg_right hprod heta_pos.le
      have b2 : ∑ a ∈ K \ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0) ≤ CR ^ 2 * eta := by
        calc ∑ a ∈ K \ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0)
            ≤ ∑ _a ∈ K \ T, ∑ _b ∈ T, eta := by
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
              split_ifs
              · nlinarith only [hu_out_le a ha, hu_le_1 b (hTK hb), hu_nn a, hu_nn b]
              · exact heta_pos.le
          _ = ((K \ T).card : ℝ) * (T.card : ℝ) * eta := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ CR ^ 2 * eta := by
              have hprod : ((K \ T).card : ℝ) * (T.card : ℝ) ≤ CR ^ 2 := by
                rw [sq]
                exact mul_le_mul hKT_le hTc_le hTc_pos.le (by linarith only [hCR_ge])
              exact mul_le_mul_of_nonneg_right hprod heta_pos.le
      have b3 : ∑ a ∈ K \ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0) ≤ CR ^ 2 * eta := by
        calc ∑ a ∈ K \ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0)
            ≤ ∑ _a ∈ K \ T, ∑ _b ∈ K \ T, eta := by
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
              split_ifs
              · nlinarith only [hu_out_le a ha, hu_out_le b hb, hu_nn a, hu_nn b, heta_le_1]
              · exact heta_pos.le
          _ = ((K \ T).card : ℝ) ^ 2 * eta := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ CR ^ 2 * eta := by
              have hsq : ((K \ T).card : ℝ) ^ 2 ≤ CR ^ 2 := by
                have hnn : (0 : ℝ) ≤ ((K \ T).card : ℝ) := Nat.cast_nonneg _
                nlinarith only [hKT_le, hnn]
              nlinarith only [hsq, heta_pos]
      linarith only [b1, b2, b3]
    have heta_err : 10 * CR ^ 3 * eta ≤ 1 / (10 * CR) := by
      dsimp only [eta]
      have hden : 0 < 100 * (CR + 1) ^ 4 := by positivity
      have hden2 : 0 < 10 * CR := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hden hden2]
      have h4 : CR ^ 4 ≤ (CR + 1) ^ 4 := by gcongr; linarith only []
      nlinarith only [h4, hCR_ge]
    have h1 : 7 * CR ^ 3 * eta + 3 * CR ^ 2 * eta ≤ 10 * CR ^ 3 * eta := by
      have h23 : CR ^ 2 ≤ CR ^ 3 := by nlinarith only [hCR_ge]
      nlinarith only [h23, heta_pos]
    have hquad_comb : kR - 1 - 1 / (5 * CR) ≤ 2 * (eT : ℝ) / (T.card : ℝ) := by
      have hqge : kR - 1 - 1 / (10 * CR) ≤ quadK := hquadK_ge
      have h15 : 1 / (10 * CR) + 1 / (10 * CR) = 1 / (5 * CR) := by field_simp; ring
      linarith only [hqge, hquadK_split, hquadT_diff, heta_err, h1, h15]
    have hmul : (T.card : ℝ) * (kR - 1) - 1 / 5 ≤ 2 * (eT : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hquad_comb hTc_pos.le
      rw [mul_div_cancel₀ _ hTc_pos.ne'] at h1
      have h2 : (T.card : ℝ) * (1 / (5 * CR)) ≤ 1 / 5 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hTc_le]
      linarith only [h1, h2]
    have hcast : ((T.card * (k - 1) : ℕ) : ℝ) = (T.card : ℝ) * (kR - 1) := by
      dsimp only [kR]
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    by_contra hlt
    push Not at hlt
    have hnat : 2 * eT + 1 ≤ T.card * (k - 1) := by omega
    have hr : 2 * (eT : ℝ) + 1 ≤ (T.card : ℝ) * (kR - 1) := by
      have hr0 : ((2 * eT + 1 : ℕ) : ℝ) ≤ ((T.card * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      calc 2 * (eT : ℝ) + 1
          = ((2 * eT + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((T.card * (k - 1) : ℕ) : ℝ) := hr0
        _ = (T.card : ℝ) * (kR - 1) := hcast
    linarith only [hmul, hr]
  have h2eT_eq_full : 2 * eT = T.card * (k - 1) := le_antisymm h2eT_le h2eT_ge
  have hdeg_T_eq : ∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card = k - 1 := by
    intro i hi
    by_contra hne
    have hlt : (T.filter (fun t => G.Adj i t)).card < k - 1 := lt_of_le_of_ne (hdeg_T i hi) hne
    have hsum_lt : ∑ a ∈ T, (T.filter (fun t => G.Adj a t)).card < ∑ _a ∈ T, (k - 1) :=
      Finset.sum_lt_sum (fun a ha => hdeg_T a ha) ⟨i, hi, hlt⟩
    rw [← h2eT_eq, h2eT_eq_full] at hsum_lt
    simp at hsum_lt
  have hT_ge_k : k ≤ T.card := by
    have h2eT_ub : 2 * eT ≤ T.card * (T.card - 1) := by
      rw [h2eT_eq]
      calc ∑ a ∈ T, (T.filter (fun t => G.Adj a t)).card
          ≤ ∑ _a ∈ T, (T.card - 1) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hsub : T.filter (fun t => G.Adj a t) ⊆ T.erase a := by
              intro t ht
              rcases Finset.mem_filter.mp ht with ⟨htT, hat⟩
              exact Finset.mem_erase.mpr ⟨hat.ne.symm, htT⟩
            calc (T.filter (fun t => G.Adj a t)).card
                ≤ (T.erase a).card := Finset.card_le_card hsub
              _ = T.card - 1 := Finset.card_erase_of_mem ha
        _ = T.card * (T.card - 1) := by simp
    rw [h2eT_eq_full] at h2eT_ub
    have h1 : k - 1 ≤ T.card - 1 := Nat.le_of_mul_le_mul_left h2eT_ub hT_pos
    omega
  have hS_defect : ∀ S ∈ K.powerset, S ≠ T → S ≠ ∅ →
      (1 / 3 : ℝ) ≤ (S.card : ℝ) - (∑ i ∈ S, u i) ^ 2 := by
    intro S hSK_pow hneT hne0
    have hSK : S ⊆ K := Finset.mem_powerset.mp hSK_pow
    let d : ℝ := ((S ∩ T).card : ℝ)
    let b : ℝ := ((S \ T).card : ℝ)
    have hS_card : (S.card : ℝ) = d + b := by
      have h := Finset.card_inter_add_card_sdiff S T
      dsimp only [d, b]
      exact_mod_cast h.symm
    have hu_T_ub : ∀ a ∈ T, u a ^ 2 ≤ 1 / (T.card : ℝ) + 5 * CR * eta := by
      intro a ha
      have h := (abs_le.mp (hu_T_sq_close a ha)).2
      linarith only [h]
    let As : ℝ := ∑ i ∈ S ∩ T, u i
    let Bs : ℝ := ∑ i ∈ S \ T, u i
    have hsum_split : ∑ i ∈ S, u i = As + Bs := by
      dsimp only [As, Bs]
      exact (sum_inter_sdiff S T u).symm
    have hAs_nn : 0 ≤ As := Finset.sum_nonneg fun i _ => hu_nn i
    have hBs_nn : 0 ≤ Bs := Finset.sum_nonneg fun i _ => hu_nn i
    have hd_le : d ≤ CR := by
      dsimp only [d, CR]
      exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_left) (le_trans (Finset.card_le_card hSK) hKC)
    have hAs_sq : As ^ 2 ≤ d ^ 2 / (T.card : ℝ) + 5 * CR ^ 3 * eta := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ∩ T) (fun _ => (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsum_ub : ∑ i ∈ S ∩ T, u i ^ 2 ≤ d * (1 / (T.card : ℝ) + 5 * CR * eta) := by
        calc ∑ i ∈ S ∩ T, u i ^ 2
            ≤ ∑ _i ∈ S ∩ T, (1 / (T.card : ℝ) + 5 * CR * eta) :=
              Finset.sum_le_sum fun i hi => hu_T_ub i (Finset.mem_inter.mp hi).2
          _ = d * (1 / (T.card : ℝ) + 5 * CR * eta) := by simp [d, nsmul_eq_mul]; ring
      have h1 : d ^ 2 * (5 * CR * eta) ≤ 5 * CR ^ 3 * eta := by
        have hd_nn : 0 ≤ d := Nat.cast_nonneg _
        have hd2 : d ^ 2 ≤ CR ^ 2 := by nlinarith only [hd_le, hd_nn]
        have h23 : d ^ 2 * CR ≤ CR ^ 3 := mul_le_mul_of_nonneg_right hd2 (by linarith only [hCR_ge])
        nlinarith only [h23, heta_pos]
      calc As ^ 2 ≤ d * ∑ i ∈ S ∩ T, u i ^ 2 := hcs
        _ ≤ d * (d * (1 / (T.card : ℝ) + 5 * CR * eta)) :=
            mul_le_mul_of_nonneg_left hsum_ub (Nat.cast_nonneg _)
        _ = d ^ 2 / (T.card : ℝ) + d ^ 2 * (5 * CR * eta) := by ring
        _ ≤ d ^ 2 / (T.card : ℝ) + 5 * CR ^ 3 * eta := by linarith only [h1]
    have hBs_sq : Bs ^ 2 ≤ CR * eta ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S \ T) (fun _ => (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsub : S \ T ⊆ K \ T := Finset.sdiff_subset_sdiff hSK (fun _ hx => hx)
      have hsum_ub : ∑ i ∈ S \ T, u i ^ 2 ≤ eta ^ 2 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) hR_sum_sq
      have hb_le : b ≤ CR := by
        dsimp only [b, CR]
        exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (le_trans (Finset.card_le_card hSK) hKC)
      calc Bs ^ 2 ≤ b * ∑ i ∈ S \ T, u i ^ 2 := hcs
        _ ≤ CR * eta ^ 2 := mul_le_mul hb_le hsum_ub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [hCR_ge])
    have hAs_le : As ≤ Real.sqrt CR := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ∩ T) (fun _ => (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsum_ub : ∑ i ∈ S ∩ T, u i ^ 2 ≤ 1 := by
        rw [← hu_norm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left.trans hSK)
          (fun _ _ _ => sq_nonneg _)
      rw [← Real.sqrt_sq hAs_nn]
      exact Real.sqrt_le_sqrt (le_trans hcs (by
        have hprod := mul_le_mul hd_le hsum_ub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [hCR_ge])
        linarith only [hprod]))
    have hBs_le : Bs ≤ Real.sqrt CR * eta := by
      rw [← Real.sqrt_sq hBs_nn]
      have h1 : Real.sqrt CR * eta = Real.sqrt (CR * eta ^ 2) := by
        rw [Real.sqrt_mul (by linarith only [hCR_ge]), Real.sqrt_sq heta_pos.le]
      rw [h1]
      exact Real.sqrt_le_sqrt hBs_sq
    have hcross : 2 * As * Bs ≤ 2 * CR * eta := by
      have h1 : As * Bs ≤ Real.sqrt CR * (Real.sqrt CR * eta) :=
        mul_le_mul hAs_le hBs_le hBs_nn (Real.sqrt_nonneg _)
      have h2 : Real.sqrt CR * (Real.sqrt CR * eta) = CR * eta := by
        rw [← mul_assoc, Real.mul_self_sqrt (by linarith only [hCR_ge])]
      linarith only [h1, h2]
    have hsq_ub : (∑ i ∈ S, u i) ^ 2 ≤ d ^ 2 / (T.card : ℝ) + 8 * CR ^ 3 * eta := by
      rw [hsum_split]
      have h13 : CR ≤ CR ^ 3 := by
        simpa using pow_le_pow_right₀ hCR_ge (by norm_num : 1 ≤ 3)
      have heta_sq : eta ^ 2 ≤ eta := by nlinarith only [heta_le_1, heta_pos]
      have h1 : CR * eta ^ 2 ≤ CR ^ 3 * eta :=
        le_trans (mul_le_mul_of_nonneg_left heta_sq (by linarith only [hCR_ge]))
          (mul_le_mul_of_nonneg_right h13 heta_pos.le)
      have h2 : 2 * CR * eta ≤ 2 * CR ^ 3 * eta := by
        have hmul := mul_le_mul_of_nonneg_right h13 heta_pos.le
        linarith only [hmul]
      nlinarith only [hAs_sq, hBs_sq, hcross, h1, h2]
    have heta_small : 8 * CR ^ 3 * eta ≤ 1 / 10 := by
      dsimp only [eta]
      have hden : 0 < 100 * (CR + 1) ^ 4 := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hden (by norm_num)]
      have h3 : CR ^ 3 ≤ (CR + 1) ^ 3 := by gcongr; linarith only []
      have h4 : (CR + 1) ^ 3 ≤ (CR + 1) ^ 4 := pow_le_pow_right₀ (by linarith only [hCR_ge]) (by norm_num)
      have hnn : 0 ≤ (CR + 1) ^ 4 := by positivity
      linarith only [h3, h4, hnn]
    have hgeom : (1 / 2 : ℝ) ≤ d + b - d ^ 2 / (T.card : ℝ) := by
      have hTc_ge2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ T.card)
      by_cases hb0 : (S \ T).card = 0
      · have hSsubT : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hb0)
        have hSssubT : S ⊂ T := ssubset_iff_subset_ne.mpr ⟨hSsubT, hneT⟩
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
        have h2 : S.card ≤ T.card - 1 := Nat.le_pred_of_lt (Finset.card_lt_card hSssubT)
        have hd_eq : d = (S.card : ℝ) := by
          simp only [d, Finset.inter_eq_left.mpr hSsubT]
        have hd_ge1 : 1 ≤ d := by rw [hd_eq]; exact_mod_cast h1
        have hd_le_pred : d ≤ (T.card : ℝ) - 1 := by
          rw [hd_eq]
          have : (S.card : ℝ) ≤ ((T.card - 1 : ℕ) : ℝ) := by exact_mod_cast h2
          rwa [Nat.cast_sub hT_pos, Nat.cast_one] at this
        have hb_eq : b = 0 := by simp [b, hb0]
        rw [hb_eq, add_zero]
        have hfac : (d - 1) * ((T.card : ℝ) - d - 1) ≥ 0 := by nlinarith only [hd_ge1, hd_le_pred]
        have h4 : (1 / 2 : ℝ) * (T.card : ℝ) ≤ d * (T.card : ℝ) - d ^ 2 := by nlinarith only [hfac, hTc_ge2]
        have hdiv : d ^ 2 / (T.card : ℝ) ≤ d - 1 / 2 := by
          rw [div_le_iff₀ hTc_pos]
          linarith only [h4]
        linarith only [hdiv]
      · have hb_ge1 : 1 ≤ b := by
          dsimp only [b]
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb0)
        have hd_le_T : d ≤ (T.card : ℝ) := by
          dsimp only [d]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hd2 : d ^ 2 / (T.card : ℝ) ≤ d := by
          rw [div_le_iff₀ hTc_pos]
          have hd_nn : 0 ≤ d := Nat.cast_nonneg _
          nlinarith only [hd_le_T, hd_nn]
        linarith only [hb_ge1, hd2]
    rw [hS_card]
    linarith only [hsq_ub, heta_small, hgeom]
  exact ⟨h2eT_eq_full, hdeg_T_eq, hT_ge_k, hS_defect⟩

private lemma stepB_out_bounds {n k C m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hKC_pos : 1 ≤ C)
    (K T : Finset (Fin n)) (hTK : T ⊆ K) (hKC : K.card ≤ C)
    (u : Fin n → ℝ) (hu_nn : ∀ v, 0 ≤ u v) (hu_norm : ∑ v ∈ K, u v ^ 2 = 1)
    (lam : ℝ) (hlam_ge_one : 1 ≤ lam) (hlam_ge_sqrt : Real.sqrt ((m : ℝ) / 2) ≤ lam)
    (_hm_pos : 0 < (m : ℝ))
    (nS : Finset (Fin n) → ℕ)
    (heig_K : ∀ i ∈ K, lam * u i = (∑ j ∈ K, if G.Adj i j then u j else 0) +
      (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S), (nS S : ℝ) * ∑ t ∈ S, u t)
    (hdeg_T : ∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card ≤ k - 1)
    (M_diff : ℝ) (eK : ℕ)
    (hmaster : M_diff + (eK : ℝ) ≤ (k : ℝ) ^ 2 +
      lam * ((∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0) - ((k : ℝ) - 1)))
    (hM_diff_rough : M_diff + (eK : ℝ) ≤ ((k : ℝ) ^ 2 + 2 * (C : ℝ)) * Real.sqrt (m : ℝ))
    (ht_le_3M : ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) ≤ 3 * M_diff) :
    let CR : ℝ := (C : ℝ)
    let kR : ℝ := (k : ℝ)
    let A1 : ℝ := kR ^ 2 + 2 * CR
    let B : ℝ := CR * (1 + 6 * A1)
    let D : ℝ := 2 * CR ^ 2 * B + CR ^ 2 * B ^ 2
    (∀ i ∈ K \ T, u i ≤ B / lam) ∧
      (∑ i ∈ K \ T, u i ^ 2 ≤ CR * B ^ 2 / lam ^ 2) ∧
      (∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0) ≤ CR ^ 2 * B ^ 2 / lam ^ 2) ∧
      (M_diff + (eK : ℝ) ≤ kR ^ 2 + D) ∧
      (∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) ≤ 3 * (kR ^ 2 + D)) := by
  intro CR kR A1 B D
  have hCR_ge : 1 ≤ CR := by dsimp only [CR]; exact_mod_cast hKC_pos
  have hkR_ge : 3 ≤ kR := by dsimp only [kR]; exact_mod_cast hk
  have hlam_pos : 0 < lam := by linarith only [hlam_ge_one]
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let t_other : ℝ := ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ)
  have hu_le_1 : ∀ i ∈ K, u i ≤ 1 := by
    intro i hi
    have hsq : u i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi) hu_norm.le
    nlinarith only [hsq, hu_nn i]
  have hu_out_sharp : ∀ i ∈ K \ T, u i ≤ B / lam := by
    intro i hi
    have he := heig_K i (Finset.mem_sdiff.mp hi).1
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    have hsum1 : (∑ j ∈ K, if G.Adj i j then u j else 0) ≤ Real.sqrt CR := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq K (fun j => if G.Adj i j then (1 : ℝ) else 0) u
      have hnn : 0 ≤ ∑ j ∈ K, if G.Adj i j then u j else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs; exact hu_nn j; exact le_rfl
      have hs : ∑ j ∈ K, (if G.Adj i j then (1 : ℝ) else 0) * u j =
          ∑ j ∈ K, if G.Adj i j then u j else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hA : ∑ j ∈ K, (if G.Adj i j then (1 : ℝ) else 0) ^ 2 ≤ CR := by
        calc ∑ j ∈ K, (if G.Adj i j then (1 : ℝ) else 0) ^ 2
            ≤ ∑ _j ∈ K, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
          _ = (K.card : ℝ) := by simp
          _ ≤ CR := by dsimp only [CR]; exact_mod_cast hKC
      have h1 : (∑ j ∈ K, if G.Adj i j then u j else 0) ^ 2 ≤ CR := by
        rw [← hs]
        calc (∑ j ∈ K, (if G.Adj i j then (1 : ℝ) else 0) * u j) ^ 2
            ≤ (∑ j ∈ K, (if G.Adj i j then (1 : ℝ) else 0) ^ 2) * ∑ j ∈ K, u j ^ 2 := hcs
          _ ≤ CR * 1 := by rw [hu_norm]; exact mul_le_mul_of_nonneg_right hA (by norm_num)
          _ = CR := mul_one _
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt h1
    have hsum2 : ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
        (nS S : ℝ) * ∑ t ∈ S, u t ≤ t_other * Real.sqrt CR := by
      have hsub : K.powerset.filter (fun S => i ∈ S) ⊆ K.powerset.filter (fun S => S ≠ T) := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hiS⟩
        exact Finset.mem_filter.mpr ⟨hSp, fun hST => hiT (hST ▸ hiS)⟩
      have hterm : ∀ S ∈ K.powerset.filter (fun S => i ∈ S),
          (nS S : ℝ) * ∑ t ∈ S, u t ≤ (nS S : ℝ) * Real.sqrt CR := by
        intro S hS
        have hSK := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) u
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hnn : 0 ≤ ∑ t ∈ S, u t := Finset.sum_nonneg fun t _ => hu_nn t
        have hsu : ∑ t ∈ S, u t ^ 2 ≤ 1 := by
          rw [← hu_norm]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSK (fun _ _ _ => sq_nonneg _)
        have hSc : (S.card : ℝ) ≤ CR := by
          dsimp only [CR]
          exact_mod_cast le_trans (Finset.card_le_card hSK) hKC
        have hst : ∑ t ∈ S, u t ≤ Real.sqrt CR := by
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt (le_trans hcs (by
            have hprod := mul_le_mul hSc hsu (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [hCR_ge])
            linarith only [hprod]))
        exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
      calc ∑ S ∈ K.powerset.filter (fun S => i ∈ S), (nS S : ℝ) * ∑ t ∈ S, u t
          ≤ ∑ S ∈ K.powerset.filter (fun S => i ∈ S), (nS S : ℝ) * Real.sqrt CR :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) * Real.sqrt CR :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        _ = t_other * Real.sqrt CR := by rw [← Finset.sum_mul]
    have hlam_ratio : Real.sqrt (m : ℝ) / lam ≤ 2 := by
      have h1 : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / 2) := by
        have heq : Real.sqrt (m : ℝ) = Real.sqrt 2 * Real.sqrt ((m : ℝ) / 2) := by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
        have hs2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [heq]
        exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
      rw [div_le_iff₀ hlam_pos]
      nlinarith only [h1, hlam_ge_sqrt]
    have hrtC : Real.sqrt CR ≤ CR := by
      have h1 : Real.sqrt CR ≤ Real.sqrt (CR ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hCR_ge])
      rwa [Real.sqrt_sq (by linarith only [hCR_ge])] at h1
    have ht_m : t_other ≤ 3 * A1 * Real.sqrt (m : ℝ) := by
      have heK_nn : 0 ≤ (eK : ℝ) := Nat.cast_nonneg _
      have h3 : t_other ≤ 3 * M_diff := ht_le_3M
      have hm_r : M_diff + (eK : ℝ) ≤ A1 * Real.sqrt (m : ℝ) := hM_diff_rough
      linarith only [h3, hm_r, heK_nn]
    have hlam_ui : lam * u i ≤ B := by
      have h2 : t_other / lam ≤ 6 * A1 := by
        rw [div_le_iff₀ hlam_pos]
        have h3 : Real.sqrt (m : ℝ) ≤ 2 * lam := by
          rw [div_le_iff₀ hlam_pos] at hlam_ratio; exact hlam_ratio
        nlinarith only [ht_m, h3, hA1_nn]
      have h1 : (1 / lam) * (t_other * Real.sqrt CR) ≤ 6 * A1 * Real.sqrt CR := by
        have : (1 / lam) * (t_other * Real.sqrt CR) = (t_other / lam) * Real.sqrt CR := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have h3 : (1 / lam) * ∑ S ∈ K.powerset.filter (fun S => i ∈ S),
          (nS S : ℝ) * ∑ t ∈ S, u t ≤ (1 / lam) * (t_other * Real.sqrt CR) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
      have h4 : lam * u i ≤ Real.sqrt CR * (1 + 6 * A1) := by linarith only [he, hsum1, h1, h3]
      dsimp only [B]
      nlinarith only [h4, hrtC, hA1_nn]
    rw [le_div_iff₀ hlam_pos, mul_comm]
    exact hlam_ui
  have hKT_le : ((K \ T).card : ℝ) ≤ CR := by
    dsimp only [CR]
    exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hKC
  have hR_sum_sq_B : ∑ i ∈ K \ T, u i ^ 2 ≤ CR * B ^ 2 / lam ^ 2 := by
    calc ∑ i ∈ K \ T, u i ^ 2
        ≤ ∑ _i ∈ K \ T, (B / lam) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          nlinarith only [hu_out_sharp i hi, hu_nn i]
      _ = ((K \ T).card : ℝ) * (B / lam) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ CR * (B / lam) ^ 2 := by nlinarith only [hKT_le, sq_nonneg (B / lam)]
      _ = CR * B ^ 2 / lam ^ 2 := by ring
  have hRR_B : ∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0) ≤
      CR ^ 2 * B ^ 2 / lam ^ 2 := by
    calc ∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0)
        ≤ ∑ _i ∈ K \ T, ∑ _j ∈ K \ T, (B / lam) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          split_ifs
          · nlinarith only [hu_out_sharp i hi, hu_out_sharp j hj, hu_nn i, hu_nn j]
          · exact sq_nonneg _
      _ = ((K \ T).card : ℝ) ^ 2 * (B / lam) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ CR ^ 2 * (B / lam) ^ 2 := by
          have h3 : ((K \ T).card : ℝ) ^ 2 ≤ CR ^ 2 := by
            have hnn : (0 : ℝ) ≤ ((K \ T).card : ℝ) := Nat.cast_nonneg _
            nlinarith only [hKT_le, hnn]
          exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = CR ^ 2 * B ^ 2 / lam ^ 2 := by ring
  let quadK : ℝ := ∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0
  let quadT : ℝ := ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0
  have hquadT_le_k1 : quadT ≤ (kR - 1) * ∑ a ∈ T, u a ^ 2 := by
    have h1 : quadT ≤ ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      split_ifs
      · nlinarith only [sq_nonneg (u a - u b)]
      · exact le_rfl
    have h2 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) =
        ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * u a ^ 2 := by
      have hsplit : ∀ a b : Fin n,
          (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) =
            (if G.Adj a b then u a ^ 2 / 2 else 0) + (if G.Adj a b then u b ^ 2 / 2 else 0) := by
        intro a b; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have s1 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a ^ 2 / 2 else 0) =
          ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * (u a ^ 2 / 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have s2 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u b ^ 2 / 2 else 0) =
          ∑ b ∈ T, ((T.filter (fun a => G.Adj b a)).card : ℝ) * (u b ^ 2 / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hf : ∑ a ∈ T, (if G.Adj a b then u b ^ 2 / 2 else 0) =
            ∑ a ∈ T, if G.Adj b a then u b ^ 2 / 2 else 0 :=
          Finset.sum_congr rfl fun a _ => by rw [if_congr (G.adj_comm a b) rfl rfl]
        rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [s1, s2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have h3 : ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * u a ^ 2 ≤
        ∑ a ∈ T, (kR - 1) * u a ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hdeg : ((T.filter (fun b => G.Adj a b)).card : ℝ) ≤ kR - 1 := by
        have hcast : ((k - 1 : ℕ) : ℝ) = kR - 1 := by
          dsimp only [kR]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hdeg_T a ha
      exact mul_le_mul_of_nonneg_right hdeg (sq_nonneg _)
    rw [← Finset.mul_sum] at h3
    exact le_trans h1 (h2 ▸ h3)
  have hquadK_decomp : quadK = quadT +
      2 * ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) +
      ∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0) := by
    dsimp only [quadK, quadT]
    have row_split : ∀ a : Fin n,
        ∑ b ∈ K, (if G.Adj a b then u a * u b else 0) =
          (∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
          (∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) :=
      fun a => (Finset.sum_sdiff hTK).symm.trans (add_comm _ _)
    have hquadK_split : quadK =
        quadT +
          (∑ a ∈ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) +
          (∑ a ∈ K \ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
          ∑ a ∈ K \ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0 := by
      dsimp only [quadK, quadT]
      calc ∑ a ∈ K, ∑ b ∈ K, (if G.Adj a b then u a * u b else 0)
          = (∑ a ∈ T, ∑ b ∈ K, if G.Adj a b then u a * u b else 0) +
              ∑ a ∈ K \ T, ∑ b ∈ K, if G.Adj a b then u a * u b else 0 :=
            (Finset.sum_sdiff hTK).symm.trans (add_comm _ _)
        _ = (∑ a ∈ T, ((∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
                ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0)) +
              ∑ a ∈ K \ T, ((∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
                ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) := by
            simp_rw [row_split]
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
            ring
    have hsym : ∑ a ∈ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0) =
        ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_congr (G.adj_comm j i) rfl rfl]
      split_ifs <;> ring
    have hsym2 : ∑ a ∈ K \ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0) =
        ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith only [hquadK_split, hsym, hsym2]
  have hT_card_le : (T.card : ℝ) ≤ CR := by
    dsimp only [CR]
    exact_mod_cast le_trans (Finset.card_le_card hTK) hKC
  have hcross_B : ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) ≤
      CR ^ 2 * B / lam := by
    calc ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0)
        ≤ ∑ _i ∈ K \ T, (B / lam) * CR := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : ∑ j ∈ T, (if G.Adj i j then u j else 0) ≤ CR := by
            calc ∑ j ∈ T, (if G.Adj i j then u j else 0)
                ≤ ∑ _j ∈ T, (1 : ℝ) := Finset.sum_le_sum fun j hj => by
                  split_ifs
                  · exact hu_le_1 j (hTK hj)
                  · norm_num
              _ = (T.card : ℝ) := by simp
              _ ≤ CR := hT_card_le
          have hnn : 0 ≤ ∑ j ∈ T, if G.Adj i j then u j else 0 :=
            Finset.sum_nonneg fun j _ => by split_ifs; exact hu_nn j; exact le_rfl
          exact mul_le_mul (hu_out_sharp i hi) h1 hnn (div_nonneg hB_nn hlam_pos.le)
      _ = ((K \ T).card : ℝ) * ((B / lam) * CR) := by simp [nsmul_eq_mul]
      _ ≤ CR * ((B / lam) * CR) := by
          have : 0 ≤ (B / lam) * CR := by positivity
          nlinarith only [hKT_le, this]
      _ = CR ^ 2 * B / lam := by ring
  have hlam_quadK_ub : lam * (quadK - (kR - 1)) ≤ D := by
    have hT_le_1 : ∑ a ∈ T, u a ^ 2 ≤ 1 := by
      rw [← hu_norm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTK (fun _ _ _ => sq_nonneg _)
    have hk1_nn : 0 ≤ kR - 1 := by linarith only [hkR_ge]
    have hq1 : quadT ≤ kR - 1 := le_trans hquadT_le_k1 (by nlinarith only [hT_le_1, hk1_nn])
    have hq2 : quadK - (kR - 1) ≤ 2 * (CR ^ 2 * B / lam) + CR ^ 2 * B ^ 2 / lam ^ 2 := by
      linarith only [hq1, hquadK_decomp, hcross_B, hRR_B]
    have hmul : lam * (quadK - (kR - 1)) ≤ lam * (2 * (CR ^ 2 * B / lam) + CR ^ 2 * B ^ 2 / lam ^ 2) :=
      mul_le_mul_of_nonneg_left hq2 hlam_pos.le
    have hrhs : lam * (2 * (CR ^ 2 * B / lam) + CR ^ 2 * B ^ 2 / lam ^ 2) =
        2 * CR ^ 2 * B + CR ^ 2 * B ^ 2 / lam := by
      field_simp [hlam_pos.ne']
    have hdiv : CR ^ 2 * B ^ 2 / lam ≤ CR ^ 2 * B ^ 2 :=
      div_le_self (by positivity) hlam_ge_one
    dsimp only [D]
    linarith only [hmul, hrhs, hdiv]
  have hM_diff_const : M_diff + (eK : ℝ) ≤ kR ^ 2 + D := by
    change M_diff + (eK : ℝ) ≤ kR ^ 2 + lam * (quadK - (kR - 1)) at hmaster
    linarith only [hmaster, hlam_quadK_ub]
  have ht_const : t_other ≤ 3 * (kR ^ 2 + D) := by
    have heK_nn : 0 ≤ (eK : ℝ) := Nat.cast_nonneg _
    have ht : t_other ≤ 3 * M_diff := ht_le_3M
    linarith only [ht, hM_diff_const, heK_nn]
  exact ⟨hu_out_sharp, hR_sum_sq_B, hRR_B, hM_diff_const, ht_const⟩

private lemma stepC_card_le_k {n k C r m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hKC_pos : 1 ≤ C)
    (K T : Finset (Fin n)) (hTK : T ⊆ K) (hKC : K.card ≤ C) (hT_pos : 1 ≤ T.card)
    (u : Fin n → ℝ) (hu_nn : ∀ v, 0 ≤ u v) (hu_norm : ∑ v ∈ K, u v ^ 2 = 1)
    (lam : ℝ) (hlam_ge_one : 1 ≤ lam)
    (eK eT : ℕ) (nST : ℕ) (M_diff : ℝ)
    (B D C0' : ℝ) (_hB_nn : 0 ≤ B) (hD_nn : 0 ≤ D) (hC0_nn : 0 ≤ C0')
    (h2eT : 2 * eT = T.card * (k - 1))
    (heK_lb_nat : eT + ∑ i ∈ K \ T, (T.filter (fun t => G.Adj i t)).card ≤ eK)
    (hm_cond1 : 2 * ((C : ℝ) ^ 2 + (C : ℝ) * C0' + 1) ≤ (m : ℝ))
    (hm_cond2 : 4 * (C : ℝ) * ((k : ℝ) ^ 2 + D) * (16 * (C : ℝ) ^ 3) ^ 2 ≤ (m : ℝ))
    (hlam_L2 : 16 * (((C : ℝ) + (C : ℝ) ^ 2 + (C : ℝ) * C0') * (C : ℝ) * B ^ 2 + (C : ℝ) ^ 2 * B ^ 2) ≤ lam)
    (hM_diff_const : M_diff ≤ (k : ℝ) ^ 2 + D)
    (hnST_T_lower : (m : ℝ) - (C : ℝ) ^ 2 - (C : ℝ) * C0' ≤ (nST : ℝ) * (T.card : ℝ))
    (hlam_sq_m_diff : lam ^ 2 - (nST : ℝ) * (T.card : ℝ) ≤ (C : ℝ) * lam + (C : ℝ) ^ 2 + (C : ℝ) * C0')
    (hR_sum_sq_B : ∑ i ∈ K \ T, u i ^ 2 ≤ (C : ℝ) * B ^ 2 / lam ^ 2)
    (hRR_B : ∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0) ≤ (C : ℝ) ^ 2 * B ^ 2 / lam ^ 2)
    (hM_lb : (nST : ℝ) * (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 ≤ M_diff)
    (hT_term_diff : (nST : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) ≤ M_diff)
    (hdeg_T : ∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card ≤ k - 1)
    (hmaster : M_diff + (eK : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * ((k : ℝ) - (r : ℝ)) / (k : ℝ) +
        lam * ((∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0) - ((k : ℝ) - 1))) :
    T.card ≤ k := by
  let CR : ℝ := (C : ℝ)
  let kR : ℝ := (k : ℝ)
  have hCR_ge : 1 ≤ CR := by dsimp only [CR]; exact_mod_cast hKC_pos
  have hkR_ge : 3 ≤ kR := by dsimp only [kR]; exact_mod_cast hk
  have hlam_pos : 0 < lam := by linarith only [hlam_ge_one]
  have hTc_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos
  have hT_card_le_C : T.card ≤ C := le_trans (Finset.card_le_card hTK) hKC
  have hTc_le : (T.card : ℝ) ≤ CR := by dsimp only [CR]; exact_mod_cast hT_card_le_C
  have hu_le_1 : ∀ i ∈ K, u i ≤ 1 := by
    intro i hi
    have hsq : u i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) hi) hu_norm.le
    nlinarith only [hsq, hu_nn i]
  have hnST_half_m : (m : ℝ) / (2 * CR) ≤ (nST : ℝ) := by
    have h1 : (m : ℝ) / 2 ≤ (nST : ℝ) * (T.card : ℝ) := by linarith only [hm_cond1, hnST_T_lower]
    have h2 : (nST : ℝ) * (T.card : ℝ) ≤ (nST : ℝ) * CR :=
      mul_le_mul_of_nonneg_left hTc_le (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1, h2]
  have hu_T_superclose : ∀ a ∈ T, ∀ b ∈ T, |u a - u b| ≤ 1 / (16 * CR ^ 3) := by
    intro a ha b hb
    have h1 : (nST : ℝ) * ((1 / 2 : ℝ) * (u a - u b) ^ 2) ≤ M_diff := by
      have hdef := subset_norm_defect K T hTK u hu_norm
      have ha' : (u a - u b) ^ 2 ≤ ∑ b' ∈ T, (u a - u b') ^ 2 :=
        Finset.single_le_sum (fun b' _ => sq_nonneg (u a - u b')) hb
      have hb' : ∑ b' ∈ T, (u a - u b') ^ 2 ≤ ∑ a' ∈ T, ∑ b' ∈ T, (u a' - u b') ^ 2 :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => sq_nonneg (u a' - u b')) ha
      have hsub1 : (u a - u b) ^ 2 ≤ ∑ a' ∈ T, ∑ b' ∈ T, (u a' - u b') ^ 2 := le_trans ha' hb'
      have hnn : 0 ≤ (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hle1 : (1 / 2 : ℝ) * (u a - u b) ^ 2 ≤ (T.card : ℝ) - (∑ t ∈ T, u t) ^ 2 := by
        rw [hdef]; linarith only [hsub1, hnn]
      have hle2 : (nST : ℝ) * ((1 / 2 : ℝ) * (u a - u b) ^ 2) ≤
          (nST : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) :=
        mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
      exact le_trans hle2 hT_term_diff
    have hsq_ub : (u a - u b) ^ 2 ≤ (1 / (16 * CR ^ 3)) ^ 2 := by
      have h2 : ((m : ℝ) / (2 * CR)) * ((1 / 2 : ℝ) * (u a - u b) ^ 2) ≤ kR ^ 2 + D := by
        have hmul := mul_le_mul_of_nonneg_right hnST_half_m (by positivity : 0 ≤ (1 / 2 : ℝ) * (u a - u b) ^ 2)
        linarith only [hmul, h1, hM_diff_const]
      have h3 : (m : ℝ) * (u a - u b) ^ 2 ≤ 4 * CR * (kR ^ 2 + D) := by
        have hdiv_eq : (m : ℝ) / (4 * CR) * (u a - u b) ^ 2 =
            (m : ℝ) / (2 * CR) * (1 / 2 * (u a - u b) ^ 2) := by ring
        have h3' : (m : ℝ) / (4 * CR) * (u a - u b) ^ 2 ≤ kR ^ 2 + D := by
          rw [hdiv_eq]; exact h2
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3'
        linarith only [h3']
      have h4 : (4 * CR * (kR ^ 2 + D) * (16 * CR ^ 3) ^ 2) * (u a - u b) ^ 2 ≤
          4 * CR * (kR ^ 2 + D) := by
        have := mul_le_mul_of_nonneg_right hm_cond2 (sq_nonneg (u a - u b))
        linarith only [this, h3]
      have hKD_pos : 0 < 4 * CR * (kR ^ 2 + D) := by positivity
      have h5 : (16 * CR ^ 3) ^ 2 * (u a - u b) ^ 2 ≤ 1 := by
        nlinarith only [h4, hKD_pos]
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      linarith only [h5]
    rw [abs_le]
    have ht_nn : 0 ≤ 1 / (16 * CR ^ 3) := by positivity
    exact ⟨by nlinarith only [hsq_ub, ht_nn], by nlinarith only [hsq_ub, ht_nn]⟩
  have hu_T_sq_ub : ∀ a ∈ T, u a ^ 2 ≤ 1 / (T.card : ℝ) + 1 / (8 * CR ^ 3) := by
    intro a ha
    have hsum : (T.card : ℝ) * u a ^ 2 - ∑ b ∈ T, u b ^ 2 ≤ (T.card : ℝ) / (8 * CR ^ 3) := by
      have heq : (T.card : ℝ) * u a ^ 2 - ∑ b ∈ T, u b ^ 2 = ∑ b ∈ T, (u a ^ 2 - u b ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      calc ∑ b ∈ T, (u a ^ 2 - u b ^ 2)
          ≤ ∑ _b ∈ T, (1 / (8 * CR ^ 3)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hfac : u a ^ 2 - u b ^ 2 = (u a - u b) * (u a + u b) := by ring
            have h1 := (abs_le.mp (hu_T_superclose a ha b hb)).2
            have h2 : u a + u b ≤ 2 := by
              linarith only [hu_le_1 a (hTK ha), hu_le_1 b (hTK hb)]
            have hnn : 0 ≤ u a + u b := add_nonneg (hu_nn a) (hu_nn b)
            have h5 : (u a - u b) * (u a + u b) ≤ (1 / (16 * CR ^ 3)) * 2 := by
              have hc_nn : 0 ≤ 1 / (16 * CR ^ 3) := by positivity
              nlinarith only [h1, h2, hnn, hc_nn]
            have h6 : (1 / (16 * CR ^ 3)) * 2 = 1 / (8 * CR ^ 3) := by ring
            linarith only [hfac, h5, h6]
        _ = (T.card : ℝ) * (1 / (8 * CR ^ 3)) := by simp [nsmul_eq_mul]
        _ = (T.card : ℝ) / (8 * CR ^ 3) := by ring
    have hT_le_1 : ∑ b ∈ T, u b ^ 2 ≤ 1 := by
      rw [← hu_norm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTK (fun _ _ _ => sq_nonneg _)
    have h1 : (T.card : ℝ) * u a ^ 2 ≤ 1 + (T.card : ℝ) / (8 * CR ^ 3) := by linarith only [hsum, hT_le_1]
    have h2 := div_le_div_of_nonneg_right h1 hTc_pos.le
    rw [mul_div_cancel_left₀ _ hTc_pos.ne', add_div, div_div, mul_comm (8 * CR ^ 3) (T.card : ℝ),
      ← div_div, div_self hTc_pos.ne'] at h2
    exact h2
  let dT : Fin n → ℕ := fun i => (T.filter (fun t => G.Adj i t)).card
  have heK_lb : ((eT : ℝ) + ∑ i ∈ K \ T, (dT i : ℝ)) ≤ (eK : ℝ) := by
    dsimp only [dT]
    exact_mod_cast heK_lb_nat
  have heT_real : (eT : ℝ) = (T.card : ℝ) * (kR - 1) / 2 := by
    have hcast : ((T.card * (k - 1) : ℕ) : ℝ) = (T.card : ℝ) * (kR - 1) := by
      dsimp only [kR]
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (2 * eT : ℝ) = (T.card : ℝ) * (kR - 1) := by
      rw [← hcast]
      exact_mod_cast h2eT
    linarith only [h1]
  let aR : Fin n → ℝ := fun i => ∑ j ∈ T, if G.Adj i j then u j else 0
  have haR_sq : ∀ i ∈ K \ T, aR i ^ 2 ≤ (dT i : ℝ) + 1 / (8 * CR) := by
    intro i _
    have hT_filt : aR i = ∑ j ∈ T.filter (fun t => G.Adj i t), u j := by
      dsimp only [aR]; rw [Finset.sum_filter]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (T.filter (fun t => G.Adj i t)) (fun _ => (1 : ℝ)) u
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
    rw [← hT_filt, Finset.sum_filter] at hcs2
    have hs3 : ∑ j ∈ T, (if G.Adj i j then u j ^ 2 else 0) ≤
        (dT i : ℝ) * (1 / (T.card : ℝ) + 1 / (8 * CR ^ 3)) := by
      calc ∑ j ∈ T, (if G.Adj i j then u j ^ 2 else 0)
          ≤ ∑ j ∈ T, (if G.Adj i j then (1 / (T.card : ℝ) + 1 / (8 * CR ^ 3)) else 0) :=
            Finset.sum_le_sum fun j hj => by
              split_ifs
              · exact hu_T_sq_ub j hj
              · exact le_rfl
        _ = (dT i : ℝ) * (1 / (T.card : ℝ) + 1 / (8 * CR ^ 3)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hmul : aR i ^ 2 ≤ (dT i : ℝ) * ((dT i : ℝ) * (1 / (T.card : ℝ) + 1 / (8 * CR ^ 3))) :=
      le_trans hcs2 (mul_le_mul_of_nonneg_left hs3 (Nat.cast_nonneg _))
    have hdT_le_T : (dT i : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le T (fun t => G.Adj i t)
    have hdT_le_C : (dT i : ℝ) ≤ CR := by linarith only [hdT_le_T, hTc_le]
    have hterm1 : (dT i : ℝ) ^ 2 / (T.card : ℝ) ≤ (dT i : ℝ) := by
      rw [div_le_iff₀ hTc_pos]
      have hnn : (0 : ℝ) ≤ (dT i : ℝ) := Nat.cast_nonneg _
      nlinarith only [hdT_le_T, hnn]
    have hterm2 : (dT i : ℝ) ^ 2 / (8 * CR ^ 3) ≤ 1 / (8 * CR) := by
      have h1 : (dT i : ℝ) ^ 2 ≤ CR ^ 2 := by
        have hnn : (0 : ℝ) ≤ (dT i : ℝ) := Nat.cast_nonneg _
        nlinarith only [hdT_le_C, hnn]
      have hden1 : 0 < 8 * CR ^ 3 := by positivity
      have hden2 : 0 < 8 * CR := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith only [h1, hCR_ge]
    have heq : (dT i : ℝ) * ((dT i : ℝ) * (1 / (T.card : ℝ) + 1 / (8 * CR ^ 3))) =
        (dT i : ℝ) ^ 2 / (T.card : ℝ) + (dT i : ℝ) ^ 2 / (8 * CR ^ 3) := by ring
    linarith only [hmul, heq, hterm1, hterm2]
  have hsum_aR : ∑ i ∈ K \ T, aR i ^ 2 ≤ (∑ i ∈ K \ T, (dT i : ℝ)) + 1 / 8 := by
    have hKT_le : ((K \ T).card : ℝ) ≤ CR := by
      dsimp only [CR]
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hKC
    calc ∑ i ∈ K \ T, aR i ^ 2
        ≤ ∑ i ∈ K \ T, ((dT i : ℝ) + 1 / (8 * CR)) := Finset.sum_le_sum haR_sq
      _ = (∑ i ∈ K \ T, (dT i : ℝ)) + ((K \ T).card : ℝ) * (1 / (8 * CR)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ i ∈ K \ T, (dT i : ℝ)) + CR * (1 / (8 * CR)) := by
          have hnn : 0 ≤ 1 / (8 * CR) := by positivity
          nlinarith only [hKT_le, hnn]
      _ = (∑ i ∈ K \ T, (dT i : ℝ)) + 1 / 8 := by congr 1; field_simp
  let quadK : ℝ := ∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0
  let quadT : ℝ := ∑ a ∈ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0
  have hquadT_le_k1 : quadT ≤ (kR - 1) * ∑ a ∈ T, u a ^ 2 := by
    have h1 : quadT ≤ ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      split_ifs
      · nlinarith only [sq_nonneg (u a - u b)]
      · exact le_rfl
    have h2 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) =
        ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * u a ^ 2 := by
      have hsplit : ∀ a b : Fin n,
          (if G.Adj a b then (u a ^ 2 + u b ^ 2) / 2 else 0) =
            (if G.Adj a b then u a ^ 2 / 2 else 0) + (if G.Adj a b then u b ^ 2 / 2 else 0) := by
        intro a b; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have s1 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u a ^ 2 / 2 else 0) =
          ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * (u a ^ 2 / 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have s2 : ∑ a ∈ T, ∑ b ∈ T, (if G.Adj a b then u b ^ 2 / 2 else 0) =
          ∑ b ∈ T, ((T.filter (fun a => G.Adj b a)).card : ℝ) * (u b ^ 2 / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hf : ∑ a ∈ T, (if G.Adj a b then u b ^ 2 / 2 else 0) =
            ∑ a ∈ T, if G.Adj b a then u b ^ 2 / 2 else 0 :=
          Finset.sum_congr rfl fun a _ => by rw [if_congr (G.adj_comm a b) rfl rfl]
        rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [s1, s2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have h3 : ∑ a ∈ T, ((T.filter (fun b => G.Adj a b)).card : ℝ) * u a ^ 2 ≤
        ∑ a ∈ T, (kR - 1) * u a ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hdeg : ((T.filter (fun b => G.Adj a b)).card : ℝ) ≤ kR - 1 := by
        have hcast : ((k - 1 : ℕ) : ℝ) = kR - 1 := by
          dsimp only [kR]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hdeg_T a ha
      exact mul_le_mul_of_nonneg_right hdeg (sq_nonneg _)
    rw [← Finset.mul_sum] at h3
    exact le_trans h1 (h2 ▸ h3)
  have hquadK_decomp : quadK = quadT + 2 * ∑ i ∈ K \ T, u i * aR i +
      ∑ i ∈ K \ T, ∑ j ∈ K \ T, (if G.Adj i j then u i * u j else 0) := by
    dsimp only [quadK, quadT, aR]
    have row_split : ∀ a : Fin n,
        ∑ b ∈ K, (if G.Adj a b then u a * u b else 0) =
          (∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
          (∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) :=
      fun a => (Finset.sum_sdiff hTK).symm.trans (add_comm _ _)
    have hquadK_split : quadK =
        quadT +
          (∑ a ∈ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) +
          (∑ a ∈ K \ T, ∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
          ∑ a ∈ K \ T, ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0 := by
      dsimp only [quadK, quadT]
      calc ∑ a ∈ K, ∑ b ∈ K, (if G.Adj a b then u a * u b else 0)
          = (∑ a ∈ T, ∑ b ∈ K, if G.Adj a b then u a * u b else 0) +
              ∑ a ∈ K \ T, ∑ b ∈ K, if G.Adj a b then u a * u b else 0 :=
            (Finset.sum_sdiff hTK).symm.trans (add_comm _ _)
        _ = (∑ a ∈ T, ((∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
                ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0)) +
              ∑ a ∈ K \ T, ((∑ b ∈ T, if G.Adj a b then u a * u b else 0) +
                ∑ b ∈ K \ T, if G.Adj a b then u a * u b else 0) := by
            simp_rw [row_split]
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
            ring
    have hsym : ∑ a ∈ T, ∑ b ∈ K \ T, (if G.Adj a b then u a * u b else 0) =
        ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_congr (G.adj_comm j i) rfl rfl]
      split_ifs <;> ring
    have hsym2 : ∑ a ∈ K \ T, ∑ b ∈ T, (if G.Adj a b then u a * u b else 0) =
        ∑ i ∈ K \ T, u i * (∑ j ∈ T, if G.Adj i j then u j else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith only [hquadK_split, hsym, hsym2]
  have hT_le_1 : ∑ a ∈ T, u a ^ 2 ≤ 1 := by
    rw [← hu_norm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hTK (fun _ _ _ => sq_nonneg _)
  have hq1 : quadT ≤ kR - 1 := le_trans hquadT_le_k1 (by nlinarith only [hT_le_1, hkR_ge])
  have hquadK_stepC : quadK - (kR - 1) ≤
      2 * ∑ i ∈ K \ T, u i * aR i + CR ^ 2 * B ^ 2 / lam ^ 2 := by
    linarith only [hq1, hquadK_decomp, hRR_B]
  have hlam_qk_mul : lam * (quadK - (kR - 1)) ≤
      2 * lam * ∑ i ∈ K \ T, u i * aR i + lam * (CR ^ 2 * B ^ 2 / lam ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hquadK_stepC hlam_pos.le
    linarith only [h1]
  have hlam_M : lam ^ 2 * ∑ i ∈ K \ T, u i ^ 2 ≤
      M_diff + (CR * lam + CR ^ 2 + CR * C0') * (CR * B ^ 2 / lam ^ 2) := by
    have hnn1 : 0 ≤ ∑ i ∈ K \ T, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ CR * lam + CR ^ 2 + CR * C0' := by positivity
    have h1 := mul_le_mul hlam_sq_m_diff hR_sum_sq_B hnn1 hnn2
    linarith only [h1, hM_lb]
  have hcomp_sq : 2 * lam * ∑ i ∈ K \ T, u i * aR i - lam ^ 2 * ∑ i ∈ K \ T, u i ^ 2 ≤
      ∑ i ∈ K \ T, aR i ^ 2 := by
    have h1 : 2 * lam * ∑ i ∈ K \ T, u i * aR i - lam ^ 2 * ∑ i ∈ K \ T, u i ^ 2 =
        ∑ i ∈ K \ T, (2 * lam * u i * aR i - lam ^ 2 * u i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (lam * u i - aR i)]
  have herr_16 : lam * (CR ^ 2 * B ^ 2 / lam ^ 2) +
      (CR * lam + CR ^ 2 + CR * C0') * (CR * B ^ 2 / lam ^ 2) ≤ 1 / 16 := by
    have h1 : CR * lam + CR ^ 2 + CR * C0' ≤ (CR + CR ^ 2 + CR * C0') * lam := by
      have hnn_c : 0 ≤ CR ^ 2 + CR * C0' := by positivity
      nlinarith only [hlam_ge_one, hnn_c]
    have h2 : (CR * lam + CR ^ 2 + CR * C0') * (CR * B ^ 2 / lam ^ 2) ≤
        ((CR + CR ^ 2 + CR * C0') * lam) * (CR * B ^ 2 / lam ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq : lam * (CR ^ 2 * B ^ 2 / lam ^ 2) +
        ((CR + CR ^ 2 + CR * C0') * lam) * (CR * B ^ 2 / lam ^ 2) =
        ((CR + CR ^ 2 + CR * C0') * CR * B ^ 2 + CR ^ 2 * B ^ 2) / lam := by
      field_simp [hlam_pos.ne']; ring
    have h3 : ((CR + CR ^ 2 + CR * C0') * CR * B ^ 2 + CR ^ 2 * B ^ 2) / lam ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hlam_pos (by norm_num)]
      linarith only [hlam_L2]
    linarith only [h2, heq, h3]
  have hrkr_bound : (r : ℝ) * (kR - (r : ℝ)) / kR ≤ kR / 4 := by
    have h1 : 4 * ((r : ℝ) * (kR - (r : ℝ))) ≤ kR ^ 2 := by
      nlinarith only [sq_nonneg (2 * (r : ℝ) - kR)]
    have hkpos : 0 < kR := by linarith only [hkR_ge]
    rw [div_le_div_iff₀ hkpos (by norm_num)]
    linarith only [h1]
  have hstepC_ineq : (T.card : ℝ) * (kR - 1) / 2 ≤
      kR * (kR - 1) / 2 + kR / 4 + 3 / 16 := by
    change M_diff + (eK : ℝ) ≤
      kR * (kR - 1) / 2 + (r : ℝ) * (kR - (r : ℝ)) / kR + lam * (quadK - (kR - 1)) at hmaster
    linarith only [hmaster, heK_lb, heT_real, hrkr_bound, hlam_qk_mul, hlam_M, hcomp_sq, hsum_aR, herr_16]
  by_contra hlt
  have hge : kR + 1 ≤ (T.card : ℝ) := by
    dsimp only [kR]
    exact_mod_cast (by omega : k + 1 ≤ T.card)
  have h1 : (kR + 1) * (kR - 1) / 2 ≤ (T.card : ℝ) * (kR - 1) / 2 := by
    nlinarith only [hge, hkR_ge]
  have h2 : (kR + 1) * (kR - 1) / 2 ≤ kR * (kR - 1) / 2 + kR / 4 + 3 / 16 := le_trans h1 hstepC_ineq
  linarith only [h2, hkR_ge]

end H2Proof

theorem OMA.solution : OMA.R_arxiv_2609_13666_R1.H2 := by
  classical
  intro k hk C
  rcases Nat.eq_zero_or_pos C with rfl | hCpos
  · refine ⟨0, 1, fun q r hr1 hrk hm1 n G _ hE _ ⟨K, hKC, _⟩ _ => ?_⟩
    exfalso
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hKC)
    have hEpos : 0 < G.edgeSet.ncard := by
      have : 1 ≤ k.choose 2 + k * q + r := by omega
      omega
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hEpos.ne'
    induction e using Sym2.ind with
    | _ a b =>
      rcases ‹∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K› a b he with h | h <;>
        rw [hK0] at h <;> exact Finset.notMem_empty _ h
  · let kR : ℝ := (k : ℝ)
    let CR : ℝ := (C : ℝ)
    let A1 : ℝ := kR ^ 2 + 2 * CR
    let A2 : ℝ := 2 * CR * ((2 : ℝ) ^ C) * A1
    let eta : ℝ := 1 / (100 * (CR + 1) ^ 4)
    let delta : ℝ := eta ^ 2
    let B : ℝ := CR * (1 + 6 * A1)
    let D : ℝ := 2 * CR ^ 2 * B + CR ^ 2 * B ^ 2
    let C0' : ℝ := 3 * (kR ^ 2 + D)
    let C' : ℕ := C + Nat.ceil C0'
    let L1 : ℝ := 10 * CR * kR ^ 2
    let L2 : ℝ := 16 * ((CR + CR ^ 2 + CR * C0') * CR * B ^ 2 + CR ^ 2 * B ^ 2)
    let L : ℝ := max L1 L2
    let M1 : ℕ := 2 * k ^ 2 + 2 * C ^ 2 + 2 * k * C * 2 ^ C +
      Nat.ceil ((A2 / delta) ^ 2) + Nat.ceil (2 * L ^ 2) +
      2 * (C ^ 2 + C * Nat.ceil C0' + 1) +
      Nat.ceil (4 * CR * (kR ^ 2 + D) * (16 * CR ^ 3) ^ 2) + 1
    refine ⟨C', M1, ?_⟩
    intro q r hr1 hrk hm1 n G hiso hE hfree ⟨K, hKC, hKcov⟩ hspec
    let m : ℕ := k.choose 2 + k * q + r
    have hm_ge : M1 ≤ m := hm1
    have hE' : G.edgeSet.ncard = m := hE
    have hn_pos : 0 < n := by
      have hEpos : 0 < G.edgeSet.ncard := by
        dsimp only [m] at hE'
        rw [hE']
        omega
      obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hEpos.ne'
      induction e using Sym2.ind with
      | _ a _ => exact Fin.pos a
    obtain ⟨x, hx_nonneg, hx_norm, hx_Q, hx_eig⟩ := H2Proof.exists_nonneg_eigenvector n hn_pos G
    let lam : ℝ := OMA.S_arxiv_2609_13666.spectralRadius G
    have hkR_ge : (3 : ℝ) ≤ kR := by dsimp only [kR]; exact_mod_cast hk
    have hCR_ge : (1 : ℝ) ≤ CR := by dsimp only [CR]; exact_mod_cast hCpos
    have hmR_ge : (M1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    let alpha : ℝ := kR * (q : ℝ) + (r : ℝ) ^ 2 / kR
    let lam0 : ℝ := ((kR - 1) + Real.sqrt ((kR - 1) ^ 2 + 4 * alpha)) / 2
    have hlam0_le : lam0 ≤ lam :=
      le_trans (H2Proof.spectralRadius_extremal_ge k q r hk hr1 hrk) hspec
    have hlam0_pos : 0 < lam0 := by
      have hk1 : 0 ≤ kR - 1 := by linarith only [hkR_ge]
      have ha : 0 < alpha := by
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        dsimp only [alpha]; positivity
      have hsq : kR - 1 < Real.sqrt ((kR - 1) ^ 2 + 4 * alpha) := by
        have h1 : Real.sqrt ((kR - 1) ^ 2) < Real.sqrt ((kR - 1) ^ 2 + 4 * alpha) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [ha])
        rwa [Real.sqrt_sq hk1] at h1
      dsimp only [lam0]; linarith only [hk1, hsq]
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam0_pos hlam0_le
    have hlam0_eq : lam0 ^ 2 - (kR - 1) * lam0 = alpha := by
      have ha : 0 ≤ alpha := by dsimp only [alpha]; positivity
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ (kR - 1) ^ 2 + 4 * alpha)
      dsimp only [lam0]
      nlinarith only [hsq]
    have hlam_quad : alpha ≤ lam ^ 2 - (kR - 1) * lam := by
      have hk1 : 0 ≤ kR - 1 := by linarith only [hkR_ge]
      have ha : 0 ≤ alpha := by dsimp only [alpha]; positivity
      have hsq : kR - 1 ≤ Real.sqrt ((kR - 1) ^ 2 + 4 * alpha) := by
        have h1 : Real.sqrt ((kR - 1) ^ 2) ≤ Real.sqrt ((kR - 1) ^ 2 + 4 * alpha) :=
          Real.sqrt_le_sqrt (by linarith only [ha])
        rwa [Real.sqrt_sq hk1] at h1
      have h1 : kR - 1 ≤ lam0 := by dsimp only [lam0]; linarith only [hk1, hsq]
      have h2 : 0 ≤ (lam - lam0) * (lam + lam0 - (kR - 1)) :=
        mul_nonneg (by linarith only [hlam0_le]) (by linarith only [hlam0_le, h1, hlam0_pos])
      rw [← hlam0_eq]
      linarith only [h2]
    have hm_real : (m : ℝ) = kR * (kR - 1) / 2 + kR * (q : ℝ) + (r : ℝ) := by
      have hch : k.choose 2 * 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      have hnat : 2 * m = k * (k - 1) + 2 * (k * q) + 2 * r := by
        dsimp only [m]
        linarith only [hch]
      have hcast : ((2 * m : ℕ) : ℝ) = ((k * (k - 1) + 2 * (k * q) + 2 * r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      have hksub : ((k - 1 : ℕ) : ℝ) = kR - 1 := by
        dsimp only [kR]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hksub] at hcast
      linarith only [hcast]
    have hrkr_bound : (r : ℝ) * (kR - (r : ℝ)) / kR ≤ kR / 4 := by
      have h1 : 4 * ((r : ℝ) * (kR - (r : ℝ))) ≤ kR ^ 2 := by
        nlinarith only [sq_nonneg (2 * (r : ℝ) - kR)]
      have hkpos : 0 < kR := by linarith only [hkR_ge]
      rw [div_le_div_iff₀ hkpos (by norm_num)]
      linarith only [h1]
    have halpha_eq : alpha = (m : ℝ) - kR * (kR - 1) / 2 - (r : ℝ) * (kR - (r : ℝ)) / kR := by
      dsimp only [alpha]
      rw [hm_real]
      have hkpos : kR ≠ 0 := by linarith only [hkR_ge]
      field_simp
      ring
    have hlam_sq_ge_half : (m : ℝ) / 2 ≤ lam ^ 2 := by
      have h1 : (kR - 1) * lam ≥ 0 := mul_nonneg (by linarith only [hkR_ge]) hlam_pos.le
      have h2 : kR * (kR - 1) / 2 + (r : ℝ) * (kR - (r : ℝ)) / kR ≤ kR ^ 2 := by
        nlinarith only [hrkr_bound, hkR_ge]
      have hlam_sq_ge_m : (m : ℝ) - kR ^ 2 ≤ lam ^ 2 := by
        linarith only [hlam_quad, halpha_eq, h1, h2]
      have hmk : 2 * kR ^ 2 ≤ (m : ℝ) := by
        have hnat : 2 * k ^ 2 ≤ m := by
          have : 2 * k ^ 2 ≤ M1 := by dsimp only [M1]; omega
          exact le_trans this hm_ge
        dsimp only [kR]
        exact_mod_cast hnat
      linarith only [hlam_sq_ge_m, hmk]
    have hlam_ge_sqrt : Real.sqrt ((m : ℝ) / 2) ≤ lam := by
      rw [← Real.sqrt_sq hlam_pos.le]
      exact Real.sqrt_le_sqrt hlam_sq_ge_half
    have hlam_le_sqrt2m : lam ≤ Real.sqrt (2 * (m : ℝ)) := by
      have hsq := H2Proof.spectralRadius_sq_le_two_edges G x hx_norm
      rw [hx_Q, hE'] at hsq
      rw [← Real.sqrt_sq hlam_pos.le]
      exact Real.sqrt_le_sqrt hsq
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := by dsimp only [m]; omega
      exact_mod_cast this
    have hlam_ge_L : L ≤ lam := by
      have hL1_nn : 0 ≤ L1 := by dsimp only [L1]; positivity
      have hL_nn : 0 ≤ L := le_trans hL1_nn (le_max_left L1 L2)
      have h1 : 2 * L ^ 2 ≤ (m : ℝ) := by
        have hceil : (Nat.ceil (2 * L ^ 2) : ℝ) ≤ (M1 : ℝ) := by
          exact_mod_cast (by dsimp only [M1]; omega : Nat.ceil (2 * L ^ 2) ≤ M1)
        exact le_trans (Nat.le_ceil _) (le_trans hceil hmR_ge)
      rw [← Real.sqrt_sq hL_nn]
      exact le_trans (Real.sqrt_le_sqrt (by linarith only [h1])) hlam_ge_sqrt
    have hlam_ge_L1 : L1 ≤ lam := le_trans (le_max_left L1 L2) hlam_ge_L
    have hlam_ge_L2 : L2 ≤ lam := le_trans (le_max_right L1 L2) hlam_ge_L
    have hlam_ge_one : 1 ≤ lam := by
      have : 1 ≤ L1 := by dsimp only [L1]; nlinarith only [hCR_ge, hkR_ge]
      linarith only [this, hlam_ge_L1]
    let sK : ℝ := Real.sqrt (∑ v ∈ K, x v ^ 2)
    obtain ⟨hsK_pos, hu_nonneg, hu_norm, heig_K, hid⟩ :=
      H2Proof.eigen_core_identity G K hKcov x hx_nonneg hx_norm lam hlam_pos hx_eig
    let u : Fin n → ℝ := fun v => x v / sK
    let nS : Finset (Fin n) → ℕ := fun S => (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) = S)).card
    let eK : ℕ := Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K}
    have hpart := H2Proof.edge_partition_cover G K hKcov
    rw [hE'] at hpart
    let M_diff : ℝ := ∑ S ∈ K.powerset, (nS S : ℝ) * ((S.card : ℝ) - (∑ t ∈ S, u t) ^ 2)
    let quadK : ℝ := ∑ w ∈ K, ∑ t ∈ K, if G.Adj w t then u w * u t else 0
    have htrM : ∑ S ∈ K.powerset, (nS S : ℝ) * (S.card : ℝ) = (m : ℝ) - (eK : ℝ) := by
      have hcast : (m : ℝ) = (eK : ℝ) + ∑ S ∈ K.powerset, (nS S : ℝ) * (S.card : ℝ) := by
        dsimp only [eK, nS]
        exact_mod_cast hpart
      linarith only [hcast]
    have hM_diff_eq : M_diff = (m : ℝ) - (eK : ℝ) - (lam ^ 2 - lam * quadK) := by
      dsimp only [M_diff]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [htrM]
      dsimp only [nS, quadK, u]
      rw [hid]
    have hmaster : M_diff + (eK : ℝ) ≤
        kR * (kR - 1) / 2 + (r : ℝ) * (kR - (r : ℝ)) / kR + lam * (quadK - (kR - 1)) := by
      linarith only [hM_diff_eq, hlam_quad, halpha_eq]
    have hmaster_k2 : M_diff + (eK : ℝ) ≤ kR ^ 2 + lam * (quadK - (kR - 1)) := by
      have hkr : kR * (kR - 1) / 2 + (r : ℝ) * (kR - (r : ℝ)) / kR ≤ kR ^ 2 := by
        nlinarith only [hrkr_bound, hkR_ge]
      linarith only [hmaster, hkr]
    have hM_diff_terms_nonneg : ∀ S ∈ K.powerset, 0 ≤ (S.card : ℝ) - (∑ t ∈ S, u t) ^ 2 := by
      intro S hS
      rw [H2Proof.subset_norm_defect K S (Finset.mem_powerset.mp hS) u hu_norm]
      positivity
    have hM_diff_nonneg : 0 ≤ M_diff :=
      Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg _) (hM_diff_terms_nonneg S hS)
    have hquadK_le_C : quadK ≤ CR := by
      have h1 : quadK ≤ ∑ w ∈ K, ∑ t ∈ K, (u w ^ 2 + u t ^ 2) / 2 := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun t _ => ?_
        split_ifs
        · nlinarith only [sq_nonneg (u w - u t)]
        · positivity
      have h2 : ∑ w ∈ K, ∑ t ∈ K, (u w ^ 2 + u t ^ 2) / 2 = (K.card : ℝ) := by
        have hi : ∀ w ∈ K, ∑ t ∈ K, (u w ^ 2 + u t ^ 2) / 2 =
            (K.card : ℝ) * (u w ^ 2 / 2) + (∑ t ∈ K, u t ^ 2) / 2 := by
          intro w _
          simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
        rw [Finset.sum_congr rfl hi]
        change ∑ w ∈ K, ((K.card : ℝ) * (u w ^ 2 / 2) + (∑ t ∈ K, u t ^ 2) / 2) = (K.card : ℝ)
        have hu_norm' : ∑ v ∈ K, u v ^ 2 = 1 := hu_norm
        rw [hu_norm', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hu_norm']
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      have hKC_real : (K.card : ℝ) ≤ CR := by dsimp only [CR]; exact_mod_cast hKC
      linarith only [h1, h2, hKC_real]
    have hquadK_ge : kR - 1 - 1 / (10 * CR) ≤ quadK := by
      have heK_nn : (0 : ℝ) ≤ (eK : ℝ) := Nat.cast_nonneg _
      have h1 : -(kR ^ 2) ≤ lam * (quadK - (kR - 1)) := by
        linarith only [hmaster_k2, hM_diff_nonneg, heK_nn]
      have hmul : -kR ^ 2 / lam ≤ quadK - (kR - 1) := by
        rw [div_le_iff₀ hlam_pos]; linarith only [h1]
      rw [neg_div] at hmul
      have hlam_err : kR ^ 2 / lam ≤ 1 / (10 * CR) := by
        rw [div_le_div_iff₀ hlam_pos (by positivity)]
        dsimp only [L1] at hlam_ge_L1
        have heq : kR ^ 2 * (10 * CR) = 10 * CR * kR ^ 2 := by ring
        linarith only [hlam_ge_L1, heq]
      linarith only [hmul, hlam_err]
    have hM_diff_rough : M_diff + (eK : ℝ) ≤ A1 * Real.sqrt (m : ℝ) := by
      have h2m : lam ≤ 2 * Real.sqrt (m : ℝ) := by
        have h2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
          Real.sqrt_mul (by norm_num) (m : ℝ)
        have hs2 : Real.sqrt 2 ≤ 2 := by
          have hsq : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        nlinarith only [hlam_le_sqrt2m, h2, hs2, Real.sqrt_nonneg (m : ℝ)]
      have hm1' : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp only [m]; omega : 1 ≤ m))
      have h1 : kR ^ 2 ≤ kR ^ 2 * Real.sqrt (m : ℝ) := by nlinarith only [hm1', sq_nonneg kR]
      have h2 : lam * (quadK - (kR - 1)) ≤ 2 * CR * Real.sqrt (m : ℝ) := by
        have hq : quadK - (kR - 1) ≤ CR := by linarith only [hquadK_le_C, hkR_ge]
        have hstep1 : lam * (quadK - (kR - 1)) ≤ lam * CR :=
          mul_le_mul_of_nonneg_left hq hlam_pos.le
        have hstep2 : lam * CR ≤ (2 * Real.sqrt (m : ℝ)) * CR :=
          mul_le_mul_of_nonneg_right h2m (by linarith only [hCR_ge])
        linarith only [hstep1, hstep2]
      dsimp only [A1]
      linarith only [hmaster_k2, h1, h2]
    have heK_le_C2 : eK ≤ C ^ 2 := by
      have h2e := H2Proof.sum_ncard_edges_within G K
      have hsum : ∑ w ∈ K, ∑ t ∈ K, (if G.Adj w t then 1 else 0) ≤ C ^ 2 := by
        calc ∑ w ∈ K, ∑ t ∈ K, (if G.Adj w t then 1 else 0)
            ≤ ∑ _w ∈ K, ∑ _t ∈ K, 1 := Finset.sum_le_sum fun w _ =>
              Finset.sum_le_sum fun t _ => by split_ifs <;> omega
          _ = K.card * K.card := by simp
          _ ≤ C * C := Nat.mul_le_mul hKC hKC
          _ = C ^ 2 := by ring
      have : 2 * eK ≤ C ^ 2 := by
        change 2 * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ K} ≤ C ^ 2
        rw [h2e]; exact hsum
      omega
    have hnS_empty : nS ∅ = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv heq
      obtain ⟨w, hw⟩ := hiso v
      have hwK : w ∈ K := (hKcov v w hw).resolve_left (Finset.mem_compl.mp hv)
      have hmem : w ∈ K.filter (fun t => G.Adj v t) := Finset.mem_filter.mpr ⟨hwK, hw⟩
      rw [heq] at hmem
      exact Finset.notMem_empty _ hmem
    have hpow_ne : K.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    obtain ⟨T, hTK_pow, hTmax⟩ := Finset.exists_max_image K.powerset (fun S => nS S * S.card) hpow_ne
    have hTK : T ⊆ K := Finset.mem_powerset.mp hTK_pow
    have hpart_lower : (m : ℝ) / 2 ≤ (2 ^ C : ℝ) * ((nS T : ℝ) * (T.card : ℝ)) := by
      have hmc : 2 * C ^ 2 ≤ m := by
        have : 2 * C ^ 2 ≤ M1 := by dsimp only [M1]; omega
        exact le_trans this hm_ge
      have heK_r : (eK : ℝ) ≤ CR ^ 2 := by dsimp only [CR]; exact_mod_cast heK_le_C2
      have hm_r : 2 * CR ^ 2 ≤ (m : ℝ) := by dsimp only [CR]; exact_mod_cast hmc
      have hsum_le : ∑ S ∈ K.powerset, nS S * S.card ≤ 2 ^ C * (nS T * T.card) := by
        calc ∑ S ∈ K.powerset, nS S * S.card
            ≤ ∑ _S ∈ K.powerset, (nS T * T.card) := Finset.sum_le_sum fun S hS => hTmax S hS
          _ = K.powerset.card * (nS T * T.card) := by simp
          _ = 2 ^ K.card * (nS T * T.card) := by rw [Finset.card_powerset]
          _ ≤ 2 ^ C * (nS T * T.card) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hKC)
      have hsum_real : (m : ℝ) - (eK : ℝ) ≤ (2 ^ C : ℝ) * ((nS T : ℝ) * (T.card : ℝ)) := by
        rw [← htrM]; exact_mod_cast hsum_le
      linarith only [heK_r, hm_r, hsum_real]
    have hT_ne : T ≠ ∅ := by
      intro hTe
      have hzero : (nS T : ℝ) * (T.card : ℝ) = 0 := by rw [hTe]; simp
      rw [hzero, mul_zero] at hpart_lower
      linarith only [hm_pos, hpart_lower]
    have hT_card_pos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT_ne)
    have hT_card_le_C : T.card ≤ C := le_trans (Finset.card_le_card hTK) hKC
    have hnST_lower : (m : ℝ) / (2 * CR * (2 : ℝ) ^ C) ≤ (nS T : ℝ) := by
      have hden_pos : 0 < 2 * CR * (2 : ℝ) ^ C := by positivity
      have hTc_le : (T.card : ℝ) ≤ CR := by dsimp only [CR]; exact_mod_cast hT_card_le_C
      have h1 : (2 : ℝ) ^ C * ((nS T : ℝ) * (T.card : ℝ)) ≤ (2 : ℝ) ^ C * ((nS T : ℝ) * CR) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTc_le (Nat.cast_nonneg _)) (by positivity)
      rw [div_le_iff₀ hden_pos]
      linarith only [hpart_lower, h1]
    have hnST_ge_k : k ≤ nS T := by
      have hnat : 2 * k * C * 2 ^ C ≤ m := by
        have : 2 * k * C * 2 ^ C ≤ M1 := by dsimp only [M1]; omega
        exact le_trans this hm_ge
      have hreal : 2 * kR * CR * (2 : ℝ) ^ C ≤ (m : ℝ) := by
        dsimp only [kR, CR]
        exact_mod_cast hnat
      have hden : 0 < 2 * CR * (2 : ℝ) ^ C := by positivity
      have h1 : kR ≤ (m : ℝ) / (2 * CR * (2 : ℝ) ^ C) := by
        rw [le_div_iff₀ hden]; linarith only [hreal]
      dsimp only [kR] at h1
      exact_mod_cast le_trans h1 hnST_lower
    have hdeg_T : ∀ i ∈ T, (T.filter (fun t => G.Adj i t)).card ≤ k - 1 :=
      H2Proof.no_deg_ge_k_of_wheelFree hk G hfree K T hTK hnST_ge_k
    have hT_term_diff : (nS T : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) ≤ M_diff :=
      Finset.single_le_sum (fun S hS => mul_nonneg (Nat.cast_nonneg _) (hM_diff_terms_nonneg S hS)) hTK_pow
    have hstepA_delta : (T.card : ℝ) * (∑ i ∈ K \ T, u i ^ 2) +
        (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T, (u a - u b) ^ 2 ≤ delta := by
      have h1 := H2Proof.subset_norm_defect K T hTK u hu_norm
      have heK_nn : 0 ≤ (eK : ℝ) := Nat.cast_nonneg _
      have hT_le : (nS T : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) ≤ A1 * Real.sqrt (m : ℝ) := by
        linarith only [hT_term_diff, hM_diff_rough, heK_nn]
      have hmul : (m : ℝ) / (2 * CR * (2 : ℝ) ^ C) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) ≤
          (nS T : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) :=
        mul_le_mul_of_nonneg_right hnST_lower (hM_diff_terms_nonneg T hTK_pow)
      have h2 : (m : ℝ) / (2 * CR * (2 : ℝ) ^ C) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) ≤
          A1 * Real.sqrt (m : ℝ) := le_trans hmul hT_le
      have hden_pos : 0 < 2 * CR * (2 : ℝ) ^ C := by positivity
      have hms_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hm_eq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt hm_pos.le).symm
      have h3 := mul_le_mul_of_nonneg_left h2 hden_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne'] at h3
      have hbound : (T.card : ℝ) - (∑ t ∈ T, u t) ^ 2 ≤ A2 / Real.sqrt (m : ℝ) := by
        have h3' : Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2)) ≤
            Real.sqrt (m : ℝ) * A2 := by
          dsimp only [A2]
          calc Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2))
              = (m : ℝ) * ((T.card : ℝ) - (∑ t ∈ T, u t) ^ 2) := by
                rw [← mul_assoc, ← hm_eq]
            _ ≤ 2 * CR * (2 : ℝ) ^ C * (A1 * Real.sqrt (m : ℝ)) := h3
            _ = Real.sqrt (m : ℝ) * (2 * CR * (2 : ℝ) ^ C * A1) := by ring
        have h4 := le_of_mul_le_mul_left h3' hms_pos
        rw [le_div_iff₀ hms_pos, mul_comm]
        exact h4
      have hsqrtm_ge : A2 / delta ≤ Real.sqrt (m : ℝ) := by
        have hA2_nn : 0 ≤ A2 := by dsimp only [A2, A1]; positivity
        have hdel_pos : 0 < delta := by dsimp only [delta, eta]; positivity
        have hceil : (Nat.ceil ((A2 / delta) ^ 2) : ℝ) ≤ (m : ℝ) := by
          have hnat : Nat.ceil ((A2 / delta) ^ 2) ≤ m := by
            have : Nat.ceil ((A2 / delta) ^ 2) ≤ M1 := by dsimp only [M1]; omega
            exact le_trans this hm_ge
          exact_mod_cast hnat
        rw [← Real.sqrt_sq (div_nonneg hA2_nn hdel_pos.le)]
        exact Real.sqrt_le_sqrt (le_trans (Nat.le_ceil _) hceil)
      have hdel_pos : 0 < delta := by dsimp only [delta, eta]; positivity
      have hA2_le : A2 / Real.sqrt (m : ℝ) ≤ delta := by
        rw [div_le_iff₀ hms_pos, mul_comm, ← div_le_iff₀ hdel_pos]
        exact hsqrtm_ge
      rw [← h1]
      exact le_trans hbound hA2_le
    obtain ⟨h2eT_eq_full, hdeg_T_eq, hT_ge_k, hS_defect⟩ :=
      H2Proof.stepA_regular_and_defect G hk hCpos K T hTK hKC hT_card_pos u hu_nonneg hu_norm
        hdeg_T hstepA_delta hquadK_ge
    let t_other : ℝ := ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ)
    have ht_le_3M : t_other ≤ 3 * M_diff := by
      have h1 : (1 / 3 : ℝ) * t_other ≤ M_diff := by
        dsimp only [t_other, M_diff]
        rw [Finset.mul_sum]
        have hsub : K.powerset.filter (fun S => S ≠ T) ⊆ K.powerset := Finset.filter_subset _ _
        refine le_trans (Finset.sum_le_sum fun S hS => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun S hS' _ => mul_nonneg (Nat.cast_nonneg _) (hM_diff_terms_nonneg S hS')))
        rcases eq_or_ne S ∅ with rfl | hS0
        · simp [hnS_empty]
        · have hdef := hS_defect S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2 hS0
          have hnn : 0 ≤ (nS S : ℝ) := Nat.cast_nonneg _
          nlinarith only [hdef, hnn]
      linarith only [h1]
    obtain ⟨hu_out_sharp, hR_sum_sq_B, hRR_B, hM_diff_const, ht_const⟩ :=
      H2Proof.stepB_out_bounds G hk hCpos K T hTK hKC u hu_nonneg hu_norm lam hlam_ge_one
        hlam_ge_sqrt hm_pos nS heig_K hdeg_T M_diff eK hmaster_k2 hM_diff_rough ht_le_3M
    have heK_nn : 0 ≤ (eK : ℝ) := Nat.cast_nonneg _
    have hM_diff_ub : M_diff ≤ kR ^ 2 + D := by linarith only [hM_diff_const, heK_nn]
    have ht_nat_le : ∑ S ∈ K.powerset.filter (fun S => S ≠ T), nS S ≤ Nat.ceil C0' := by
      have hcast : ((∑ S ∈ K.powerset.filter (fun S => S ≠ T), nS S : ℕ) : ℝ) = t_other := by
        dsimp only [t_other]
        push_cast
        rfl
      have hle : ((∑ S ∈ K.powerset.filter (fun S => S ≠ T), nS S : ℕ) : ℝ) ≤ (Nat.ceil C0' : ℝ) := by
        rw [hcast]
        exact le_trans ht_const (Nat.le_ceil C0')
      exact_mod_cast hle
    have hnST_T_lower : (m : ℝ) - CR ^ 2 - CR * C0' ≤ (nS T : ℝ) * (T.card : ℝ) := by
      have hsum_split : ∑ S ∈ K.powerset, (nS S : ℝ) * (S.card : ℝ) =
          (nS T : ℝ) * (T.card : ℝ) +
            ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) * (S.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not K.powerset (fun S => S ≠ T)]
        have hf : K.powerset.filter (fun S => ¬ S ≠ T) = {T} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hTK_pow, h⟩⟩
        rw [hf, Finset.sum_singleton, add_comm]
      have hother_ub : ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) * (S.card : ℝ) ≤
          CR * C0' := by
        calc ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) * (S.card : ℝ)
            ≤ ∑ S ∈ K.powerset.filter (fun S => S ≠ T), (nS S : ℝ) * CR := by
              refine Finset.sum_le_sum fun S hS => ?_
              have hSc : (S.card : ℝ) ≤ CR := by
                dsimp only [CR]
                exact_mod_cast le_trans (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)) hKC
              exact mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _)
          _ = t_other * CR := by rw [← Finset.sum_mul]
          _ ≤ C0' * CR := mul_le_mul_of_nonneg_right ht_const (by linarith only [hCR_ge])
          _ = CR * C0' := mul_comm _ _
      have heK_real : (eK : ℝ) ≤ CR ^ 2 := by dsimp only [CR]; exact_mod_cast heK_le_C2
      linarith only [htrM, hsum_split, hother_ub, heK_real]
    have hlam_sq_m_diff : lam ^ 2 - (nS T : ℝ) * (T.card : ℝ) ≤ CR * lam + CR ^ 2 + CR * C0' := by
      have h1 : lam ^ 2 ≤ (m : ℝ) + lam * CR := by
        have hq : lam * quadK ≤ lam * CR := mul_le_mul_of_nonneg_left hquadK_le_C hlam_pos.le
        linarith only [hM_diff_eq, hM_diff_nonneg, heK_nn, hq]
      linarith only [h1, hnST_T_lower]
    have hM_lb : (nS T : ℝ) * (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 ≤ M_diff := by
      have hdef := H2Proof.subset_norm_defect K T hTK u hu_norm
      have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T, (u a - u b) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : (T.card : ℝ) * ∑ i ∈ K \ T, u i ^ 2 ≤ (T.card : ℝ) - (∑ t ∈ T, u t) ^ 2 := by
        rw [hdef]; linarith only [hnn]
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hT_term_diff
    have hB_nn : 0 ≤ B := by dsimp only [B, A1]; positivity
    have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
    have hC0_nn : 0 ≤ C0' := by dsimp only [C0']; positivity
    have hm_cond1 : 2 * (CR ^ 2 + CR * C0' + 1) ≤ (m : ℝ) := by
      have hnat : 2 * (C ^ 2 + C * Nat.ceil C0' + 1) ≤ m := by
        have : 2 * (C ^ 2 + C * Nat.ceil C0' + 1) ≤ M1 := by dsimp only [M1]; omega
        exact le_trans this hm_ge
      have h1 : (2 * (C ^ 2 + C * Nat.ceil C0' + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      have hceil := Nat.le_ceil C0'
      dsimp only [CR]
      nlinarith only [h1, hceil, hCR_ge]
    have hm_cond2 : 4 * CR * (kR ^ 2 + D) * (16 * CR ^ 3) ^ 2 ≤ (m : ℝ) := by
      have hnat : Nat.ceil (4 * CR * (kR ^ 2 + D) * (16 * CR ^ 3) ^ 2) ≤ m := by
        have : Nat.ceil (4 * CR * (kR ^ 2 + D) * (16 * CR ^ 3) ^ 2) ≤ M1 := by
          dsimp only [M1]; omega
        exact le_trans this hm_ge
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hT_le_k : T.card ≤ k :=
      H2Proof.stepC_card_le_k G hk hCpos K T hTK hKC hT_card_pos u hu_nonneg hu_norm
        lam hlam_ge_one eK _ (nS T) M_diff B D C0' hB_nn hD_nn hC0_nn h2eT_eq_full
        (H2Proof.sum_edges_within_subset G K T hTK)
        hm_cond1 hm_cond2 hlam_ge_L2 hM_diff_ub hnST_T_lower hlam_sq_m_diff hR_sum_sq_B hRR_B
        hM_lb hT_term_diff hdeg_T hmaster
    have hT_card_eq : T.card = k := le_antisymm hT_le_k hT_ge_k
    have hT_clique : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → G.Adj v w := by
      intro v hv w hw hne
      have hsub : T.filter (fun t => G.Adj v t) ⊆ T.erase v := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, hvt⟩
        exact Finset.mem_erase.mpr ⟨hvt.ne.symm, htT⟩
      have hcard_eq : (T.erase v).card ≤ (T.filter (fun t => G.Adj v t)).card := by
        rw [Finset.card_erase_of_mem hv, hT_card_eq, hdeg_T_eq v hv]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq
      have hw_er : w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
      rw [← heq] at hw_er
      exact (Finset.mem_filter.mp hw_er).2
    let J : Finset (Fin n) := (K \ T) ∪ (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) ≠ T))
    have hJ_card : J.card ≤ C' := by
      have h1 : (K \ T).card ≤ C := le_trans (Finset.card_le_card Finset.sdiff_subset) hKC
      have h2 : (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) ≠ T)).card =
          ∑ S ∈ K.powerset.filter (fun S => S ≠ T), nS S := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_powerset]
        constructor
        · rintro ⟨hvK, hne⟩
          exact ⟨hvK, Finset.filter_subset _ _, hne⟩
        · rintro ⟨hvK, _, hne⟩
          exact ⟨hvK, hne⟩
      calc J.card ≤ (K \ T).card + (Kᶜ.filter (fun v => K.filter (fun t => G.Adj v t) ≠ T)).card :=
            Finset.card_union_le _ _
        _ ≤ C + Nat.ceil C0' := by rw [h2]; exact Nat.add_le_add h1 ht_nat_le
        _ = C' := rfl
    refine ⟨T, J, hT_card_eq, hT_clique, hJ_card, ?_⟩
    intro v hvT hvJ w
    have hvK : v ∉ K := fun hvK =>
      hvJ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvK, hvT⟩))
    have hfv : K.filter (fun t => G.Adj v t) = T := by
      by_contra hne
      exact hvJ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hvK, hne⟩))
    constructor
    · intro hvw
      have hwK : w ∈ K := (hKcov v w hvw).resolve_left hvK
      rw [← hfv]
      exact Finset.mem_filter.mpr ⟨hwK, hvw⟩
    · intro hwT
      rw [← hfv] at hwT
      exact (Finset.mem_filter.mp hwT).2
