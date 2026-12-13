import OMAReductions.R_arxiv_2609_13666_R1
import Mathlib

-- Step arxiv-2609.13666.R1.H3: hypothesis H3 of reduction arxiv-2609.13666.R1
-- Credit: @aren209
-- Proof by contradiction using Rayleigh quotient bounds on ExtremalGraph k q r and G.

namespace OMA.H3Proof

private theorem quadForm_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    dotProduct x ((G.adjMatrix ℝ).mulVec x) =
      ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  classical
  rw [dotProduct]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp [SimpleGraph.adjMatrix_apply, h]
  · simp [SimpleGraph.adjMatrix_apply, h]

private theorem bddAbove_rayleigh {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddAbove {a : ℝ | ∃ x : V → ℝ, (∑ v : V, x v ^ 2) = 1 ∧
      a = dotProduct x ((G.adjMatrix ℝ).mulVec x)} := by
  classical
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro a ⟨x, hxnorm, rfl⟩
  rw [quadForm_eq_sum]
  calc
    ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0)
      ≤ ∑ u : V, ∑ v : V, (x u ^ 2 + x v ^ 2) / 2 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · nlinarith [sq_nonneg (x u - x v)]
        · positivity
    _ = (Fintype.card V : ℝ) * (∑ u : V, x u ^ 2) := by
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ = (Fintype.card V : ℝ) := by rw [hxnorm, mul_one]

private theorem nonempty_rayleigh {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) :
    Set.Nonempty {a : ℝ | ∃ x : Fin n → ℝ, (∑ v : Fin n, x v ^ 2) = 1 ∧
      a = dotProduct x ((G.adjMatrix ℝ).mulVec x)} := by
  let v₀ : Fin n := ⟨0, hn⟩
  let x : Fin n → ℝ := fun v => if v = v₀ then 1 else 0
  refine ⟨dotProduct x ((G.adjMatrix ℝ).mulVec x), x, ?_, rfl⟩
  have hxsq : ∀ v : Fin n, x v ^ 2 = if v = v₀ then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : v = v₀ <;> simp [x, hv]
  simp [hxsq]

private theorem sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnonneg : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * ((s.card : ℝ) * ∑ a ∈ s, f a ^ 2) - 2 * (∑ a ∈ s, f a) ^ 2 := by
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_partition_TJU {n : ℕ} (T J : Finset (Fin n)) (g : Fin n → ℝ) :
    ∑ v : Fin n, g v =
      (∑ t ∈ T, g t) + (∑ z ∈ J \ T, g z) + (∑ u ∈ (T ∪ J)ᶜ, g u) := by
  have hTJ' : Disjoint T (J \ T) := Finset.disjoint_left.mpr fun x hxT hx =>
    (Finset.mem_sdiff.mp hx).2 hxT
  have hTU : Disjoint T (T ∪ J)ᶜ := Finset.disjoint_left.mpr fun x hxT hx =>
    (Finset.mem_compl.mp hx) (Finset.mem_union_left J hxT)
  have hJ'U : Disjoint (J \ T) (T ∪ J)ᶜ := Finset.disjoint_left.mpr fun x hxJ hx =>
    (Finset.mem_compl.mp hx) (Finset.mem_union_right T (Finset.mem_sdiff.mp hxJ).1)
  have hUniv : T ∪ (J \ T) ∪ (T ∪ J)ᶜ = Finset.univ := by
    ext x
    by_cases hxT : x ∈ T <;> by_cases hxJ : x ∈ J <;> simp [hxT, hxJ]
  rw [← hUniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hTU, hJ'U⟩),
    Finset.sum_union hTJ']

private theorem card_filter_lt_fin {k r : ℕ} (hrk : r < k) :
    ((Finset.univ : Finset (Fin k)).filter (fun i : Fin k => i.val < r)).card = r := by
  let f : Fin r → Fin k := fun j => ⟨j.val, Nat.lt_trans j.isLt hrk⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Fin.mk.inj hab)
  have himg : Finset.univ.image f =
      (Finset.univ : Finset (Fin k)).filter (fun i : Fin k => i.val < r) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← himg, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]

private theorem ext_adj_inl_inl (k q r : ℕ) (i j : Fin k) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  simp

private theorem ext_adj_inl_inrl (k q r : ℕ) (i : Fin k) (p : Fin q) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inl p)) := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  simp

private theorem ext_adj_inrl_inl (k q r : ℕ) (p : Fin q) (i : Fin k) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl p)) (Sum.inl i) := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  simp

private theorem ext_adj_inl_inrr (k q r : ℕ) (i : Fin k) (u : Unit) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) (Sum.inr (Sum.inr u)) ↔
      i.val < r := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  simp

private theorem ext_adj_inrr_inl (k q r : ℕ) (u : Unit) (i : Fin k) :
    (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr u)) (Sum.inl i) ↔
      i.val < r := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  simp

private theorem ext_not_adj_inr_inr (k q r : ℕ) (a b : Fin q ⊕ Unit) :
    ¬ (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr a) (Sum.inr b) := by
  dsimp [OMA.S_arxiv_2609_13666.ExtremalGraph, SimpleGraph.fromRel]
  cases a <;> cases b <;> simp

private theorem mu_le_spectralRadius_extremal (k q r : ℕ) (hk : 3 ≤ k) (hrk : r < k)
    (A₀ μ : ℝ) (hA₀ : A₀ = (k : ℝ) * q + (r : ℝ) ^ 2 / k) (hμ_pos : 0 < μ)
    (hμ_eq : μ ^ 2 - ((k : ℝ) - 1) * μ = A₀) :
    μ ≤ OMA.S_arxiv_2609_13666.spectralRadius (OMA.S_arxiv_2609_13666.ExtremalGraph k q r) := by
  classical
  let V₀ := Fin k ⊕ (Fin q ⊕ Unit)
  let G₀ := OMA.S_arxiv_2609_13666.ExtremalGraph k q r
  let y : V₀ → ℝ := fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => (k : ℝ) / μ
    | Sum.inr (Sum.inr _) => (r : ℝ) / μ
  let N : ℝ := ∑ v : V₀, y v ^ 2
  let Q : ℝ := ∑ u : V₀, ∑ v : V₀, if G₀.Adj u v then y u * y v else 0
  have hN : N = (k : ℝ) + (q : ℝ) * ((k : ℝ) / μ) ^ 2 + ((r : ℝ) / μ) ^ 2 := by
    dsimp [N, y]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hsum_ite : ∀ c : ℝ, (∑ i : Fin k, if i.val < r then c else 0) = (r : ℝ) * c := by
    intro c
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_fin hrk, nsmul_eq_mul]
  have hsum_diag : (∑ i : Fin k, ∑ j : Fin k, if i ≠ j then (1 : ℝ) else 0) =
      (k : ℝ) * ((k : ℝ) - 1) := by
    have hinner : ∀ i : Fin k, (∑ j : Fin k, if i ≠ j then (1 : ℝ) else 0) = (k : ℝ) - 1 := by
      intro i
      have hterm : ∀ j : Fin k, (if i ≠ j then (1 : ℝ) else 0) = 1 - if j = i then (1 : ℝ) else 0 := by
        intro j
        by_cases hij : j = i
        · subst hij
          simp
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hQ : Q = (k : ℝ) * ((k : ℝ) - 1) +
      2 * ((k : ℝ) * q * ((k : ℝ) / μ) + (r : ℝ) * ((r : ℝ) / μ)) := by
    dsimp [Q, G₀]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin k, ∑ v : V₀,
        if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) v then y (Sum.inl i) * y v else 0) =
        (k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * q * ((k : ℝ) / μ) + (r : ℝ) * ((r : ℝ) / μ) := by
      have hrow : ∀ i : Fin k,
          (∑ v : V₀, if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inl i) v
            then y (Sum.inl i) * y v else 0) =
          (∑ j : Fin k, if i ≠ j then (1 : ℝ) else 0) +
          (q : ℝ) * ((k : ℝ) / μ) +
          (if i.val < r then (r : ℝ) / μ else 0) := by
        intro i
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        simp only [ext_adj_inl_inl, ext_adj_inl_inrl, ext_adj_inl_inrr, y, ite_true, one_mul, mul_one]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hrow, Finset.sum_add_distrib]
      rw [hsum_diag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_ite]
      ring
    have h2 : (∑ p : Fin q, ∑ v : V₀,
        if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl p)) v
          then y (Sum.inr (Sum.inl p)) * y v else 0) =
        (k : ℝ) * q * ((k : ℝ) / μ) := by
      have hrow : ∀ p : Fin q,
          (∑ v : V₀, if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inl p)) v
            then y (Sum.inr (Sum.inl p)) * y v else 0) =
          (k : ℝ) * ((k : ℝ) / μ) := by
        intro p
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        simp only [ext_adj_inrl_inl, ext_not_adj_inr_inr, y, ite_true, ite_false, mul_one,
          add_zero, Finset.sum_const_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have h3 : (∑ u : Unit, ∑ v : V₀,
        if (OMA.S_arxiv_2609_13666.ExtremalGraph k q r).Adj (Sum.inr (Sum.inr u)) v
          then y (Sum.inr (Sum.inr u)) * y v else 0) =
        (r : ℝ) * ((r : ℝ) / μ) := by
      rw [Fintype.sum_unique (ι := Unit), Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_unique (ι := Unit)]
      simp only [ext_adj_inrr_inl, ext_not_adj_inr_inr, y, ite_false, mul_one, add_zero,
        Finset.sum_const_zero]
      exact hsum_ite ((r : ℝ) / μ)
    rw [h1, h2, h3]
    ring
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  have hN_pos : 0 < N := by
    rw [hN]
    positivity
  have hsqrtN_ne : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have hQN : Q = μ * N := by
    have h1 : (k : ℝ) ^ 2 * q + (r : ℝ) ^ 2 = (k : ℝ) * A₀ := by
      rw [hA₀]
      field_simp [hk_ne]
    rw [hQ, hN]
    apply mul_right_cancel₀ hμ_ne
    calc
      ((k : ℝ) * ((k : ℝ) - 1) + 2 * ((k : ℝ) * q * ((k : ℝ) / μ) + (r : ℝ) * ((r : ℝ) / μ))) * μ
        = (k : ℝ) * ((k : ℝ) - 1) * μ + 2 * ((k : ℝ) ^ 2 * q + (r : ℝ) ^ 2) := by
          field_simp [hμ_ne]
      _ = (k : ℝ) * ((k : ℝ) - 1) * μ + 2 * ((k : ℝ) * A₀) := by rw [h1]
      _ = (k : ℝ) * μ ^ 2 + (k : ℝ) * A₀ := by
          have hpol : (k : ℝ) * ((k : ℝ) - 1) * μ + (k : ℝ) * A₀ = (k : ℝ) * μ ^ 2 := by
            nlinarith [hμ_eq]
          linarith
      _ = (k : ℝ) * μ ^ 2 + ((k : ℝ) ^ 2 * q + (r : ℝ) ^ 2) := by rw [← h1]
      _ = μ * ((k : ℝ) + (q : ℝ) * ((k : ℝ) / μ) ^ 2 + ((r : ℝ) / μ) ^ 2) * μ := by
          field_simp [hμ_ne]; ring
  let x₀ : V₀ → ℝ := fun v => y v / Real.sqrt N
  have hx₀_norm : (∑ v : V₀, x₀ v ^ 2) = 1 := by
    calc
      ∑ v : V₀, x₀ v ^ 2 = ∑ v : V₀, y v ^ 2 / Real.sqrt N ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => by dsimp [x₀]; ring
      _ = N / Real.sqrt N ^ 2 := by rw [← Finset.sum_div]
      _ = N / N := by rw [hsqN]
      _ = 1 := div_self hN_pos.ne'
  have hx₀_val : μ = dotProduct x₀ ((G₀.adjMatrix ℝ).mulVec x₀) := by
    rw [quadForm_eq_sum]
    have hq_scaled : (∑ u : V₀, ∑ v : V₀, if G₀.Adj u v then x₀ u * x₀ v else 0) =
        Q / Real.sqrt N ^ 2 := by
      calc
        ∑ u : V₀, ∑ v : V₀, (if G₀.Adj u v then x₀ u * x₀ v else 0)
          = ∑ u : V₀, ∑ v : V₀, (if G₀.Adj u v then y u * y v else 0) / Real.sqrt N ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · dsimp [x₀]; ring
            · ring
        _ = Q / Real.sqrt N ^ 2 := by
            simp_rw [← Finset.sum_div]
            rfl
    rw [hq_scaled, hsqN, hQN, mul_div_cancel_right₀ _ hN_pos.ne']
  unfold OMA.S_arxiv_2609_13666.spectralRadius
  exact le_csSup (bddAbove_rayleigh G₀) ⟨x₀, hx₀_norm, hx₀_val⟩

set_option maxHeartbeats 800000 in
private theorem spectralRadius_le_lambdaStar {k q r n C' : ℕ}
    (G : SimpleGraph (Fin n)) (hk : 3 ≤ k) (_hr1 : 1 ≤ r) (hrk : r < k)
    (hEdges : G.edgeSet.ncard = k.choose 2 + k * q + r)
    (T J : Finset (Fin n)) (hTcard : T.card = k)
    (hTclique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (hJcard : J.card ≤ C')
    (hOutside : ∀ v, v ∉ T → v ∉ J → ∀ u, G.Adj v u ↔ u ∈ T)
    (hDelta : r * (k - r) + 1 ≤
      ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} * (k - Set.ncard {t | t ∈ T ∧ G.Adj z t}) +
        k * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T})
    (Astar lam : ℝ)
    (hAstar : Astar = (k : ℝ) * q + (r : ℝ) ^ 2 / k - 1 / (2 * (k : ℝ)))
    (hlam_pos : 0 < lam) (hlam_sub_pos : 0 < lam - (C' : ℝ))
    (hlam_eq : lam ^ 2 - ((k : ℝ) - 1) * lam = Astar)
    (hCk_le : (C' : ℝ) * (k : ℝ) ≤ lam - (C' : ℝ))
    (hC_quad_le : 2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1) ≤ lam - (C' : ℝ)) :
    OMA.S_arxiv_2609_13666.spectralRadius G ≤ lam := by
  classical
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hn_pos : 0 < n := by
    have hpos : 0 < T.card := by omega
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp hpos
    exact Fin.pos v₀
  let J' : Finset (Fin n) := J \ T
  let U : Finset (Fin n) := (T ∪ J)ᶜ
  let d : Fin n → ℕ := fun z => Set.ncard {t | t ∈ T ∧ G.Adj z t}
  let eOff : ℕ := Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T}
  let Δ : ℕ := ∑ z ∈ Tᶜ, d z * (k - d z) + k * eOff
  have hJ'_card : J'.card ≤ C' := le_trans (Finset.card_le_card Finset.sdiff_subset) hJcard
  have hU_mem : ∀ u : Fin n, u ∈ U → u ∉ T ∧ u ∉ J := by
    intro u hu
    simpa [U] using hu
  have hTc_eq : Tᶜ = U ∪ J' := by
    ext v
    by_cases hvT : v ∈ T <;> by_cases hvJ : v ∈ J <;> simp [U, J', hvT, hvJ]
  have hUJ'_disj : Disjoint U J' := Finset.disjoint_left.mpr fun v hvU hvJ' =>
    (hU_mem v hvU).2 (Finset.mem_sdiff.mp hvJ').1
  have hd_eq : ∀ z : Fin n, (T.filter (fun t => G.Adj z t)).card = d z := by
    intro z
    dsimp [d]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext t
    simp
  have hd_le : ∀ z : Fin n, d z ≤ k := by
    intro z
    rw [← hd_eq z, ← hTcard]
    exact Finset.card_filter_le _ _
  have hd_U : ∀ z : Fin n, z ∈ U → d z = k := by
    intro z hzU
    obtain ⟨hzT, hzJ⟩ := hU_mem z hzU
    have hset : {t | t ∈ T ∧ G.Adj z t} = (T : Set (Fin n)) := by
      ext t
      simp [hOutside z hzT hzJ t]
    dsimp [d]
    rw [hset, Set.ncard_coe_finset, hTcard]
  have hedge_count := OMA.R_arxiv_2609_13666_R1.edge_count G T hTclique
  have hsum_d_Tc : ∑ z ∈ Tᶜ, d z = k * U.card + ∑ z ∈ J', d z := by
    rw [hTc_eq, Finset.sum_union hUJ'_disj]
    have hUsum : ∑ z ∈ U, d z = k * U.card := by
      calc
        ∑ z ∈ U, d z = ∑ _z ∈ U, k := Finset.sum_congr rfl fun z hz => hd_U z hz
        _ = U.card * k := by simp
        _ = k * U.card := Nat.mul_comm _ _
    rw [hUsum]
  have hnat_edges : k * q + r = k * U.card + ∑ z ∈ J', d z + eOff := by
    have h1 : k.choose 2 + k * q + r = k.choose 2 + (k * U.card + ∑ z ∈ J', d z) + eOff := by
      calc
        k.choose 2 + k * q + r = G.edgeSet.ncard := hEdges.symm
        _ = T.card.choose 2 + ∑ z ∈ Tᶜ, d z + eOff := hedge_count
        _ = k.choose 2 + (k * U.card + ∑ z ∈ J', d z) + eOff := by
              rw [hTcard, hsum_d_Tc]
    omega
  have hDelta_J' : Δ = ∑ z ∈ J', d z * (k - d z) + k * eOff := by
    dsimp [Δ]
    rw [hTc_eq, Finset.sum_union hUJ'_disj]
    have hUzero : ∑ z ∈ U, d z * (k - d z) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [hd_U z hz, Nat.sub_self, mul_zero]
    rw [hUzero, zero_add]
  let S2 : ℝ := ∑ z ∈ J', (d z : ℝ) ^ 2
  have hS2_eq : k * (U.card : ℝ) + S2 / k = (k : ℝ) * q + r - (Δ : ℝ) / k := by
    have hDelta_real : (Δ : ℝ) =
        (k : ℝ) * (∑ z ∈ J', (d z : ℝ)) - S2 + (k : ℝ) * (eOff : ℝ) := by
      have hcast : (Δ : ℝ) = ∑ z ∈ J', (d z : ℝ) * ((k : ℝ) - (d z : ℝ)) + (k : ℝ) * (eOff : ℝ) := by
        rw [hDelta_J', Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
        refine congrArg (· + (k : ℝ) * (eOff : ℝ)) ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Nat.cast_mul, Nat.cast_sub (hd_le z)]
      have hexp : ∑ z ∈ J', (d z : ℝ) * ((k : ℝ) - (d z : ℝ)) =
          (k : ℝ) * (∑ z ∈ J', (d z : ℝ)) - S2 := by
        calc
          ∑ z ∈ J', (d z : ℝ) * ((k : ℝ) - (d z : ℝ))
            = ∑ z ∈ J', ((k : ℝ) * (d z : ℝ) - (d z : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun z _ => by ring
          _ = (k : ℝ) * (∑ z ∈ J', (d z : ℝ)) - S2 := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [hcast, hexp]
    have hnat_real : (k : ℝ) * q + r = (k : ℝ) * (U.card : ℝ) + (∑ z ∈ J', (d z : ℝ)) + (eOff : ℝ) := by
      exact_mod_cast hnat_edges
    apply mul_right_cancel₀ hk_ne
    calc
      ((k : ℝ) * (U.card : ℝ) + S2 / (k : ℝ)) * (k : ℝ)
        = (k : ℝ) * (U.card : ℝ) * (k : ℝ) + S2 := by field_simp [hk_ne]
      _ = ((k : ℝ) * (U.card : ℝ) + (∑ z ∈ J', (d z : ℝ)) + (eOff : ℝ)) * (k : ℝ) -
            ((k : ℝ) * (∑ z ∈ J', (d z : ℝ)) - S2 + (k : ℝ) * (eOff : ℝ)) := by ring
      _ = ((k : ℝ) * q + r) * (k : ℝ) - (Δ : ℝ) := by rw [← hnat_real, ← hDelta_real]
      _ = ((k : ℝ) * q + r - (Δ : ℝ) / (k : ℝ)) * (k : ℝ) := by field_simp [hk_ne]
  have hS2_le : S2 ≤ (C' : ℝ) * (k : ℝ) ^ 2 := by
    calc
      S2 = ∑ z ∈ J', (d z : ℝ) ^ 2 := rfl
      _ ≤ ∑ _z ∈ J', (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hdz_le : (d z : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_le z
          nlinarith [hdz_le, show (0 : ℝ) ≤ (d z : ℝ) by positivity]
      _ = (J'.card : ℝ) * (k : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (C' : ℝ) * (k : ℝ) ^ 2 := by
          have hJ'_real : (J'.card : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hJ'_card
          nlinarith [sq_nonneg (k : ℝ)]
  have hDelta_real : (r : ℝ) * ((k : ℝ) - (r : ℝ)) + 1 ≤ (Δ : ℝ) := by
    have hrk_le : r ≤ k := hrk.le
    have hcast : ((r * (k - r) + 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hDelta
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hrk_le] at hcast
    exact hcast
  unfold OMA.S_arxiv_2609_13666.spectralRadius
  refine csSup_le (nonempty_rayleigh G hn_pos) ?_
  rintro a ⟨x, hxnorm, rfl⟩
  rw [quadForm_eq_sum]
  let ST : ℝ := ∑ t ∈ T, x t
  let T2 : ℝ := ∑ t ∈ T, x t ^ 2
  let J2 : ℝ := ∑ z ∈ J', x z ^ 2
  let U2 : ℝ := ∑ u ∈ U, x u ^ 2
  let Sz : Fin n → ℝ := fun z => ∑ t ∈ T, if G.Adj z t then x t else 0
  have hsum_norm : ∑ v : Fin n, x v ^ 2 = T2 + J2 + U2 := sum_partition_TJU T J (fun v => x v ^ 2)
  have hTT : (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then x u * x v else 0) = ST ^ 2 - T2 := by
    have hrow : ∀ u ∈ T, (∑ v ∈ T, if G.Adj u v then x u * x v else 0) =
        x u * ST - x u ^ 2 := by
      intro u hu
      have hterm : ∀ v ∈ T, (if G.Adj u v then x u * x v else 0) =
          x u * x v - (if v = u then x u ^ 2 else 0) := by
        intro v hv
        by_cases huv : v = u
        · subst huv
          simp
          ring
        · have hadj : G.Adj u v := hTclique u hu v hv (Ne.symm huv)
          simp [huv, hadj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', if_pos hu]
    calc
      ∑ u ∈ T, ∑ v ∈ T, (if G.Adj u v then x u * x v else 0)
        = ∑ u ∈ T, (x u * ST - x u ^ 2) := Finset.sum_congr rfl hrow
      _ = (∑ u ∈ T, x u) * ST - T2 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ST ^ 2 - T2 := by ring
  have hTU : (∑ t ∈ T, ∑ u ∈ U, if G.Adj t u then x t * x u else 0) =
      ∑ u ∈ U, x u * ST := by
    have hterm : ∀ t ∈ T, ∀ u ∈ U, (if G.Adj t u then x t * x u else 0) = x t * x u := by
      intro t ht u hu
      obtain ⟨huT, huJ⟩ := hU_mem u hu
      have hadj : G.Adj t u := by symm; exact (hOutside u huT huJ t).mpr ht
      simp [hadj]
    calc
      ∑ t ∈ T, ∑ u ∈ U, (if G.Adj t u then x t * x u else 0)
        = ∑ t ∈ T, ∑ u ∈ U, x t * x u :=
          Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun u hu => hterm t ht u hu
      _ = ∑ u ∈ U, ∑ t ∈ T, x t * x u := Finset.sum_comm
      _ = ∑ u ∈ U, x u * ST := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_mul]
          ring
  have hUT : (∑ u ∈ U, ∑ t ∈ T, if G.Adj u t then x u * x t else 0) =
      ∑ u ∈ U, x u * ST := by
    have hterm : ∀ u ∈ U, ∀ t ∈ T, (if G.Adj u t then x u * x t else 0) = x u * x t := by
      intro u hu t ht
      obtain ⟨huT, huJ⟩ := hU_mem u hu
      simp [(hOutside u huT huJ t).mpr ht]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun t ht => hterm u hu t ht, ← Finset.mul_sum]
  have hUU : (∑ u ∈ U, ∑ w ∈ U, if G.Adj u w then x u * x w else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨huT, huJ⟩ := hU_mem u hu
    obtain ⟨hwT, _⟩ := hU_mem w hw
    have hn : ¬ G.Adj u w := by
      rw [hOutside u huT huJ w]
      exact hwT
    simp [hn]
  have hUJ' : (∑ u ∈ U, ∑ z ∈ J', if G.Adj u z then x u * x z else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨huT, huJ⟩ := hU_mem u hu
    have hzT : z ∉ T := (Finset.mem_sdiff.mp hz).2
    have hn : ¬ G.Adj u z := by
      rw [hOutside u huT huJ z]
      exact hzT
    simp [hn]
  have hJ'U : (∑ z ∈ J', ∑ u ∈ U, if G.Adj z u then x z * x u else 0) = 0 := by
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨huT, huJ⟩ := hU_mem u hu
    have hzT : z ∉ T := (Finset.mem_sdiff.mp hz).2
    have hn : ¬ G.Adj z u := fun hadj => hzT ((hOutside u huT huJ z).mp (by symm; exact hadj))
    simp [hn]
  have hTJ' : (∑ t ∈ T, ∑ z ∈ J', if G.Adj t z then x t * x z else 0) =
      ∑ z ∈ J', x z * Sz z := by
    calc
      ∑ t ∈ T, ∑ z ∈ J', (if G.Adj t z then x t * x z else 0)
        = ∑ z ∈ J', ∑ t ∈ T, (if G.Adj t z then x t * x z else 0) := Finset.sum_comm
      _ = ∑ z ∈ J', ∑ t ∈ T, x z * (if G.Adj z t then x t else 0) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
          by_cases hadj : G.Adj z t
          · have hadj' : G.Adj t z := by symm; exact hadj
            simp [hadj, hadj', mul_comm]
          · have hadj' : ¬ G.Adj t z := fun h => hadj (by symm; exact h)
            simp [hadj, hadj']
      _ = ∑ z ∈ J', x z * Sz z := by
          refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
  have hJ'T : (∑ z ∈ J', ∑ t ∈ T, if G.Adj z t then x z * x t else 0) =
      ∑ z ∈ J', x z * Sz z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    have hterm : ∀ t ∈ T, (if G.Adj z t then x z * x t else 0) = x z * (if G.Adj z t then x t else 0) := by
      intro t _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hJ'J' : (∑ z ∈ J', ∑ w ∈ J', if G.Adj z w then x z * x w else 0) ≤ (C' : ℝ) * J2 := by
    calc
      ∑ z ∈ J', ∑ w ∈ J', (if G.Adj z w then x z * x w else 0)
        ≤ ∑ z ∈ J', ∑ w ∈ J', (x z ^ 2 + x w ^ 2) / 2 := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · nlinarith [sq_nonneg (x z - x w)]
          · positivity
      _ = (J'.card : ℝ) * J2 := by
          simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp [J2]
          ring
      _ ≤ (C' : ℝ) * J2 := by
          have hJ'_real : (J'.card : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hJ'_card
          have hJ2_nn : 0 ≤ J2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
  have hQ_split :
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) =
        (ST ^ 2 - T2) + 2 * (∑ u ∈ U, x u * ST) + 2 * (∑ z ∈ J', x z * Sz z) +
          ∑ z ∈ J', ∑ w ∈ J', if G.Adj z w then x z * x w else 0 := by
    let B : Fin n → Fin n → ℝ := fun u v => if G.Adj u v then x u * x v else 0
    have houter : (∑ u : Fin n, ∑ v : Fin n, B u v) =
        (∑ u ∈ T, ∑ v : Fin n, B u v) + (∑ u ∈ J', ∑ v : Fin n, B u v) +
          (∑ u ∈ U, ∑ v : Fin n, B u v) :=
      sum_partition_TJU T J (fun u => ∑ v : Fin n, B u v)
    have hinner_term : ∀ u : Fin n, ∑ v : Fin n, B u v =
        (∑ v ∈ T, B u v) + (∑ v ∈ J', B u v) + (∑ v ∈ U, B u v) :=
      fun u => sum_partition_TJU T J (B u)
    have hinner : ∀ s : Finset (Fin n),
        (∑ u ∈ s, ∑ v : Fin n, B u v) =
          (∑ u ∈ s, ∑ v ∈ T, B u v) + (∑ u ∈ s, ∑ v ∈ J', B u v) +
            (∑ u ∈ s, ∑ v ∈ U, B u v) := by
      intro s
      simp_rw [hinner_term, Finset.sum_add_distrib]
    rw [houter, hinner T, hinner J', hinner U]
    dsimp only [B]
    rw [hTT, hTJ', hTU, hJ'T, hJ'U, hUT, hUJ', hUU]
    ring
  have hU_sq : ∑ u ∈ U, (2 * x u * ST - lam * x u ^ 2) ≤ (U.card : ℝ) * (ST ^ 2 / lam) := by
    calc
      ∑ u ∈ U, (2 * x u * ST - lam * x u ^ 2)
        ≤ ∑ _u ∈ U, ST ^ 2 / lam := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hdiff : ST ^ 2 / lam - (2 * x u * ST - lam * x u ^ 2) =
              (lam * x u - ST) ^ 2 / lam := by
            field_simp [hlam_pos.ne']
            ring
          have hnn : 0 ≤ (lam * x u - ST) ^ 2 / lam := by positivity
          linarith
      _ = (U.card : ℝ) * (ST ^ 2 / lam) := by simp [nsmul_eq_mul]
  have hJ'_sq : ∑ z ∈ J', (2 * x z * Sz z - (lam - (C' : ℝ)) * x z ^ 2) ≤
      ∑ z ∈ J', Sz z ^ 2 / (lam - (C' : ℝ)) := by
    refine Finset.sum_le_sum fun z _ => ?_
    have hdiff : Sz z ^ 2 / (lam - (C' : ℝ)) - (2 * x z * Sz z - (lam - (C' : ℝ)) * x z ^ 2) =
        ((lam - (C' : ℝ)) * x z - Sz z) ^ 2 / (lam - (C' : ℝ)) := by
      field_simp [hlam_sub_pos.ne']
      ring
    have hnn : 0 ≤ ((lam - (C' : ℝ)) * x z - Sz z) ^ 2 / (lam - (C' : ℝ)) := by positivity
    linarith
  have hQ_minus :
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) - lam * (T2 + J2 + U2) ≤
        (ST ^ 2 - (lam + 1) * T2) + (U.card : ℝ) * (ST ^ 2 / lam) +
          ∑ z ∈ J', Sz z ^ 2 / (lam - (C' : ℝ)) := by
    rw [hQ_split]
    have hid :
        (ST ^ 2 - T2) + 2 * (∑ u ∈ U, x u * ST) + 2 * (∑ z ∈ J', x z * Sz z) +
            (∑ z ∈ J', ∑ w ∈ J', if G.Adj z w then x z * x w else 0) - lam * (T2 + J2 + U2) =
          (ST ^ 2 - (lam + 1) * T2) +
            (∑ u ∈ U, (2 * x u * ST - lam * x u ^ 2)) +
            (∑ z ∈ J', (2 * x z * Sz z - (lam - (C' : ℝ)) * x z ^ 2)) +
            ((∑ z ∈ J', ∑ w ∈ J', if G.Adj z w then x z * x w else 0) - (C' : ℝ) * J2) := by
      have hU_id : ∑ u ∈ U, (2 * x u * ST - lam * x u ^ 2) = 2 * (∑ u ∈ U, x u * ST) - lam * U2 := by
        simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rfl
      have hJ'_id : ∑ z ∈ J', (2 * x z * Sz z - (lam - (C' : ℝ)) * x z ^ 2) =
          2 * (∑ z ∈ J', x z * Sz z) - (lam - (C' : ℝ)) * J2 := by
        simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rfl
      rw [hU_id, hJ'_id]
      ring
    rw [hid]
    linarith [hU_sq, hJ'_sq, hJ'J']
  let avg : ℝ := ST / (k : ℝ)
  let δ : Fin n → ℝ := fun t => x t - avg
  let D2 : ℝ := ∑ t ∈ T, δ t ^ 2
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδ_sum : ∑ t ∈ T, δ t = 0 := by
    calc
      ∑ t ∈ T, (x t - avg) = ST - (T.card : ℝ) * avg := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = ST - (k : ℝ) * (ST / (k : ℝ)) := by rw [hTcard]
      _ = 0 := by field_simp [hk_ne]; ring
  have hT2_decomp : T2 = ST ^ 2 / (k : ℝ) + D2 := by
    calc
      T2 = ∑ t ∈ T, (avg + δ t) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => by dsimp [δ]; ring
      _ = ∑ t ∈ T, (avg ^ 2 + 2 * avg * δ t + δ t ^ 2) := by
        refine Finset.sum_congr rfl fun t _ => by ring
      _ = (T.card : ℝ) * avg ^ 2 + 2 * avg * (∑ t ∈ T, δ t) + D2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rfl
      _ = (k : ℝ) * (ST / (k : ℝ)) ^ 2 + 2 * avg * 0 + D2 := by rw [hTcard, hδ_sum]
      _ = ST ^ 2 / (k : ℝ) + D2 := by field_simp [hk_ne]; ring
  have hSz_bound : ∀ z ∈ J',
      Sz z ^ 2 ≤ (1 + 1 / lam) * ((d z : ℝ) * avg) ^ 2 + (lam + 1) * ((k : ℝ) * D2) := by
    intro z _
    let Tz := T.filter (fun t => G.Adj z t)
    have hSz_eq : Sz z = (d z : ℝ) * avg + ∑ t ∈ Tz, δ t := by
      calc
        Sz z = ∑ t ∈ Tz, x t := (Finset.sum_filter _ _).symm
        _ = ∑ t ∈ Tz, (avg + δ t) := Finset.sum_congr rfl fun t _ => by dsimp [δ]; ring
        _ = (Tz.card : ℝ) * avg + ∑ t ∈ Tz, δ t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (d z : ℝ) * avg + ∑ t ∈ Tz, δ t := by rw [hd_eq z]
    let a0 : ℝ := (d z : ℝ) * avg
    let b0 : ℝ := ∑ t ∈ Tz, δ t
    have hsplit_sq : (a0 + b0) ^ 2 ≤ (1 + 1 / lam) * a0 ^ 2 + (lam + 1) * b0 ^ 2 := by
      have hdiff : (1 + 1 / lam) * a0 ^ 2 + (lam + 1) * b0 ^ 2 - (a0 + b0) ^ 2 =
          (a0 - lam * b0) ^ 2 / lam := by
        field_simp [hlam_pos.ne']
        ring
      have hnn : 0 ≤ (a0 - lam * b0) ^ 2 / lam := by positivity
      linarith
    have hb0_sq : b0 ^ 2 ≤ (k : ℝ) * D2 := by
      have hcs := sq_sum_le_card_mul_sum_sq_real Tz δ
      have hcard_le : (Tz.card : ℝ) ≤ (k : ℝ) := by
        rw [hd_eq z]
        exact_mod_cast hd_le z
      have hsum_le : ∑ t ∈ Tz, δ t ^ 2 ≤ D2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hsum_nn : 0 ≤ ∑ t ∈ Tz, δ t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc
        b0 ^ 2 ≤ (Tz.card : ℝ) * ∑ t ∈ Tz, δ t ^ 2 := hcs
        _ ≤ (k : ℝ) * D2 := mul_le_mul hcard_le hsum_le hsum_nn (by positivity)
    rw [hSz_eq]
    have hlam1_nn : 0 ≤ lam + 1 := by linarith
    have hmul_b : (lam + 1) * b0 ^ 2 ≤ (lam + 1) * ((k : ℝ) * D2) :=
      mul_le_mul_of_nonneg_left hb0_sq hlam1_nn
    linarith [hsplit_sq, hmul_b]
  have hSz_sum_bound :
      ∑ z ∈ J', Sz z ^ 2 / (lam - (C' : ℝ)) ≤
        ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2) * ST ^ 2 +
          ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2 := by
    calc
      ∑ z ∈ J', Sz z ^ 2 / (lam - (C' : ℝ))
        ≤ ∑ z ∈ J',
            ((1 + 1 / lam) * ((d z : ℝ) * avg) ^ 2 + (lam + 1) * ((k : ℝ) * D2)) /
              (lam - (C' : ℝ)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          exact div_le_div_of_nonneg_right (hSz_bound z hz) hlam_sub_pos.le
      _ = ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2) * ST ^ 2 +
            ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2 := by
          have hterm : ∀ z ∈ J',
              ((1 + 1 / lam) * ((d z : ℝ) * avg) ^ 2 + (lam + 1) * ((k : ℝ) * D2)) /
                (lam - (C' : ℝ)) =
              ((1 + 1 / lam) / (lam - (C' : ℝ))) * (ST ^ 2 / (k : ℝ) ^ 2) * (d z : ℝ) ^ 2 +
                ((k : ℝ) * (lam + 1) * D2 / (lam - (C' : ℝ))) := by
            intro z _
            dsimp [avg]
            field_simp [hk_ne, hlam_pos.ne', hlam_sub_pos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          dsimp [S2]
          ring
  have hD2_cancel : ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2 -
      (lam + 1) * D2 ≤ 0 := by
    have hJ'_real : (J'.card : ℝ) ≤ (C' : ℝ) := by exact_mod_cast hJ'_card
    have hfrac_le : (J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ)) ≤ 1 := by
      rw [div_le_one hlam_sub_pos]
      have hmul_k := mul_le_mul_of_nonneg_right hJ'_real hk_pos.le
      linarith [hCk_le]
    have hfac_nn : 0 ≤ (lam + 1) * D2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hfrac_le hfac_nn
    have heq : ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2 - (lam + 1) * D2 =
        ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * ((lam + 1) * D2) - 1 * ((lam + 1) * D2) := by
      ring
    linarith
  have hcoeff_le :
      (1 - (lam + 1) / (k : ℝ)) + (U.card : ℝ) / lam +
        ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2) ≤ 0 := by
    have hpart1 : 1 - (lam + 1) / (k : ℝ) = - Astar / ((k : ℝ) * lam) := by
      have hden : (k : ℝ) * lam ≠ 0 := mul_ne_zero hk_ne hlam_pos.ne'
      apply mul_right_cancel₀ hden
      calc
        (1 - (lam + 1) / (k : ℝ)) * ((k : ℝ) * lam)
          = - (lam ^ 2 - ((k : ℝ) - 1) * lam) := by field_simp [hk_ne]; ring
        _ = - Astar := by rw [hlam_eq]
        _ = (- Astar / ((k : ℝ) * lam)) * ((k : ℝ) * lam) := by field_simp [hden]
    have hpart2 : ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2) =
        S2 / ((k : ℝ) ^ 2 * lam) +
          ((C' : ℝ) + 1) * S2 / ((k : ℝ) ^ 2 * lam * (lam - (C' : ℝ))) := by
      field_simp [hk_ne, hlam_pos.ne', hlam_sub_pos.ne']
      ring
    have hnum_le : - Astar + (k : ℝ) * (U.card : ℝ) + S2 / (k : ℝ) ≤ - 1 / (2 * (k : ℝ)) := by
      have hcomb : - Astar + (k : ℝ) * (U.card : ℝ) + S2 / (k : ℝ) =
          ((r : ℝ) * ((k : ℝ) - (r : ℝ)) - (Δ : ℝ) + 1 / 2) / (k : ℝ) := by
        rw [add_assoc, hS2_eq, hAstar]
        field_simp [hk_ne]
        ring
      rw [hcomb]
      have htop : (r : ℝ) * ((k : ℝ) - (r : ℝ)) - (Δ : ℝ) + 1 / 2 ≤ -(1 / 2) := by linarith
      calc
        ((r : ℝ) * ((k : ℝ) - (r : ℝ)) - (Δ : ℝ) + 1 / 2) / (k : ℝ)
          ≤ (-(1 / 2)) / (k : ℝ) := div_le_div_of_nonneg_right htop hk_pos.le
        _ = - 1 / (2 * (k : ℝ)) := by ring
    have hmain_le :
        - Astar / ((k : ℝ) * lam) + (U.card : ℝ) / lam + S2 / ((k : ℝ) ^ 2 * lam) ≤
          - 1 / (2 * (k : ℝ) ^ 2 * lam) := by
      have hfac : - Astar / ((k : ℝ) * lam) + (U.card : ℝ) / lam + S2 / ((k : ℝ) ^ 2 * lam) =
          (- Astar + (k : ℝ) * (U.card : ℝ) + S2 / (k : ℝ)) / ((k : ℝ) * lam) := by
        field_simp [hk_ne, hlam_pos.ne']
      rw [hfac]
      have hden_pos : 0 < (k : ℝ) * lam := by positivity
      calc
        (- Astar + (k : ℝ) * (U.card : ℝ) + S2 / (k : ℝ)) / ((k : ℝ) * lam)
          ≤ (- 1 / (2 * (k : ℝ))) / ((k : ℝ) * lam) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = - 1 / (2 * (k : ℝ) ^ 2 * lam) := by
            field_simp [hk_ne, hlam_pos.ne']
    have herr_le :
        ((C' : ℝ) + 1) * S2 / ((k : ℝ) ^ 2 * lam * (lam - (C' : ℝ))) ≤
          1 / (2 * (k : ℝ) ^ 2 * lam) := by
      have hden1_pos : 0 < (k : ℝ) ^ 2 * lam * (lam - (C' : ℝ)) := by positivity
      have hs1 : ((C' : ℝ) + 1) * S2 / ((k : ℝ) ^ 2 * lam * (lam - (C' : ℝ))) ≤
          ((C' : ℝ) + 1) * ((C' : ℝ) * (k : ℝ) ^ 2) /
            ((k : ℝ) ^ 2 * lam * (lam - (C' : ℝ))) := by
        refine div_le_div_of_nonneg_right ?_ hden1_pos.le
        exact mul_le_mul_of_nonneg_left hS2_le (by positivity)
      have hs2 : ((C' : ℝ) + 1) * ((C' : ℝ) * (k : ℝ) ^ 2) /
            ((k : ℝ) ^ 2 * lam * (lam - (C' : ℝ))) =
          (C' : ℝ) * ((C' : ℝ) + 1) / (lam * (lam - (C' : ℝ))) := by
        field_simp [hk_ne, hlam_pos.ne', hlam_sub_pos.ne']
      have hs3 : (C' : ℝ) * ((C' : ℝ) + 1) / (lam * (lam - (C' : ℝ))) ≤
          1 / (2 * (k : ℝ) ^ 2 * lam) := by
        have hden_a : 0 < lam * (lam - (C' : ℝ)) := by positivity
        have hden_b : 0 < 2 * (k : ℝ) ^ 2 * lam := by positivity
        rw [div_le_div_iff₀ hden_a hden_b]
        calc
          (C' : ℝ) * ((C' : ℝ) + 1) * (2 * (k : ℝ) ^ 2 * lam)
            = (2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1)) * lam := by ring
          _ ≤ (lam - (C' : ℝ)) * lam := mul_le_mul_of_nonneg_right hC_quad_le hlam_pos.le
          _ = 1 * (lam * (lam - (C' : ℝ))) := by ring
      linarith [hs1, hs2, hs3]
    have hsum_zero : (-1 : ℝ) / (2 * (k : ℝ) ^ 2 * lam) + 1 / (2 * (k : ℝ) ^ 2 * lam) = 0 := by
      ring
    rw [hpart1, hpart2]
    linarith [hmain_le, herr_le, hsum_zero]
  have hfinal_neg :
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) -
        lam * (T2 + J2 + U2) ≤ 0 := by
    have hcomb :
        (ST ^ 2 - (lam + 1) * T2) + (U.card : ℝ) * (ST ^ 2 / lam) +
          (((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2) * ST ^ 2 +
            ((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2) =
        ((1 - (lam + 1) / (k : ℝ)) + (U.card : ℝ) / lam +
            ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2)) * ST ^ 2 +
          (((J'.card : ℝ) * (k : ℝ) / (lam - (C' : ℝ))) * (lam + 1) * D2 -
            (lam + 1) * D2) := by
      rw [hT2_decomp]
      ring
    have hST_sq_le :
        ((1 - (lam + 1) / (k : ℝ)) + (U.card : ℝ) / lam +
            ((1 + 1 / lam) / (lam - (C' : ℝ))) * (S2 / (k : ℝ) ^ 2)) * ST ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_le (sq_nonneg ST)
    linarith [hQ_minus, hSz_sum_bound, hcomb, hST_sq_le, hD2_cancel]
  have hTJU : T2 + J2 + U2 = 1 := by linarith [hsum_norm, hxnorm]
  rw [hTJU, mul_one] at hfinal_neg
  linarith

end OMA.H3Proof

theorem OMA.solution : OMA.R_arxiv_2609_13666_R1.H3 := by
  intro k hk C'
  let L : ℕ := C' + 2 * k ^ 2 * C' * (C' + 1) + C' * (k + 1) + k + 2
  refine ⟨L ^ 2 + k.choose 2 + k + 2, ?_⟩
  intro q r hr1 hrk hm2 n G hEdges T J hTcard hTclique hJcard hOutside hSpec
  by_contra hnot
  have hDelta : r * (k - r) + 1 ≤
      ∑ z ∈ Tᶜ, Set.ncard {t | t ∈ T ∧ G.Adj z t} * (k - Set.ncard {t | t ∈ T ∧ G.Adj z t}) +
        k * Set.ncard {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∉ T} := by
    omega
  have hkq_nat : L ^ 2 + 2 ≤ k * q := by
    have : r ≤ k := hrk.le
    linarith
  have hkq_real : (L : ℝ) ^ 2 + 2 ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast hkq_nat
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let A₀ : ℝ := (k : ℝ) * q + (r : ℝ) ^ 2 / k
  let Astar : ℝ := A₀ - 1 / (2 * (k : ℝ))
  let μ : ℝ := (((k : ℝ) - 1) + Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * A₀)) / 2
  let lam : ℝ := (((k : ℝ) - 1) + Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * Astar)) / 2
  have hAstar_gt_kq : (k : ℝ) * q < Astar := by
    dsimp [Astar, A₀]
    have h1 : 1 / (2 * (k : ℝ)) < (r : ℝ) ^ 2 / (k : ℝ) := by
      have hr_sq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) hk_pos]
      nlinarith
    linarith
  have hAstar_gt_L2 : (L : ℝ) ^ 2 < Astar := by linarith
  have hAstar_pos : 0 < Astar := by
    have : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hAstar_lt_A₀ : Astar < A₀ := by
    dsimp [Astar]
    have : 0 < 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have hL_lt_lam : (L : ℝ) < lam := by
    have hsq : (2 * (L : ℝ)) ^ 2 < ((k : ℝ) - 1) ^ 2 + 4 * Astar := by
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have hsqrt : 2 * (L : ℝ) < Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * Astar) :=
      Real.lt_sqrt_of_sq_lt hsq
    dsimp [lam]
    linarith
  have hlam_lt_μ : lam < μ := by
    have hnn : 0 ≤ ((k : ℝ) - 1) ^ 2 + 4 * Astar := by positivity
    have hlt : ((k : ℝ) - 1) ^ 2 + 4 * Astar < ((k : ℝ) - 1) ^ 2 + 4 * A₀ := by linarith
    have hsqrt : Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * Astar) <
        Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * A₀) := Real.sqrt_lt_sqrt hnn hlt
    dsimp [lam, μ]
    linarith
  have hlam_pos : 0 < lam := by
    have : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hμ_pos : 0 < μ := by linarith
  have hL_cast : (L : ℝ) = (C' : ℝ) + 2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1) +
      (C' : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 2 := by
    simp only [L]
    push_cast
    ring
  have hlam_sub_pos : 0 < lam - (C' : ℝ) := by
    have hnn1 : 0 ≤ 2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ (C' : ℝ) * ((k : ℝ) + 1) := by positivity
    linarith [hL_lt_lam, hL_cast]
  have hCk_le : (C' : ℝ) * (k : ℝ) ≤ lam - (C' : ℝ) := by
    have hnn1 : 0 ≤ 2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ (C' : ℝ) := Nat.cast_nonneg C'
    have hCk_exp : (C' : ℝ) * ((k : ℝ) + 1) = (C' : ℝ) * (k : ℝ) + (C' : ℝ) := by ring
    linarith [hL_lt_lam, hL_cast, hCk_exp]
  have hC_quad_le : 2 * (k : ℝ) ^ 2 * (C' : ℝ) * ((C' : ℝ) + 1) ≤ lam - (C' : ℝ) := by
    have hnn2 : 0 ≤ (C' : ℝ) * ((k : ℝ) + 1) := by positivity
    linarith [hL_lt_lam, hL_cast]
  have hlam_eq : lam ^ 2 - ((k : ℝ) - 1) * lam = Astar := by
    have hd : 0 ≤ ((k : ℝ) - 1) ^ 2 + 4 * Astar := by positivity
    have hsq := Real.sq_sqrt hd
    calc
      lam ^ 2 - ((k : ℝ) - 1) * lam
        = (Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * Astar) ^ 2 - ((k : ℝ) - 1) ^ 2) / 4 := by
          dsimp [lam]; ring
      _ = Astar := by rw [hsq]; ring
  have hμ_eq : μ ^ 2 - ((k : ℝ) - 1) * μ = A₀ := by
    have hd : 0 ≤ ((k : ℝ) - 1) ^ 2 + 4 * A₀ := by linarith [sq_nonneg ((k : ℝ) - 1)]
    have hsq := Real.sq_sqrt hd
    calc
      μ ^ 2 - ((k : ℝ) - 1) * μ
        = (Real.sqrt (((k : ℝ) - 1) ^ 2 + 4 * A₀) ^ 2 - ((k : ℝ) - 1) ^ 2) / 4 := by
          dsimp [μ]; ring
      _ = A₀ := by rw [hsq]; ring
  have hlow := OMA.H3Proof.mu_le_spectralRadius_extremal k q r hk hrk A₀ μ rfl hμ_pos hμ_eq
  have hhigh := OMA.H3Proof.spectralRadius_le_lambdaStar G hk hr1 hrk hEdges T J hTcard hTclique
    hJcard hOutside hDelta Astar lam rfl hlam_pos hlam_sub_pos hlam_eq hCk_le hC_quad_le
  linarith
