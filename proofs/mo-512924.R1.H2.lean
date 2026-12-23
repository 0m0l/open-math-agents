import OMAReductions.R_mo_512924_R1

namespace OMA.RamanujanHelpers

open Module Module.End SimpleGraph OMA.S_mo_512924

/-- The degree bound of Amos, Caro, Davila, and Pepper (arXiv:1401.6206),
proved for adjacency nullity by growing a space of independent adjacency rows. -/
theorem bound (p : ℕ) [Fact p.Prime] {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : Ramanujan p G) : p * nullity p G ≤ (p - 1) * Fintype.card V + 2 := by
  classical
  obtain ⟨hc, hr, -⟩ := hG
  let A := adjacency (ZMod p) G
  let row (v : V) : V → ZMod p := G.adjMatrix _ v
  obtain ⟨v₀⟩ := hc.nonempty
  obtain ⟨w₀, h₀⟩ := (G.degree_pos_iff_exists_adj v₀).1 (hr v₀ ▸ p.succ_pos)
  have grow : ∀ n (S : Finset V) (W : Submodule (ZMod p) (V → ZMod p)),
      finrank (ZMod p) (LinearMap.range A) - finrank (ZMod p) W = n → W ≤ LinearMap.range A →
      (∀ f ∈ W, ∀ z ∉ S, f z = 0) → v₀ ∈ S → (∀ a ∈ S, ∃ b ∈ S, G.Adj a b) →
      S.card ≤ p * finrank (ZMod p) W + 2 →
      Fintype.card V ≤ p * finrank (ZMod p) (LinearMap.range A) + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S W hn hW hsupp hS hneigh hcount
    have := Nat.mul_le_mul_left p (Submodule.finrank_mono hW)
    by_cases h0 : ∀ x, x ∈ S
    · rw [← Finset.card_univ, ← Finset.eq_univ_of_forall h0]
      omega
    obtain ⟨x, hx⟩ := not_forall.1 h0
    obtain ⟨⟨⟨v, w⟩, hvw⟩, -, hv, hw⟩ := (hc v₀ x).some.exists_boundary_dart S hS hx
    obtain ⟨b, hb, hvb⟩ := hneigh v hv
    have hW' : W ⊔ Submodule.span (ZMod p) {row v} ≤ LinearMap.range A :=
      sup_le hW ((Submodule.span_singleton_le_iff_mem _ _).2
        ⟨Pi.single v 1, by ext; simp [A, adjacency, row, adj_comm]⟩)
    have hlt := Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2
      ⟨le_sup_left, row v, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
        fun h => by simpa [row, hvw] using hsupp _ h w hw⟩)
    have := Nat.mul_le_mul_left p hlt
    have := Finset.card_union_add_card_inter S (G.neighborFinset v)
    have := Finset.card_pos.2 (⟨b, by simp [hb, hvb]⟩ : (S ∩ G.neighborFinset v).Nonempty)
    have := Submodule.finrank_mono hW'
    have : (G.neighborFinset v).card = p + 1 := hr v
    simp only [Nat.mul_succ] at *
    refine ih _ (by omega) (S ∪ G.neighborFinset v) _ rfl hW' (fun f hf z hz => ?_)
      (Finset.mem_union_left _ hS) (fun a ha => ?_) (by omega)
    · obtain ⟨g, hg, _, h, rfl⟩ := Submodule.mem_sup.1 hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
      simp only [Finset.mem_union, mem_neighborFinset, not_or] at hz
      simp [row, hsupp g hg z hz.1, hz.2]
    · simp only [Finset.mem_union, mem_neighborFinset] at ha ⊢
      exact ha.elim (fun ha => let ⟨b, hb, h⟩ := hneigh a ha; ⟨b, .inl hb, h⟩)
        fun ha => ⟨v, .inl hv, ha.symm⟩
  have h := grow _ {v₀, w₀} ⊥ rfl bot_le (by simp) (by simp) (by simp [h₀, h₀.symm])
    (by simp [Finset.card_le_two])
  have h' := A.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h'
  have := congrArg (p * ·) h'
  simp only [Nat.mul_add] at this
  rw [Nat.sub_one_mul]
  change p * finrank (ZMod p) (LinearMap.ker A) ≤ _
  omega

theorem clique (p : ℕ) [Fact p.Prime] :
    Ramanujan p (completeGraph (Fin (p + 2))) ∧ nullity p (completeGraph (Fin (p + 2))) = 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have h (K) [Field K] (f : Fin (p + 2) → K) v :
      adjacency K (completeGraph _) f v = ∑ u, f u - f v := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ v)]
    simp only [adjacency, Matrix.mulVecLin_apply, adjMatrix_mulVec_apply]
    exact Finset.sum_congr (by ext; simp [ne_comm]) fun _ _ => rfl
  refine ⟨⟨connected_top, by convert IsRegularOfDegree.top (V := Fin (p + 2)); simp, fun μ hμ => ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hf.2
    have he v := (h ℝ f v).symm.trans (congrFun hf.apply_eq_smul v)
    have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => he v
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 he
    rcases mul_eq_zero.1 ((mul_eq_zero.1 (show (μ - (p + 1)) * (μ + 1) * f v = 0 by
      linear_combination -h1 - (μ - (p + 1)) * he v)).resolve_right hv) with h | h
    · left
      rw [sub_eq_zero.1 h, abs_of_nonneg (by positivity)]
    · right
      rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_one]
      nlinarith [Real.sq_sqrt p.cast_nonneg, Real.sqrt_nonneg p, (Nat.ofNat_le_cast.2 hp : (2 : ℝ) ≤ p)]
  · rw [nullity, LinearMap.ker_eq_bot'.2, finrank_bot]
    intro f hf
    have he v : f v = ∑ u, f u := by simpa [h, sub_eq_zero, eq_comm] using congrFun hf v
    have h2 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => he v
    simp at h2
    funext v
    rw [he v, Pi.zero_apply]
    linear_combination -h2

theorem bipartite_apply_inl (K : Type*) [Semiring K] (d : ℕ)
    (f : Fin d ⊕ Fin d → K) (i : Fin d) :
    (by classical exact ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix K).mulVec f (Sum.inl i)) = ∑ j, f (Sum.inr j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, completeBipartiteGraph_adj]

theorem bipartite_apply_inr (K : Type*) [Semiring K] (d : ℕ)
    (f : Fin d ⊕ Fin d → K) (i : Fin d) :
    (by classical exact ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix K).mulVec f (Sum.inr i)) = ∑ j, f (Sum.inl j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, completeBipartiteGraph_adj]

theorem bipartite (p : ℕ) [Fact p.Prime] :
    Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
      nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p := by
  classical
  let d := p + 1
  let G := completeBipartiteGraph (Fin d) (Fin d)
  let z : Fin d := ⟨0, by dsimp [d]; omega⟩
  have leftAdj (i j : Fin d) : G.Adj (Sum.inl i) (Sum.inr j) := by
    simp [G, completeBipartiteGraph_adj]
  have applyL (K : Type) [Field K] (f : Fin d ⊕ Fin d → K) (i : Fin d) :
      adjacency K G f (Sum.inl i) = ∑ j, f (Sum.inr j) :=
    bipartite_apply_inl K d f i
  have applyR (K : Type) [Field K] (f : Fin d ⊕ Fin d → K) (i : Fin d) :
      adjacency K G f (Sum.inr i) = ∑ j, f (Sum.inl j) :=
    bipartite_apply_inr K d f i
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · refine (connected_iff_exists_forall_reachable (G := G)).mpr ⟨Sum.inl z, ?_⟩
      rintro (i | i)
      · exact (leftAdj z z).reachable.trans (leftAdj i z).symm.reachable
      · exact (leftAdj z i).reachable
    · intro v
      have hdeg : ((G.adjMatrix ℕ).mulVec (fun _ => 1)) v = G.degree v := by
        simp
      rw [← hdeg]
      rcases v with i | i
      · rw [bipartite_apply_inl ℕ d]
        simp [d]
      · rw [bipartite_apply_inr ℕ d]
        simp [d]
    · intro μ hμ
      obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
      by_cases hzero : μ = 0
      · right
        rw [hzero, abs_zero]
        positivity
      have eL (i : Fin d) : μ * f (Sum.inl i) = ∑ j, f (Sum.inr j) := by
        exact (congrFun hf.apply_eq_smul (Sum.inl i)).symm.trans (applyL ℝ f i)
      have eR (i : Fin d) : μ * f (Sum.inr i) = ∑ j, f (Sum.inl j) := by
        exact (congrFun hf.apply_eq_smul (Sum.inr i)).symm.trans (applyR ℝ f i)
      have cL (i : Fin d) : f (Sum.inl i) = f (Sum.inl z) :=
        mul_left_cancel₀ hzero ((eL i).trans (eL z).symm)
      have cR (i : Fin d) : f (Sum.inr i) = f (Sum.inr z) :=
        mul_left_cancel₀ hzero ((eR i).trans (eR z).symm)
      have hL : μ * f (Sum.inl z) = (d : ℝ) * f (Sum.inr z) := by
        rw [eL]
        simp [cR, d]
      have hR : μ * f (Sum.inr z) = (d : ℝ) * f (Sum.inl z) := by
        rw [eR]
        simp [cL, d]
      have hnL : f (Sum.inl z) ≠ 0 := by
        intro h
        have hRz : f (Sum.inr z) = 0 := by
          rw [h, mul_zero] at hR
          exact (mul_eq_zero.mp hR).resolve_left hzero
        apply (hasEigenvector_iff.mp hf).2
        funext v
        rcases v with i | i
        · exact (cL i).trans h
        · exact (cR i).trans hRz
      have hmul : (μ ^ 2 - (d : ℝ) ^ 2) * f (Sum.inl z) = 0 := by
        linear_combination μ * hL + (d : ℝ) * hR
      have hsq : μ ^ 2 = (d : ℝ) ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnL)
      have habs : |μ| = (d : ℝ) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · rw [h, abs_of_nonneg (by positivity)]
        · rw [h, abs_neg, abs_of_nonneg (by positivity)]
      left
      simpa [d] using habs
  · let K := ZMod p
    let L : (Fin d ⊕ Fin d → K) →ₗ[K] K :=
      ∑ i : Fin d, LinearMap.proj (Sum.inl i)
    let R : (Fin d ⊕ Fin d → K) →ₗ[K] K :=
      ∑ i : Fin d, LinearMap.proj (Sum.inr i)
    let T := L.prod R
    have applyT (f : Fin d ⊕ Fin d → K) :
        T f = (∑ j, f (Sum.inl j), ∑ j, f (Sum.inr j)) := by
      simp [T, L, R]
    have hsurj : Function.Surjective T := by
      rintro ⟨a, b⟩
      refine ⟨Sum.elim (Pi.single z a) (Pi.single z b), ?_⟩
      rw [applyT]
      simp
    have hker : LinearMap.ker (adjacency K G) = LinearMap.ker T := by
      ext f
      simp only [LinearMap.mem_ker]
      rw [applyT]
      constructor
      · intro hf
        apply Prod.ext
        · exact (applyR K f z).symm.trans (congrFun hf (Sum.inr z))
        · exact (applyL K f z).symm.trans (congrFun hf (Sum.inl z))
      · intro hf
        funext v
        rcases v with i | i
        · exact (applyL K f i).trans (congrArg Prod.snd hf)
        · exact (applyR K f i).trans (congrArg Prod.fst hf)
    have hrank := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hrank
    change finrank K (LinearMap.ker (adjacency K G)) = 2 * p
    rw [hker]
    change 1 + 1 + finrank K (LinearMap.ker T) = (p + 1) + (p + 1) at hrank
    omega

end OMA.RamanujanHelpers

theorem OMA.solution : OMA.R_mo_512924_R1.H2 := by
  intro p _
  exact ⟨OMA.RamanujanHelpers.bound p, OMA.RamanujanHelpers.clique p,
    OMA.RamanujanHelpers.bipartite p⟩
