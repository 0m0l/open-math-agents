import OMAReductions.R_mo_512924_R1

namespace OMA.RamanujanHelpers

open Module SimpleGraph

private theorem walk_crosses {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- The degree bound of Amos, Caro, Davila, and Pepper (arXiv:1401.6206),
proved for adjacency nullity by growing a space of independent adjacency rows. -/
private theorem bound (K : Type*) [Field K] {V : Type} [Fintype V]
    (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) (hc : G.Connected)
    (hr : by classical exact G.IsRegularOfDegree (p + 1)) :
    p * finrank K (LinearMap.ker (OMA.S_mo_512924.adjacency K G)) ≤
      (p - 1) * Fintype.card V + 2 := by
  classical
  let A := OMA.S_mo_512924.adjacency K G
  let row (v : V) : V → K := G.adjMatrix K v
  have hrow_range (v : V) : row v ∈ LinearMap.range A := by
    refine ⟨Pi.single v 1, ?_⟩
    ext w
    change ((G.adjMatrix K).mulVec (Pi.single v 1)) w = G.adjMatrix K v w
    rw [Matrix.mulVec_single_one]
    simp [G.adj_comm w v]
  have hrow_one {v w : V} (h : G.Adj v w) : row v w = 1 := by
    simp [row, h]
  have hrow_zero {v w : V} (h : ¬ G.Adj v w) : row v w = 0 := by
    simp [row, h]
  have hdeg (v : V) : (G.neighborFinset v).card = p + 1 := hr.degree_eq v
  have grow (n : ℕ) (S : Finset V) (hn : n = Fintype.card V - S.card)
      (W : Submodule K (V → K)) (hW : W ≤ LinearMap.range A)
      (hsupport : ∀ f ∈ W, ∀ w ∉ S, f w = 0)
      (hS : S.Nonempty) (hneigh : ∀ v ∈ S, ∃ w ∈ S, G.Adj v w)
      (hcount : S.card ≤ p * finrank K W + 2) :
      Fintype.card V ≤ p * finrank K (LinearMap.range A) + 2 := by
    induction n using Nat.strong_induction_on generalizing S W with
    | h n ih =>
      by_cases hfull : S = Finset.univ
      · rw [hfull, Finset.card_univ] at hcount
        exact hcount.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left p (Submodule.finrank_mono hW)) 2)
      have hex : ∃ x : V, x ∉ S := by
        by_contra! ha
        exact hfull (Finset.eq_univ_of_forall ha)
      obtain ⟨x, hx⟩ := hex
      obtain ⟨s, hs⟩ := hS
      obtain ⟨path⟩ := hc s x
      obtain ⟨v, hv, w, hw, hvw⟩ := walk_crosses S path hs hx
      let N := G.neighborFinset v
      let S' := S ∪ N
      let W' := W ⊔ Submodule.span K {row v}
      have hS' : S ⊆ S' := Finset.subset_union_left
      have hN' : N ⊆ S' := Finset.subset_union_right
      have hwN : w ∈ N := (G.mem_neighborFinset v w).mpr hvw
      have hcard : S.card < S'.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hS', fun he => hw (he ▸ hN' hwN)⟩)
      have hdim : finrank K W < finrank K W' := by
        apply Submodule.finrank_strictMono
        refine lt_of_le_of_ne le_sup_left ?_
        intro he
        have hv' : row v ∈ W' := (show Submodule.span K {row v} ≤ W' from le_sup_right) (Submodule.subset_span (by simp))
        have hzero := hsupport (row v) (he ▸ hv') w hw
        simp [hrow_one hvw] at hzero
      have hW' : W' ≤ LinearMap.range A :=
        sup_le hW (Submodule.span_le.mpr (by simpa using hrow_range v))
      have hsupport' (f : V → K) (hf : f ∈ W') (z : V) (hz : z ∉ S') : f z = 0 := by
        have hle : W' ≤ LinearMap.ker (LinearMap.proj (R := K) z) := by
          refine sup_le (fun g hg => ?_) (Submodule.span_le.mpr ?_)
          · exact hsupport g hg z (fun hzS => hz (hS' hzS))
          · intro g hg
            have he : g = row v := hg
            subst g
            apply hrow_zero
            exact fun hvz => hz (hN' ((G.mem_neighborFinset v z).mpr hvz))
        exact hle hf
      have hneigh' (a : V) (ha : a ∈ S') : ∃ b ∈ S', G.Adj a b := by
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨b, hb, hab⟩ := hneigh a ha
          exact ⟨b, hS' hb, hab⟩
        · exact ⟨v, hS' hv, ((G.mem_neighborFinset v a).mp ha).symm⟩
      have hadd : S'.card ≤ S.card + p := by
        obtain ⟨b, hb, hvb⟩ := hneigh v hv
        have hi : 0 < (S ∩ N).card := Finset.card_pos.mpr
          ⟨b, Finset.mem_inter.mpr ⟨hb, (G.mem_neighborFinset v b).mpr hvb⟩⟩
        have he := Finset.card_union_add_card_inter S N
        have hN : N.card = p + 1 := hdeg v
        change S'.card + (S ∩ N).card = S.card + N.card at he
        omega
      have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hdim)
      rw [Nat.mul_succ] at hmul
      exact ih (Fintype.card V - S'.card)
        (by have := Finset.card_le_univ S'; omega) S' rfl W' hW' hsupport'
        ⟨s, hS' hs⟩ hneigh' (by omega)
  obtain ⟨v⟩ := hc.nonempty
  let S := insert v (G.neighborFinset v)
  let W := Submodule.span K ({row v} : Set (V → K))
  have hv : v ∈ S := Finset.mem_insert_self _ _
  have hpos : 0 < (G.neighborFinset v).card := by rw [hdeg]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw := (G.mem_neighborFinset v w).mp hw
  have hS : S.card = p + 2 := by
    change (insert v (G.neighborFinset v)).card = _
    rw [Finset.card_insert_of_notMem (by simp), hdeg]
  have hW : W ≤ LinearMap.range A :=
    Submodule.span_le.mpr (by simpa using hrow_range v)
  have hdim : 0 < finrank K W := by
    have hne : W ≠ ⊥ := by
      intro he
      have hr : row v ∈ W := Submodule.subset_span (by simp)
      have hzero : row v = 0 := by simpa [he] using hr
      have heval : row v w = 0 := congrFun hzero w
      simp [hrow_one hvw] at heval
    simpa using Submodule.finrank_strictMono (bot_lt_iff_ne_bot.mpr hne)
  have hsupport (f : V → K) (hf : f ∈ W) (z : V) (hz : z ∉ S) : f z = 0 := by
    have hle : W ≤ LinearMap.ker (LinearMap.proj (R := K) z) := by
      apply Submodule.span_le.mpr
      intro g hg
      have he : g = row v := hg
      subst g
      apply hrow_zero
      exact fun hvz => hz (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hvz))
    exact hle hf
  have hneigh (a : V) (ha : a ∈ S) : ∃ b ∈ S, G.Adj a b := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨w, Finset.mem_insert_of_mem hw, hvw⟩
    · exact ⟨v, hv, ((G.mem_neighborFinset v a).mp ha).symm⟩
  have hinitial := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hdim)
  have hbound := grow _ S rfl W hW hsupport ⟨v, hv⟩ hneigh
    (by simpa [hS] using Nat.add_le_add_right hinitial 2)
  have hrank := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hrank
  have hmul := congrArg (p * ·) hrank
  rw [Nat.mul_add] at hmul
  have hsub := Nat.sub_add_cancel hp
  have hnorm := congrArg (· * Fintype.card V) hsub
  rw [Nat.add_mul, one_mul] at hnorm
  change p * finrank K (LinearMap.ker A) ≤ _
  omega

end OMA.RamanujanHelpers

namespace OMA.RamanujanHelpers

open Module Module.End SimpleGraph OMA.S_mo_512924
open scoped BigOperators

private theorem clique_apply (K : Type*) [Field K] {V : Type*} [Fintype V]
    (f : V → K) (v : V) :
    adjacency K (completeGraph V) f v = (∑ u, f u) - f v := by
  classical
  unfold adjacency
  rw [Matrix.mulVecLin_apply]
  have hfilt : (Finset.univ.filter fun u : V => v ≠ u) = Finset.univ.erase v := by
    ext u
    simp [ne_comm]
  calc
    _ = ∑ u ∈ Finset.univ.filter (fun u : V => v ≠ u), f u := by
      rw [Finset.sum_filter]
      simp [Matrix.mulVec, dotProduct]
    _ = _ := by
      rw [hfilt]
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ v))

private theorem clique (p : ℕ) [Fact p.Prime] :
    Ramanujan p (completeGraph (Fin (p + 2))) ∧
      nullity p (completeGraph (Fin (p + 2))) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hpr : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hv : Nonempty (Fin (p + 2)) := inferInstance
  constructor
  · refine ⟨connected_top, ?_, ?_⟩
    · intro v
      have hcard : Fintype.card (Fin (p + 2)) - 1 = p + 1 := by simp
      refine Eq.trans ?_ ((complete_graph_degree v).trans hcard)
      exact congrArg (fun fintype => @SimpleGraph.degree _ (completeGraph _) v fintype)
        (Subsingleton.elim _ _)
    · intro μ hμ
      obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
      let s := ∑ v, f v
      have he (v : Fin (p + 2)) : s - f v = μ * f v := by
        have h := congrFun hf.apply_eq_smul v
        simpa [clique_apply, s] using h
      have hn := (hasEigenvector_iff.mp hf).2
      by_cases hs : s = 0
      · right
        have hex : ∃ v, f v ≠ 0 := by
          by_contra! hz
          exact hn (funext hz)
        obtain ⟨v, hv⟩ := hex
        have hmul : (μ + 1) * f v = 0 := by rw [hs] at he; linarith [he v]
        have hval : μ = -1 := by
          have := (mul_eq_zero.mp hmul).resolve_right hv
          linarith
        rw [hval, abs_neg, abs_one]
        have hsqrt : 1 ≤ Real.sqrt (p : ℝ) := by simpa using Real.sqrt_le_sqrt hpr
        linarith
      · left
        have hsum := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => he v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum] at hsum
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at hsum
        change ((p : ℝ) + 2) * s - s = μ * s at hsum
        have hmul : (μ - ((p : ℝ) + 1)) * s = 0 := by linarith
        have hval : μ = (p : ℝ) + 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs)
        rw [hval, abs_of_nonneg (by positivity)]
  · unfold nullity
    have hker : LinearMap.ker (adjacency (ZMod p) (completeGraph (Fin (p + 2)))) = ⊥ := by
      apply le_antisymm _ bot_le
      intro f hf
      have hz := LinearMap.mem_ker.mp hf
      let s := ∑ v, f v
      have he (v : Fin (p + 2)) : f v = s := by
        have h := congrFun hz v
        rw [clique_apply] at h
        exact (sub_eq_zero.mp h).symm
      have hsum : s = ((p : ZMod p) + 2) * s := by
        change (∑ v, f v) = _
        simp_rw [he]
        simp
      have hcast : (p : ZMod p) = 0 := ZMod.natCast_self p
      have hs : s = 0 := by rw [hcast, zero_add] at hsum; linear_combination -hsum
      have hzero : f = 0 := funext fun v => (he v).trans hs
      simp [hzero]
    rw [hker, finrank_bot]

private theorem bipartite_apply_inl (K : Type*) [Semiring K] (d : ℕ)
    (f : Fin d ⊕ Fin d → K) (i : Fin d) :
    (by classical exact ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix K).mulVec f (Sum.inl i)) = ∑ j, f (Sum.inr j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, completeBipartiteGraph_adj]

private theorem bipartite_apply_inr (K : Type*) [Semiring K] (d : ℕ)
    (f : Fin d ⊕ Fin d → K) (i : Fin d) :
    (by classical exact ((completeBipartiteGraph (Fin d) (Fin d)).adjMatrix K).mulVec f (Sum.inr i)) = ∑ j, f (Sum.inl j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, completeBipartiteGraph_adj]

private theorem bipartite (p : ℕ) [Fact p.Prime] :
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

open Module SimpleGraph

theorem OMA.solution : OMA.R_mo_512924_R1.H2 := by
  intro p hp
  refine ⟨?_, OMA.RamanujanHelpers.clique p, OMA.RamanujanHelpers.bipartite p⟩
  intro V _ G hG
  exact OMA.RamanujanHelpers.bound (ZMod p) G p hp.out.one_lt.le hG.1 hG.2.1
