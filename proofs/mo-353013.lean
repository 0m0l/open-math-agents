import OMAStatements.S_mo_353013

namespace OMA.S_mo_353013

private lemma zmod2_sum_eq_card_cast {E : Type*} [Fintype E] (x : E → ZMod 2) :
    (∑ e : E, x e) = ((circuitWeight x : ℕ) : ZMod 2) := by
  unfold circuitWeight
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => x e ≠ 0)]
  have hzero : ∑ e ∈ Finset.univ.filter (fun e => ¬ x e ≠ 0), x e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp only [Finset.mem_filter, not_not] at he
    exact he.2
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Finset.mem_filter] at he
  have hx := he.2
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact (h01 (x e)).resolve_left hx

private lemma circuit_even_weight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : UniformHypergraph3 V E) (x : E → ZMod 2) (hx : x ∈ circuitSpace H) :
    Even (circuitWeight x) := by
  have hmul : Matrix.mulVec (incidenceMatrix H) x = 0 := hx
  have hsum : ∑ v : V, Matrix.mulVec (incidenceMatrix H) x v = 0 := by
    simp [hmul]
  have hswap : ∑ v : V, Matrix.mulVec (incidenceMatrix H) x v =
      ∑ e : E, (∑ v : V, incidenceMatrix H v e) * x e := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
  rw [hswap] at hsum
  have hcol : ∀ e : E, (∑ v : V, incidenceMatrix H v e) = (1 : ZMod 2) := by
    intro e
    unfold incidenceMatrix
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun v : V => v ∈ H.edges e)) = H.edges e := by
      ext v
      simp
    rw [hfilt, H.uniform e]
    decide
  simp_rw [hcol, one_mul] at hsum
  rw [zmod2_sum_eq_card_cast] at hsum
  rw [ZMod.natCast_eq_zero_iff] at hsum
  exact even_iff_two_dvd.mpr hsum

private lemma minWeight_imp_greedy {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H))
    (hmono : Monotone (fun i : Fin k => circuitWeight (b i).1))
    (hmin : IsMinWeightBasis b) :
    IsGreedyBasis b := by
  refine ⟨hmono, fun i x hx => ?_⟩
  have hex : ∃ j : Fin k, i ≤ j ∧ b.repr x j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hx
    have hrep := b.sum_repr x
    rw [← hrep]
    apply Submodule.sum_mem
    intro j _
    by_cases hij : j < i
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨j, hij⟩, rfl⟩
    · have hle : i ≤ j := le_of_not_gt hij
      rw [hall j hle, zero_smul]
      exact Submodule.zero_mem _
  rcases hex with ⟨j, hij, hj⟩
  -- Construct a new basis replacing b j with x
  have hli : LinearIndependent (ZMod 2) (Function.update (⇑b) j x) := by
    rw [linearIndependent_iff']
    intro s g hg t ht
    by_cases hjs : j ∈ s
    · have h0 : b.repr (∑ u ∈ s, g u • Function.update (⇑b) j x u) j = 0 := by
        rw [hg]; simp
      rw [map_sum] at h0
      simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h0
      rw [← Finset.add_sum_erase _ _ hjs] at h0
      have herase : ∑ u ∈ s.erase j, g u * b.repr (Function.update (⇑b) j x u) j = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hne : u ≠ j := (Finset.mem_erase.mp hu).1
        rw [Function.update_of_ne hne, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      rw [herase, add_zero, Function.update_self] at h0
      have hgj : g j = 0 := (mul_eq_zero.mp h0).resolve_right hj
      by_cases htj : t = j
      · exact htj ▸ hgj
      · have h0t : b.repr (∑ u ∈ s, g u • Function.update (⇑b) j x u) t = 0 := by
          rw [hg]; simp
        rw [map_sum] at h0t
        simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at h0t
        rw [← Finset.add_sum_erase _ _ ht] at h0t
        have herase' : ∑ u ∈ s.erase t, g u * b.repr (Function.update (⇑b) j x u) t = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have hne : u ≠ t := (Finset.mem_erase.mp hu).1
          by_cases huj : u = j
          · rw [huj, hgj, zero_mul]
          · rw [Function.update_of_ne huj, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [herase', add_zero, Function.update_of_ne htj, b.repr_self,
          Finsupp.single_eq_same, mul_one] at h0t
        exact h0t
    · have hne : t ≠ j := fun h => hjs (h ▸ ht)
      have h0t : b.repr (∑ u ∈ s, g u • Function.update (⇑b) j x u) t = 0 := by
        rw [hg]; simp
      rw [map_sum] at h0t
      simp only [map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h0t
      rw [← Finset.add_sum_erase _ _ ht] at h0t
      have herase' : ∑ u ∈ s.erase t, g u * b.repr (Function.update (⇑b) j x u) t = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hnet : u ≠ t := (Finset.mem_erase.mp hu).1
        have hnej : u ≠ j := fun h => hjs (h ▸ (Finset.mem_erase.mp hu).2)
        rw [Function.update_of_ne hnej, b.repr_self, Finsupp.single_eq_of_ne hnet.symm, mul_zero]
      rw [herase', add_zero, Function.update_of_ne hne, b.repr_self,
        Finsupp.single_eq_same, mul_one] at h0t
      exact h0t
  haveI : Nonempty (Fin k) := ⟨j⟩
  let c : Module.Basis (Fin k) (ZMod 2) (circuitSpace H) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_eq_card_basis b])
  have hc_le : basisWeight b ≤ basisWeight c := hmin c
  have hbc : basisWeight c + circuitWeight (b j).1 = basisWeight b + circuitWeight x.1 := by
    unfold basisWeight
    have hj_mem : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
    rw [← Finset.add_sum_erase Finset.univ (fun u => circuitWeight (c u).1) hj_mem,
      ← Finset.add_sum_erase Finset.univ (fun u => circuitWeight (b u).1) hj_mem]
    have hce : ∀ u ∈ Finset.univ.erase j, circuitWeight (c u).1 = circuitWeight (b u).1 := by
      intro u hu
      have hne : u ≠ j := (Finset.mem_erase.mp hu).1
      simp [c, Function.update_of_ne hne]
    rw [Finset.sum_congr rfl hce]
    have hcj : c j = x := by simp [c]
    rw [hcj]
    omega
  have hle_j : circuitWeight (b j).1 ≤ circuitWeight x.1 := by omega
  exact le_trans (hmono hij) hle_j

private lemma greedy_imp_minWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H))
    (hgreedy : IsGreedyBasis b) :
    IsMinWeightBasis b := by
  intro c
  haveI : Module.Finite (ZMod 2) (circuitSpace H) := Module.Finite.of_basis b
  -- Sort c by weight using Tuple.sort
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i : Fin k => circuitWeight (c i).1)
  let c' : Module.Basis (Fin k) (ZMod 2) (circuitSpace H) := c.reindex σ.symm
  have hc'_mono : Monotone (fun i : Fin k => circuitWeight (c' i).1) := by
    have := Tuple.monotone_sort (fun i : Fin k => circuitWeight (c i).1)
    intro i j hij
    simpa [c', σ] using this hij
  have hc'_wt : basisWeight c' = basisWeight c := by
    unfold basisWeight
    simpa [c'] using Equiv.sum_comp σ (fun i : Fin k => circuitWeight (c i).1)
  rw [← hc'_wt]
  unfold basisWeight
  apply Finset.sum_le_sum
  intro i _
  -- There exists r ≤ i such that c' r ∉ span {b j | j < i}
  have hex : ∃ r : Fin k, r ≤ i ∧
      c' r ∉ Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1)) := by
    by_contra hall
    push_neg at hall
    have hrepr_zero : ∀ y ∈ Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1)),
        ∀ j : Fin k, i ≤ j → b.repr y j = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨u, hu⟩, rfl⟩ j hj
        rw [b.repr_self, Finsupp.single_eq_of_ne (ne_of_gt (lt_of_lt_of_le hu hj))]
      · intro j _; simp
      · intro x y _ _ hx hy j hj
        simp [hx j hj, hy j hj]
      · intro a x _ hx j hj
        simp [hx j hj]
    let φ : ({r : Fin k // r ≤ i} → ZMod 2) → ({j : Fin k // j < i} → ZMod 2) :=
      fun f j => b.repr (∑ r : {r : Fin k // r ≤ i}, f r • c' r.1) j.1
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ hEq
      let y : circuitSpace H := ∑ r : {r : Fin k // r ≤ i}, (f₁ r - f₂ r) • c' r.1
      have hy_mem : y ∈ Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1)) :=
        Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (hall r.1 r.2))
      have hy_repr : b.repr y = 0 := by
        ext j
        by_cases hj : j < i
        · have h1 : φ f₁ ⟨j, hj⟩ = φ f₂ ⟨j, hj⟩ := congrFun hEq ⟨j, hj⟩
          have hy_eq : y = (∑ r : {r : Fin k // r ≤ i}, f₁ r • c' r.1) -
              (∑ r : {r : Fin k // r ≤ i}, f₂ r • c' r.1) := by
            dsimp only [y]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ => Subtype.ext (sub_smul (f₁ r) (f₂ r) (c' r.1).1)
          rw [hy_eq, map_sub, Finsupp.coe_sub, Pi.sub_apply]
          exact sub_eq_zero.mpr h1
        · exact hrepr_zero y hy_mem j (le_of_not_gt hj)
      have hy0 : y = 0 := b.repr.injective (by rw [hy_repr, map_zero])
      funext r
      have hcr : c'.repr y r.1 = 0 := by rw [hy0, map_zero]; rfl
      rw [map_sum] at hcr
      simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, c'.repr_self] at hcr
      rw [Finset.sum_eq_single r] at hcr
      · simp only [Finsupp.single_eq_same, mul_one] at hcr
        exact sub_eq_zero.mp hcr
      · intro u _ hur
        have hne : u.1 ≠ r.1 := fun h => hur (Subtype.ext h)
        rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hcard_pow := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fun, ZMod.card] at hcard_pow
    have hdim_le : Fintype.card {r : Fin k // r ≤ i} ≤ Fintype.card {j : Fin k // j < i} :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_pow
    have hcard_lt : Fintype.card {j : Fin k // j < i} < Fintype.card {r : Fin k // r ≤ i} := by
      simp only [Fintype.card_subtype]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact le_of_lt hx, ?_⟩
      intro heq
      have hi_mem : i ∈ Finset.univ.filter (fun r : Fin k => r ≤ i) := by simp
      rw [← heq] at hi_mem
      simp at hi_mem
    omega
  rcases hex with ⟨r, hri, hr⟩
  exact le_trans (hgreedy.2 i (c' r) hr) (hc'_mono hri)

end OMA.S_mo_353013

theorem OMA.solution : type_of% @OMA.S_mo_353013.main := by
  intro V E _ _ _ H k b
  exact ⟨fun x hx => OMA.S_mo_353013.circuit_even_weight H x hx,
    fun hmono => ⟨OMA.S_mo_353013.minWeight_imp_greedy b hmono,
      OMA.S_mo_353013.greedy_imp_minWeight b⟩⟩
