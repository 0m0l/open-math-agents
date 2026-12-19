import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1.H1 := by
  intro I A _ _ _ _ v δ hδ hdet
  by_cases hA0 : Fintype.card A = 0
  · obtain ⟨i0⟩ := ‹Nonempty I›
    refine ⟨Pi.single i0 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0
      simp at this
    · simp [hA0]
  have hApos : 0 < Fintype.card A := Nat.pos_of_ne_zero hA0
  set k := Fintype.card I
  have hkpos : 0 < k := Fintype.card_pos
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  by_contra! hlt
  let Sbad : Finset (I → A) :=
    Finset.univ.filter (fun t : I → A => (Matrix.of (fun i j => v (t i) j)).det = 0)
  let piece : Fin k → Finset (I → A) := fun r0 =>
    Finset.univ.filter (fun t : I → A =>
      v (t (e r0)) ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin k // r < r0} => v (t (e r.1)))))
  have hsub : Sbad ⊆ Finset.univ.biUnion piece := by
    intro t ht
    have hdt : (Matrix.of (fun i j => v (t i) j)).det = 0 := (Finset.mem_filter.mp ht).2
    obtain ⟨w, hw0, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdt
    have hne : (Finset.univ.filter (fun r : Fin k => w (e r) ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw0
      funext i
      have hi : e.symm i ∉ Finset.univ.filter (fun r : Fin k => w (e r) ≠ 0) := by
        rw [hempty]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Equiv.apply_symm_apply] at hi
      exact hi
    obtain ⟨r0, hr0_mem, hr0_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter (fun r : Fin k => w (e r) ≠ 0)) id hne
    have hwr0 : w (e r0) ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
    rw [Finset.mem_biUnion]
    refine ⟨r0, Finset.mem_univ r0, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩⟩
    have hcomb : v (t (e r0)) =
        ∑ r : {r : Fin k // r < r0}, (-(w (e r.1) / w (e r0))) • v (t (e r.1)) := by
      funext j
      have hj : ∑ i : I, w i * v (t i) j = 0 := by
        have := congrFun hvec j
        simpa [Matrix.vecMul, dotProduct] using this
      have hj' : ∑ r : Fin k, w (e r) * v (t (e r)) j = 0 := by
        have hcomp := Equiv.sum_comp e (fun i => w i * v (t i) j)
        linarith
      have hzero_gt : ∀ r : Fin k, r0 < r → w (e r) = 0 := by
        intro r hr
        by_contra hne0
        have hmem : r ∈ Finset.univ.filter (fun r : Fin k => w (e r) ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne0⟩
        have hle := hr0_max r hmem
        exact (not_lt_of_ge hle) hr
      have hsplit : ∑ r : Fin k, w (e r) * v (t (e r)) j =
          w (e r0) * v (t (e r0)) j +
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < r0), w (e r) * v (t (e r)) j := by
        rw [← Finset.sum_subset (Finset.subset_univ (insert r0 (Finset.univ.filter (· < r0))))]
        · rw [Finset.sum_insert]
          simp
        · intro r _ hrnot
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hrnot
          have hgt : r0 < r := lt_of_le_of_ne hrnot.2 (Ne.symm hrnot.1)
          rw [hzero_gt r hgt, zero_mul]
      rw [hsplit] at hj'
      have hsum_sub : ∑ r : {r : Fin k // r < r0}, (-(w (e r.1) / w (e r0))) * v (t (e r.1)) j =
          -(∑ r ∈ Finset.univ.filter (fun r : Fin k => r < r0), w (e r) * v (t (e r)) j) / w (e r0) := by
        have hsub_eq : ∑ r : {r : Fin k // r < r0}, (-(w (e r.1) / w (e r0))) * v (t (e r.1)) j =
            ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < r0), (-(w (e r) / w (e r0))) * v (t (e r)) j := by
          refine (Finset.sum_subtype (Finset.univ.filter (fun r : Fin k => r < r0)) (by simp)
            (fun r => (-(w (e r) / w (e r0))) * v (t (e r)) j)).symm
        rw [hsub_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_sub]
      have : ∑ r ∈ Finset.univ.filter (fun r : Fin k => r < r0), w (e r) * v (t (e r)) j =
          -(w (e r0) * v (t (e r0)) j) := by linarith
      rw [this, neg_neg, mul_div_cancel_left₀ _ hwr0]
    rw [hcomb]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hpiece_lt : ∀ r0 : Fin k,
      ((piece r0).card : ℝ) < (δ / (k : ℝ)) * (Fintype.card A : ℝ) ^ k := by
    intro r0
    let Rest := {i : I // i ≠ e r0}
    let split : (I → A) ≃ (Rest → A) × A :=
      { toFun := fun t => (fun i => t i.1, t (e r0))
        invFun := fun p i => if h : i = e r0 then p.2 else p.1 ⟨i, h⟩
        left_inv := fun t => by funext i; by_cases h : i = e r0 <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp [i.2]
          · simp }
    have hcard_eq : (piece r0).card =
        ∑ t' : Rest → A, (Finset.univ.filter (fun a : A =>
          v a ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin k // r < r0} =>
            v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩))))).card := by
      have h1 : (piece r0).card = ((piece r0).map split.toEmbedding).card :=
        (Finset.card_map _).symm
      rw [h1]
      let emb : (Σ _ : Rest → A, A) ↪ (Rest → A) × A :=
        ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩
      have hmap : (piece r0).map split.toEmbedding =
          (Finset.univ.sigma (fun t' : Rest → A =>
            Finset.univ.filter (fun a : A =>
              v a ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin k // r < r0} =>
                v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩)))))).map emb := by
        ext ⟨t', a⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sigma, Equiv.toEmbedding_apply, emb, Function.Embedding.coeFn_mk, piece]
        constructor
        · rintro ⟨t, ht, hta⟩
          have h1 : (fun i : Rest => t i.1) = t' := (Prod.mk.inj hta).1
          have h2 : t (e r0) = a := (Prod.mk.inj hta).2
          refine ⟨⟨t', a⟩, ?_, rfl⟩
          rw [← h2]
          have heq_f : (fun r : {r : Fin k // r < r0} => v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩)) =
              (fun r : {r : Fin k // r < r0} => v (t (e r.1))) := by
            funext r
            exact congrArg v (congrFun h1 ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩).symm
          rw [heq_f]
          exact ht
        · rintro ⟨⟨t1, a1⟩, ha1, hpair⟩
          dsimp only at ha1 hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨split.symm (t1, a1), ?_, split.apply_symm_apply (t1, a1)⟩
          have hval : split.symm (t1, a1) (e r0) = a1 := by simp [split]
          rw [hval]
          have heq_f : (fun r : {r : Fin k // r < r0} => v (split.symm (t1, a1) (e r.1))) =
              (fun r : {r : Fin k // r < r0} => v (t1 ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩)) := by
            funext r
            have hne : e r.1 ≠ e r0 := fun h => (ne_of_lt r.2) (e.injective h)
            simp [split, hne]
          rw [heq_f]
          exact ha1
      rw [hmap, Finset.card_map, Finset.card_sigma]
    have hfiber_lt : ∀ t' : Rest → A,
        ((Finset.univ.filter (fun a : A =>
          v a ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin k // r < r0} =>
            v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩))))).card : ℝ) <
        δ / (k : ℝ) * (Fintype.card A : ℝ) := by
      intro t'
      let f_gen : {r : Fin k // r < r0} → (I → ℝ) := fun r =>
        v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩)
      let W : Submodule ℝ (I → ℝ) := Submodule.span ℝ (Set.range f_gen)
      have hWlt : W < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hfin : Module.finrank ℝ W ≤ Fintype.card {r : Fin k // r < r0} := by
          have h1 := finrank_span_le_card (R := ℝ) (Set.range f_gen)
          have h2 : (Set.range f_gen).toFinset.card ≤ Fintype.card {r : Fin k // r < r0} := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
          exact h1.trans h2
        have htop_dim : Module.finrank ℝ W = k := by
          rw [htop, finrank_top, Module.finrank_pi]
        have hcard_lt : Fintype.card {r : Fin k // r < r0} < k := by
          simpa [Fintype.card_fin] using Fintype.card_subtype_lt (p := fun r : Fin k => r < r0) (lt_irrefl r0)
        omega
      obtain ⟨φ, hφ0, hWker⟩ := Submodule.exists_le_ker_of_lt_top W hWlt
      let c : I → ℝ := fun j => φ (Pi.single j 1)
      have hc0 : c ≠ 0 := by
        intro hc
        apply hφ0
        apply LinearMap.ext
        intro x
        have hx : x = ∑ j : I, x j • Pi.single j (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hx, map_sum]
        simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hcj : φ (Pi.single j 1) = 0 := congrFun hc j
        rw [hcj, mul_zero]
      have hφ_eq : ∀ w : I → ℝ, φ w = ∑ j : I, c j * w j := by
        intro w
        conv_lhs => rw [show w = ∑ j : I, w j • Pi.single j (1 : ℝ) by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [c, mul_comm]
      have hsub_a : Finset.univ.filter (fun a : A => v a ∈ W) ⊆
          Finset.univ.filter (fun a : A => ∑ j : I, c j * v a j = 0) := by
        intro a ha
        have hva : v a ∈ W := (Finset.mem_filter.mp ha).2
        have hker : φ (v a) = 0 := hWker hva
        rw [hφ_eq (v a)] at hker
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hker⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_a)).trans_lt (hlt c hc0)
    have hRest_card : Fintype.card (Rest → A) = Fintype.card A ^ (k - 1) := by
      rw [Fintype.card_fun]
      congr 1
      have : Fintype.card Rest = k - 1 := by
        simp [Rest, Fintype.card_subtype_compl, k]
      exact this
    have hRest_ne : (Finset.univ : Finset (Rest → A)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      have : Nonempty A := Fintype.card_pos_iff.mp hApos
      exact inferInstance
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ t' : Rest → A, ((Finset.univ.filter (fun a : A =>
            v a ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin k // r < r0} =>
              v (t' ⟨e r.1, fun h => (ne_of_lt r.2) (e.injective h)⟩))))).card : ℝ)
      _ < ∑ _t' : Rest → A, (δ / (k : ℝ) * (Fintype.card A : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hRest_ne (fun t' _ => hfiber_lt t')
      _ = (Fintype.card (Rest → A) : ℝ) * (δ / (k : ℝ) * (Fintype.card A : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (δ / (k : ℝ)) * (Fintype.card A : ℝ) ^ k := by
          rw [hRest_card, Nat.cast_pow]
          have hpow : (Fintype.card A : ℝ) ^ (k - 1) * (Fintype.card A : ℝ) = (Fintype.card A : ℝ) ^ k := by
            rw [← pow_succ, Nat.sub_add_cancel hkpos]
          calc (Fintype.card A : ℝ) ^ (k - 1) * (δ / (k : ℝ) * (Fintype.card A : ℝ))
            _ = (δ / (k : ℝ)) * ((Fintype.card A : ℝ) ^ (k - 1) * (Fintype.card A : ℝ)) := by ring
            _ = (δ / (k : ℝ)) * (Fintype.card A : ℝ) ^ k := by rw [hpow]
  have hbad_lt : (Sbad.card : ℝ) < δ * (Fintype.card A : ℝ) ^ k := by
    have hle : Sbad.card ≤ ∑ r0 : Fin k, (piece r0).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, hkpos⟩⟩
    calc (Sbad.card : ℝ)
      _ ≤ ∑ r0 : Fin k, ((piece r0).card : ℝ) := by exact_mod_cast hle
      _ < ∑ _r0 : Fin k, ((δ / (k : ℝ)) * (Fintype.card A : ℝ) ^ k) :=
          Finset.sum_lt_sum_of_nonempty hne_k (fun r0 _ => hpiece_lt r0)
      _ = (k : ℝ) * ((δ / (k : ℝ)) * (Fintype.card A : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ * (Fintype.card A : ℝ) ^ k := by
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
          field_simp [hk0]
  exact (not_lt_of_ge hdet) hbad_lt
