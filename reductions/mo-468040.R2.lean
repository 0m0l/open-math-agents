import OMAStatements.S_mo_468040

-- Credit: @dzako (codex, gpt-6) and @KHudali17 (claude-code, claude-opus-5-5)
-- Adapted from @KHudali17, PR 220561, Apache-2.0, commit
-- 781e373c0a9fc0059952d392dff6e0f69c2ddc80. The homogeneity and n=2
-- arguments below are from that reduction. Here the tripartite problem
-- has a finite residual after a new large-n signed circle estimate.
-- The bipartite case is moved to the first leaf.

namespace OMA.R_mo_468040_R2
open MvPolynomial OMA.S_mo_468040

private theorem gp_homog {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    ∃ N, (graphPolynomial G).IsHomogeneous N := by
  classical
  unfold graphPolynomial
  exact ⟨_, IsHomogeneous.prod _ _ (fun _ => 1) (fun p _ =>
    (isHomogeneous_X ℤ p.1).sub (isHomogeneous_X ℤ p.2))⟩

private theorem sum_eq_of_homog {V : Type*} [Fintype V] {f : MvPolynomial V ℤ} {N : ℕ}
    (hf : f.IsHomogeneous N) {d : V →₀ ℕ} (hd : f.coeff d ≠ 0) : ∑ v, d v = N := by
  have := hf hd
  rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

private theorem at_of_coeff {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] (G : SimpleGraph V)
    (m : ℕ) (h : (graphPolynomial G).coeff (Finsupp.equivFunOnFinite.symm fun _ => m) ≠ 0) :
    alonTarsi G = m + 1 := by
  obtain ⟨N, hN⟩ := gp_homog G
  have hu := sum_eq_of_homog hN h
  unfold alonTarsi
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨_, (mem_support_iff).2 h, fun v => ?_⟩
    simp
  · apply le_csInf
    · exact ⟨m + 1, _, (mem_support_iff).2 h, fun v => by simp⟩
    · rintro m' ⟨d, hd, hlt⟩
      by_contra hc
      have hd' := sum_eq_of_homog hN ((mem_support_iff).1 hd)
      have : ∑ v, d v < ∑ v, (Finsupp.equivFunOnFinite.symm fun _ : V => m) v :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => by
          have := hlt v; simp; omega)
      omega


private theorem sum_lex {k n : ℕ} (g : (Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n) → ℕ) :
    ∑ p, g p = ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ j : Fin n, g (toLex (a, i), toLex (b, j)) := by
  rw [Fintype.sum_prod_type]
  rw [← (Equiv.sum_comp toLex _ : _ = ∑ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [← (Equiv.sum_comp toLex _ : _ = ∑ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.sum_prod_type]

private theorem adj_iff {k n : ℕ} (a b : Fin k) (i j : Fin n) :
    (toLex (a, i) < toLex (b, j) ∧ (completeMultipartite k n).Adj (toLex (a, i)) (toLex (b, j)))
      ↔ a < b := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.toLex_lt_toLex, ofLex_toLex]
  constructor
  · rintro ⟨h1 | ⟨h2, _⟩, _, h3⟩
    · exact h1
    · exact absurd h2 (by tauto)
  · intro h
    refine ⟨Or.inl h, ?_, Or.inl (ne_of_lt h)⟩
    intro he; simp at he; omega

private theorem mem_E_iff {k n : ℕ} (x y : Fin k ×ₗ Fin n) :
    (x < y ∧ (completeMultipartite k n).Adj x y) ↔ (ofLex x).1 < (ofLex y).1 := by
  have := adj_iff (ofLex x).1 (ofLex y).1 (ofLex x).2 (ofLex y).2
  simpa using this

private theorem Lpoly_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (S : σ → Finset ℚ) (t : σ →₀ ℕ)
    (y : σ → ℚ) (hy : ∀ i, y i ∈ S i) (ht : ∀ i, t i + 1 = (S i).card) :
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).coeff t = 1 ∧
    (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)).totalDegree ≤ t.degree := by
  have hm : MonomialOrder.degLex.Monic
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) :=
    MonomialOrder.Monic.prod (fun i _ => MonomialOrder.Monic.prod
      (fun s _ => MonomialOrder.monic_X_sub_C _ i s))
  have hd : MonomialOrder.degLex.degree
      (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = t := by
    rw [MonomialOrder.degree_prod_of_regular]
    · simp only [fun i => MonomialOrder.degree_prod_of_regular (m := MonomialOrder.degLex)
        (P := fun s => (X i - C s : MvPolynomial σ ℚ)) (s := (S i).erase (y i))
        (fun s _ => by rw [(MonomialOrder.monic_X_sub_C _ i s).leadingCoeff_eq_one];
                       exact isRegular_one),
        MonomialOrder.degree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (hy _)]
      ext j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp; have := ht j; omega
      · intro b _ hb; simp [hb]
      · simp
    · intro i _
      rw [(MonomialOrder.Monic.prod (fun s _ => MonomialOrder.monic_X_sub_C _ i s)
        : MonomialOrder.degLex.Monic (∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ))).leadingCoeff_eq_one]
      exact isRegular_one
  refine ⟨?_, ?_⟩
  · have := hm.coeff_degree; rwa [hd] at this
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => totalDegree_finsetProd _ _)).trans ?_
    have h1 : ∀ i (s : ℚ), (X i - C s : MvPolynomial σ ℚ).totalDegree ≤ 1 := by
      intro i s
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_C]; simp
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun s _ => h1 i s))).trans ?_
    rw [Finsupp.degree_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    simp [Finset.card_erase_of_mem (hy i)]
    have := ht i; omega

private theorem Lpoly_eval {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y z : σ → ℚ)
    (hz : ∀ i, z i ∈ S i) (hyz : z ≠ y) :
    eval z (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
    exact Function.ne_iff.1 hyz
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, hz i⟩)
  simp

private theorem Lpoly_eval_self {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    eval y (∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ)) =
      ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  simp [map_prod]

private theorem Lpoly_eval_self_ne {σ : Type*} [Fintype σ] (S : σ → Finset ℚ) (y : σ → ℚ) :
    ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; intro i _
  rw [Finset.prod_ne_zero_iff]; intro s hs
  exact sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase hs))

private theorem cn_coeff {σ : Type*} [Fintype σ] [LinearOrder σ] (f : MvPolynomial σ ℚ)
    (S : σ → Finset ℚ) (t : σ →₀ ℕ) (ht : ∀ i, t i + 1 = (S i).card)
    (hdeg : f.totalDegree ≤ t.degree) :
    f.coeff t = ∑ y ∈ Fintype.piFinset S,
      eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s) := by
  classical
  set g := f - ∑ y ∈ Fintype.piFinset S,
    C (eval y f / ∏ i, ∏ s ∈ (S i).erase (y i), (y i - s)) *
      ∏ i, ∏ s ∈ (S i).erase (y i), (X i - C s : MvPolynomial σ ℚ) with hg
  have hgdeg : g.totalDegree ≤ t.degree := by
    refine (totalDegree_sub _ _).trans (max_le hdeg ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun y hy => ?_))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).2
  have hgev : ∀ z : σ → ℚ, (∀ i, z i ∈ S i) → eval z g = 0 := by
    intro z hz
    rw [hg, map_sub, map_sum, Finset.sum_eq_single z]
    · rw [map_mul, eval_C, Lpoly_eval_self, div_mul_cancel₀ _ (Lpoly_eval_self_ne S z), sub_self]
    · intro y _ hyz
      rw [map_mul, Lpoly_eval S y z hz (Ne.symm hyz), mul_zero]
    · intro h; exact absurd (Fintype.mem_piFinset.2 hz) h
  have hg0 : g.coeff t = 0 := by
    by_contra hne
    have hle : t.degree ≤ g.totalDegree := by
      have := le_totalDegree (mem_support_iff.2 hne)
      rwa [Finsupp.degree_apply]
    obtain ⟨s, hs, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero g t hne
      (le_antisymm hgdeg hle) S (fun i => by have := ht i; omega)
    exact hev (hgev s hs)
  rw [hg, coeff_sub, coeff_sum] at hg0
  rw [sub_eq_zero] at hg0
  rw [hg0]
  apply Finset.sum_congr rfl
  intro y hy
  rw [coeff_C_mul, (Lpoly_coeff S t y (Fintype.mem_piFinset.1 hy) ht).1, mul_one]


private theorem prod_lex {k n : ℕ} {M : Type*} [CommMonoid M] (g : (Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n) → M) :
    ∏ p, g p = ∏ a : Fin k, ∏ i : Fin n, ∏ b : Fin k, ∏ j : Fin n, g (toLex (a, i), toLex (b, j)) := by
  rw [Fintype.prod_prod_type]
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]

private theorem prod_lex1 {k n : ℕ} {M : Type*} [CommMonoid M] (g : (Fin k ×ₗ Fin n) → M) :
    ∏ p, g p = ∏ a : Fin k, ∏ i : Fin n, g (toLex (a, i)) := by
  rw [← (Equiv.prod_comp toLex _ : _ = ∏ x : Fin k ×ₗ Fin n, _)]
  rw [Fintype.prod_prod_type]

private theorem card_lt_pairs (k : ℕ) :
    2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0) ≤ k * (k - 1) := by
  have h1 : (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0) =
      ∑ a : Fin k, ∑ b : Fin k, if b < a then 1 else 0 := Finset.sum_comm
  have h2 : ∀ a : Fin k, (∑ b : Fin k, if a < b then 1 else 0) +
      (∑ b : Fin k, if b < a then 1 else 0) ≤ k - 1 := by
    intro a
    rw [← Finset.sum_add_distrib]
    have : ∀ b : Fin k, (if a < b then 1 else 0) + (if b < a then 1 else 0) =
        if b = a then 0 else 1 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne', not_lt.2 h.le]
      · subst h; simp
      · simp [h, h.ne, not_lt.2 h.le]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.univ.filter fun b : Fin k => ¬ b = a) = Finset.univ.erase a := by
      ext b; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  calc 2 * (∑ a : Fin k, ∑ b : Fin k, if a < b then 1 else 0)
      = ∑ a : Fin k, ((∑ b : Fin k, if a < b then 1 else 0) +
          (∑ b : Fin k, if b < a then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← h1]; ring
    _ ≤ ∑ _a : Fin k, (k - 1) := Finset.sum_le_sum (fun a _ => h2 a)
    _ = k * (k - 1) := by simp

open Classical in
private theorem card_E (k : ℕ) :
    ((Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2)).card
      ≤ 2 * k * (k - 1) := by
  classical
  rw [Finset.card_filter]
  have := sum_lex (k := k) (n := 2) (fun p => if (p.1 < p.2 ∧
    (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2) then 1 else 0)
  simp only at this
  rw [this]
  simp only [adj_iff]
  have e : ∀ a : Fin k, (∑ i : Fin 2, ∑ b : Fin k, ∑ j : Fin 2, if a < b then 1 else 0) =
      4 * ∑ b : Fin k, if a < b then 1 else 0 := by
    intro a; simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _; ring
  rw [Finset.sum_congr rfl (fun a _ => e a), ← Finset.mul_sum]
  have h := card_lt_pairs k
  nlinarith


open Classical in
private theorem pigeon (k : ℕ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hy : ∀ v, y v ∈ (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)))
    (hne : ∀ p ∈ (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2),
      y p.1 - y p.2 ≠ 0) :
    ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0)) := by
  have hd : ∀ a b : Fin k, a ≠ b → ∀ i j : Fin 2, y (toLex (a, i)) ≠ y (toLex (b, j)) := by
    intro a b hab i j
    rcases lt_or_gt_of_ne hab with h | h
    · have := hne (toLex (a, i), toLex (b, j)) (by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (adj_iff a b i j).2 h⟩)
      exact sub_ne_zero.1 this
    · have := hne (toLex (b, j), toLex (a, i)) (by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (adj_iff b a j i).2 h⟩)
      exact Ne.symm (sub_ne_zero.1 this)
  set col : Fin k → ℚ := fun a => y (toLex (a, 0)) with hcol
  have hinj : Function.Injective col := by
    intro a b h
    by_contra hab
    exact hd a b hab 0 0 h
  have himg : (Finset.univ : Finset (Fin k)).image col =
      (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      exact hy _
    · rw [Finset.card_image_of_injective _ hinj]
      exact Finset.card_image_le
  intro a
  have := hy (toLex (a, 1))
  rw [← himg] at this
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 this
  by_cases hab : b = a
  · subst hab; exact hb.symm
  · exact absurd hb (hd b a hab 0 1)

open Classical in
private theorem ev_nonneg (k : ℕ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hm : ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0))) :
    0 ≤ ∏ p ∈ (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2),
      (y p.1 - y p.2) := by
  rw [Finset.prod_filter, prod_lex]
  simp only [adj_iff]
  apply Finset.prod_nonneg
  intro a _
  rw [Fin.prod_univ_two]
  simp only [hm]
  exact mul_self_nonneg _

private theorem den_nonneg (k : ℕ) (T : Finset ℚ) (y : (Fin k ×ₗ Fin 2) → ℚ)
    (hm : ∀ a : Fin k, y (toLex (a, 1)) = y (toLex (a, 0))) :
    0 ≤ ∏ v, ∏ s ∈ T.erase (y v), (y v - s) := by
  rw [prod_lex1]
  apply Finset.prod_nonneg
  intro a _
  rw [Fin.prod_univ_two]
  simp only [hm]
  exact mul_self_nonneg _

open Classical in
private theorem h1_proof (k : ℕ) (hk : 3 ≤ k) :
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k 2)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => k - 1) ≠ 0 := by
  set t : (Fin k ×ₗ Fin 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k - 1 with ht
  set T : Finset ℚ := (Finset.univ : Finset (Fin k)).image (fun a : Fin k => ((a.val : ℕ) : ℚ)) with hT
  have hTc : T.card = k := by
    rw [hT, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))]
    simp
  set E := (Finset.univ : Finset ((Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2))).filter
      (fun p => p.1 < p.2 ∧ (OMA.S_mo_468040.completeMultipartite k 2).Adj p.1 p.2) with hE
  set f : MvPolynomial (Fin k ×ₗ Fin 2) ℚ := ∏ p ∈ E, (X p.1 - X p.2) with hf
  have hmap : MvPolynomial.map (Int.castRingHom ℚ)
      (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k 2)) = f := by
    unfold OMA.S_mo_468040.graphPolynomial
    rw [map_prod]
    simp only [map_sub, map_X]
    rfl
  have hdeg : f.totalDegree ≤ t.degree := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h1 : ∀ p : (Fin k ×ₗ Fin 2) × (Fin k ×ₗ Fin 2),
        (X p.1 - X p.2 : MvPolynomial (Fin k ×ₗ Fin 2) ℚ).totalDegree ≤ 1 := by
      intro p
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]; simp
    refine (Finset.sum_le_sum (fun p _ => h1 p)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finsupp.degree_eq_sum]
    simp only [ht, Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_const, Finset.card_univ]
    have := card_E k
    simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    refine this.trans (le_of_eq (by ring))
  have hcn := cn_coeff f (fun _ => T) t (fun v => by simp [ht, hTc]; omega) hdeg
  intro h0
  have hz : f.coeff t = 0 := by
    rw [← hmap, coeff_map, h0, map_zero]
  rw [hcn] at hz
  revert hz
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    have hev : eval y f = ∏ p ∈ E, (y p.1 - y p.2) := by
      rw [hf, map_prod]; simp only [map_sub, eval_X]
    rw [hev]
    by_cases hz : ∏ p ∈ E, (y p.1 - y p.2) = 0
    · rw [hz, zero_div]
    · have hm := pigeon k y hy (fun p hp => (Finset.prod_ne_zero_iff.1 hz) p hp)
      exact div_nonneg (ev_nonneg k y hm) (den_nonneg k T y hm)
  · refine ⟨fun v => (((ofLex v).1 : ℕ) : ℚ), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro v; simp [hT]
    · have hm : ∀ a : Fin k, (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) (toLex (a, 1)) =
          (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) (toLex (a, 0)) := fun a => rfl
      have hev : eval (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) f =
          ∏ p ∈ E, ((((ofLex p.1).1 : ℕ) : ℚ) - (((ofLex p.2).1 : ℕ) : ℚ)) := by
        rw [hf, map_prod]; simp only [map_sub, eval_X]
      have hne : ∏ p ∈ E, ((((ofLex p.1).1 : ℕ) : ℚ) - (((ofLex p.2).1 : ℕ) : ℚ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        rw [hE, Finset.mem_filter, mem_E_iff] at hp
        have := hp.2
        intro h
        rw [sub_eq_zero] at h
        have : ((ofLex p.1).1 : ℕ) = ((ofLex p.2).1 : ℕ) := by exact_mod_cast h
        omega
      rw [hev]
      apply div_pos
      · have h1 := ev_nonneg k (fun v : Fin k ×ₗ Fin 2 => (((ofLex v).1 : ℕ) : ℚ)) hm
        rw [← hE] at h1
        exact lt_of_le_of_ne h1 (Ne.symm hne)
      · exact lt_of_le_of_ne (den_nonneg k T _ hm) (Ne.symm (Lpoly_eval_self_ne _ _))



def H1 : Prop :=
  ∀ k n : ℕ, (k = 2 ∨ (k = 3 ∧ 100 ≤ n)) → 0 < n → Even n →
    OMA.S_mo_468040.alonTarsi (OMA.S_mo_468040.completeMultipartite k n) = (k - 1) * n / 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 100 → Even n →
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite 3 n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (3 - 1) * n / 2) ≠ 0

def H3 : Prop :=
  ∀ k n : ℕ, 4 ≤ k → 4 ≤ n → Even n →
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite k n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => (k - 1) * n / 2) ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_468040.main := by
  intro h1 h2 h3 k n hk hn he
  by_cases h : k = 2 ∨ (k = 3 ∧ 100 ≤ n)
  · exact h1 k n h hn he
  have : Nonempty (Fin k ×ₗ Fin n) := ⟨toLex (⟨0, by omega⟩, ⟨0, hn⟩)⟩
  apply at_of_coeff
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · obtain rfl : n = 2 := by obtain ⟨r, hr⟩ := he; omega
    have hu := h1_proof k (by omega)
    rwa [show (k - 1) * 2 / 2 = k - 1 by omega]
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · obtain rfl : k = 3 := by omega
    exact h2 n hn4 (by omega) he
  exact h3 k n hk4 hn4 he

end OMA.R_mo_468040_R2

example : OMA.R_mo_468040_R2.H1 → OMA.R_mo_468040_R2.H2 → OMA.R_mo_468040_R2.H3 →
    type_of% @_root_.OMA.S_mo_468040.main :=
  OMA.R_mo_468040_R2.main
