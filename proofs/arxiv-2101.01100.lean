import OMAStatements.S_arxiv_2101_01100

open OMA.S_arxiv_2101_01100
open Finset

private theorem halfPairs {k : ℕ} (f : Fin k → Fin k → ℝ)
    (hs : ∀ a b, f a b = f b a) (hz : ∀ a, f a a = 0) :
    (∑ a, ∑ b, f a b) = 2 * ∑ p : {p : Fin k × Fin k // p.1 < p.2}, f p.1.1 p.1.2 := by
  classical
  let g : Fin k × Fin k → ℝ := fun p => if p.1 < p.2 then f p.1 p.2 else 0
  have h : (∑ p : Fin k × Fin k, g p.swap) = ∑ p, g p :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  calc
    _ = (∑ p : Fin k × Fin k, f p.1 p.2) := (Fintype.sum_prod_type (fun p : Fin k × Fin k => f p.1 p.2)).symm
    _ = ∑ p, (g p + g p.swap) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ _
      rcases lt_trichotomy a b with hab|rfl|hab
      · simp [g, hab, not_lt_of_gt hab]
      · simp [g, hz]
      · simp [g, hab, not_lt_of_gt hab, hs a b]
    _ = 2 * ∑ p : {p : Fin k × Fin k // p.1 < p.2}, f p.1.1 p.1.2 := by
      rw [sum_add_distrib, h, two_mul]
      have hg : (∑ p, g p) = ∑ p : {p : Fin k × Fin k // p.1 < p.2}, f p.1.1 p.1.2 := by
        unfold g
        rw [← sum_filter]
        exact Finset.sum_subtype (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) (by simp) (fun p : Fin k × Fin k => f p.1 p.2)
      rw [hg]

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01100.main := by
  intro n k D hk hn G inst hD
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have dot_lt (i i' : Fin k) (h : i < i') (v v' : Fin n) :
      ∑ c : Coord k n, phi G i v c * phi G i' v' c = if G.Adj v v' then 1 else 0 := by
    let w : Coord k n := (⟨(i,i'),h⟩,v,v')
    rw [sum_eq_single w]
    · simp [phi, w]
    · rintro ⟨⟨⟨a,b⟩,hab⟩,u,z⟩ _ hne
      change a < b at hab
      simp only [phi, Prod.fst, Prod.snd]
      split_ifs with h1 h2
      · exfalso
        apply hne
        rcases h1.2 with h1|h1 <;> rcases h2.2 with h2|h2 <;>
          rcases h1 with ⟨ha,hu⟩ <;> rcases h2 with ⟨hb,hz⟩ <;>
          first | (solve | simp [w, ha, hu, hb, hz]) | grind
      all_goals simp
    · simp
  have dot (i i' : Fin k) (h : i ≠ i') (v v' : Fin n) :
      ∑ c : Coord k n, phi G i v c * phi G i' v' c = if G.Adj v v' then 1 else 0 := by
    rcases lt_or_gt_of_ne h with h|h
    · exact dot_lt i i' h v v'
    · simpa [mul_comm, G.adj_comm] using dot_lt i' i h v' v
  have deg (v : Fin n) : (∑ u : Fin n, if G.Adj v u then (1 : ℝ) else 0) = D := by
    rw [← sum_filter]
    simp [show (univ.filter (G.Adj v)) = G.neighborFinset v by ext; simp,
      SimpleGraph.card_neighborFinset_eq_degree, hD.degree_eq]
  have hsng (v : Fin n) : (∑ x : Fin n, ∑ u : Fin n, if G.Adj x u then if x = v then (1 : ℝ) else 0 else 0) = D := by
    rw [sum_eq_single v]
    · simpa using deg v
    · intro x _ hx
      simp [hx]
    · simp
  have norm (i : Fin k) (v : Fin n) :
      ∑ c : Coord k n, phi G i v c ^ 2 = (D : ℝ) * ((k : ℝ) - 1) := by
    let f : Fin k → Fin k → ℝ := fun a b => if a ≠ b ∧ (a = i ∨ b = i) then D else 0
    have hs (a b : Fin k) : f a b = f b a := by simp [f, ne_comm, or_comm]
    have hz (a : Fin k) : f a a = 0 := by simp [f]
    have hp := halfPairs f hs hz
    have hrow : (∑ a, ∑ b, f a b) = 2 * ((D : ℝ) * (k - 1)) := by
      have he (a b : Fin k) : f a b = (if a = i then if b ≠ i then (D : ℝ) else 0 else 0) +
          (if b = i then if a ≠ i then (D : ℝ) else 0 else 0) := by
        by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [f, eq_comm] <;> grind
      simp_rw [he, sum_add_distrib]
      simp [sum_ite_irrel, sum_ite_eq', sum_ite_eq, sum_ite, filter_ne, filter_ne', cast_card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ k)]
      <;> ring
    rw [hrow] at hp
    rw [Fintype.sum_prod_type]
    have hp' : (∑ p : {p : Fin k × Fin k // p.1 < p.2}, ∑ q : Fin n × Fin n,
        phi G i v (p,q) ^ 2) = ∑ p : {p : Fin k × Fin k // p.1 < p.2}, f p.1.1 p.1.2 := by
      apply sum_congr rfl
      rintro ⟨⟨a,b⟩,hab⟩ _
      rw [Fintype.sum_prod_type]
      by_cases ha : a = i
      · have hb : b ≠ i := by grind
        subst a
        simp [phi, f, hb, ne_of_lt hab, ite_and, deg, sum_ite_eq', hsng]
      · by_cases hb : b = i
        · subst b
          rw [sum_comm]
          simp [phi, f, ha, ne_of_lt hab, ite_and, G.adj_comm, deg, sum_ite_eq', hsng]
        · simp [phi, f, ha, hb]
    change (∑ p : {p : Fin k × Fin k // p.1 < p.2}, ∑ q : Fin n × Fin n,
      phi G i v (p,q) ^ 2) = _
    rw [hp']
    linarith
  have edges (j : Fin k → Fin n) :
      (∑ p : {p : Fin k × Fin k // p.1 < p.2}, if G.Adj (j p.1.1) (j p.1.2) then (1 : ℝ) else 0)
        = edgeCount G j := by
    rw [← Finset.sum_subtype (univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
      (by simp) (fun p => if G.Adj (j p.1) (j p.2) then (1 : ℝ) else 0), ← sum_filter]
    simp [edgeCount, filter_filter, and_comm]
  have sqsum (j : Fin k → Fin n) :
      (∑ c : Coord k n, (∑ i : Fin k, phi G i (j i) c)^2) =
        k * (D * (k - 1)) + 2 * (edgeCount G j : ℝ) := by
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Coord k n)))]
    have he (a b : Fin k) : (∑ c : Coord k n, phi G a (j a) c * phi G b (j b) c) =
        (if a = b then (D : ℝ) * (k - 1) else 0) +
        (if G.Adj (j a) (j b) then 1 else 0) := by
      by_cases h : a = b
      · subst b
        simpa [pow_two] using norm a (j a)
      · simp [h, dot a b h]
    simp_rw [he, sum_add_distrib]
    have hp := halfPairs (fun a b => if G.Adj (j a) (j b) then (1 : ℝ) else 0)
      (fun a b => by
        by_cases h : G.Adj (j a) (j b)
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]) (fun a => by simp)
    rw [hp, edges]
    simp
  have val (j : Fin k → Fin n) : (⨅ y : Coord k n → ℝ, cost G j y) =
      (D : ℝ) * ((k : ℝ) - 1)^2 - 2 / (k : ℝ) * (edgeCount G j : ℝ) := by
    let m : Coord k n → ℝ := fun c => (∑ i : Fin k, phi G i (j i) c) / k
    have hcost (y : Coord k n → ℝ) :
        cost G j y = (D : ℝ) * ((k : ℝ) - 1)^2 - 2 / (k : ℝ) * (edgeCount G j : ℝ) +
          k * ∑ c, (y c - m c)^2 := by
      have hc (c : Coord k n) : (∑ i : Fin k, (phi G i (j i) c - y c)^2) =
          (∑ i : Fin k, phi G i (j i) c ^ 2) - (1 / (k : ℝ)) * (∑ i : Fin k, phi G i (j i) c)^2 +
          k * (y c - m c)^2 := by
        simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
        simp [m]
        field_simp
        ring
      unfold cost
      rw [sum_comm]
      simp_rw [hc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [sum_comm, sqsum]
      simp_rw [norm]
      simp
      field_simp
      ring
    have hl (y : Coord k n → ℝ) : (D : ℝ) * ((k : ℝ) - 1)^2 - 2 / (k : ℝ) * (edgeCount G j : ℝ) ≤ cost G j y := by
      rw [hcost]
      exact le_add_of_nonneg_right (by positivity)
    apply le_antisymm
    · exact ciInf_le_of_le ⟨_, Set.forall_mem_range.mpr hl⟩ m (by simp [hcost])
    · exact le_ciInf hl
  let T := (univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2
  have hT : (2 : ℝ) * T.card = k * (k - 1) := by
    have hcard : T.card = k.choose 2 := by
      simpa [T] using (Finset.card_product_filter_lt (s := (univ : Finset (Fin k))))
    rw [hcard, Nat.cast_choose_two]
    ring
  have sub (j : Fin k → Fin n) : (univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ G.Adj (j p.1) (j p.2)) ⊆ T := by
    simp [T, subset_iff]
    exact fun a b hab _ => hab
  have bound (j : Fin k → Fin n) : edgeCount G j ≤ T.card := card_le_card (sub j)
  have eqFull (j : Fin k → Fin n) : edgeCount G j = T.card ↔ ∀ a b, a < b → G.Adj (j a) (j b) := by
    constructor
    · intro he a b hab
      have heq := eq_of_subset_of_card_le (sub j) (by change T.card ≤ edgeCount G j; rw [he])
      have hm : (a,b) ∈ T := by simp [T,hab]
      rw [← heq] at hm
      exact (mem_filter.mp hm).2.2
    · intro h
      unfold edgeCount
      congr 1
      ext ⟨a,b⟩
      simp [T]
      exact h a b
  have base (j : Fin k → Fin n) : (D : ℝ) * ((k : ℝ) - 1)^2 - k + 1 ≤ ⨅ y, cost G j y := by
    rw [val]
    have hb : (edgeCount G j : ℝ) ≤ T.card := by exact_mod_cast bound j
    have ht : 2 / (k : ℝ) * T.card = k - 1 := by
      field_simp
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / (k : ℝ))
    linarith
  refine ⟨dot, norm, val, ?_, ?_⟩
  · rintro ⟨s,hs⟩
    let e := G.topEmbeddingOfNotCliqueFree hs.not_cliqueFree
    let j : Fin k → Fin n := e
    have hj : edgeCount G j = T.card := (eqFull j).2 (fun a b h => e.map_adj_iff.mpr (by simpa using ne_of_lt h))
    unfold Fstar
    apply le_antisymm
    · apply ciInf_le_of_le ⟨_, Set.forall_mem_range.mpr base⟩ j
      rw [val, hj]
      field_simp
      nlinarith
    · exact le_ciInf base
  · intro hfree
    unfold Fstar
    apply le_ciInf
    intro j
    have hlt : edgeCount G j < T.card := by
      refine lt_of_le_of_ne (bound j) ?_
      intro he
      have ha := (eqFull j).1 he
      have adj (a b : Fin k) (h : a ≠ b) : G.Adj (j a) (j b) := by
        rcases lt_or_gt_of_ne h with h|h
        · exact ha a b h
        · exact (ha b a h).symm
      have inj : Function.Injective j := fun a b h => by
        by_contra hn
        exact (G.ne_of_adj (adj a b hn)) h
      apply hfree (univ.image j)
      refine ⟨?_, by simp [card_image_of_injective _ inj]⟩
      intro a ha b hb h
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb
      exact adj a b (fun he => h (congrArg j he))
    have hb : (edgeCount G j : ℝ) + 1 ≤ T.card := by exact_mod_cast hlt
    rw [val]
    have ht : 2 / (k : ℝ) * T.card = k - 1 := by
      field_simp
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / (k : ℝ))
    rw [mul_add, mul_one, ht] at hmul
    linarith
