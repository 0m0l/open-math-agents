import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1
open SimpleGraph Filter Finset
open scoped Topology Classical

namespace E713B

/-- s copies of K_{3,3} glued at one vertex. -/
abbrev Bs (s : ℕ) : SimpleGraph (Option (Fin s × (Fin 2 ⊕ Fin 3))) :=
  SimpleGraph.fromRel (fun u v => ∃ i k, v = some (i, Sum.inr k) ∧ (u = none ∨ ∃ j, u = some (i, Sum.inl j)))

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A configuration at x: two more vertices and three neighbours of x, completely joined. -/
def IsConf (x : V) (c : Fin 2 ⊕ Fin 3 → V) : Prop :=
  Function.Injective c ∧ (∀ a, c a ≠ x) ∧ (∀ k, G.Adj x (c (Sum.inr k))) ∧
    ∀ j k, G.Adj (c (Sum.inl j)) (c (Sum.inr k))

theorem emb (s : ℕ) (x : V) (g : Fin s × (Fin 2 ⊕ Fin 3) → V) (hg : Function.Injective g)
    (hx : ∀ p, g p ≠ x) (h1 : ∀ i k, G.Adj x (g (i, Sum.inr k)))
    (h2 : ∀ i j k, G.Adj (g (i, Sum.inl j)) (g (i, Sum.inr k))) : Bs s ⊑ G := by
  refine ⟨⟨⟨fun o => o.elim x g, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    obtain ⟨_, h | h⟩ := huv
    · obtain ⟨i, k, rfl, rfl | ⟨j, rfl⟩⟩ := h
      · exact h1 i k
      · exact h2 i j k
    · obtain ⟨i, k, rfl, rfl | ⟨j, rfl⟩⟩ := h
      · exact (h1 i k).symm
      · exact (h2 i j k).symm
  · rintro (_ | p) (_ | q) h
    · rfl
    · exact (hx q h.symm).elim
    · exact (hx p h).elim
    · exact congrArg some (hg h)

theorem cover (s : ℕ) (hfree : (Bs s).Free G) (x : V) :
    ∃ S : Finset V, S.card ≤ 5 * s ∧ ∀ c, IsConf G x c → ∃ a, c a ∈ S := by
  have key : ∀ j : ℕ, (∃ F : Finset (Fin 2 ⊕ Fin 3 → V), F.card = j ∧ (∀ c ∈ F, IsConf G x c) ∧
      ∀ c ∈ F, ∀ c' ∈ F, ∀ a a', c a = c' a' → c = c') ∨
      (∃ S : Finset V, S.card ≤ 5 * j ∧ ∀ c, IsConf G x c → ∃ a, c a ∈ S) := by
    intro j
    induction j with
    | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
    | succ j ih =>
      rcases ih with ⟨F, hF, hc, hd⟩ | ⟨S, hS, hh⟩
      · by_cases hall : ∀ c, IsConf G x c → ∃ a, c a ∈ F.biUnion (fun c => univ.image c)
        · refine Or.inr ⟨_, ?_, hall⟩
          have := card_biUnion_le_card_mul F (fun c => univ.image c) 5 (fun c _ => by
            refine card_image_le.trans ?_
            simp)
          rw [hF] at this
          omega
        · push Not at hall
          obtain ⟨c, hc0, hc1⟩ := hall
          have hmem : ∀ c' ∈ F, ∀ a a', c a ≠ c' a' := by
            intro c' hc' a a' h
            exact hc1 a (mem_biUnion.mpr ⟨c', hc', by rw [h]; exact mem_image_of_mem _ (mem_univ _)⟩)
          have hcF : c ∉ F := fun h => hmem c h (Sum.inl 0) (Sum.inl 0) rfl
          refine Or.inl ⟨insert c F, by rw [card_insert_of_notMem hcF, hF], ?_, ?_⟩
          · intro c' hc'
            rcases mem_insert.mp hc' with rfl | h
            · exact hc0
            · exact hc c' h
          · intro c1 h1 c2 h2 a a' h
            rcases mem_insert.mp h1 with g1 | g1 <;> rcases mem_insert.mp h2 with g2 | g2
            · rw [g1, g2]
            · rw [g1] at h
              exact (hmem c2 g2 a a' h).elim
            · rw [g2] at h
              exact (hmem c1 g1 a' a h.symm).elim
            · exact hd c1 g1 c2 g2 a a' h
      · exact Or.inr ⟨S, by omega, hh⟩
  rcases key s with ⟨F, hF, hc, hd⟩ | h
  · exfalso
    apply hfree
    have hF' : Fintype.card F = s := by rw [Fintype.card_coe]; exact hF
    obtain ⟨e⟩ : Nonempty (F ≃ Fin s) := ⟨Fintype.equivFinOfCardEq hF'⟩
    refine emb G s x (fun p => ((e.symm p.1 : F) : Fin 2 ⊕ Fin 3 → V) p.2) ?_ ?_ ?_ ?_
    · rintro ⟨i, a⟩ ⟨i', a'⟩ h
      have h1 := hd _ (e.symm i).2 _ (e.symm i').2 a a' h
      have h2 : i = i' := e.symm.injective (Subtype.ext h1)
      subst h2
      have h3 : a = a' := (hc _ (e.symm i).2).1 h
      rw [h3]
    · intro p
      exact (hc _ (e.symm p.1).2).2.1 p.2
    · intro i k
      exact (hc _ (e.symm i).2).2.2.1 k
    · intro i j k
      exact (hc _ (e.symm i).2).2.2.2 j k
  · exact h

def pf (y y' : V) : Fin 2 → V := fun j => if j = 0 then y else y'

theorem pf_cases (y y' : V) (j : Fin 2) : pf y y' j = y ∨ pf y y' j = y' := by
  by_cases h : j = 0
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

theorem pf_inj (y y' : V) (hne : y ≠ y') : Function.Injective (pf y y') := by
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · exact absurd ((if_pos ha).symm.trans (hab.trans (if_neg hb))) hne
  · exact absurd ((if_neg ha).symm.trans (hab.trans (if_pos hb))) (Ne.symm hne)
  · rw [Fin.eq_one_of_ne_zero a ha, Fin.eq_one_of_ne_zero b hb]

theorem conf_of (x y y' : V) (T : Finset V) (hT : T.card = 3) (hne : y ≠ y') (hyx : y ≠ x)
    (hyx' : y' ≠ x) (hK : ∀ z ∈ T, G.Adj x z ∧ G.Adj z y ∧ G.Adj z y') :
    ∃ c, IsConf G x c ∧ ∀ a, c a = y ∨ c a = y' ∨ c a ∈ T := by
  have hT' : Fintype.card T = 3 := by rw [Fintype.card_coe]; exact hT
  obtain ⟨e⟩ : Nonempty (T ≃ Fin 3) := ⟨Fintype.equivFinOfCardEq hT'⟩
  obtain ⟨t, htinj, ht⟩ : ∃ t : Fin 3 → V, Function.Injective t ∧ ∀ k, t k ∈ T :=
    ⟨fun k => ((e.symm k : T) : V), fun a b h => e.symm.injective (Subtype.ext h),
      fun k => (e.symm k).2⟩
  refine ⟨Sum.elim (pf y y') t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (pf_inj y y' hne).sumElim htinj (fun a b h => ?_)
    rcases pf_cases y y' a with h1 | h1
    · rw [h1] at h
      exact G.ne_of_adj (hK _ (ht b)).2.1 h.symm
    · rw [h1] at h
      exact G.ne_of_adj (hK _ (ht b)).2.2 h.symm
  · rintro (j | k)
    · change pf y y' j ≠ x
      rcases pf_cases y y' j with h | h
      · rw [h]; exact hyx
      · rw [h]; exact hyx'
    · change t k ≠ x
      exact (G.ne_of_adj (hK _ (ht k)).1).symm
  · intro k
    exact (hK _ (ht k)).1
  · intro j k
    change G.Adj (pf y y' j) (t k)
    rcases pf_cases y y' j with h | h
    · rw [h]; exact (hK _ (ht k)).2.1.symm
    · rw [h]; exact (hK _ (ht k)).2.2.symm
  · rintro (j | k)
    · change pf y y' j = y ∨ pf y y' j = y' ∨ pf y y' j ∈ T
      rcases pf_cases y y' j with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ht k))

noncomputable def Kset (x : V) (S : Finset V) (y : V) : Finset V :=
  (G.neighborFinset x).filter (fun z => G.Adj z y ∧ z ∉ S)

noncomputable def Yset (x : V) (S : Finset V) : Finset V := univ.filter (fun y => y ≠ x ∧ y ∉ S)

noncomputable def aK (x : V) (S : Finset V) (y : V) : ℕ := (Kset G x S y).card - 2

theorem triple (x : V) (S : Finset V) (hS : ∀ c, IsConf G x c → ∃ a, c a ∈ S) :
    ∑ y ∈ Yset x S, (Kset G x S y).card.choose 3 ≤ (G.degree x).choose 3 := by
  have hdis : ((Yset x S : Finset V) : Set V).PairwiseDisjoint
      (fun y => powersetCard 3 (Kset G x S y)) := by
    intro y hy y' hy' hne
    show Disjoint (powersetCard 3 (Kset G x S y)) (powersetCard 3 (Kset G x S y'))
    rw [Finset.disjoint_left]
    intro T hT hT'
    rw [mem_powersetCard] at hT hT'
    rw [mem_coe, Yset, mem_filter] at hy hy'
    have hK : ∀ z ∈ T, G.Adj x z ∧ G.Adj z y ∧ G.Adj z y' := by
      intro z hz
      have h1 := hT.1 hz
      have h2 := hT'.1 hz
      simp only [Kset, mem_filter, mem_neighborFinset] at h1 h2
      exact ⟨h1.1, h1.2.1, h2.2.1⟩
    obtain ⟨c, hc, hp⟩ := conf_of G x y y' T hT.2 hne hy.2.1 hy'.2.1 hK
    obtain ⟨a, ha⟩ := hS c hc
    rcases hp a with h | h | h
    · rw [h] at ha
      exact hy.2.2 ha
    · rw [h] at ha
      exact hy'.2.2 ha
    · have h1 := hT.1 h
      simp only [Kset, mem_filter, mem_neighborFinset] at h1
      exact h1.2.2 ha
  calc ∑ y ∈ Yset x S, (Kset G x S y).card.choose 3
      = ((Yset x S).biUnion (fun y => powersetCard 3 (Kset G x S y))).card := by
        rw [card_biUnion hdis]
        exact sum_congr rfl (fun y _ => (card_powersetCard 3 _).symm)
    _ ≤ (powersetCard 3 (G.neighborFinset x)).card :=
        card_le_card (biUnion_subset.mpr (fun y _ => powersetCard_mono (filter_subset _ _)))
    _ = (G.degree x).choose 3 := by rw [card_powersetCard, card_neighborFinset_eq_degree]

theorem cube_le (k : ℕ) : (k-2)^3 ≤ 6 * k.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  have h3 : k.descFactorial 3 = (k-2)*((k-1)*((k-0)*1)) := rfl
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h3, h6] at h
  rw [← h]
  calc (k-2)^3 = (k-2)*((k-2)*(k-2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem choose_le (k : ℕ) : 6 * k.choose 3 ≤ k^3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  have h3 : k.descFactorial 3 = (k-2)*((k-1)*((k-0)*1)) := rfl
  have h6 : Nat.factorial 3 = 6 := rfl
  rw [h3, h6] at h
  rw [← h]
  calc (k-2)*((k-1)*((k-0)*1)) ≤ k*(k*k) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = k^3 := by ring

theorem cube_sum (x : V) (S : Finset V) (hS : ∀ c, IsConf G x c → ∃ a, c a ∈ S) :
    ∑ y ∈ Yset x S, (aK G x S y)^3 ≤ (G.degree x)^3 :=
  calc ∑ y ∈ Yset x S, (aK G x S y)^3
      ≤ ∑ y ∈ Yset x S, 6 * (Kset G x S y).card.choose 3 := sum_le_sum (fun y _ => cube_le _)
    _ = 6 * ∑ y ∈ Yset x S, (Kset G x S y).card.choose 3 := by rw [mul_sum]
    _ ≤ 6 * (G.degree x).choose 3 := Nat.mul_le_mul_left _ (triple G x S hS)
    _ ≤ _ := choose_le _

theorem lin_sum (x : V) (S : Finset V) (hS : ∀ c, IsConf G x c → ∃ a, c a ∈ S) (m : ℝ)
    (hm : 0 ≤ m) (hm3 : m^3 = (Fintype.card V : ℝ)) :
    ∑ y ∈ Yset x S, (aK G x S y : ℝ) ≤ m^2 * (G.degree x : ℝ) := by
  have h1 : ∑ y ∈ Yset x S, (aK G x S y : ℝ)^3 ≤ (G.degree x : ℝ)^3 := by
    exact_mod_cast cube_sum G x S hS
  have h2 : (∑ y ∈ Yset x S, (aK G x S y : ℝ))^3 ≤
      ((Yset x S).card : ℝ)^2 * ∑ y ∈ Yset x S, (aK G x S y : ℝ)^3 :=
    pow_sum_le_card_mul_sum_pow (fun y _ => Nat.cast_nonneg _) 2
  have hY : ((Yset x S).card : ℝ) ≤ m^3 := by
    rw [hm3]
    exact_mod_cast card_le_univ _
  have hA0 : 0 ≤ ∑ y ∈ Yset x S, (aK G x S y : ℝ) := sum_nonneg (fun y _ => Nat.cast_nonneg _)
  have hd0 : (0:ℝ) ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
  have h3 : (∑ y ∈ Yset x S, (aK G x S y : ℝ))^3 ≤ (m^2 * (G.degree x : ℝ))^3 :=
    calc (∑ y ∈ Yset x S, (aK G x S y : ℝ))^3
        ≤ ((Yset x S).card : ℝ)^2 * ∑ y ∈ Yset x S, (aK G x S y : ℝ)^3 := h2
      _ ≤ (m^3)^2 * (G.degree x : ℝ)^3 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hY 2) h1
            (sum_nonneg (fun y _ => pow_nonneg (Nat.cast_nonneg _) 3)) (by positivity)
      _ = (m^2 * (G.degree x : ℝ))^3 := by ring
  exact (pow_le_pow_iff_left₀ hA0 (mul_nonneg (by positivity) hd0) (by norm_num)).mp h3

theorem count (x : V) (S : Finset V) :
    ∑ z ∈ G.neighborFinset x, G.degree z ≤
      (2 * S.card + 3) * Fintype.card V + ∑ y ∈ Yset x S, aK G x S y := by
  have hdeg : ∀ z, G.degree z = ∑ y, if G.Adj z y then 1 else 0 := by
    intro z
    have : G.neighborFinset z = univ.filter (fun y => G.Adj z y) := by
      ext y
      simp
    rw [← card_neighborFinset_eq_degree, this, card_filter]
  have e1 : ∑ z ∈ G.neighborFinset x, G.degree z =
      ∑ y, ((G.neighborFinset x).filter (fun z => G.Adj z y)).card := by
    rw [sum_congr rfl (fun z _ => hdeg z), sum_comm]
    exact sum_congr rfl (fun y _ => (card_filter _ _).symm)
  have hsplit := sum_filter_add_sum_filter_not univ (fun y => y ≠ x ∧ y ∉ S)
    (fun y => ((G.neighborFinset x).filter (fun z => G.Adj z y)).card)
  have hA : ∑ y ∈ univ.filter (fun y => y ≠ x ∧ y ∉ S),
      ((G.neighborFinset x).filter (fun z => G.Adj z y)).card ≤
      ∑ y ∈ Yset x S, (aK G x S y + (2 + S.card)) := by
    refine sum_le_sum (fun y _ => ?_)
    have hsub : (G.neighborFinset x).filter (fun z => G.Adj z y) ⊆ Kset G x S y ∪ S := by
      intro z hz
      rw [mem_filter] at hz
      by_cases hzS : z ∈ S
      · exact mem_union_right _ hzS
      · exact mem_union_left _ (by rw [Kset, mem_filter]; exact ⟨hz.1, hz.2, hzS⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    unfold aK
    omega
  have hB : ∑ y ∈ univ.filter (fun y => ¬ (y ≠ x ∧ y ∉ S)),
      ((G.neighborFinset x).filter (fun z => G.Adj z y)).card ≤
      (S.card + 1) * Fintype.card V := by
    have hc : (univ.filter (fun y => ¬ (y ≠ x ∧ y ∉ S))).card ≤ S.card + 1 := by
      refine (card_le_card ?_).trans (card_insert_le x S)
      intro y hy
      rw [mem_filter] at hy
      rw [mem_insert]
      by_contra h
      push Not at h
      exact hy.2 ⟨h.1, h.2⟩
    calc ∑ y ∈ univ.filter (fun y => ¬ (y ≠ x ∧ y ∉ S)),
          ((G.neighborFinset x).filter (fun z => G.Adj z y)).card
        ≤ ∑ y ∈ univ.filter (fun y => ¬ (y ≠ x ∧ y ∉ S)), Fintype.card V :=
          sum_le_sum (fun y _ => card_le_univ _)
      _ = (univ.filter (fun y => ¬ (y ≠ x ∧ y ∉ S))).card * Fintype.card V := by
          rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hY : (Yset x S).card ≤ Fintype.card V := card_le_univ _
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hA
  have hC := Nat.mul_le_mul_right (2 + S.card) hY
  rw [e1, ← hsplit]
  nlinarith [hA, hB, hC]

theorem local_ineq (s : ℕ) (hfree : (Bs s).Free G) (x : V) (m : ℝ)
    (hm : 0 ≤ m) (hm3 : m^3 = (Fintype.card V : ℝ)) :
    ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) ≤
      m^2 * (G.degree x : ℝ) + (10 * (s:ℝ) + 3) * (Fintype.card V : ℝ) := by
  obtain ⟨S, hS5, hS⟩ := cover G s hfree x
  have h1 := count G x S
  have h2 := lin_sum G x S hS m hm hm3
  have h1' : ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) ≤
      (2 * (S.card : ℝ) + 3) * (Fintype.card V : ℝ) + ∑ y ∈ Yset x S, (aK G x S y : ℝ) := by
    exact_mod_cast h1
  have h3 : (S.card : ℝ) ≤ 5 * (s:ℝ) := by exact_mod_cast hS5
  have hn : (0:ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h3 hn]

theorem quad (D p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) (h : D^2 ≤ p * D + p * t) : D ≤ p + t := by
  by_contra hlt
  push Not at hlt
  have h1 : 0 < D - p - t := by linarith
  have h2 : 0 < D - p := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg hp h1.le, mul_nonneg ht h2.le]

theorem global (s : ℕ) (hfree : (Bs s).Free G) (m : ℝ)
    (hm : 0 ≤ m) (hm3 : m^3 = (Fintype.card V : ℝ)) :
    ∑ x, (G.degree x : ℝ) ≤ m^5 + (10 * (s:ℝ) + 3) * m^4 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ x, (G.degree x : ℝ) := ⟨_, rfl⟩
  have hsq : ∑ x, (G.degree x:ℝ)^2 = ∑ x, ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) := by
    have h0 : ∀ x, ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) =
        ∑ z, if G.Adj x z then (G.degree z : ℝ) else 0 := by
      intro x
      rw [← sum_filter]
      congr 1
      ext z
      simp
    rw [sum_congr rfl (fun x _ => h0 x), sum_comm]
    refine sum_congr rfl (fun z _ => ?_)
    have hc : (univ.filter (fun x => G.Adj x z)).card = G.degree z := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [adj_comm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, hc, sq]
  have hloc : ∑ x, ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) ≤
      ∑ x, (m^2 * (G.degree x : ℝ) + (10 * (s:ℝ) + 3) * (Fintype.card V : ℝ)) :=
    sum_le_sum (fun x _ => local_ineq G s hfree x m hm hm3)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hm3, ← hD] at hloc
  have hcs : (∑ x, (G.degree x : ℝ))^2 ≤ ((univ : Finset V).card : ℝ) * ∑ x, (G.degree x:ℝ)^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [card_univ, ← hm3, hsq, ← hD] at hcs
  rw [← hD]
  have hp : 0 ≤ m^5 := pow_nonneg hm 5
  have ht : 0 ≤ (10 * (s:ℝ) + 3) * m^4 := by positivity
  have h4 : D^2 ≤ m^5 * D + m^5 * ((10 * (s:ℝ) + 3) * m^4) :=
    calc D^2 ≤ m^3 * ∑ x, ∑ z ∈ G.neighborFinset x, (G.degree z : ℝ) := hcs
      _ ≤ m^3 * (m^2 * D + m^3 * ((10 * (s:ℝ) + 3) * m^3)) :=
          mul_le_mul_of_nonneg_left hloc (pow_nonneg hm 3)
      _ = _ := by ring
  exact quad D _ _ hp ht h4

theorem final (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n (Bs s) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 10 * (s:ℝ) + 3 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈(C/ε)^3⌉₊] with n hn1 hn2
  have npos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hn2' : (C/ε)^3 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = (n:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hme]; exact Real.rpow_nonneg npos.le _
  have hm3 : m^3 = (n:ℝ) := by
    rw [hme, ← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (1/3:ℝ) * ((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hm5 : (n:ℝ)^(5/3:ℝ) = m^5 := by
    rw [hme, ← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (1/3:ℝ) * ((5:ℕ):ℝ) = 5/3 by norm_num]
  have hCm : C ≤ ε * m := by
    by_contra h
    push Not at h
    have h1 : m < C/ε := by rw [lt_div_iff₀ hε]; linarith
    have h2 : m^3 < (C/ε)^3 := pow_lt_pow_left₀ h1 hm0 (by norm_num)
    linarith
  rw [hm5]
  have hm50 : 0 ≤ m^5 := pow_nonneg hm0 5
  have key : ∀ G : SimpleGraph (Fin n), (Bs s).Free G →
      (∑ x, (G.degree x : ℝ)) ≤ (1+ε) * m^5 := by
    intro G hfree
    have h := global G s hfree m hm0 (by rw [hm3]; simp)
    rw [← hC] at h
    have h5 : C * m^4 ≤ ε * m * m^4 := mul_le_mul_of_nonneg_right hCm (by positivity)
    have e : ε * m * m^4 = ε * m^5 := by ring
    linarith
  have hnn : (0:ℝ) ≤ (1+ε)*(1/2)*m^5 := mul_nonneg (by positivity) hm50
  have main := (extremalNumber_le_iff_of_nonneg (V := Fin n) (Bs s) hnn).mpr (by
    intro G _ hG
    have h1 : (∑ x, (G.degree x : ℝ)) ≤ (1+ε) * m^5 := by
      convert key G hG
    have h3 := G.sum_degrees_eq_twice_card_edges
    have h2 : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast h3
    linarith)
  simpa using main

/-- The book with the two sides of every copy written in the other order. -/
theorem relabel (s : ℕ) :
    SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 3 ⊕ Fin 2))) =>
      ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k))) ⊑ Bs s := by
  refine ⟨⟨⟨Option.map (fun q => (q.1, Sum.swap q.2)), ?_⟩, ?_⟩⟩
  · intro u v h
    rw [SimpleGraph.fromRel_adj] at h ⊢
    obtain ⟨hne, h⟩ := h
    have key : ∀ a b : Option (Fin s × (Fin 3 ⊕ Fin 2)),
        (∃ i j, a = some (i,Sum.inl j) ∧ (b = none ∨ ∃ k, b = some (i,Sum.inr k))) →
        ∃ i k, Option.map (fun q : Fin s × (Fin 3 ⊕ Fin 2) => (q.1, Sum.swap q.2)) a = some (i, Sum.inr k) ∧
          (Option.map (fun q : Fin s × (Fin 3 ⊕ Fin 2) => (q.1, Sum.swap q.2)) b = none ∨
            ∃ j, Option.map (fun q : Fin s × (Fin 3 ⊕ Fin 2) => (q.1, Sum.swap q.2)) b = some (i, Sum.inl j)) := by
      rintro a b ⟨i, j, rfl, rfl | ⟨k, rfl⟩⟩
      · exact ⟨i, j, rfl, Or.inl rfl⟩
      · exact ⟨i, j, rfl, Or.inr ⟨k, rfl⟩⟩
    have inj : Function.Injective
        (Option.map (fun q : Fin s × (Fin 3 ⊕ Fin 2) => (q.1, Sum.swap q.2))) := by
      apply Option.map_injective
      rintro ⟨i, a⟩ ⟨i', a'⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have e3 := congrArg Sum.swap e2
      simp only [Sum.swap_swap] at e3
      exact Prod.ext e1 e3
    refine ⟨fun e => hne (inj e), ?_⟩
    rcases h with h | h
    · exact Or.inr (key u v h)
    · exact Or.inl (key v u h)
  · apply Option.map_injective
    rintro ⟨i, a⟩ ⟨i', a'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 := congrArg Sum.swap e2
    simp only [Sum.swap_swap] at e3
    exact Prod.ext e1 e3

end E713B

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  fun s _ ε hε => (E713B.final s ε hε).mono (fun _ hn =>
    le_trans (by exact_mod_cast (E713B.relabel s).extremalNumber_le) hn)
