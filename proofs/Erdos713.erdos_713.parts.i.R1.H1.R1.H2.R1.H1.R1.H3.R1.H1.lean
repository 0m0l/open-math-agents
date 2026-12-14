import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1
open SimpleGraph Filter Finset
open scoped Topology Classical

namespace E713W

/-- W(s,t+1): s copies of K_{2,t+1} glued at one vertex of the big side. -/
abbrev WG (s t : ℕ) : SimpleGraph (Option (Fin s × (Fin 2 ⊕ Fin t))) :=
  SimpleGraph.fromRel (fun u v => ∃ i j, u = some (i, Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i, Sum.inr k)))

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Codegree. -/
noncomputable def cod (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card

theorem cod_comm (u v : V) : cod G u v = cod G v u := by
  unfold cod; rw [inter_comm]

theorem embW (s t : ℕ) (φ : Option (Fin s × (Fin 2 ⊕ Fin t)) → V) (hφ : Function.Injective φ)
    (h1 : ∀ i j, G.Adj (φ (some (i, Sum.inl j))) (φ none))
    (h2 : ∀ i j k, G.Adj (φ (some (i, Sum.inl j))) (φ (some (i, Sum.inr k)))) : WG s t ⊑ G := by
  have edge : ∀ u v : Option (Fin s × (Fin 2 ⊕ Fin t)),
      (∃ i j, u = some (i, Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i, Sum.inr k))) →
      G.Adj (φ u) (φ v) := by
    rintro u v ⟨i, j, rfl, rfl | ⟨k, rfl⟩⟩
    · exact h1 i j
    · exact h2 i j k
  refine ⟨⟨⟨φ, ?_⟩, hφ⟩⟩
  intro u v huv
  rw [SimpleGraph.fromRel_adj] at huv
  obtain ⟨_, h | h⟩ := huv
  · exact edge u v h
  · exact (edge v u h).symm

theorem disj_family (P : Finset V → Prop) (m : ℕ) (hP : ∀ A, P A → A.card ≤ m) (j : ℕ) :
    (∃ F : Fin j → Finset V, (∀ i, P (F i)) ∧ ∀ i i', i ≠ i' → Disjoint (F i) (F i')) ∨
    (∃ S : Finset V, S.card ≤ (j-1)*m ∧ ∀ A, P A → ¬ Disjoint A S) := by
  induction j with
  | zero => exact Or.inl ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    rcases ih with ⟨F, hF, hd⟩ | ⟨S, hS, hm⟩
    · by_cases hc : ∀ A, P A → ¬ Disjoint A (univ.biUnion F)
      · refine Or.inr ⟨univ.biUnion F, ?_, hc⟩
        calc (univ.biUnion F).card ≤ ∑ i : Fin j, (F i).card := card_biUnion_le
          _ ≤ ∑ _i : Fin j, m := sum_le_sum (fun i _ => hP _ (hF i))
          _ = (j+1-1)*m := by simp
      · push Not at hc
        obtain ⟨A, hA, hAd⟩ := hc
        have hAF : ∀ l, Disjoint A (F l) := fun l =>
          disjoint_of_subset_right (subset_biUnion_of_mem F (mem_univ l)) hAd
        refine Or.inl ⟨fun i => if h : i.val < j then F ⟨i.val, h⟩ else A, ?_, ?_⟩
        · intro i
          dsimp only
          split_ifs
          · exact hF _
          · exact hA
        · intro i i' hne
          dsimp only
          split_ifs with h h'
          · exact hd _ _ (fun e => hne (Fin.ext (by have h9 := congrArg Fin.val e; exact h9)))
          · exact (hAF _).symm
          · exact hAF _
          · have h3 := i.isLt
            have h4 := i'.isLt
            exact absurd (Fin.ext (by omega)) hne
    · refine Or.inr ⟨S, hS.trans ?_, hm⟩
      exact Nat.mul_le_mul_right m (by omega)

/-- A rooted copy of K_{2,t+1} at x. -/
def Rooted (x u v : V) (R : Finset V) : Prop :=
  G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ x ∉ R ∧ ∀ y ∈ R, G.Adj u y ∧ G.Adj v y

/-- The map of W built from s rooted copies. -/
noncomputable def phi (s t : ℕ) (x : V) (u v : Fin s → V) (e : Fin s → Fin t → V) :
    Option (Fin s × (Fin 2 ⊕ Fin t)) → V
  | none => x
  | some (i, Sum.inl j) => if j = 0 then u i else v i
  | some (i, Sum.inr k) => e i k

theorem fin2 : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide

theorem cover (s t : ℕ) (hfree : (WG s t).Free G) (x : V) :
    ∃ S : Finset V, S.card ≤ (s-1)*(t+2) ∧ ∀ u v R, Rooted G x u v R → R.card = t →
      ¬ Disjoint (insert u (insert v R)) S := by
  rcases disj_family (fun A => ∃ u v R, Rooted G x u v R ∧ R.card = t ∧ A = insert u (insert v R))
    (t+2) (by
      rintro A ⟨u, v, R, _, hc, rfl⟩
      have h1 := card_insert_le u (insert v R)
      have h2 := card_insert_le v R
      omega) s with ⟨F, hF, hd⟩ | ⟨S, hS, hm⟩
  · exfalso
    apply hfree
    choose u v R hR hc hFe using hF
    let eq : ∀ i, Fin t ≃ R i := fun i => ((R i).equivFinOfCardEq (hc i)).symm
    have huR : ∀ i, u i ∉ R i := fun i h => G.irrefl ((hR i).2.2.2.2 _ h).1
    have hvR : ∀ i, v i ∉ R i := fun i h => G.irrefl ((hR i).2.2.2.2 _ h).2
    have hsupp : ∀ i z, phi s t x u v (fun i k => ((eq i k : R i) : V)) (some (i, z)) ∈ F i := by
      intro i z
      rw [hFe]
      rcases z with j | k
      · change (if j = 0 then u i else v i) ∈ _
        split_ifs
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (eq i k).2)
    have hx : ∀ i, x ∉ F i := by
      intro i h
      rw [hFe] at h
      rcases mem_insert.mp h with h | h
      · exact G.irrefl (h ▸ (hR i).1)
      · rcases mem_insert.mp h with h | h
        · exact G.irrefl (h ▸ (hR i).2.1)
        · exact (hR i).2.2.2.1 h
    refine embW G s t (phi s t x u v (fun i k => ((eq i k : R i) : V))) ?_ ?_ ?_
    · rintro (_ | ⟨i, z⟩) (_ | ⟨i', z'⟩) h
      · rfl
      · have h6 := hsupp i' z'
        rw [← h] at h6
        exact absurd h6 (hx i')
      · have h6 := hsupp i z
        rw [h] at h6
        exact absurd h6 (hx i)
      · have hi : i = i' := by
          by_contra hne
          have h5 := hsupp i' z'
          rw [← h] at h5
          exact Finset.disjoint_left.mp (hd i i' hne) (hsupp i z) h5
        subst hi
        rcases z with j | k <;> rcases z' with j' | k'
        · change (if j = 0 then u i else v i) = (if j' = 0 then u i else v i) at h
          by_cases hj : j = 0 <;> by_cases hj' : j' = 0
          · rw [hj, hj']
          · rw [if_pos hj, if_neg hj'] at h
            exact absurd h (hR i).2.2.1
          · rw [if_neg hj, if_pos hj'] at h
            exact absurd h.symm (hR i).2.2.1
          · rw [fin2 j hj, fin2 j' hj']
        · change (if j = 0 then u i else v i) = ((eq i k' : R i) : V) at h
          exfalso
          split_ifs at h
          · exact huR i (h ▸ (eq i k').2)
          · exact hvR i (h ▸ (eq i k').2)
        · change ((eq i k : R i) : V) = (if j' = 0 then u i else v i) at h
          exfalso
          split_ifs at h
          · exact huR i (h.symm ▸ (eq i k).2)
          · exact hvR i (h.symm ▸ (eq i k).2)
        · change ((eq i k : R i) : V) = ((eq i k' : R i) : V) at h
          rw [(eq i).injective (Subtype.ext h)]
    · intro i j
      change G.Adj (if j = 0 then u i else v i) x
      split_ifs
      · exact (hR i).1.symm
      · exact (hR i).2.1.symm
    · intro i j k
      change G.Adj (if j = 0 then u i else v i) ((eq i k : R i) : V)
      split_ifs
      · exact ((hR i).2.2.2.2 _ (eq i k).2).1
      · exact ((hR i).2.2.2.2 _ (eq i k).2).2
  · exact ⟨S, hS, fun u v R h hc => hm _ ⟨u, v, R, h, hc, rfl⟩⟩

/-- The covering property of the set S at x. -/
def Cov (t : ℕ) (x : V) (S : Finset V) : Prop :=
  ∀ u v, G.Adj x u → G.Adj x v → u ≠ v → u ∉ S → v ∉ S → ∀ R : Finset V, x ∉ R →
    (∀ y ∈ R, G.Adj u y ∧ G.Adj v y) → R.card = t → ∃ y ∈ R, y ∈ S

theorem cov (s t : ℕ) (hfree : (WG s t).Free G) (x : V) :
    ∃ S : Finset V, S.card ≤ (s-1)*(t+2) ∧ Cov G t x S := by
  obtain ⟨S, hS, h⟩ := cover G s t hfree x
  refine ⟨S, hS, ?_⟩
  intro u v hu hv huv huS hvS R hxR hR hc
  obtain ⟨y, hy, hyS⟩ := not_disjoint_iff.mp (h u v R ⟨hu, hv, huv, hxR, hR⟩ hc)
  rcases mem_insert.mp hy with h | h
  · exact absurd (h ▸ hyS) huS
  · rcases mem_insert.mp h with h | h
    · exact absurd (h ▸ hyS) hvS
    · exact ⟨y, h, hyS⟩

/-- Step (2): pairs avoiding S have small codegree. -/
theorem cov_cod (t k : ℕ) (x : V) (S : Finset V) (hS : S.card ≤ k) (hc : Cov G t x S)
    (u v : V) (hu : G.Adj x u) (hv : G.Adj x v) (huv : u ≠ v) (huS : u ∉ S) (hvS : v ∉ S) :
    cod G u v ≤ t + k := by
  by_contra hlt
  push Not at hlt
  unfold cod at hlt
  have h1 := le_card_sdiff (insert x S) (G.neighborFinset u ∩ G.neighborFinset v)
  have h2 := card_insert_le x S
  obtain ⟨R, hRs, hRc⟩ := Finset.exists_subset_card_eq
    (show t ≤ ((G.neighborFinset u ∩ G.neighborFinset v) \ insert x S).card by omega)
  have hmem : ∀ y ∈ R, (G.Adj u y ∧ G.Adj v y) ∧ y ∉ insert x S := by
    intro y hy
    have h3 := mem_sdiff.mp (hRs hy)
    have h4 := mem_inter.mp h3.1
    exact ⟨⟨(G.mem_neighborFinset _ _).mp h4.1, (G.mem_neighborFinset _ _).mp h4.2⟩, h3.2⟩
  obtain ⟨y, hy, hyS⟩ := hc u v hu hv huv huS hvS R
    (fun h => (hmem x h).2 (mem_insert_self _ _)) (fun y hy => (hmem y hy).1) hRc
  exact (hmem y hy).2 (mem_insert_of_mem hyS)

/-- Adjacency indicator. -/
noncomputable def a (u x : V) : ℝ := if G.Adj u x then 1 else 0
/-- Codegree as a real sum. -/
noncomputable def c (u v : V) : ℝ := ∑ x, a G u x * a G v x
/-- Degree as a real sum. -/
noncomputable def d (x : V) : ℝ := ∑ u, a G u x

theorem a_symm (u x : V) : a G u x = a G x u := by
  unfold a; simp [G.adj_comm]

theorem a_nonneg (u x : V) : 0 ≤ a G u x := by
  unfold a; split_ifs <;> norm_num

theorem a_le_one (u x : V) : a G u x ≤ 1 := by
  unfold a; split_ifs <;> norm_num

theorem a_sq (u x : V) : a G u x * a G u x = a G u x := by
  unfold a; split_ifs <;> norm_num

theorem c_eq_cod (u v : V) : c G u v = cod G u v := by
  unfold c cod a
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v)]
  have h1 : ∀ x ∈ univ.filter (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 1 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset] at this
    simp [this.1, this.2]
  have h2 : ∀ x ∈ univ.filter (fun x => ¬ x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 0 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset, not_and] at this
    by_cases h : G.Adj u x
    · simp [this h]
    · simp [h]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp only [sum_const, mul_one, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_one]
  congr 2
  ext x
  simp

theorem c_nonneg (u v : V) : 0 ≤ c G u v :=
  sum_nonneg (fun x _ => mul_nonneg (a_nonneg G u x) (a_nonneg G v x))

theorem d_nonneg (x : V) : 0 ≤ d G x := sum_nonneg (fun u _ => a_nonneg G u x)

theorem c_self (u : V) : c G u u = d G u := by
  unfold c d
  exact sum_congr rfl (fun x _ => by rw [a_sq, a_symm])

theorem d_eq_degree (x : V) : d G x = G.degree x := by
  rw [← c_self, c_eq_cod]; unfold cod; rw [inter_self, card_neighborFinset_eq_degree]

theorem card_nb (x : V) : ((G.neighborFinset x).card : ℝ) = d G x := by
  rw [d_eq_degree, card_neighborFinset_eq_degree]

theorem le_of_sq (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith

theorem d_le_card (x : V) : d G x ≤ Fintype.card V := by
  unfold d
  calc ∑ u, a G u x ≤ ∑ _u : V, (1:ℝ) := sum_le_sum (fun u _ => a_le_one G u x)
    _ = Fintype.card V := by simp

theorem d_eq' (x : V) : d G x = ∑ u, a G x u := by
  unfold d; exact sum_congr rfl (fun u _ => a_symm G u x)

/-- Double counting of codegrees. -/
theorem dc (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, c G u v = ∑ x, (∑ u ∈ A, a G u x) * (∑ v ∈ B, a G v x) := by
  unfold c
  have h : ∀ u ∈ A, ∑ v ∈ B, ∑ x, a G u x * a G v x = ∑ x, ∑ v ∈ B, a G u x * a G v x :=
    fun u _ => sum_comm
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_mul_sum]

theorem sum_d (X : Finset V) : ∑ u ∈ X, d G u = ∑ y, ∑ u ∈ X, a G u y := by
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [d_eq']

theorem dsq : ∑ x, (d G x)^2 = ∑ u, ∑ v, c G u v := by
  rw [dc G univ univ]
  exact sum_congr rfl (fun x _ => by rw [sq]; rfl)

theorem nb_eq (x : V) : G.neighborFinset x = univ.filter (fun u => G.Adj u x) := by
  ext u; simp [adj_comm]

theorem sum_d_le : ∑ x, d G x ≤ (Fintype.card V:ℝ)^2 := by
  calc ∑ x, d G x ≤ ∑ _x : V, (Fintype.card V:ℝ) := sum_le_sum (fun x _ => d_le_card G x)
    _ = (Fintype.card V:ℝ)^2 := by simp [sq]

/-- Distinct pairs of codegree above τ. -/
def Hv (τ : ℕ) (u v : V) : Prop := u ≠ v ∧ τ < cod G u v

theorem split (τ : ℕ) : ∑ x, (d G x)^2 ≤ ∑ x, d G x + (τ:ℝ) * (Fintype.card V:ℝ)^2 +
    ∑ u, ∑ v, (if Hv G τ u v then c G u v else 0) := by
  rw [dsq]
  have pt : ∀ u v : V, c G u v ≤ (if u = v then d G u else 0) + (τ:ℝ) +
      (if Hv G τ u v then c G u v else 0) := by
    intro u v
    have hτ : (0:ℝ) ≤ τ := Nat.cast_nonneg _
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, c_self, if_neg (fun h => h.1 rfl)]
      linarith
    · rw [if_neg huv]
      by_cases h : τ < cod G u v
      · rw [if_pos ⟨huv, h⟩]; linarith
      · rw [if_neg (fun h' => h h'.2), c_eq_cod]
        push Not at h
        have : (cod G u v : ℝ) ≤ τ := by exact_mod_cast h
        linarith
  calc ∑ u, ∑ v, c G u v ≤ ∑ u, ∑ v, ((if u = v then d G u else 0) + (τ:ℝ) +
        (if Hv G τ u v then c G u v else 0)) :=
        sum_le_sum (fun u _ => sum_le_sum (fun v _ => pt u v))
    _ = _ := by
      simp_rw [sum_add_distrib]
      congr 1
      congr 1
      · refine sum_congr rfl (fun u _ => ?_)
        rw [sum_ite_eq univ u (fun _ => d G u), if_pos (mem_univ _)]
      · simp only [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- Weighted pair sums, counted through the common neighbour. -/
theorem pw (Hp : V → V → Prop) (B : V → ℝ)
    (hB : ∀ x, (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
      (fun p => Hp p.1 p.2)).card : ℝ) ≤ B x) :
    ∑ u, ∑ v, (if Hp u v then c G u v else 0) ≤ ∑ x, B x := by
  have e : ∀ x, (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
      (fun p => Hp p.1 p.2)).card : ℝ) =
      ∑ u, ∑ v, (if Hp u v then a G u x * a G v x else 0) := by
    intro x
    rw [nb_eq, card_filter, sum_product]
    push_cast
    rw [sum_filter]
    refine sum_congr rfl (fun u _ => ?_)
    by_cases hu : G.Adj u x
    · rw [if_pos hu, sum_filter]
      refine sum_congr rfl (fun v _ => ?_)
      by_cases hv : G.Adj v x <;> by_cases hq : Hp u v <;> simp [a, hu, hv, hq]
    · rw [if_neg hu]
      symm
      apply sum_eq_zero
      intro v _
      simp [a, hu]
  have e2 : ∑ u, ∑ v, (if Hp u v then c G u v else 0) =
      ∑ x, ∑ u, ∑ v, (if Hp u v then a G u x * a G v x else 0) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases h : Hp u v
    · simp only [if_pos h]; rfl
    · simp [h]
  rw [e2]
  exact sum_le_sum (fun x _ => (e x).symm.le.trans (hB x))

/-- Pairs meeting a small set. -/
theorem pm (S N : Finset V) (Hp : V → V → Prop)
    (h : ∀ u ∈ N, ∀ v ∈ N, Hp u v → u ∈ S ∨ v ∈ S) :
    ((N ×ˢ N).filter (fun p => Hp p.1 p.2)).card ≤ 2 * S.card * N.card := by
  have hsub : (N ×ˢ N).filter (fun p => Hp p.1 p.2) ⊆ (S ×ˢ N) ∪ (N ×ˢ S) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp1
    rcases h p.1 h1 p.2 h2 hp2 with h3 | h3
    · exact mem_union_left _ (mem_product.mpr ⟨h3, h2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨h1, h3⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (S ×ˢ N) (N ×ˢ S)
  rw [card_product, card_product] at h2
  have e : S.card * N.card + N.card * S.card = 2 * S.card * N.card := by ring
  omega

/-- Step (2), counting form. -/
theorem hc_count (s t : ℕ) (hfree : (WG s t).Free G) (x : V) :
    (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
      (fun p => Hv G (t + (s-1)*(t+2)) p.1 p.2)).card : ℝ) ≤
      2 * (((s-1)*(t+2) : ℕ):ℝ) * d G x := by
  obtain ⟨S, hS, hc⟩ := cov G s t hfree x
  have h1 := pm S (G.neighborFinset x) (Hv G (t + (s-1)*(t+2))) (by
    intro u hu v hv huv
    by_contra hn
    push Not at hn
    have h5 := cov_cod G t _ x S hS hc u v ((G.mem_neighborFinset _ _).mp hu)
      ((G.mem_neighborFinset _ _).mp hv) huv.1 hn.1 hn.2
    have h6 : t + (s-1)*(t+2) < cod G u v := huv.2
    omega)
  have h2 : 2 * S.card * (G.neighborFinset x).card ≤ 2 * ((s-1)*(t+2)) * (G.neighborFinset x).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hS)
  rw [← card_nb]
  exact_mod_cast h1.trans h2

/-- Step (3): the second moment of the degrees. -/
theorem m3 (s t : ℕ) (hfree : (WG s t).Free G) :
    ∑ x, (d G x)^2 ≤ ((1 + t + 3*((s-1)*(t+2)) : ℕ):ℝ) * (Fintype.card V:ℝ)^2 := by
  have h1 := split G (t + (s-1)*(t+2))
  have h2 := pw G (Hv G (t + (s-1)*(t+2)))
    (fun x => 2 * (((s-1)*(t+2) : ℕ):ℝ) * d G x) (hc_count G s t hfree)
  rw [← mul_sum] at h2
  have h3 := sum_d_le G
  have hk : (0:ℝ) ≤ (((s-1)*(t+2) : ℕ):ℝ) := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
  push_cast at h1 h2 h4 ⊢
  linarith

/-- Step (4): the degree cap. -/
theorem cap (δ : ℝ) (h0 : 0 ≤ δ) :
    ∃ (G' : SimpleGraph V) (S : ℝ), G' ≤ G ∧ (∀ v, d G' v ≤ δ) ∧ 0 ≤ S ∧
      S * δ ≤ ∑ x, (d G x)^2 ∧ ∑ x, d G x ≤ ∑ x, d G' x + 2 * S := by
  obtain ⟨X, hX⟩ : ∃ X : Finset V, X = univ.filter (fun v => δ < d G v) := ⟨_, rfl⟩
  let G' : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ u ∉ X ∧ v ∉ X
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => G.irrefl h.1⟩ }
  have hS : ∑ u ∈ X, d G u = ∑ y, ∑ u ∈ X, a G u y := sum_d G X
  refine ⟨G', ∑ u ∈ X, d G u, fun u v h => h.1, ?_,
    sum_nonneg (fun u _ => d_nonneg G u), ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ X
    · have : d G' v = 0 := by
        unfold d
        apply sum_eq_zero
        intro u _
        unfold a
        rw [if_neg]
        exact fun h => h.2.2 hv
      rw [this]
      exact h0
    · have h1 : d G' v ≤ d G v := by
        unfold d
        apply sum_le_sum
        intro u _
        by_cases h : G'.Adj u v
        · unfold a
          rw [if_pos h, if_pos h.1]
        · have : a G' u v = 0 := by unfold a; rw [if_neg h]
          rw [this]
          exact a_nonneg G u v
      have h2 : ¬ δ < d G v := fun h => hv (by rw [hX]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
      linarith [not_lt.mp h2]
  · calc (∑ u ∈ X, d G u) * δ = ∑ u ∈ X, d G u * δ := by rw [sum_mul]
      _ ≤ ∑ u ∈ X, (d G u)^2 := sum_le_sum (fun u hu => by
          rw [hX] at hu
          have := (mem_filter.mp hu).2
          nlinarith [d_nonneg G u])
      _ ≤ ∑ u, (d G u)^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => sq_nonneg _)
  · have pt : ∀ u v : V, a G u v ≤ a G' u v + (if u ∈ X then a G u v else 0) +
        (if v ∈ X then a G u v else 0) := by
      intro u v
      have h1 := a_nonneg G u v
      have h2 := a_nonneg G' u v
      by_cases hu : u ∈ X
      · rw [if_pos hu]
        split_ifs <;> linarith
      · by_cases hv : v ∈ X
        · rw [if_pos hv, if_neg hu]
          linarith
        · rw [if_neg hu, if_neg hv]
          by_cases h : G.Adj u v
          · have h3 : G'.Adj u v := ⟨h, hu, hv⟩
            unfold a
            rw [if_pos h3, if_pos h]
            norm_num
          · have e : a G u v = 0 := by unfold a; rw [if_neg h]
            linarith
    have e0 : ∑ v, ∑ u, a G' u v = ∑ x, d G' x := rfl
    have e1 : ∑ v, ∑ u, (if u ∈ X then a G u v else 0) = ∑ u ∈ X, d G u := by
      rw [hS]
      refine sum_congr rfl (fun v _ => ?_)
      rw [← sum_filter]
      congr 1
      ext u
      simp
    have e2 : ∑ v, ∑ u, (if v ∈ X then a G u v else 0) = ∑ u ∈ X, d G u := by
      have h : ∀ v, ∑ u, (if v ∈ X then a G u v else 0) = if v ∈ X then d G v else 0 := by
        intro v
        split_ifs
        · rfl
        · simp
      simp_rw [h]
      rw [← sum_filter]
      congr 1
      ext u
      simp
    calc ∑ x, d G x = ∑ v, ∑ u, a G u v := rfl
      _ ≤ ∑ v, ∑ u, (a G' u v + (if u ∈ X then a G u v else 0) +
            (if v ∈ X then a G u v else 0)) :=
          sum_le_sum (fun v _ => sum_le_sum (fun u _ => pt u v))
      _ = ∑ x, d G' x + 2 * ∑ u ∈ X, d G u := by
          simp_rw [sum_add_distrib]
          rw [e0, e1, e2]
          ring

/-- Iterated averaging: a complete bipartite pattern between F and P. -/
theorem dense (j : ℕ) : ∀ (F P : Finset V) (θ δ : ℝ), 0 < θ → 0 < δ → (F.card:ℝ) ≤ δ →
    P.Nonempty → (∀ v ∈ P, θ + (j:ℝ) ≤ ((F.filter (fun b => G.Adj v b)).card : ℝ)) →
    ∃ H ⊆ F, H.card = j ∧ ∃ P' ⊆ P, (θ/δ)^j * (P.card:ℝ) ≤ (P'.card:ℝ) ∧
      ∀ b ∈ H, ∀ v ∈ P', G.Adj v b := by
  induction j with
  | zero =>
    intro F P θ δ _ _ _ _ _
    exact ⟨∅, empty_subset _, rfl, P, Subset.refl _, by simp, by simp⟩
  | succ j ih =>
    intro F P θ δ hθ hδ hF hP hdeg
    have hPpos : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
    have hr : 0 < θ/δ := div_pos hθ hδ
    have dcnt : ∑ v ∈ P, ((F.filter (fun b => G.Adj v b)).card:ℝ) =
        ∑ f ∈ F, ((P.filter (fun v => G.Adj v f)).card:ℝ) := by
      exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := P) (t := F) (fun v f => G.Adj v f)
    obtain ⟨f, hf, hfl⟩ : ∃ f ∈ F, θ/δ * (P.card:ℝ) ≤ ((P.filter (fun v => G.Adj v f)).card:ℝ) := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ f ∈ F, ((P.filter (fun v => G.Adj v f)).card:ℝ) ≤
          ∑ _f ∈ F, θ/δ * (P.card:ℝ) := sum_le_sum (fun f hf => (hcon f hf).le)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ _v ∈ P, (θ + ((j+1:ℕ):ℝ)) ≤ ∑ v ∈ P, ((F.filter (fun b => G.Adj v b)).card:ℝ) :=
        sum_le_sum hdeg
      rw [sum_const, nsmul_eq_mul] at h2
      have h3 : (F.card:ℝ) * (θ/δ * P.card) ≤ δ * (θ/δ * P.card) :=
        mul_le_mul_of_nonneg_right hF (by positivity)
      have h4 : δ * (θ/δ * P.card) = θ * P.card := by field_simp
      have h5 : 0 < (P.card:ℝ) * ((j:ℝ)+1) := by positivity
      push_cast at h2
      rw [dcnt] at h2
      linarith
    have hP1 : (P.filter (fun v => G.Adj v f)).Nonempty := by
      rw [← card_pos]
      have : (0:ℝ) < ((P.filter (fun v => G.Adj v f)).card:ℝ) :=
        lt_of_lt_of_le (by positivity) hfl
      exact_mod_cast this
    have hF1 : ((F.erase f).card:ℝ) ≤ δ :=
      le_trans (by exact_mod_cast card_le_card (erase_subset f F)) hF
    obtain ⟨H1, hH1, hH1c, P', hP', hP'c, hadj⟩ := ih (F.erase f)
      (P.filter (fun v => G.Adj v f)) θ δ hθ hδ hF1 hP1 (by
      intro v hv
      have hvP := (mem_filter.mp hv).1
      have h1 := hdeg v hvP
      have h2 : (F.filter (fun b => G.Adj v b)) ⊆
          insert f ((F.erase f).filter (fun b => G.Adj v b)) := by
        intro b hb
        obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
        by_cases hbf : b = f
        · rw [hbf]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hbf, hb1⟩, hb2⟩)
      have h3 := (card_le_card h2).trans (card_insert_le _ _)
      have h4 : ((F.filter (fun b => G.Adj v b)).card:ℝ) ≤
          (((F.erase f).filter (fun b => G.Adj v b)).card:ℝ) + 1 := by exact_mod_cast h3
      push_cast at h1
      linarith)
    have hfH : f ∉ H1 := fun h => (mem_erase.mp (hH1 h)).1 rfl
    refine ⟨insert f H1, ?_, ?_, P', hP'.trans (filter_subset _ _), ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with hb | hb
      · rw [hb]; exact hf
      · exact (mem_erase.mp (hH1 hb)).2
    · rw [card_insert_of_notMem hfH, hH1c]
    · calc (θ/δ)^(j+1) * (P.card:ℝ) = (θ/δ)^j * (θ/δ * P.card) := by ring
        _ ≤ (θ/δ)^j * ((P.filter (fun v => G.Adj v f)).card:ℝ) :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
        _ ≤ _ := hP'c
    · intro b hb v hv
      rcases mem_insert.mp hb with hb | hb
      · rw [hb]; exact (mem_filter.mp (hP' hv)).2
      · exact hadj b hb v hv

/-- The map of W into a complete bipartite pattern. -/
def psi {α β : Type} (f g : Option (α × (Fin 2 ⊕ β)) → V) : Option (α × (Fin 2 ⊕ β)) → V
  | none => g none
  | some (i, Sum.inl j) => f (some (i, Sum.inl j))
  | some (i, Sum.inr k) => g (some (i, Sum.inr k))

theorem kemb (s t : ℕ) (H P' : Finset V)
    (hH : Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t))) ≤ H.card)
    (hP : Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t))) ≤ P'.card)
    (hadj : ∀ b ∈ H, ∀ v ∈ P', G.Adj v b) : WG s t ⊑ G := by
  obtain ⟨e1⟩ : Nonempty (Option (Fin s × (Fin 2 ⊕ Fin t)) ↪ H) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hH)
  obtain ⟨e2⟩ : Nonempty (Option (Fin s × (Fin 2 ⊕ Fin t)) ↪ P') :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hP)
  have hA : ∀ w w', G.Adj (e2 w : V) (e1 w' : V) := fun w w' => hadj _ (e1 w').2 _ (e2 w).2
  have hdis : ∀ w w', (e2 w : V) ≠ (e1 w' : V) := fun w w' => (hA w w').ne
  refine embW G s t (psi (fun w => (e2 w : V)) (fun w => (e1 w : V))) ?_ ?_ ?_
  · rintro (_ | ⟨i, j | k⟩) (_ | ⟨i', j' | k'⟩) h
    · rfl
    · exact absurd h.symm (hdis (some (i', Sum.inl j')) none)
    · exact e1.injective (Subtype.ext h)
    · exact absurd h (hdis (some (i, Sum.inl j)) none)
    · exact e2.injective (Subtype.ext h)
    · exact absurd h (hdis (some (i, Sum.inl j)) (some (i', Sum.inr k')))
    · exact e1.injective (Subtype.ext h)
    · exact absurd h.symm (hdis (some (i', Sum.inl j')) (some (i, Sum.inr k)))
    · exact e1.injective (Subtype.ext h)
  · intro i j
    exact hA _ _
  · intro i j k
    exact hA _ _

/-- Step (5): every vertex has boundedly many partners of very large codegree. -/
theorem qdeg (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ v, d G v ≤ δ)
    (hθ : 2 * (Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t))) : ℝ) ≤ θ) (hθ0 : 0 < θ) (u : V) :
    ((univ.filter (fun v => θ ≤ (cod G u v : ℝ))).card : ℝ) ≤
      (Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t))) : ℝ) *
        (2*δ/θ)^(Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t)))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t))) := ⟨_, rfl⟩
  rw [← hh] at hcon hθ
  obtain ⟨P, hPe⟩ : ∃ P : Finset V, P = univ.filter (fun v => θ ≤ (cod G u v : ℝ)) := ⟨_, rfl⟩
  rw [← hPe] at hcon
  have hPne : P.Nonempty := by
    rw [← card_pos]
    have : (0:ℝ) < (P.card:ℝ) := lt_of_le_of_lt (by positivity) hcon
    exact_mod_cast this
  have hF : ((G.neighborFinset u).card : ℝ) ≤ δ := by rw [card_nb]; exact hδ u
  obtain ⟨H, _, hHc, P', _, hP'c, hadj⟩ := dense G h (G.neighborFinset u) P (θ/2) δ (by linarith)
    hδ0 hF hPne (by
      intro v hv
      rw [hPe] at hv
      have h1 := (mem_filter.mp hv).2
      have e : (G.neighborFinset u).filter (fun b => G.Adj v b) =
          G.neighborFinset u ∩ G.neighborFinset v := by
        ext b
        simp [mem_inter, mem_filter, mem_neighborFinset]
      rw [e]
      unfold cod at h1
      linarith)
  apply hfree
  refine kemb G s t H P' (by rw [hHc, hh]) ?_ hadj
  rw [← hh]
  have e1 : (θ/2/δ) * (2*δ/θ) = 1 := by field_simp
  have h2 : (θ/2/δ)^h * ((h:ℝ) * (2*δ/θ)^h) = h := by
    rw [mul_left_comm, ← mul_pow, e1, one_pow, mul_one]
  have h3 : (θ/2/δ)^h * ((h:ℝ) * (2*δ/θ)^h) ≤ (θ/2/δ)^h * (P.card:ℝ) :=
    mul_le_mul_of_nonneg_left hcon.le (by positivity)
  have h4 : (h:ℝ) ≤ (P'.card:ℝ) := by linarith
  exact_mod_cast h4

/-- The size of the covering sets. -/
def kk (s t : ℕ) : ℕ := (s-1)*(t+2)
/-- The number of vertices of W. -/
def hh (s t : ℕ) : ℕ := Fintype.card (Option (Fin s × (Fin 2 ⊕ Fin t)))
/-- The bound on the number of Q-partners. -/
noncomputable def MM (s t : ℕ) (δ θ : ℝ) : ℝ := (hh s t : ℝ) * (2*δ/θ)^(hh s t)
/-- Pairs of very large codegree. -/
def Qp (θ : ℝ) (u v : V) : Prop := θ ≤ (cod G u v : ℝ) ∧ u ≠ v
/-- Pairs meeting S. -/
def Ms (S : Finset V) (u v : V) : Prop := u ∈ S ∨ v ∈ S

theorem cov' (s t : ℕ) (hfree : (WG s t).Free G) (x : V) :
    ∃ S : Finset V, S.card ≤ kk s t ∧ Cov G t x S := cov G s t hfree x

theorem qdeg' (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ v, d G v ≤ δ) (hθ : 2 * (hh s t : ℝ) ≤ θ) (hθ0 : 0 < θ) (u : V) :
    ((univ.filter (fun v => θ ≤ (cod G u v : ℝ))).card : ℝ) ≤ MM s t δ θ :=
  qdeg G s t hfree δ θ hδ0 hδ hθ hθ0 u

/-- Step (6), local form: Q-pairs inside a neighbourhood. -/
theorem q_count (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ v, d G v ≤ δ) (hθ : 2 * (hh s t : ℝ) ≤ θ) (hθ0 : 0 < θ)
    (hθk : ((t + kk s t : ℕ):ℝ) < θ) (x : V) :
    (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Qp G θ p.1 p.2)).card : ℝ) ≤
      2 * (kk s t : ℝ) * MM s t δ θ := by
  obtain ⟨S, hS, hc⟩ := cov' G s t hfree x
  have hM0 : 0 ≤ MM s t δ θ := by unfold MM; positivity
  have b1 : ∀ T : V → Finset (V × V), (∀ u, ((T u).card:ℝ) ≤ MM s t δ θ) →
      ((S.biUnion T).card : ℝ) ≤ (kk s t : ℝ) * MM s t δ θ := by
    intro T hT
    calc ((S.biUnion T).card:ℝ) ≤ ∑ u ∈ S, ((T u).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _u ∈ S, MM s t δ θ := sum_le_sum (fun u _ => hT u)
      _ = S.card * MM s t δ θ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (kk s t : ℝ) * MM s t δ θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hM0
  have sub : (G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Qp G θ p.1 p.2) ⊆
      S.biUnion (fun u => (univ.filter (fun v => θ ≤ (cod G u v : ℝ))).image (fun v => (u, v))) ∪
      S.biUnion (fun v => (univ.filter (fun u => θ ≤ (cod G v u : ℝ))).image (fun u => (u, v))) := by
    intro p hp
    obtain ⟨hp1, hq⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp1
    by_cases hS1 : p.1 ∈ S
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p.1, hS1,
        mem_image.mpr ⟨p.2, mem_filter.mpr ⟨mem_univ _, hq.1⟩, rfl⟩⟩)
    · by_cases hS2 : p.2 ∈ S
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p.2, hS2,
          mem_image.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, by rw [cod_comm]; exact hq.1⟩, rfl⟩⟩)
      · exfalso
        have h3 := cov_cod G t _ x S hS hc p.1 p.2 ((G.mem_neighborFinset _ _).mp h1)
          ((G.mem_neighborFinset _ _).mp h2) hq.2 hS1 hS2
        have h4 : (cod G p.1 p.2 : ℝ) ≤ ((t + kk s t : ℕ):ℝ) := by exact_mod_cast h3
        have h5 := hq.1
        linarith
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h3 : (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Qp G θ p.1 p.2)).card : ℝ) ≤
      ((S.biUnion (fun u => (univ.filter (fun v => θ ≤ (cod G u v : ℝ))).image
        (fun v => (u, v)))).card : ℝ) +
      ((S.biUnion (fun v => (univ.filter (fun u => θ ≤ (cod G v u : ℝ))).image
        (fun u => (u, v)))).card : ℝ) := by exact_mod_cast h1
  have h4 := b1 (fun u => (univ.filter (fun v => θ ≤ (cod G u v : ℝ))).image (fun v => (u, v)))
    (fun u => le_trans (by exact_mod_cast card_image_le)
      (qdeg' G s t hfree δ θ hδ0 hδ hθ hθ0 u))
  have h5 := b1 (fun v => (univ.filter (fun u => θ ≤ (cod G v u : ℝ))).image (fun u => (u, v)))
    (fun u => le_trans (by exact_mod_cast card_image_le)
      (qdeg' G s t hfree δ θ hδ0 hδ hθ hθ0 u))
  linarith

/-- Step (6): few exceptional vertices. -/
theorem exc (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ v, d G v ≤ δ) (hθ : 2 * (hh s t : ℝ) ≤ θ) (hθ0 : 0 < θ)
    (hθk : ((t + kk s t : ℕ):ℝ) < θ) :
    θ * ((univ.filter (fun x => ∃ y, Qp G θ x y)).card : ℝ) ≤
      (Fintype.card V : ℝ) * (2 * (kk s t : ℝ) * MM s t δ θ) := by
  have h1 : ((univ.filter (fun x => ∃ y, Qp G θ x y)).card : ℝ) ≤
      ∑ u, ∑ v, (if Qp G θ u v then (1:ℝ) else 0) := by
    calc ((univ.filter (fun x => ∃ y, Qp G θ x y)).card : ℝ)
        = ∑ _u ∈ univ.filter (fun x => ∃ y, Qp G θ x y), (1:ℝ) := by simp
      _ ≤ ∑ u ∈ univ.filter (fun x => ∃ y, Qp G θ x y),
            ∑ v, (if Qp G θ u v then (1:ℝ) else 0) := by
          refine sum_le_sum (fun u hu => ?_)
          obtain ⟨y, hy⟩ := (mem_filter.mp hu).2
          calc (1:ℝ) = (if Qp G θ u y then (1:ℝ) else 0) := by rw [if_pos hy]
            _ ≤ _ := Finset.single_le_sum (f := fun v => if Qp G θ u v then (1:ℝ) else 0)
                (fun v _ => by split_ifs <;> norm_num) (mem_univ y)
      _ ≤ ∑ u, ∑ v, (if Qp G θ u v then (1:ℝ) else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun u _ _ => sum_nonneg (fun v _ => by split_ifs <;> norm_num))
  have h2 : θ * ∑ u, ∑ v, (if Qp G θ u v then (1:ℝ) else 0) ≤
      ∑ u, ∑ v, (if Qp G θ u v then c G u v else 0) := by
    rw [mul_sum]
    refine sum_le_sum (fun u _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun v _ => ?_)
    by_cases h : Qp G θ u v
    · rw [if_pos h, if_pos h, c_eq_cod, mul_one]; exact h.1
    · rw [if_neg h, if_neg h, mul_zero]
  have h3 := pw G (Qp G θ) (fun _ => 2 * (kk s t : ℝ) * MM s t δ θ)
    (q_count G s t hfree δ θ hδ0 hδ hθ hθ0 hθk)
  rw [sum_const, card_univ, nsmul_eq_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hθ0.le
  linarith

/-- Step (7), exceptional vertices. -/
theorem v_count_all (t : ℕ) (δ : ℝ) (hδ : ∀ v, d G v ≤ δ) (x : V) :
    (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Hv G t p.1 p.2)).card : ℝ) ≤
      δ^2 := by
  have h1 : ((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Hv G t p.1 p.2)).card ≤
      (G.neighborFinset x).card * (G.neighborFinset x).card :=
    (card_filter_le _ _).trans (card_product _ _).le
  have h2 : (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
      (fun p => Hv G t p.1 p.2)).card : ℝ) ≤ d G x * d G x := by
    rw [← card_nb]
    exact_mod_cast h1
  nlinarith [hδ x, d_nonneg G x]

/-- Step (7), non-exceptional vertices. -/
theorem v_count_good (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ : ∀ v, d G v ≤ δ)
    (x : V) (hx : ∀ y, ¬ Qp G θ x y) :
    (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Hv G t p.1 p.2)).card : ℝ) ≤
      2 * (kk s t : ℝ) * δ + (kk s t : ℝ) * θ^2 := by
  obtain ⟨S, hS, hc⟩ := cov' G s t hfree x
  have sub : (G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Hv G t p.1 p.2) ⊆
      ((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Ms S p.1 p.2)) ∪
      (S.erase x).biUnion (fun y => (G.neighborFinset x ∩ G.neighborFinset y) ×ˢ
        (G.neighborFinset x ∩ G.neighborFinset y)) := by
    intro p hp
    obtain ⟨hp1, hq⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp1
    by_cases hS1 : p.1 ∈ S ∨ p.2 ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hp1, hS1⟩)
    · push Not at hS1
      apply mem_union_right
      have hq2 : t < cod G p.1 p.2 := hq.2
      unfold cod at hq2
      have h3 := Finset.pred_card_le_card_erase
        (s := G.neighborFinset p.1 ∩ G.neighborFinset p.2) (a := x)
      obtain ⟨R, hRs, hRc⟩ := Finset.exists_subset_card_eq
        (show t ≤ ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).erase x).card by omega)
      have hmem : ∀ y ∈ R, y ≠ x ∧ G.Adj p.1 y ∧ G.Adj p.2 y := by
        intro y hy
        have h4 := mem_erase.mp (hRs hy)
        have h5 := mem_inter.mp h4.2
        exact ⟨h4.1, (G.mem_neighborFinset _ _).mp h5.1, (G.mem_neighborFinset _ _).mp h5.2⟩
      obtain ⟨y, hy, hyS⟩ := hc p.1 p.2 ((G.mem_neighborFinset _ _).mp h1)
        ((G.mem_neighborFinset _ _).mp h2) hq.1 hS1.1 hS1.2 R (fun h => (hmem x h).1 rfl)
        (fun y hy => (hmem y hy).2) hRc
      obtain ⟨hyx, ha1, ha2⟩ := hmem y hy
      refine mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, hyS⟩,
        mem_product.mpr ⟨mem_inter.mpr ⟨h1, ?_⟩, mem_inter.mpr ⟨h2, ?_⟩⟩⟩
      · exact (G.mem_neighborFinset _ _).mpr ha1.symm
      · exact (G.mem_neighborFinset _ _).mpr ha2.symm
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := pm S (G.neighborFinset x) (Ms S) (fun u _ v _ h => h)
  have h3 : (((S.erase x).biUnion (fun y => (G.neighborFinset x ∩ G.neighborFinset y) ×ˢ
        (G.neighborFinset x ∩ G.neighborFinset y))).card : ℝ) ≤ (kk s t : ℝ) * θ^2 := by
    calc (((S.erase x).biUnion (fun y => (G.neighborFinset x ∩ G.neighborFinset y) ×ˢ
        (G.neighborFinset x ∩ G.neighborFinset y))).card : ℝ)
        ≤ ∑ y ∈ S.erase x, (((G.neighborFinset x ∩ G.neighborFinset y) ×ˢ
          (G.neighborFinset x ∩ G.neighborFinset y)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _y ∈ S.erase x, θ^2 := sum_le_sum (fun y hy => by
          rw [card_product]
          push_cast
          have h4 : ¬ θ ≤ (cod G x y : ℝ) := fun h => hx y ⟨h, (mem_erase.mp hy).1.symm⟩
          push Not at h4
          unfold cod at h4
          have h5 : (0:ℝ) ≤ ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) :=
            Nat.cast_nonneg _
          nlinarith)
      _ = ((S.erase x).card : ℝ) * θ^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (kk s t : ℝ) * θ^2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card (erase_subset x S)).trans hS) (sq_nonneg θ)
  have h4 : (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Ms S p.1 p.2)).card : ℝ) ≤
      2 * (kk s t : ℝ) * δ := by
    have e0 : (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
        (fun p => Ms S p.1 p.2)).card : ℝ) ≤ 2 * (S.card : ℝ) * ((G.neighborFinset x).card : ℝ) := by
      exact_mod_cast h2
    rw [card_nb] at e0
    have e1 : (S.card:ℝ) ≤ (kk s t : ℝ) := by exact_mod_cast hS
    have e2 := mul_le_mul e1 (hδ x) (d_nonneg G x) (Nat.cast_nonneg _)
    linarith
  have h5 : (((G.neighborFinset x ×ˢ G.neighborFinset x).filter
      (fun p => Hv G t p.1 p.2)).card : ℝ) ≤
      (((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p => Ms S p.1 p.2)).card : ℝ) +
      (((S.erase x).biUnion (fun y => (G.neighborFinset x ∩ G.neighborFinset y) ×ˢ
        (G.neighborFinset x ∩ G.neighborFinset y))).card : ℝ) := by exact_mod_cast h1
  linarith

/-- Step (8): the master inequality for the capped graph. -/
theorem master (s t : ℕ) (hfree : (WG s t).Free G) (δ θ : ℝ) (hδ0 : 0 < δ)
    (hδ : ∀ v, d G v ≤ δ) (hθ : 2 * (hh s t : ℝ) ≤ θ) (hθ0 : 0 < θ)
    (hθk : ((t + kk s t : ℕ):ℝ) < θ) :
    ∃ E : ℝ, 0 ≤ E ∧ θ * E ≤ (Fintype.card V : ℝ) * (2 * (kk s t : ℝ) * MM s t δ θ) ∧
      ∑ x, (d G x)^2 ≤ (Fintype.card V : ℝ) * δ + (t:ℝ) * (Fintype.card V : ℝ)^2 + E * δ^2 +
        (Fintype.card V : ℝ) * (2 * (kk s t : ℝ) * δ + (kk s t : ℝ) * θ^2) := by
  refine ⟨((univ.filter (fun x => ∃ y, Qp G θ x y)).card : ℝ), Nat.cast_nonneg _,
    exc G s t hfree δ θ hδ0 hδ hθ hθ0 hθk, ?_⟩
  have h1 := split G t
  have h2 := pw G (Hv G t) (fun x => (if (∃ y, Qp G θ x y) then δ^2 else 0) +
      (2 * (kk s t : ℝ) * δ + (kk s t : ℝ) * θ^2)) (by
    intro x
    have hk0 : 0 ≤ 2 * (kk s t:ℝ) * δ + (kk s t:ℝ) * θ^2 := by positivity
    by_cases hx : ∃ y, Qp G θ x y
    · rw [if_pos hx]
      have := v_count_all G t δ hδ x
      linarith
    · rw [if_neg hx, zero_add]
      push Not at hx
      exact v_count_good G s t hfree δ θ hδ x hx)
  have e : ((univ.filter (fun x => ∃ y, Qp G θ x y)).card : ℝ) * δ^2 =
      ∑ x, (if (∃ y, Qp G θ x y) then δ^2 else 0) := by
    rw [card_filter]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  rw [sum_add_distrib, ← e, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : ∑ x, d G x ≤ (Fintype.card V : ℝ) * δ := by
    calc ∑ x, d G x ≤ ∑ _x : V, δ := sum_le_sum (fun x _ => hδ x)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem arithS (S Λ r n C1 e0 : ℝ) (hr : 0 < r) (hr2 : r^2 = n) (hΛ : Λ * e0 = 4*C1)
    (he0 : 0 < e0) (hC1 : 0 < C1) (h : S * (Λ * r) ≤ C1 * n^2) : S ≤ e0/4 * (n * r) := by
  have h1 : (S*Λ)*r ≤ (C1*n*r)*r := by
    calc (S*Λ)*r = S*(Λ*r) := by ring
      _ ≤ C1*n^2 := h
      _ = (C1*n*r)*r := by rw [← hr2]; ring
  have h2 : S*Λ ≤ C1*n*r := le_of_mul_le_mul_right h1 hr
  have h3 : (S*4)*C1 ≤ (n*r*e0)*C1 := by
    calc (S*4)*C1 = S*(Λ*e0) := by rw [hΛ]; ring
      _ = (S*Λ)*e0 := by ring
      _ ≤ (C1*n*r)*e0 := mul_le_mul_of_nonneg_right h2 he0.le
      _ = (n*r*e0)*C1 := by ring
  have h4 := le_of_mul_le_mul_right h3 hC1
  linarith

theorem arithE (E η r n Λ k M0 C3 : ℝ) (hη : 0 < η) (hr : 0 < r) (hr2 : r^2 = n)
    (hC3 : C3 * η = 2*k*M0*Λ^2) (hE : (η*r)*E ≤ n*(2*k*M0)) :
    E*(Λ*r)^2 ≤ C3 * (n*r) := by
  have h1 := mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ Λ^2*r^2)
  have e : (η*r)*(C3*(n*r)) = n*(2*k*M0)*(Λ^2*r^2) := by
    calc (η*r)*(C3*(n*r)) = (C3*η)*n*r^2 := by ring
      _ = 2*k*M0*Λ^2*n*r^2 := by rw [hC3]
      _ = n*(2*k*M0)*(Λ^2*r^2) := by ring
  have h2 : (η*r)*(E*(Λ*r)^2) ≤ (η*r)*(C3*(n*r)) := by
    rw [e]
    calc (η*r)*(E*(Λ*r)^2) = (η*r)*E*(Λ^2*r^2) := by ring
      _ ≤ _ := h1
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem arithD (D n r t k η Λ EE C3 e0 σ : ℝ) (hcs : D^2 ≤ n * σ)
    (hσ : σ ≤ n*(Λ*r) + t*n^2 + EE + n*(2*k*(Λ*r) + k*(η*r)^2))
    (hEE : EE ≤ C3*(n*r)) (hkη : k*η^2 ≤ e0/2) (ht : 1 ≤ t) (he0 : 0 < e0)
    (hr : 0 < r) (hr2 : r^2 = n) (hbig : 2*(Λ + C3 + 2*k*Λ) ≤ r * e0) :
    D^2 ≤ (1+e0/2)^2 * t * n^3 := by
  have n0 : 0 < n := by rw [← hr2]; positivity
  have s1 : σ ≤ t*n^2 + (k*η^2)*n^2 + (Λ + C3 + 2*k*Λ)*(n*r) := by
    have e : (η*r)^2 = η^2*n := by rw [mul_pow, hr2]
    rw [e] at hσ
    linarith
  have s2 : (k*η^2)*n^2 ≤ (e0/2)*n^2 := mul_le_mul_of_nonneg_right hkη (sq_nonneg n)
  have s3 : (Λ + C3 + 2*k*Λ)*(n*r) ≤ (e0/2*r)*(n*r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have s4 : (e0/2*r)*(n*r) = e0/2*n^2 := by rw [← hr2]; ring
  have s5 : σ ≤ (t + e0)*n^2 := by linarith
  have s6 : n*σ ≤ n*((t+e0)*n^2) := mul_le_mul_of_nonneg_left s5 n0.le
  have s7 : (t + e0) ≤ (1+e0/2)^2*t := by
    nlinarith [mul_nonneg he0.le (sub_nonneg.mpr ht), mul_nonneg (sq_nonneg e0) (by linarith : (0:ℝ) ≤ t)]
  calc D^2 ≤ n*σ := hcs
    _ ≤ n*((t+e0)*n^2) := s6
    _ = (t+e0)*n^3 := by ring
    _ ≤ (1+e0/2)^2*t*n^3 := mul_le_mul_of_nonneg_right s7 (by positivity)

set_option maxHeartbeats 1000000 in
theorem final (s t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n (WG s t) : ℝ) ≤
      (1+ε)*(Real.sqrt (t:ℝ)/2)*(n:ℝ)^(3/2:ℝ) := by
  have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  obtain ⟨e0, he0, he01, he0ε⟩ : ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 ∧ e0 ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨k, hke⟩ : ∃ k : ℝ, k = (kk s t : ℝ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hke]; exact Nat.cast_nonneg _
  obtain ⟨C1, hC1e⟩ : ∃ C1 : ℝ, C1 = ((1 + t + 3*((s-1)*(t+2)) : ℕ):ℝ) := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by
    rw [hC1e]
    exact_mod_cast (by omega : 0 < 1 + t + 3*((s-1)*(t+2)))
  obtain ⟨Λ, hΛ0, hΛe⟩ : ∃ Λ : ℝ, 0 < Λ ∧ Λ * e0 = 4*C1 :=
    ⟨4*C1/e0, by positivity, div_mul_cancel₀ _ he0.ne'⟩
  obtain ⟨η, hη0, hηe⟩ : ∃ η : ℝ, 0 < η ∧ η * (2*(k+1)) = e0 :=
    ⟨e0/(2*(k+1)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have h2η : 2*η ≤ e0 := by nlinarith [mul_nonneg hη0.le hk0]
  have hkη : k*η^2 ≤ e0/2 := by
    nlinarith [mul_nonneg (mul_nonneg hη0.le hk0) (by linarith : (0:ℝ) ≤ 1 - η)]
  obtain ⟨M0, hM0e⟩ : ∃ M0 : ℝ, M0 = (hh s t : ℝ) * (2*Λ/η)^(hh s t) := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 * η = 2*k*M0*Λ^2 :=
    ⟨2*k*M0*Λ^2/η, div_mul_cancel₀ _ hη0.ne'⟩
  obtain ⟨A1, hA1e⟩ : ∃ A1 : ℝ, A1 = (2*(hh s t : ℝ) + ((t + kk s t : ℕ):ℝ) + 1)/η := ⟨_, rfl⟩
  obtain ⟨A2, hA2e⟩ : ∃ A2 : ℝ, A2 = 2*(Λ + C3 + 2*k*Λ)/e0 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈A1^2⌉₊,
    eventually_ge_atTop ⌈A2^2⌉₊] with n hn1 hnA1 hnA2
  have npos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hA1 : A1^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnA1)
  have hA2 : A2^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnA2)
  obtain ⟨r, hre⟩ : ∃ r : ℝ, r = Real.sqrt n := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hre]; exact Real.sqrt_pos.mpr npos
  have hr2 : r^2 = (n:ℝ) := by rw [hre]; exact Real.sq_sqrt npos.le
  have hA1r : A1 ≤ r := le_of_sq _ _ hr0.le (by rw [hr2]; exact hA1)
  have hA2r : A2 ≤ r := le_of_sq _ _ hr0.le (by rw [hr2]; exact hA2)
  rw [hA1e, div_le_iff₀ hη0] at hA1r
  rw [hA2e, div_le_iff₀ he0] at hA2r
  have hh0 : (0:ℝ) ≤ (hh s t : ℝ) := Nat.cast_nonneg _
  have htk0 : (0:ℝ) ≤ ((t + kk s t : ℕ):ℝ) := Nat.cast_nonneg _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n:ℝ)^(3/2:ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Real.rpow_nonneg npos.le _
  have hN2 : N^2 = (n:ℝ)^3 := by
    rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul npos.le,
      show (3/2:ℝ) * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, sb = Real.sqrt (t:ℝ) := ⟨_, rfl⟩
  have hsb0 : 0 ≤ sb := by rw [hsb]; exact Real.sqrt_nonneg _
  have hsb2 : sb^2 = (t:ℝ) := by rw [hsb]; exact Real.sq_sqrt (by linarith)
  have hsb1 : 1 ≤ sb := le_of_sq _ _ hsb0 (by rw [hsb2, one_pow]; exact ht1)
  have hnr : (n:ℝ)*r ≤ N := le_of_sq _ _ hN0 (by
    rw [hN2, mul_pow, hr2]
    exact le_of_eq (by ring))
  rw [← hN, ← hsb]
  have key : ∀ G : SimpleGraph (Fin n), (WG s t).Free G → (∑ x, d G x) ≤ (1+ε) * sb * N := by
    intro G hfree
    have cardn : (Fintype.card (Fin n) : ℝ) = n := by simp
    have hm3 := m3 G s t hfree
    rw [cardn, ← hC1e] at hm3
    obtain ⟨G', S, hle, hdeg, hS0, hSδ, hDD⟩ := cap G (Λ * r) (by positivity)
    have hfree' : (WG s t).Free G' := fun hc => hfree (hc.trans (IsContained.of_le hle))
    obtain ⟨E, hE0, hE, hσ⟩ := master G' s t hfree' (Λ * r) (η * r) (by positivity) hdeg
      (by linarith) (by positivity) (by linarith)
    have e : 2*(Λ*r)/(η*r) = 2*Λ/η := by
      rw [← mul_assoc, mul_div_mul_right _ _ hr0.ne']
    have hMM : MM s t (Λ*r) (η*r) = M0 := by
      unfold MM
      rw [e, hM0e]
    rw [cardn, hMM, ← hke] at hE
    rw [cardn, ← hke] at hσ
    have hS : S ≤ e0/4 * ((n:ℝ) * r) :=
      arithS S Λ r n C1 e0 hr0 hr2 hΛe he0 hC1 (hSδ.trans hm3)
    have hEE := arithE E η r n Λ k M0 C3 hη0 hr0 hr2 hC3 hE
    have cs : (∑ x, d G' x)^2 ≤ (n:ℝ) * ∑ x, (d G' x)^2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun x => d G' x)
      rwa [card_univ, cardn] at this
    have hD2 := arithD (∑ x, d G' x) n r t k η Λ (E*(Λ*r)^2) C3 e0 _ cs hσ hEE hkη ht1 he0
      hr0 hr2 hA2r
    have hD' : (∑ x, d G' x) ≤ (1 + e0/2) * sb * N := by
      apply le_of_sq _ _ (by positivity)
      rw [mul_pow, mul_pow, hsb2, hN2]
      exact hD2
    have f1 : e0/2*((n:ℝ)*r) ≤ e0/2*N := mul_le_mul_of_nonneg_left hnr (by positivity)
    have f2 : N ≤ sb*N := le_mul_of_one_le_left hN0 hsb1
    have f2' : e0/2*N ≤ e0/2*(sb*N) := mul_le_mul_of_nonneg_left f2 (by positivity)
    have f3 : e0*(sb*N) ≤ ε*(sb*N) := mul_le_mul_of_nonneg_right he0ε (by positivity)
    linarith
  have hnn : (0:ℝ) ≤ (1+ε)*(sb/2)*N := by positivity
  have main := (extremalNumber_le_iff_of_nonneg (V := Fin n) (WG s t) hnn).mpr (by
    intro G _ hG
    have h1 := key G hG
    have h2 : (∑ x, d G x) = 2 * (G.edgeFinset.card : ℝ) := by
      have h3 := G.sum_degrees_eq_twice_card_edges
      have h4 : ∑ x, d G x = ((∑ x, G.degree x : ℕ) : ℝ) := by
        push_cast
        refine sum_congr rfl (fun x _ => ?_)
        rw [d_eq_degree]
        congr!
      rw [h4, h3]
      push_cast
      rfl
    linarith)
  simpa using main

end E713W

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  fun s t _ ht ε hε => E713W.final s t ht ε hε
