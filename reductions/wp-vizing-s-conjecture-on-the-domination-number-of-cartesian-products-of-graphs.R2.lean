import OMAStatements.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

/-!
Complete each factor to an edge-maximal graph with the same domination number.
Monotonicity of product domination means this cannot make Vizing's inequality
easier to satisfy. Every nonedge of a completed factor has a certificate:
a set of size gamma-1 containing one endpoint and dominating all vertices
except possibly the other endpoint. This follows by completing that one edge
and using a minimum dominating set of the augmented graph.
The projection argument for gamma at most 1 is credited to @shunendo181-boop
(R1). The small-gamma hypothesis covers known cases; the other hypothesis is
only for both factors with gamma at least 4 and the nonedge certificates.
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2
open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

private theorem exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = dominationNumber G ∧ IsDominatingSet G (S : Set V) := by
  classical
  exact Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)})
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩

private theorem le_card {V : Type} (G : SimpleGraph V) (S : Finset V)
    (hS : IsDominatingSet G (S : Set V)) : dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

private theorem gamma_anti {V : Type} [Fintype V] {G K : SimpleGraph V} (h : G ≤ K) :
    dominationNumber K ≤ dominationNumber G := by
  obtain ⟨D, hc, hd⟩ := exists_min G
  rw [←hc]
  apply le_card
  intro v
  rcases hd v with hv | ⟨s,hs,hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨s,hs,h hadj⟩

private theorem extension {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ K : SimpleGraph V, G≤K ∧ dominationNumber K = dominationNumber G ∧
      ∀ L : SimpleGraph V, K < L → dominationNumber L < dominationNumber K := by
  classical
  let s : Set (SimpleGraph V) := {K | G ≤ K ∧ dominationNumber K = dominationNumber G}
  obtain ⟨K,hK⟩ := (Set.toFinite s).exists_maximal ⟨G,le_rfl,rfl⟩
  obtain ⟨hGK, he⟩ := hK.1
  refine ⟨K, hGK, he, ?_⟩
  intro L hKL
  have ha := gamma_anti hKL.le
  by_contra! hnot
  have hs : L ∈ s := ⟨hGK.trans hKL.le, (le_antisymm ha hnot).trans he⟩
  exact not_le_of_gt hKL (hK.2 hs hKL.le)

private theorem prod_mono {V W : Type} {G K : SimpleGraph V} {H L : SimpleGraph W}
    (h : G≤K) (h' : H≤L) : (G □ H) ≤ (K □ L) := by
  intro v w hadj
  rw [boxProd_adj] at hadj ⊢
  rcases hadj with ⟨ha,he⟩ | ⟨ha,he⟩
  · exact Or.inl ⟨h ha,he⟩
  · exact Or.inr ⟨h' ha,he⟩

private theorem nonedge_certificate {V : Type} [Fintype V] (K : SimpleGraph V)
    (hK : ∀ L : SimpleGraph V, K < L → dominationNumber L < dominationNumber K)
    (v w : V) (hne : v≠w) (hnadj : ¬ K.Adj v w) :
    ∃ D : Finset V, D.card+1=dominationNumber K ∧
      ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, K.Adj x d) ∨
       (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, K.Adj x d)) := by
  classical
  let L := K ⊔ SimpleGraph.edge v w
  have hKL : K < L := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    apply hnadj
    rw [he]
    exact (sup_adj _ _ _ _).2 (Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩, hne⟩))
  obtain ⟨D,hD,hd⟩ := exists_min L
  have hlt : D.card < dominationNumber K := hD ▸ hK L hKL
  have hnD : ¬ IsDominatingSet K (D : Set V) := by
    intro h
    exact (not_le_of_gt hlt) (le_card K D h)
  unfold IsDominatingSet at hnD
  push Not at hnD
  obtain ⟨x,hx,hxad⟩ := hnD
  have hx' : x∉D := hx
  rcases hd x with hm | ⟨y,hy,hadj⟩
  · exact False.elim (hx hm)
  have hadj' := (sup_adj _ _ _ _).1 hadj
  rcases hadj' with h | h
  · exact False.elim (hxad y hy h)
  · have hh := ((edge_adj _ _ _ _).1 h).1
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hrest : ∀ z : V, z≠x → z ∈ D ∨ ∃ d ∈ D, K.Adj z d := by
        intro z hzx
        rcases hd z with hm | ⟨d,hdm,hzd⟩
        · left; exact hm
        rcases (sup_adj _ _ _ _).1 hzd with h | h
        · exact Or.inr ⟨d,hdm,h⟩
        rcases ((edge_adj _ _ _ _).1 h).1 with ⟨e,_⟩ | ⟨_,e⟩
        · contradiction
        · exact False.elim (hx' (e ▸ hdm))
      have hplus : IsDominatingSet K (↑(insert x D) : Set V) := by
        intro z
        by_cases hzx : z=x
        · left; simp [hzx]
        rcases hrest z hzx with hm | ⟨d, hdm, hadj⟩
        · left; simpa using Finset.mem_insert_of_mem hm
        · right; exact ⟨d,Finset.mem_insert_of_mem hdm,hadj⟩
      have hu := le_card K (insert x D) hplus
      rw [Finset.card_insert_of_notMem hx'] at hu
      exact ⟨D, by omega, Or.inl ⟨hy,hrest⟩⟩
    · have hrest : ∀ z : V, z≠x → z ∈ D ∨ ∃ d ∈ D, K.Adj z d := by
        intro z hzx
        rcases hd z with hm | ⟨d,hdm,hzd⟩
        · left; exact hm
        rcases (sup_adj _ _ _ _).1 hzd with h | h
        · exact Or.inr ⟨d,hdm,h⟩
        rcases ((edge_adj _ _ _ _).1 h).1 with ⟨_,e⟩ | ⟨e,_⟩
        · exact False.elim (hx' (e ▸ hdm))
        · contradiction
      have hplus : IsDominatingSet K (↑(insert x D) : Set V) := by
        intro z
        by_cases hzx : z=x
        · left; simp [hzx]
        rcases hrest z hzx with hm | ⟨d, hdm, hadj⟩
        · left; simpa using Finset.mem_insert_of_mem hm
        · right; exact ⟨d,Finset.mem_insert_of_mem hdm,hadj⟩
      have hu := le_card K (insert x D) hplus
      rw [Finset.card_insert_of_notMem hx'] at hu
      exact ⟨D, by omega, Or.inr ⟨hy,hrest⟩⟩

private theorem eq_zero_of_isEmpty {V : Type} [IsEmpty V] (G : SimpleGraph V) : dominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero (le_card G ∅ fun v => isEmptyElim v)

/-- Projecting a dominating set of `G □ H` to the second factor dominates `H`. -/
private theorem le_box_right {V W : Type} [Fintype V] [Fintype W] [Nonempty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_trans (le_card H (D.image Prod.snd) ?_) (hDc ▸ Finset.card_image_le)
  intro w
  rcases hD (v, w) with h | ⟨s, hs, hadj⟩
  · exact Or.inl (by simpa using ⟨v, h⟩)
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨-, h2⟩ | ⟨h2, -⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, h2.symm⟩
    · right
      exact ⟨s.2, by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨s, hs, rfl⟩, h2⟩

private theorem le_box_left {V W : Type} [Fintype V] [Fintype W] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : dominationNumber G ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  obtain ⟨w⟩ := ‹Nonempty W›
  refine le_trans (le_card G (D.image Prod.fst) ?_) (hDc ▸ Finset.card_image_le)
  intro v
  rcases hD (v, w) with h | ⟨s, hs, hadj⟩
  · exact Or.inl (by simpa using ⟨w, h⟩)
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨h1, -⟩ | ⟨-, h1⟩
    · right
      exact ⟨s.1, by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨s, hs, rfl⟩, h1⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, h1.symm⟩


def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card+1=dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) →
    (∀ v w : W, v ≠ w → ¬ H.Adj v w →
      ∃ D : Finset W, D.card+1=dominationNumber H ∧
        ((w ∈ D ∧ ∀ x : W, x≠v → x ∈ D ∨ ∃ d ∈ D, H.Adj x d) ∨
         (v ∈ D ∧ ∀ x : W, x≠w → x ∈ D ∨ ∃ d ∈ D, H.Adj x d))) →
    2 ≤ dominationNumber G → 2 ≤ dominationNumber H →
    (dominationNumber G ≤ 3 ∨ dominationNumber H ≤ 3) →
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card+1=dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) →
    (∀ v w : W, v ≠ w → ¬ H.Adj v w →
      ∃ D : Finset W, D.card+1=dominationNumber H ∧
        ((w ∈ D ∧ ∀ x : W, x≠v → x ∈ D ∨ ∃ d ∈ D, H.Adj x d) ∨
         (v ∈ D ∧ ∀ x : W, x≠w → x ∈ D ∨ ∃ d ∈ D, H.Adj x d))) →
    4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 → type_of% @OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs.main := by
  intro h1 h2 V W _ _ G H
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [eq_zero_of_isEmpty G]; simp
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [eq_zero_of_isEmpty H]; simp
  by_cases hG : dominationNumber G ≤ 1
  · calc dominationNumber G * dominationNumber H ≤ 1 * dominationNumber H :=
          Nat.mul_le_mul_right _ hG
      _ = dominationNumber H := one_mul _
      _ ≤ dominationNumber (G □ H) := le_box_right G H
  by_cases hH : dominationNumber H ≤ 1
  · calc dominationNumber G * dominationNumber H ≤ dominationNumber G * 1 :=
          Nat.mul_le_mul_left _ hH
      _ = dominationNumber G := mul_one _
      _ ≤ dominationNumber (G □ H) := le_box_left G H
  obtain ⟨K,hGK,hK,hKcr⟩ := extension G
  obtain ⟨L,hHL,hL,hLcr⟩ := extension H
  have hk := nonedge_certificate K hKcr
  have hl := nonedge_certificate L hLcr
  rw [←hK, ←hL]
  apply le_trans _ (gamma_anti (prod_mono hGK hHL))
  by_cases hsmall : dominationNumber K ≤ 3 ∨ dominationNumber L ≤ 3
  · exact h1 K L hk hl (by omega) (by omega) hsmall
  · exact h2 K L hk hl (by omega) (by omega)

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2
