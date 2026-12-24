import OMAReductions.R_arxiv_1810_06660_R1
import Mathlib.Combinatorics.Hall.Basic

-- Reduction arxiv-1810.06660.R1.H1.R2
-- Credit: @Qwert-ly

/-!
Cover the high-degree regime by the Chetwynd–Hilton theorem. In the remaining
regime delete two nonadjacent vertices u and w. A colouring of the remaining
edges need only satisfy a list test on the common neighbours. Every exclusive
neighbour of u has just one free colour, so the test sets can all include the
exclusive neighbours. This leaves 2^μ tests, instead of 2^k. Hall restores
the star at u. Matching parity then restores the star at w without any test.
-/

namespace OMA.R_arxiv_1810_06660_R1_H1_R2

open SimpleGraph

/-- The dense theorem, in the same form as wp-1-factorization-conjecture.R1.H1.
Its checked proof is available there. The order here is twice m. -/
def H1 : Prop :=
  ∀ m k : ℕ, 12 * m ≤ 7 * k → k + 3 ≤ 2 * m →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → Nonempty (G.lineGraph.Coloring (Fin k))

/-- The two-vertex-deleted problem. The values of c on deleted edges do not
matter. Only sets containing every exclusive neighbour are tested. -/
def H2 : Prop :=
  ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k + 3 ≤ n → 1 ≤ μ → μ < k →
    n ≤ 2 * k → 7 * k < 6 * n → G.Connected → Even n →
    ∃ (u w : Fin n) (c : Fin n → Fin n → Fin k), u ≠ w ∧ ¬ G.Adj u w ∧
      (∀ x y, c x y = c y x) ∧
      (∀ x y z, x ≠ u → x ≠ w → y ≠ u → y ≠ w → z ≠ u → z ≠ w →
        G.Adj x y → G.Adj x z → c x y = c x z → y = z) ∧
      let L := fun x : {x // G.Adj u x} =>
        (Finset.univ : Finset (Fin k)) \ (((G.neighborFinset x.val).erase u).erase w).image (c x.val)
      ∀ S : Finset {x // G.Adj u x}, (∀ x, ¬ G.Adj w x.val → x ∈ S) →
        S.card ≤ (S.biUnion L).card

/-- A Hall test need only be performed on supersets of E when every
list indexed by E has size at most one. -/
lemma hall_forced {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (E : Finset α)
    (hsmall : ∀ a ∈ E, (L a).card ≤ 1)
    (htest : ∀ S : Finset α, E ⊆ S → S.card ≤ (S.biUnion L).card) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, f a ∈ L a := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro S
  have h := htest ((E \ S) ∪ S) (by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Finset.mem_union_right _ hxs
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
  rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.union_biUnion] at h
  have h₁ := Finset.card_biUnion_le_card_mul (E \ S) L 1
    (fun a ha => hsmall a (Finset.mem_sdiff.mp ha).1)
  have h₂ := Finset.card_union_le ((E \ S).biUnion L) (S.biUnion L)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/wp-1-factorization-conjecture.R1.H1.lean (via LTS Wiki)
-- Adapted from @PandaWill's coloring_of_deleteVertex, taking the partial
-- colouring on pairs directly and using the parent reduction's output lemma.
theorem finish_star {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} [NeZero k] (hG : G.IsRegularOfDegree k)
    (hev : Even (Fintype.card V)) (w : V) (c0 : V → V → Fin k)
    (hs0 : ∀ x y, c0 x y = c0 y x)
    (hp0 : ∀ v y z, v ≠ w → y ≠ w → z ≠ w → G.Adj v y → G.Adj v z →
      c0 v y = c0 v z → y = z) : G.lineGraph.Colorable k := by
  classical
  -- colours used at v (in G - w)
  let used : V → Finset (Fin k) := fun v => ((G.neighborFinset v).erase w).image (c0 v)
  have hused_card : ∀ v, v ≠ w → (used v).card = k - (if G.Adj v w then 1 else 0) := by
    intro v hv
    rw [Finset.card_image_of_injOn]
    · by_cases h : G.Adj v w
      · rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 h), card_neighborFinset_eq_degree,
          hG v, if_pos h]
      · rw [Finset.erase_eq_of_notMem (by simpa using h), card_neighborFinset_eq_degree, hG v, if_neg h, Nat.sub_zero]
    · intro y hy z hz e
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_neighborFinset,
        Set.mem_singleton_iff] at hy hz
      exact hp0 v y z hv hy.2 hz.2 hy.1 hz.1 e
  let missing : Fin k → Finset V := fun i => Finset.univ.filter (fun v => v ≠ w ∧ i ∉ used v)
  -- each colour misses at least one vertex (parity)
  have hmiss_pos : ∀ i, 1 ≤ (missing i).card := by
    intro i
    let M : G.Subgraph :=
      { verts := {v | v ≠ w ∧ i ∈ used v}
        Adj := fun a b => a ≠ w ∧ b ≠ w ∧ G.Adj a b ∧ c0 a b = i
        adj_sub := fun h => h.2.2.1
        edge_vert := fun {a b} h => ⟨h.1, Finset.mem_image.2 ⟨b, by simp [h.2.1, h.2.2.1], h.2.2.2⟩⟩
        symm := ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.1.symm, (hs0 _ _).trans h.2.2.2⟩⟩ }
    have hM : M.IsMatching := by
      rintro v ⟨hv, hi⟩
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hi
      simp only [Finset.mem_erase, mem_neighborFinset] at hb
      refine ⟨b, ⟨hv, hb.1, hb.2, e⟩, ?_⟩
      rintro y ⟨-, hy, hvy, ey⟩
      exact hp0 v y b hv hy hb.1 hvy hb.2 (ey.trans e.symm)
    have hev' := hM.even_card
    have hsplit : (M.verts.toFinset).card + (missing i).card = Fintype.card V - 1 := by
      have : M.verts.toFinset = Finset.univ.filter (fun v => v ≠ w ∧ i ∈ used v) := by
        ext v; simp [M]
      rw [this]
      have h2 : (Finset.univ.filter (fun v => v ≠ w ∧ i ∈ used v)) ∪ missing i =
          Finset.univ.erase w := by
        ext v; by_cases hv : v = w <;> by_cases hi : i ∈ used v <;> simp [missing, hv, hi]
      rw [← Finset.card_union_of_disjoint, h2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [missing, Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
    have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
    obtain ⟨r, hr⟩ := hev'
    obtain ⟨t, ht⟩ := hev
    omega
  -- total number of misses is k
  have htotal : ∑ i, (missing i).card = k := by
    have h1 : ∑ i, (missing i).card =
        ∑ v ∈ Finset.univ.erase w, (Finset.univ.filter (fun i => i ∉ used v)).card := by
      simp only [missing, Finset.card_filter]
      rw [Finset.sum_comm]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w)]
      simp only [ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv' : v ≠ w := Finset.ne_of_mem_erase hv
      simp [hv']
    have h2 : ∀ v ∈ Finset.univ.erase w, (Finset.univ.filter (fun i => i ∉ used v)).card =
        if G.Adj v w then 1 else 0 := by
      intro v hv
      have hv' : v ≠ w := Finset.ne_of_mem_erase hv
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun i => i ∈ used v)
      have h3 : (Finset.univ.filter (fun i => i ∈ used v)) = used v := by ext; simp
      rw [h3, hused_card v hv', Finset.card_univ, Fintype.card_fin] at this
      have hle : (if G.Adj v w then 1 else 0) ≤ k := by
        have := NeZero.pos k; split_ifs <;> omega
      omega
    rw [h1, Finset.sum_congr rfl h2, ← Finset.card_filter]
    have : (Finset.univ.erase w).filter (fun v => G.Adj v w) = G.neighborFinset w := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨-, h⟩; exact h.symm
      · intro h; exact ⟨⟨(G.ne_of_adj h).symm, Finset.mem_univ _⟩, h.symm⟩
    rw [this, card_neighborFinset_eq_degree, hG w]
  have hmiss1 : ∀ i, (missing i).card = 1 := by
    intro i
    by_contra hne
    have h2 : 2 ≤ (missing i).card := by have := hmiss_pos i; omega
    have : ∑ _j : Fin k, (1 : ℕ) + 1 ≤ ∑ j, (missing j).card := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add (f := fun j => (missing j).card) _ (Finset.mem_univ i)]
      have := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hmiss_pos j)
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  -- the missing colour at a neighbour of w
  have hφ : ∀ v, G.Adj w v → ∃ i, i ∉ used v := by
    intro v h
    have hv : v ≠ w := (G.ne_of_adj h).symm
    by_contra hall
    push Not at hall
    have : Finset.univ ⊆ used v := fun i _ => hall i
    have := Finset.card_le_card this
    rw [hused_card v hv, if_pos h.symm, Finset.card_univ, Fintype.card_fin] at this
    have := NeZero.pos k
    omega
  let φ : V → Fin k := fun v => if h : G.Adj w v then (hφ v h).choose else 0
  have hφu : ∀ v (h : G.Adj w v), φ v ∉ used v := fun v h => by
    simp only [φ, dif_pos h]; exact (hφ v h).choose_spec
  have hφm : ∀ v (h : G.Adj w v), v ∈ missing (φ v) := fun v h => by
    simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(G.ne_of_adj h).symm, hφu v h⟩
  let c : V → V → Fin k := fun v x => if v = w then φ x else if x = w then φ v else c0 v x
  apply OMA.R_arxiv_1810_06660_R1.lineGraph_colorable_of_symm_fn G k c
  · intro x y
    simp only [c]
    by_cases hx : x = w <;> by_cases hy : y = w
    · subst hx; subst hy; rfl
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, hs0]
  · intro v y z hy hz hne e
    apply hne
    by_cases hv : v = w
    · subst hv
      simp only [c, if_true] at e
      have h1 := hφm y hy
      have h2 := hφm z hz
      rw [e] at h1
      exact Finset.card_le_one.1 (hmiss1 (φ z)).le y h1 z h2
    · have hu : ∀ x, x ≠ w → G.Adj v x → c0 v x ∈ used v := fun x hx hvx =>
        Finset.mem_image.2 ⟨x, by simp [hx, hvx], rfl⟩
      by_cases hyw : y = w <;> by_cases hzw : z = w
      · rw [hyw, hzw]
      · subst hyw
        simp only [c, hv, if_true, if_false, hzw] at e
        exact absurd (e ▸ hu z hzw hz) (hφu v hy.symm)
      · subst hzw
        simp only [c, hv, if_true, if_false, hyw] at e
        exact absurd (e.symm ▸ hu y hyw hy) (hφu v hz.symm)
      · simp only [c, hv, hyw, hzw, if_false] at e
        exact hp0 v y z hv hyw hzw hy hz e


lemma gap {n k l m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.IsSRGWith n k l m) (hn : k < n - 1) (hm : m < k) (hpos : 1 ≤ m) :
    k + 3 ≤ n := by
  by_contra hgap
  have he := OMA.R_arxiv_1810_06660_R1.srg_param_eq G h (by omega)
  rw [show n - k - 1 = 1 by omega, mul_one] at he
  exact (Nat.not_le_of_gt hm) (Nat.le_of_dvd hpos ⟨k - l - 1, he.symm⟩)

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1.H1 := by
  intro high middle n k ℓ μ G inst hG hk hkn hμ hμk hd hc he
  have hg := gap G hG hkn hμk hμ
  by_cases hdense : 6 * n ≤ 7 * k
  · obtain ⟨m, hm⟩ := he
    rw [← two_mul] at hm
    subst n
    exact high m k (by omega) hg G hG.regular
  obtain ⟨u, w, c, _, hnon, hs, hp, hall⟩ :=
    middle n k ℓ μ G hG hk hg hμ hμk hd (by omega) hc he
  have hk0 : NeZero k := ⟨by omega⟩
  let A := {x // G.Adj u x}
  let E := (Finset.univ : Finset A).filter fun x => ¬ G.Adj w x.val
  let L := fun x : A =>
    (Finset.univ : Finset (Fin k)) \ (((G.neighborFinset x.val).erase u).erase w).image (c x.val)
  have hsmall : ∀ x ∈ E, (L x).card ≤ 1 := by
    intro x hx
    have hxw : ¬ G.Adj w x.val := (Finset.mem_filter.mp hx).2
    have hxu : G.Adj x.val u := x.property.symm
    have hne : x.val ≠ w := by
      intro e
      exact hnon (e ▸ x.property)
    have hnot : w ∉ (G.neighborFinset x.val).erase u := by
      intro h
      exact hxw ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h).2).symm
    unfold L
    rw [Finset.erase_eq_of_notMem hnot, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxu),
        card_neighborFinset_eq_degree, hG.regular x.val]
      omega
    · intro y hy z hz e
      exact hp x.val y z hxu.ne hne (Finset.ne_of_mem_erase hy) (fun ey => hnot (ey ▸ hy))
        (Finset.ne_of_mem_erase hz) (fun ez => hnot (ez ▸ hz))
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz).2) e
  obtain ⟨f, hf, hfree⟩ := hall_forced L E hsmall (fun S hS =>
    hall S (fun x hx => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)))
  let φ := fun x => if h : G.Adj u x then f ⟨x, h⟩ else (0 : Fin k)
  have havoid : ∀ x y, G.Adj u x → G.Adj x y → y ≠ u → y ≠ w → c x y ≠ φ x := by
    intro x y hux hxy hy hyw e
    have hm := (Finset.mem_sdiff.mp (hfree ⟨x, hux⟩)).2
    apply hm
    exact Finset.mem_image.mpr ⟨y, by simp [hyw, hy, hxy], by simpa [φ, hux] using e⟩
  let d := fun x y => if x = u then φ y else if y = u then φ x else c x y
  apply finish_star G hG.regular (by simpa using he) w d
  · intro x y
    by_cases hx : x = u <;> by_cases hy : y = u <;> simp [d, hx, hy, hs]
  · intro x y z hxw hyw hzw hxy hxz eq
    by_cases hx : x = u
    · subst x
      simp only [d, if_true, φ, dif_pos hxy, dif_pos hxz] at eq
      exact congrArg Subtype.val (hf eq)
    by_cases hy : y = u
    · subst y
      by_cases hz : z = u
      · exact hz.symm
      exact (havoid x z hxy.symm hxz hz hzw (by simpa [d, hx, hz] using eq.symm)).elim
    by_cases hz : z = u
    · subst z
      exact (havoid x y hxz.symm hxy hy hyw (by simpa [d, hx, hy] using eq)).elim
    exact hp x y z hx hxw hy hyw hz hzw hxy hxz (by simpa [d, hx, hy, hz] using eq)

end OMA.R_arxiv_1810_06660_R1_H1_R2
