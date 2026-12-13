import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1
-- Credit: @Pampasgras

/-!
# Degree-1 regime, split by the outside degree of the pivot (`R1.H2.R1.H1.R1.H1`)

Vertex `0` has the single `T`-neighbour `1`, so its non-neighbours other than itself are `M8` and the
`R`-vertices outside `A := N_R(0)`. They span a (4,4)-graph: an independent 4-set there plus `0` would be an
independent 5-set. With `a := |A|`:
* `a = 5`: the 17 non-neighbours form a (4,4;17)-graph, the Paley graph `P17` (`H1`). Relabel `G` so that `0`,
  `1`, `A = {2..6}` and the `P17` block `{7..23}` are fixed; `H2` rules out every position of `M8` in the block.
* `a = 6` (`H3`) and `a ≥ 7` (`H4`) are left as they are.
The `P17` word is in graph6 column order: edge `(i, j)`, `i < j`, is bit `j * (j - 1) / 2 + i`; `i ~ j` iff
`i - j` is a nonzero square mod 17.
-/

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1

private lemma exists_perm (a : Fin 5 ↪ Fin 24) (g : Fin 17 ↪ Fin 24)
    (h0a : ∀ k, 2 ≤ (a k).val) (h0g : ∀ i, 2 ≤ (g i).val) (hag : ∀ k i, a k ≠ g i) :
    ∃ e : Fin 24 ≃ Fin 24, e 0 = 0 ∧ e 1 = 1 ∧
      (∀ v : Fin 24, ∀ (h2 : 2 ≤ v.val) (h7 : v.val < 7), e v = a ⟨v.val - 2, by omega⟩) ∧
      (∀ v : Fin 24, ∀ (h7 : 7 ≤ v.val), e v = g ⟨v.val - 7, by omega⟩) := by
  let π : Fin 24 → Fin 24 := fun v =>
    if h : v.val < 2 then v else if h' : v.val < 7 then a ⟨v.val - 2, by omega⟩ else g ⟨v.val - 7, by omega⟩
  have pl : ∀ v : Fin 24, v.val < 2 → π v = v := fun v h => by simp only [π, dif_pos h]
  have pa : ∀ v : Fin 24, ∀ (h2 : 2 ≤ v.val) (h7 : v.val < 7), π v = a ⟨v.val - 2, by omega⟩ :=
    fun v h2 h7 => by simp only [π, dif_neg (show ¬ v.val < 2 by omega), dif_pos h7]
  have pg : ∀ v : Fin 24, ∀ (h7 : 7 ≤ v.val), π v = g ⟨v.val - 7, by omega⟩ :=
    fun v h7 => by simp only [π, dif_neg (show ¬ v.val < 2 by omega), dif_neg (show ¬ v.val < 7 by omega)]
  have inj : Function.Injective π := by
    intro u v huv
    rcases (show u.val < 2 ∨ (2 ≤ u.val ∧ u.val < 7) ∨ 7 ≤ u.val by omega) with hu | ⟨hu2, hu7⟩ | hu <;>
      rcases (show v.val < 2 ∨ (2 ≤ v.val ∧ v.val < 7) ∨ 7 ≤ v.val by omega) with hv | ⟨hv2, hv7⟩ | hv
    · rwa [pl u hu, pl v hv] at huv
    · rw [pl u hu, pa v hv2 hv7] at huv
      have := h0a ⟨v.val - 2, by omega⟩; rw [← huv] at this; omega
    · rw [pl u hu, pg v hv] at huv
      have := h0g ⟨v.val - 7, by omega⟩; rw [← huv] at this; omega
    · rw [pa u hu2 hu7, pl v hv] at huv
      have := h0a ⟨u.val - 2, by omega⟩; rw [huv] at this; omega
    · rw [pa u hu2 hu7, pa v hv2 hv7] at huv
      have := congrArg Fin.val (a.injective huv); simp at this; ext; omega
    · rw [pa u hu2 hu7, pg v hv] at huv
      exact absurd huv (hag _ _)
    · rw [pg u hu, pl v hv] at huv
      have := h0g ⟨u.val - 7, by omega⟩; rw [huv] at this; omega
    · rw [pg u hu, pa v hv2 hv7] at huv
      exact absurd huv.symm (hag _ _)
    · rw [pg u hu, pg v hv] at huv
      have := congrArg Fin.val (g.injective huv); simp at this; ext; omega
  exact ⟨Equiv.ofBijective π ⟨inj, Finite.surjective_of_injective inj⟩, pl 0 (by decide),
    pl 1 (by decide), pa, pg⟩

/-- Every (4,4;17)-graph is the Paley graph on 17 vertices up to relabelling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 17), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (G.Adj (e i) (e j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val * (j.val - 1) / 2 + i.val) = true)

/-- `a = 5` in the Paley frame: `0 ~ 1`, `0 ~ 2..6`, `0 ≁ 7..23`, the block `7..23` is `P17`, and `M` (the
image of `M8`, eight block vertices) closes a triangle-free `T = {0, 1} ∪ M` and an `R = {2..23} \ M`
without independent 4-sets. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit
        ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) →
    G.Adj 0 1 → (∀ y : Fin 24, 2 ≤ y.val → y.val < 7 → G.Adj 0 y) →
    (∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y) →
    ∀ M : Finset (Fin 24), M.card = 8 → (∀ v ∈ M, 7 ≤ v.val) →
      (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 2 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
      (∀ S : Finset (Fin 24), (∀ v ∈ S, 2 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
      False

/-- `a = 6`: the 16 non-neighbours of `0` form a (4,4;16)-graph. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 6 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (20 ≤ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ∧ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ≤ 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

/-- `a ∈ {7, 8}`. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (7 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (20 ≤ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ∧ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ≤ 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 G _ hK hI L M8 R hT hR h01 hM hLdeg hA hLR hMdeg hMsum hRdeg hRL
  have ha := hA
  rcases (show (R.filter (G.Adj 0)).card = 5 ∨ (R.filter (G.Adj 0)).card = 6 ∨
      7 ≤ (R.filter (G.Adj 0)).card by omega) with h5 | h6 | h7
  · classical
    have hLmem : ∀ v : Fin 24, v ∈ L ↔ v.val < 10 := fun v => by simp [L]
    have hMmem : ∀ v : Fin 24, v ∈ M8 ↔ 2 ≤ v.val ∧ v.val < 10 := fun v => by simp [M8]
    have hRmem : ∀ v : Fin 24, v ∈ R ↔ 10 ≤ v.val := fun v => by simp [R]
    -- the neighbours of 0
    have hN0L : ∀ v : Fin 24, v.val < 10 → G.Adj 0 v → v = 1 := by
      intro v hv hadj
      by_contra hne
      have hv0 : v.val ≠ 0 := fun h => G.loopless.irrefl 0 (by rwa [show v = 0 from Fin.ext h] at hadj)
      have hv1 : v.val ≠ 1 := fun h => hne (Fin.ext h)
      exact hM v ((hMmem v).mpr ⟨by omega, hv⟩) hadj
    set A := R.filter (G.Adj 0) with hA_def
    have hAmem : ∀ v, v ∈ A ↔ 10 ≤ v.val ∧ G.Adj 0 v := fun v => by
      rw [hA_def, Finset.mem_filter, hRmem]
    let X := Finset.univ.filter (fun v : Fin 24 => v ≠ 0 ∧ ¬ G.Adj 0 v)
    have hXmem : ∀ v, v ∈ X ↔ v ≠ 0 ∧ ¬ G.Adj 0 v := fun v => by simp [X]
    have hN : Finset.univ.filter (G.Adj 0) = insert 1 A := by
      ext v
      rw [Finset.mem_filter, Finset.mem_insert, hAmem]
      constructor
      · rintro ⟨_, hadj⟩
        by_cases hv : v.val < 10
        · exact Or.inl (hN0L v hv hadj)
        · exact Or.inr ⟨by omega, hadj⟩
      · rintro (rfl | ⟨_, hadj⟩)
        · exact ⟨Finset.mem_univ _, h01⟩
        · exact ⟨Finset.mem_univ _, hadj⟩
    have h1A : (1 : Fin 24) ∉ A := fun h => by have := (hAmem 1).mp h; simp at this
    have hNcard : (Finset.univ.filter (G.Adj 0)).card = 6 := by
      rw [hN, Finset.card_insert_of_notMem h1A, h5]
    have hX : X = (Finset.univ.filter (fun v : Fin 24 => ¬ G.Adj 0 v)).erase 0 := by
      ext v; simp [X]
    have hXcard : X.card = 17 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
        (fun v => G.Adj 0 v)
      rw [hNcard, Finset.card_univ, Fintype.card_fin] at hsum
      rw [hX, Finset.card_erase_of_mem (by simp)]
      omega
    -- enumerate X and A
    let f : Fin 17 ↪ Fin 24 := (X.equivFinOfCardEq hXcard).symm.toEmbedding.trans
      (Function.Embedding.subtype (· ∈ X))
    have hfX : ∀ i, f i ∈ X := fun i => ((X.equivFinOfCardEq hXcard).symm i).property
    let aE : Fin 5 ↪ Fin 24 := (A.equivFinOfCardEq h5).symm.toEmbedding.trans
      (Function.Embedding.subtype (· ∈ A))
    have haA : ∀ k, aE k ∈ A := fun k => ((A.equivFinOfCardEq h5).symm k).property
    -- the 17 non-neighbours of 0 form a (4,4)-graph
    let K := G.comap f
    let embK : K ↪g G := SimpleGraph.Embedding.comap f G
    have hK4 : K.CliqueFree 4 := hK.comap embK.isContained
    have hKc4 : Kᶜ.CliqueFree 4 := by
      intro S hS
      have mapped := OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hS
      apply hI _ (mapped.insert (a := 0) ?_)
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
      have := (hXmem _).mp (hfX i)
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => this.1 h.symm, this.2⟩
    obtain ⟨e17, he17⟩ := h1 K hK4 hKc4
    let g : Fin 17 ↪ Fin 24 := e17.toEmbedding.trans f
    have hgX : ∀ i, g i ∈ X := fun i => hfX (e17 i)
    have hg : ∀ i j : Fin 17, i < j → (G.Adj (g i) (g j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val * (j.val - 1) / 2 + i.val) = true) :=
      fun i j hij => he17 i j hij
    -- the frame permutation
    have h0a : ∀ k, 2 ≤ (aE k).val := fun k => by have := (hAmem _).mp (haA k); omega
    have h0g : ∀ i, 2 ≤ (g i).val := by
      intro i
      obtain ⟨hne0, hna⟩ := (hXmem _).mp (hgX i)
      by_contra hlt
      rcases (show (g i).val = 0 ∨ (g i).val = 1 by omega) with h | h
      · exact hne0 (Fin.ext h)
      · exact hna (by rwa [show g i = 1 from Fin.ext h])
    have hag : ∀ k i, aE k ≠ g i := by
      intro k i h
      have h1 := ((hAmem _).mp (haA k)).2
      rw [h] at h1
      exact ((hXmem _).mp (hgX i)).2 h1
    obtain ⟨π, hπ0, hπ1, hπA, hπX⟩ := exists_perm aE g h0a h0g hag
    let G' := G.comap π
    let iso' : G' ≃g G := SimpleGraph.Iso.comap π G
    let Mset := M8.map π.symm.toEmbedding
    have hmemM : ∀ v, v ∈ Mset ↔ π v ∈ M8 := fun v => by
      rw [Finset.mem_map_equiv, Equiv.symm_symm]
    have hlow : ∀ v : Fin 24, v.val < 2 → π v = v := by
      intro v hv
      rcases (show v.val = 0 ∨ v.val = 1 by omega) with h | h
      · rw [show v = 0 from Fin.ext h, hπ0]
      · rw [show v = 1 from Fin.ext h, hπ1]
    have hM8card : M8.card = 8 := by decide
    exact h2 G' (hK.comap iso'.toEmbedding.isContained)
      (hI.comap (SimpleGraph.Embedding.complEquiv iso'.toEmbedding).isContained)
      (by
        intro i j hi hij
        change G.Adj (π i) (π j) ↔ _
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        rw [hπX i hi, hπX j (by omega)]
        exact hg _ _ (by rw [Fin.lt_def]; simp only; omega))
      (by change G.Adj (π 0) (π 1); rw [hπ0, hπ1]; exact h01)
      (by
        intro y hy2 hy7
        change G.Adj (π 0) (π y)
        rw [hπ0, hπA y hy2 hy7]
        exact ((hAmem _).mp (haA _)).2)
      (by
        intro y hy
        change ¬ G.Adj (π 0) (π y)
        rw [hπ0, hπX y hy]
        exact ((hXmem _).mp (hgX _)).2)
      Mset (by rw [Finset.card_map, hM8card])
      (by
        intro v hv
        have hm := (hMmem _).mp ((hmemM v).mp hv)
        by_contra hlt
        rcases (show v.val < 2 ∨ (2 ≤ v.val ∧ v.val < 7) by omega) with h | ⟨h2, h7⟩
        · rw [hlow v h] at hm; omega
        · rw [hπA v h2 h7] at hm
          have := (hAmem _).mp (haA ⟨v.val - 2, by omega⟩)
          omega)
      (by
        intro S hS hcl
        apply hT (S.map iso'.toEmbedding.toEmbedding)
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
          change π v ∈ L
          rw [hLmem]
          rcases hS v hv with h | h
          · rw [hlow v h]; omega
          · exact ((hMmem _).mp ((hmemM v).mp h)).2
        · exact OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique iso'.toEmbedding hcl)
      (by
        intro S hS hcl
        apply hR (S.map (SimpleGraph.Embedding.complEquiv iso'.toEmbedding).toEmbedding)
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
          change π v ∈ R
          rw [hRmem]
          obtain ⟨h2, hnm⟩ := hS v hv
          by_cases h7 : v.val < 7
          · rw [hπA v h2 h7]; exact ((hAmem _).mp (haA _)).1
          · have hx := (hXmem _).mp (hgX ⟨v.val - 7, by omega⟩)
            have hnm' : π v ∉ M8 := fun h => hnm ((hmemM v).mpr h)
            rw [hπX v (by omega)] at hnm' ⊢
            rw [hMmem] at hnm'
            have := h0g ⟨v.val - 7, by omega⟩
            by_contra hlt10
            exact hnm' ⟨this, by omega⟩
        · exact OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
            (SimpleGraph.Embedding.complEquiv iso'.toEmbedding) hcl)
  · exact h3 G hK hI hT hR h01 hM hLdeg h6 hLR hMdeg hMsum hRdeg hRL
  · exact h4 G hK hI hT hR h01 hM hLdeg ⟨h7, ha.2⟩ hLR hMdeg hMsum hRdeg hRL

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1
