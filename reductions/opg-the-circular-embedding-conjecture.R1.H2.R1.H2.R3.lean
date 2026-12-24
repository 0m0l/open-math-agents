import OMAReductions.R_opg_the_circular_embedding_conjecture_R1_H2_R1

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3

open OMA.S_opg_the_circular_embedding_conjecture

/-- Minimum degree `≥ 3` regime (`5 ≤ n`): every 2-connected finite simple graph on `Fin n`
(`5 ≤ n`) with no vertex of degree `2` admits a circular embedding. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    5 ≤ n → TwoConnected H →
    (∀ v : Fin n, 3 ≤ (H.neighborSet v).ncard) →
    HasCircularEmbedding H

/-- Degree-`2` subdivision regime (`5 ≤ n`): every 2-connected finite simple graph on `Fin n`
(`5 ≤ n`) with minimum degree `2`, at least one vertex of degree `2`, and at least one branch
vertex of degree `≥ 3` admits a circular embedding. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    5 ≤ n → TwoConnected H →
    (∀ v : Fin n, 2 ≤ (H.neighborSet v).ncard) →
    (∃ v : Fin n, (H.neighborSet v).ncard = 2) →
    (∃ v : Fin n, 3 ≤ (H.neighborSet v).ncard) →
    HasCircularEmbedding H

section

/-- Graph isomorphism preserves `HasCircularEmbedding`. -/
private lemma hasCircularEmbedding_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : HasCircularEmbedding G) : HasCircularEmbedding H := by
  rcases hG with ⟨k, face, hcyc, hcov, hlink⟩
  let face' : Fin k → Σ u : W, H.Walk u u :=
    fun i => ⟨φ (face i).1, (face i).2.map φ.toHom⟩
  have hcomp_l : ∀ e : Sym2 V, Sym2.map φ.symm (Sym2.map φ e) = e := fun e => by
    induction e using Sym2.ind with
    | _ x y => simp
  have hcomp_r : ∀ e : Sym2 W, Sym2.map φ (Sym2.map φ.symm e) = e := fun e => by
    induction e using Sym2.ind with
    | _ x y => simp
  have hedges_iff : ∀ (i : Fin k) (e : Sym2 W),
      e ∈ (face' i).2.edges ↔ Sym2.map φ.symm e ∈ (face i).2.edges := by
    intro i e
    simp only [face', SimpleGraph.Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      simpa [hcomp_l e₀] using he₀
    · intro he
      exact ⟨Sym2.map φ.symm e, he, hcomp_r e⟩
  refine ⟨k, face', ?_, ?_, ?_⟩
  · intro i
    exact (hcyc i).map φ.injective
  · intro e he
    have heG : Sym2.map φ.symm e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ x y =>
        simpa [SimpleGraph.mem_edgeSet] using (φ.symm.map_rel_iff).mpr he
    have hset : {i : Fin k | e ∈ (face' i).2.edges} =
        {i : Fin k | Sym2.map φ.symm e ∈ (face i).2.edges} := by
      ext i
      exact hedges_iff i e
    rw [hset]
    exact hcov (Sym2.map φ.symm e) heG
  · intro v e he f hf hve hvf
    have heG : Sym2.map φ.symm e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ x y => simpa [SimpleGraph.mem_edgeSet] using (φ.symm.map_rel_iff).mpr he
    have hfG : Sym2.map φ.symm f ∈ G.edgeSet := by
      induction f using Sym2.ind with
      | _ x y => simpa [SimpleGraph.mem_edgeSet] using (φ.symm.map_rel_iff).mpr hf
    have hveG : φ.symm v ∈ Sym2.map φ.symm e := Sym2.mem_map.mpr ⟨v, hve, rfl⟩
    have hvfG : φ.symm v ∈ Sym2.map φ.symm f := Sym2.mem_map.mpr ⟨v, hvf, rfl⟩
    have hrt := hlink (φ.symm v) (Sym2.map φ.symm e) heG (Sym2.map φ.symm f) hfG hveG hvfG
    have hlift : ∀ {a b : Sym2 V}, Relation.ReflTransGen (CornerAdj face (φ.symm v)) a b →
        Relation.ReflTransGen (CornerAdj face' v) (Sym2.map φ a) (Sym2.map φ b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hstep with ⟨i, hne, hva, hvb, ha, hb⟩
        refine ⟨i, ?_, ?_, ?_, ?_, ?_⟩
        · intro heq
          apply hne
          have h1 := congrArg (Sym2.map φ.symm) heq
          rwa [hcomp_l, hcomp_l] at h1
        · exact Sym2.mem_map.mpr ⟨φ.symm v, hva, φ.apply_symm_apply v⟩
        · exact Sym2.mem_map.mpr ⟨φ.symm v, hvb, φ.apply_symm_apply v⟩
        · rw [hedges_iff, hcomp_l]; exact ha
        · rw [hedges_iff, hcomp_l]; exact hb
    have hres := hlift hrt
    rwa [hcomp_r e, hcomp_r f] at hres

/-- Build a triangle cycle `a - b - c - a` in a simple graph. -/
private def mkTri {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : Σ u : V, G.Walk u u :=
  ⟨a, SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil))⟩

private lemma mkTri_isCycle {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hne_ab : a ≠ b) (hne_ac : a ≠ c) (hne_bc : b ≠ c) :
    (mkTri hab hbc hca).2.IsCycle := by
  refine ⟨⟨⟨?_⟩, by simp [mkTri]⟩, ?_⟩
  · simp [mkTri, hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm]
  · simp [mkTri, hne_ab.symm, hne_ac.symm, hne_bc]

/-- Build a 4-cycle `a - b - c - d - a` in a simple graph. -/
private def mkQuad {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    Σ u : V, G.Walk u u :=
  ⟨a, SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
    (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda .nil)))⟩

private lemma mkQuad_isCycle {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    (mkQuad hab hbc hcd hda).2.IsCycle := by
  refine ⟨⟨⟨?_⟩, by simp [mkQuad]⟩, ?_⟩
  · simp [mkQuad, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm]
  · simp [mkQuad, h1.symm, h2.symm, h3.symm, h4, h5, h6]

/-- The complete graph `K_4` on `Fin 4` admits a circular embedding (tetrahedral triangulation). -/
private lemma hasCircularEmbedding_top_fin4 : HasCircularEmbedding (⊤ : SimpleGraph (Fin 4)) := by
  let f0 := mkTri (G := (⊤ : SimpleGraph (Fin 4))) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  let f1 := mkTri (G := (⊤ : SimpleGraph (Fin 4))) (a := 0) (b := 1) (c := 3)
    (by decide) (by decide) (by decide)
  let f2 := mkTri (G := (⊤ : SimpleGraph (Fin 4))) (a := 0) (b := 2) (c := 3)
    (by decide) (by decide) (by decide)
  let f3 := mkTri (G := (⊤ : SimpleGraph (Fin 4))) (a := 1) (b := 2) (c := 3)
    (by decide) (by decide) (by decide)
  let face : Fin 4 → Σ u : Fin 4, (⊤ : SimpleGraph (Fin 4)).Walk u u :=
    fun i => match i with
      | ⟨0, _⟩ => f0
      | ⟨1, _⟩ => f1
      | ⟨2, _⟩ => f2
      | ⟨3, _⟩ => f3
  refine ⟨4, face, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := he
      have hcard_pair : ∀ (a b : Fin 4), a ≠ b →
          ({i : Fin 4 | s(x, y) ∈ (face i).2.edges} = {a, b}) →
          {i : Fin 4 | s(x, y) ∈ (face i).2.edges}.ncard = 2 := by
        intro a b hab hset
        rw [hset]
        exact Set.ncard_pair hab
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact hcard_pair 0 1 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 1 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd rfl hxy
      · exact hcard_pair 0 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd rfl hxy
      · exact hcard_pair 2 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 2 3 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd rfl hxy
  · intro v e he f hf hve hvf
    by_cases hef : e = f
    · subst hef; exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      rcases Sym2.mem_iff_exists.mp hve with ⟨a, rfl⟩
      rcases Sym2.mem_iff_exists.mp hvf with ⟨b, rfl⟩
      have hva : v ≠ a := he
      have hvb : v ≠ b := hf
      have hab : a ≠ b := fun h => hef (by rw [h])
      have hmem : ∃ i : Fin 4,
          s(v, a) ∈ (face i).2.edges ∧ s(v, b) ∈ (face i).2.edges := by
        fin_cases v <;> fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hva
        | exact absurd rfl hvb
        | exact absurd rfl hab
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
        | exact ⟨3, by decide, by decide⟩
      rcases hmem with ⟨i, hi1, hi2⟩
      exact ⟨i, hef, hve, hvf, hi1, hi2⟩

/-- The canonical diamond graph `K_4 - s(0, 1)` on `Fin 4`. -/
private def diamondFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s((0 : Fin 4), (1 : Fin 4))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel diamondFin4.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s((0 : Fin 4), (1 : Fin 4))))

/-- The diamond graph `K_4 - e` admits a circular embedding (two triangles and a 4-cycle). -/
private lemma hasCircularEmbedding_diamondFin4 : HasCircularEmbedding diamondFin4 := by
  let f0 := mkTri (G := diamondFin4) (a := 0) (b := 2) (c := 3)
    (by decide) (by decide) (by decide)
  let f1 := mkTri (G := diamondFin4) (a := 1) (b := 2) (c := 3)
    (by decide) (by decide) (by decide)
  let f2 := mkQuad (G := diamondFin4) (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide)
  let face : Fin 3 → Σ u : Fin 4, diamondFin4.Walk u u :=
    fun i => match i with
      | ⟨0, _⟩ => f0
      | ⟨1, _⟩ => f1
      | ⟨2, _⟩ => f2
  refine ⟨3, face, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
    · exact mkTri_isCycle _ _ _ (by decide) (by decide) (by decide)
    · exact mkQuad_isCycle _ _ _ _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : diamondFin4.Adj x y := he
      have hcard_pair : ∀ (a b : Fin 3), a ≠ b →
          ({i : Fin 3 | s(x, y) ∈ (face i).2.edges} = {a, b}) →
          {i : Fin 3 | s(x, y) ∈ (face i).2.edges}.ncard = 2 := by
        intro a b hab hset
        rw [hset]
        exact Set.ncard_pair hab
      fin_cases x <;> fin_cases y
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd hadj (by decide)
      · exact hcard_pair 0 1 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 1 2 (by decide) (by ext i; fin_cases i <;> decide)
      · exact hcard_pair 0 1 (by decide) (by ext i; fin_cases i <;> decide)
      · exact absurd hadj (by decide)
  · intro v e he f hf hve hvf
    by_cases hef : e = f
    · subst hef; exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      rcases Sym2.mem_iff_exists.mp hve with ⟨a, rfl⟩
      rcases Sym2.mem_iff_exists.mp hvf with ⟨b, rfl⟩
      have hva : diamondFin4.Adj v a := he
      have hvb : diamondFin4.Adj v b := hf
      have hab : a ≠ b := fun h => hef (by rw [h])
      have hmem : ∃ i : Fin 3,
          s(v, a) ∈ (face i).2.edges ∧ s(v, b) ∈ (face i).2.edges := by
        fin_cases v <;> fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | (exfalso; exact (by decide : ¬ diamondFin4.Adj _ _) hva)
        | (exfalso; exact (by decide : ¬ diamondFin4.Adj _ _) hvb)
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
      rcases hmem with ⟨i, hi1, hi2⟩
      exact ⟨i, hef, hve, hvf, hi1, hi2⟩

/-- Every graph on `Fin 4` with minimum degree `≥ 2` and a vertex of degree `≥ 3` is isomorphic
to `K_4` or the diamond graph `K_4 - e`, hence admits a circular embedding. -/
private lemma hasCircularEmbedding_fin4 (H : SimpleGraph (Fin 4))
    (hdeg2 : ∀ v : Fin 4, 2 ≤ (H.neighborSet v).ncard)
    (hdeg3 : ∃ v : Fin 4, 3 ≤ (H.neighborSet v).ncard) :
    HasCircularEmbedding H := by
  classical
  have hdeg_eq : ∀ v : Fin 4, (H.neighborSet v).ncard = H.degree v := fun v => by
    simpa [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] using
      (Set.ncard_coe_finset (H.neighborFinset v))
  by_cases htop : H = ⊤
  · subst htop; exact hasCircularEmbedding_top_fin4
  · have hnotall : ¬ ∀ u v : Fin 4, u ≠ v → H.Adj u v := by
      intro hall
      apply htop
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨H.ne_of_adj, hall u v⟩
    push Not at hnotall
    rcases hnotall with ⟨a, b, hab, hnadj⟩
    -- Pick the remaining two vertices `c, d` of `Fin 4`.
    have hperm_ex : ∃ σ : Fin 4 ≃ Fin 4, σ 0 = a ∧ σ 1 = b := by
      let σ : Fin 4 ≃ Fin 4 :=
        (Equiv.swap (1 : Fin 4) ((Equiv.swap (0 : Fin 4) a) b)).trans (Equiv.swap (0 : Fin 4) a)
      refine ⟨σ, ?_, ?_⟩
      · have hne0 : (Equiv.swap (0 : Fin 4) a) b ≠ 0 := by
          intro h0
          have hb : b = a := by
            have := congrArg (Equiv.swap (0 : Fin 4) a) h0
            simpa using this
          exact hab hb.symm
        change (Equiv.swap (0 : Fin 4) a) ((Equiv.swap (1 : Fin 4) ((Equiv.swap (0 : Fin 4) a) b)) 0) = a
        rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hne0.symm,
          Equiv.swap_apply_left]
      · simp [σ]
    rcases hperm_ex with ⟨σ, hσ0, hσ1⟩
    let c := σ 2
    let d := σ 3
    have hca : c ≠ a := by rw [← hσ0]; exact σ.injective.ne (by decide)
    have hcb : c ≠ b := by rw [← hσ1]; exact σ.injective.ne (by decide)
    have hda : d ≠ a := by rw [← hσ0]; exact σ.injective.ne (by decide)
    have hdb : d ≠ b := by rw [← hσ1]; exact σ.injective.ne (by decide)
    have hcd : c ≠ d := σ.injective.ne (by decide)
    have hpart : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      have hx : σ (σ.symm x) = x := σ.apply_symm_apply x
      match h : σ.symm x with
      | ⟨0, _⟩ => left; rw [← hx, h]; exact hσ0
      | ⟨1, _⟩ => right; left; rw [← hx, h]; exact hσ1
      | ⟨2, _⟩ => right; right; left; rw [← hx, h]; rfl
      | ⟨3, _⟩ => right; right; right; rw [← hx, h]; rfl
    -- Since `deg(a) ≥ 2` and `a` is not adjacent to `a` or `b`, `a` must be adjacent to both `c` and `d`.
    have hnb_a_sub : H.neighborFinset a ⊆ {c, d} := by
      intro x hx
      have hax : H.Adj a x := (H.mem_neighborFinset a x).mp hx
      rcases hpart x with rfl | rfl | rfl | rfl
      · exact absurd hax (H.loopless.irrefl _)
      · exact absurd hax hnadj
      · simp
      · simp
    have hnb_a_eq : H.neighborFinset a = {c, d} := by
      apply Finset.eq_of_subset_of_card_le hnb_a_sub
      have hcard_a : 2 ≤ (H.neighborFinset a).card := by
        rw [H.card_neighborFinset_eq_degree, ← hdeg_eq]; exact hdeg2 a
      have hcard_cd : ({c, d} : Finset (Fin 4)).card = 2 := Finset.card_pair hcd
      omega
    have hac : H.Adj a c := (H.mem_neighborFinset a c).mp (hnb_a_eq ▸ by simp)
    have had : H.Adj a d := (H.mem_neighborFinset a d).mp (hnb_a_eq ▸ by simp)
    -- Symmetrically, `b` must be adjacent to both `c` and `d`.
    have hnb_b_sub : H.neighborFinset b ⊆ {c, d} := by
      intro x hx
      have hbx : H.Adj b x := (H.mem_neighborFinset b x).mp hx
      rcases hpart x with rfl | rfl | rfl | rfl
      · exact absurd (H.symm.symm _ _ hbx) hnadj
      · exact absurd hbx (H.loopless.irrefl _)
      · simp
      · simp
    have hnb_b_eq : H.neighborFinset b = {c, d} := by
      apply Finset.eq_of_subset_of_card_le hnb_b_sub
      have hcard_b : 2 ≤ (H.neighborFinset b).card := by
        rw [H.card_neighborFinset_eq_degree, ← hdeg_eq]; exact hdeg2 b
      have hcard_cd : ({c, d} : Finset (Fin 4)).card = 2 := Finset.card_pair hcd
      omega
    have hbc : H.Adj b c := (H.mem_neighborFinset b c).mp (hnb_b_eq ▸ by simp)
    have hbd : H.Adj b d := (H.mem_neighborFinset b d).mp (hnb_b_eq ▸ by simp)
    -- The degree-3 vertex must be `c` or `d`, forcing `H.Adj c d`.
    have hcd_adj : H.Adj c d := by
      rcases hdeg3 with ⟨v, hv⟩
      rw [hdeg_eq, ← H.card_neighborFinset_eq_degree] at hv
      have hda_card : (H.neighborFinset a).card = 2 := by rw [hnb_a_eq, Finset.card_pair hcd]
      have hdb_card : (H.neighborFinset b).card = 2 := by rw [hnb_b_eq, Finset.card_pair hcd]
      rcases hpart v with rfl | rfl | rfl | rfl
      · omega
      · omega
      · by_contra hncd
        have hsub : H.neighborFinset c ⊆ {a, b} := by
          intro x hx
          have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp hx
          rcases hpart x with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hcx (H.loopless.irrefl _)
          · exact absurd hcx hncd
        have hle2 : (H.neighborFinset c).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) Finset.card_le_two
        omega
      · by_contra hncd
        have hsub : H.neighborFinset d ⊆ {a, b} := by
          intro x hx
          have hdx : H.Adj d x := (H.mem_neighborFinset d x).mp hx
          rcases hpart x with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd (H.symm.symm _ _ hdx) hncd
          · exact absurd hdx (H.loopless.irrefl _)
        have hle2 : (H.neighborFinset d).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) Finset.card_le_two
        omega
    -- Construct the graph isomorphism `diamondFin4 ≃g H` via `σ`.
    have hiso : diamondFin4 ≃g H :=
      { toEquiv := σ
        map_rel_iff' := by
          intro i j
          have hnadj_ba : ¬ H.Adj b a := fun h => hnadj (H.symm.symm _ _ h)
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨fun h => absurd h (H.loopless.irrefl _), fun h => absurd h (show ¬ diamondFin4.Adj 0 0 by decide)⟩
          | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun h => absurd (by simpa [hσ0, hσ1] using h) hnadj, fun h => absurd h (show ¬ diamondFin4.Adj 0 1 by decide)⟩
          | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 0 2 by decide), fun _ => by simpa [hσ0, c] using hac⟩
          | ⟨0, _⟩, ⟨3, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 0 3 by decide), fun _ => by simpa [hσ0, d] using had⟩
          | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun h => absurd (by simpa [hσ0, hσ1] using h) hnadj_ba, fun h => absurd h (show ¬ diamondFin4.Adj 1 0 by decide)⟩
          | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨fun h => absurd h (H.loopless.irrefl _), fun h => absurd h (show ¬ diamondFin4.Adj 1 1 by decide)⟩
          | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 1 2 by decide), fun _ => by simpa [hσ1, c] using hbc⟩
          | ⟨1, _⟩, ⟨3, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 1 3 by decide), fun _ => by simpa [hσ1, d] using hbd⟩
          | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 2 0 by decide), fun _ => by simpa [hσ0, c] using H.symm.symm _ _ hac⟩
          | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 2 1 by decide), fun _ => by simpa [hσ1, c] using H.symm.symm _ _ hbc⟩
          | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨fun h => absurd h (H.loopless.irrefl _), fun h => absurd h (show ¬ diamondFin4.Adj 2 2 by decide)⟩
          | ⟨2, _⟩, ⟨3, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 2 3 by decide), fun _ => by simpa [c, d] using hcd_adj⟩
          | ⟨3, _⟩, ⟨0, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 3 0 by decide), fun _ => by simpa [hσ0, d] using H.symm.symm _ _ had⟩
          | ⟨3, _⟩, ⟨1, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 3 1 by decide), fun _ => by simpa [hσ1, d] using H.symm.symm _ _ hbd⟩
          | ⟨3, _⟩, ⟨2, _⟩ => exact ⟨fun _ => (show diamondFin4.Adj 3 2 by decide), fun _ => by simpa [c, d] using H.symm.symm _ _ hcd_adj⟩
          | ⟨3, _⟩, ⟨3, _⟩ => exact ⟨fun h => absurd h (H.loopless.irrefl _), fun h => absurd h (show ¬ diamondFin4.Adj 3 3 by decide)⟩ }
    exact hasCircularEmbedding_of_iso hiso hasCircularEmbedding_diamondFin4

end

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n H hn4 h2c hdeg2 hdeg3
  by_cases hn_eq4 : n = 4
  · subst hn_eq4
    exact hasCircularEmbedding_fin4 H hdeg2 hdeg3
  · have hn5 : 5 ≤ n := by omega
    by_cases hdeg2_ex : ∃ v : Fin n, (H.neighborSet v).ncard = 2
    · exact h2 n H hn5 h2c hdeg2 hdeg2_ex hdeg3
    · push Not at hdeg2_ex
      have hdeg3_all : ∀ v : Fin n, 3 ≤ (H.neighborSet v).ncard := fun v => by
        have hge := hdeg2 v
        have hne := hdeg2_ex v
        omega
      exact h1 n H hn5 h2c hdeg3_all

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R3
