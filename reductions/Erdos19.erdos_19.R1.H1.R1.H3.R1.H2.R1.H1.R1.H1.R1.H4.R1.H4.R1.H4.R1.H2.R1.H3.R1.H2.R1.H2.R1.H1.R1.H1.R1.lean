import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1` (`n = 13`, `n_4 = 2`, `Δ_{L_3} = 5`, `χ(L_3) = 7`, Fano `K_7`)

Extracts Fano structure (`Fano_of_K7_of_n4_le_2`) and structured proper `7`-coloring (`Col7Part2`)
of `L_3`, splitting `H1` into:
- `H1`: `k_4 = 0` (`b₁ ∉ C ∧ b₂ ∉ C`, Hall-pass `7`-coloring);
- `H2`: `k_4 ∈ {1, 2}` (`b₁ ∈ C`, Hall-pass or Hall-fail `7`-coloring).
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- General pair-degree upper bound: `d_2(v) + 2 d_{L_3}(v) ≤ 12` for any linear space on `Fin 13`. -/
lemma deg_le_12_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  change B2.card + 2 * B3.card ≤ 12; omega

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨m, hm⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
    omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
    omega

set_option maxHeartbeats 800000 in
theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x := ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪ ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W) (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu => u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj w' ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          obtain ⟨hc_odd, hc_ne⟩ := hc
          have hne0 : c ≠ c0 := fun h => hc_ne (Set.mem_singleton_iff.mpr h)
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hxu0, _, hu0S⟩ := hc_in_T c hc_odd hne0 x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hxu0
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hiff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hc_eq : H.connectedComponentMk x0 = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0
            constructor
            · intro h
              have hr : GS.Reachable u0v u := (SimpleGraph.ConnectedComponent.eq.mp h).symm
              have hhr := hlift_reach u0v u hr
              rw [← hx0eq] at hhr
              exact (SimpleGraph.ConnectedComponent.eq.mpr hhr.symm).trans hc_eq
            · intro h
              have hhr : H.Reachable x0 (emb u) := SimpleGraph.ConnectedComponent.eq.mp (hc_eq.trans h.symm)
              obtain ⟨w⟩ := hhr
              have hr := hproj_walk c hc_odd hne0 x0 (emb u) w hx0 u0v u hx0eq rfl
              exact SimpleGraph.ConnectedComponent.eq.mpr hr.symm
          have hsupp_eq_card : c'.supp.ncard = c.supp.ncard := by
            have himg : emb '' c'.supp = c.supp := by
              ext y
              constructor
              · rintro ⟨u, hu, rfl⟩; exact (hiff u).mp hu
              · intro hy
                obtain ⟨v, hyv, _, hvS⟩ := hc_in_T c hc_odd hne0 y hy
                let vv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨trivial, hvS⟩⟩
                have hyeq : emb vv = y := Subtype.ext hyv.symm
                exact ⟨vv, (hiff vv).mpr (hyeq.symm ▸ hy), hyeq⟩
            rw [← himg, Set.ncard_image_of_injective _ hemb_inj]
          refine ⟨c', ⟨?_, ?_⟩, hiff⟩
          · change Odd c'.supp.ncard; rw [hsupp_eq_card]; exact hc_odd
          · intro u hu
            obtain ⟨v, hveq, hvT, _⟩ := hc_in_T c hc_odd hne0 (emb u) ((hiff u).mp hu)
            have : u.1 = v := Sum.inl.inj hveq
            exact this ▸ hvT
        let φ : ↑(H.oddComponents \ {c0}) → ↑goodGS := fun c => ⟨(hmap c.1 c.2).choose, (hmap c.1 c.2).choose_spec.1⟩
        have hφ_inj : Function.Injective φ := by
          intro c1 c2 h12
          apply Subtype.ext
          have hiff1 := (hmap c1.1 c1.2).choose_spec.2
          have hiff2 := (hmap c2.1 c2.2).choose_spec.2
          have hceq : (hmap c1.1 c1.2).choose = (hmap c2.1 c2.2).choose := congrArg Subtype.val h12
          obtain ⟨u, hu⟩ := (hmap c1.1 c1.2).choose.nonempty_supp
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp ((hiff1 u).mp hu)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp ((hiff2 u).mp (hceq ▸ hu))
          exact h1.symm.trans h2
        have hdiff_le : (H.oddComponents \ {c0}).ncard ≤ goodGS.ncard := by
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective φ hφ_inj)
        have htot_le : H.oddComponents.ncard ≤ (H.oddComponents \ {c0}).ncard + 1 := by
          have hsub : H.oddComponents ⊆ (H.oddComponents \ {c0}) ∪ {c0} := fun x hx =>
            by by_cases h : x = c0 <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          calc H.oddComponents.ncard
              ≤ ((H.oddComponents \ {c0}) ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (H.oddComponents \ {c0}).ncard + ({c0} : Set H.ConnectedComponent).ncard := Set.ncard_union_le _ _
            _ = (H.oddComponents \ {c0}).ncard + 1 := by rw [Set.ncard_singleton]
        have hgs_bd : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hUD : D ≤ U.ncard := by
          let B : Set W := (fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ
          have hBU : B ⊆ U := by rintro _ ⟨j, _, rfl⟩; exact hmiss_D j
          have hBcard : B.ncard = D := by
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
                Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          rw [← hBcard]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        have hHleN : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          have hexV : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, ∃ u : V, x.1 = Sum.inl u := by
            intro x
            rcases hx : x.1 with u | (a | j)
            · exact ⟨u, rfl⟩
            · exact (x.2.2 (hx ▸ hmiss_d a)).elim
            · exact (x.2.2 (hx ▸ hmiss_D j)).elim
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x => (hexV x).choose
          have hinj : Function.Injective proj := fun x y hxy =>
            Subtype.ext ((hexV x).choose_spec.trans ((congrArg Sum.inl hxy).trans (hexV y).choose_spec.symm))
          simpa [N, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective proj hinj
        have hcomp_le : H.oddComponents.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          let pick : H.oddComponents → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun c => c.1.nonempty_supp.some
          have hinj : Function.Injective pick := by
            intro c1 c2 heq
            apply Subtype.ext
            have h1 : H.connectedComponentMk (pick c1) = c1.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp c1.1.nonempty_supp.some_mem
            have h2 : H.connectedComponentMk (pick c2) = c2.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp c2.1.nonempty_supp.some_mem
            rw [← h1, heq, h2]
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective pick hinj)
        have hND : N ≤ D := by dsimp [D]; omega
        omega
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  let M : G.Subgraph := {
    verts := {u : V | ∃ v : V, Maux.Adj (Sum.inl u) (Sum.inl v)}
    Adj := fun u v => Maux.Adj (Sum.inl u) (Sum.inl v)
    adj_sub := fun {u v} hadj => hadj.adj_sub
    edge_vert := fun {u v} hadj => ⟨v, hadj⟩
    symm := ⟨fun _ _ hadj => Maux.adj_symm hadj⟩
  }
  have hMmatch : M.IsMatching := by
    intro u ⟨v, huv⟩
    refine ⟨v, huv, fun w huw => ?_⟩
    exact Sum.inl.inj (hMaux.1.eq_of_adj_left huw huv)
  have huncov : (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
    have hmatch_d : ∀ v ∈ T.filter (fun v => v ∉ M.verts), ∃ i : Fin d, Maux.Adj (Sum.inl v) (Sum.inr (Sum.inl i)) := by
      intro v hv
      obtain ⟨hvT, hvM⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hvw, _⟩ := hMaux.1 (hMaux.2 (Sum.inl v))
      rcases hw : w with u | (i | j)
      · rw [hw] at hvw; exact (hvM ⟨u, hvw⟩).elim
      · rw [hw] at hvw; exact ⟨i, hvw⟩
      · rw [hw] at hvw
        have hadj : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) := hvw.adj_sub
        exact (hadj hvT).elim
    let f : {v : V // v ∈ T.filter (fun v => v ∉ M.verts)} → Fin d :=
      fun x => (hmatch_d x.1 x.2).choose
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := (hmatch_d x.1 x.2).choose_spec
      have hy := (hmatch_d y.1 y.2).choose_spec
      change Maux.Adj (Sum.inl x.1) (Sum.inr (Sum.inl (f x))) at hx
      change Maux.Adj (Sum.inl y.1) (Sum.inr (Sum.inl (f y))) at hy
      rw [hxy] at hx
      exact Sum.inl.inj (hMaux.1.eq_of_adj_right hx hy)
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  refine ⟨M, hMmatch, ?_⟩
  convert huncov

/-- From a matching in the disjointness graph of `F` leaving `d` vertices uncovered with
`F.card + d ≤ 2 * k`, construct a proper `k`-coloring of `F`. -/
lemma exists_col_of_disj_matching (F : Finset Block13) (k : ℕ)
    (G : SimpleGraph ↑F) (hG : ∀ a b : ↑F, G.Adj a b ↔ Disjoint a.1 b.1 ∧ a ≠ b)
    (M : G.Subgraph) (hM : M.IsMatching)
    (huncov : (Finset.univ.filter fun v : ↑F => v ∉ M.verts).card + F.card ≤ 2 * k) :
    ∃ c : ↑F → Fin k, ∀ A B : ↑F, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  -- Color classes: matched pairs (as 2-element Finsets) + uncovered singletons
  let U : Finset (↑F) := Finset.univ.filter fun v : ↑F => v ∉ M.verts
  let Vm : Finset (↑F) := Finset.univ.filter fun v : ↑F => v ∈ M.verts
  have hpart_v : U.card + Vm.card = F.card := by
    have hd : Disjoint U Vm := disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hu : U ∪ Vm = Finset.univ := by
      ext v; simp only [U, Vm, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
    rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_coe]
  let partner (v : ↑F) (hv : v ∈ Vm) : ↑F := (hM (mem_filter.mp hv).2).choose
  have hpartner_adj : ∀ v (hv : v ∈ Vm), M.Adj v (partner v hv) := fun v hv =>
    (hM (mem_filter.mp hv).2).choose_spec.1
  have hpartner_mem : ∀ v (hv : v ∈ Vm), partner v hv ∈ Vm := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, M.edge_vert (M.adj_symm (hpartner_adj v hv))⟩
  have hpartner_inv : ∀ v (hv : v ∈ Vm), partner (partner v hv) (hpartner_mem v hv) = v := fun v hv =>
    ((hM (mem_filter.mp (hpartner_mem v hv)).2).choose_spec.2 v (M.adj_symm (hpartner_adj v hv))).symm
  have hpartner_ne : ∀ v (hv : v ∈ Vm), partner v hv ≠ v := fun v hv heq => by
    have hadj := (hpartner_adj v hv).adj_sub
    rw [heq] at hadj
    exact G.loopless.irrefl v hadj
  let cls (v : ↑F) : Finset (↑F) :=
    if hv : v ∈ Vm then {v, partner v hv} else {v}
  let Cls : Finset (Finset (↑F)) := Finset.univ.image cls
  have hCls_card : Cls.card ≤ k := by
    let Pcls := Vm.image (fun v => cls v)
    let Ucls := U.image (fun v => cls v)
    have hsub : Cls ⊆ Pcls ∪ Ucls := by
      intro s hs; obtain ⟨v, _, rfl⟩ := mem_image.mp hs
      by_cases hv : v ∈ Vm
      · exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)⟩, rfl⟩)
    have hUcls_le : Ucls.card ≤ U.card := card_image_le
    have hPcls_le : 2 * Pcls.card = Vm.card := by
      have hfib : ∀ s ∈ Pcls, (Vm.filter fun v => cls v = s).card = 2 := by
        intro s hs; obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
        have hfeq : Vm.filter (fun w => cls w = cls v) = {v, partner v hv} := by
          ext w; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hw, hcw⟩
            have hvmem : w ∈ cls w := by dsimp only [cls]; rw [dif_pos hw]; exact mem_insert_self _ _
            rw [hcw] at hvmem; dsimp only [cls] at hvmem; rw [dif_pos hv] at hvmem
            exact mem_insert.mp hvmem |> fun h => h.imp id mem_singleton.mp
          · rintro (rfl | rfl)
            · exact ⟨hv, rfl⟩
            · refine ⟨hpartner_mem v hv, ?_⟩
              dsimp only [cls]; rw [dif_pos (hpartner_mem v hv), dif_pos hv, hpartner_inv v hv]
              ext x; simp only [mem_insert, mem_singleton]; tauto
        rw [hfeq, card_pair (hpartner_ne v hv).symm]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v => cls v) (s := Vm) (t := Pcls)
        (fun v hv => mem_image.mpr ⟨v, hv, rfl⟩)
      rw [sum_congr rfl hfib, sum_const, smul_eq_mul] at hsum; omega
    have hle : Cls.card ≤ Pcls.card + Ucls.card := (card_le_card hsub).trans (card_union_le _ _)
    dsimp only [U] at hpart_v hUcls_le
    omega
  let e : ↥Cls ≃ Fin Cls.card := Cls.equivFin
  let c : ↑F → Fin k := fun v =>
    ⟨(e ⟨cls v, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩).1,
      lt_of_lt_of_le (e ⟨cls v, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩).2 hCls_card⟩
  refine ⟨c, fun A B hne hinter heq => ?_⟩
  have hval : (c A).1 = (c B).1 := congrArg Fin.val heq
  have he_eq : e ⟨cls A, mem_image.mpr ⟨A, mem_univ _, rfl⟩⟩ = e ⟨cls B, mem_image.mpr ⟨B, mem_univ _, rfl⟩⟩ :=
    Fin.ext hval
  have hcls_eq : cls A = cls B := congrArg Subtype.val (e.injective he_eq)
  have hBmem : B ∈ cls A := by
    rw [hcls_eq]; dsimp only [cls]; split_ifs
    · exact mem_insert_self _ _
    · exact mem_singleton_self _
  dsimp only [cls] at hBmem
  split_ifs at hBmem with hA
  · rcases mem_insert.mp hBmem with hBA | hBp
    · exact hne hBA.symm
    · have hBeq : B = partner A hA := mem_singleton.mp hBp
      have hdisj := ((hG A B).mp (hBeq ▸ (hpartner_adj A hA).adj_sub)).1
      obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
  · exact hne (mem_singleton.mp hBmem).symm

/-- No `K_8` (8 pairwise-intersecting blocks in `L_3`) when `n_4 ≤ 2` (in fact `n_4 ≤ 3`). -/
lemma no_K8_of_n4_le_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC8 : C.card = 8)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) : False := by
  let dC (v : Fin 13) : ℕ := (C.filter fun b => v ∈ b).card
  obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 13)) dC univ_nonempty
  have hd_le6 : dC v0 ≤ 6 := by
    have h12 := deg_le_12_any L hsize hlin hcov v0
    have hsub : C.filter (fun b => v0 ∈ b) ⊆ (L.filter fun b => 3 ≤ b.card).filter (fun b => v0 ∈ b) :=
      filter_subset_filter _ hCL
    have := card_le_card hsub; dsimp only [dC]; omega
  by_cases hge4 : 4 ≤ dC v0
  · let Star := C.filter fun b => v0 ∈ b
    let Out := C.filter fun b => v0 ∉ b
    have hOut_card : Out.card = 8 - dC v0 := by
      have hd : Disjoint Star Out := disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Star ∪ Out = C := by ext b; simp only [Star, Out, mem_union, mem_filter]; tauto
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hC8] at hc; dsimp only [dC, Star] at *; omega
    have hOut_ge4 : ∀ b ∈ Out, dC v0 ≤ b.card := by
      intro b hb
      have hbC : b ∈ C := (mem_filter.mp hb).1
      have hbv0 : v0 ∉ b := (mem_filter.mp hb).2
      have hhit : ∀ a ∈ Star, ∃ x ∈ b, x ∈ a := fun a ha => by
        have haC : a ∈ C := (mem_filter.mp ha).1
        have hne : a ≠ b := fun h => hbv0 (h ▸ (mem_filter.mp ha).2)
        obtain ⟨x, hx⟩ := hCint a haC b hbC hne
        exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
      let f : ↑Star → ↑b := fun a => ⟨(hhit a.1 a.2).choose, (hhit a.1 a.2).choose_spec.1⟩
      have hfinj : Function.Injective f := by
        intro a1 a2 heq; apply Subtype.ext; by_contra hne
        have hx1 : (f a1).1 ∈ a1.1 := (hhit a1.1 a1.2).choose_spec.2
        have hx2 : (f a1).1 ∈ a2.1 := (congrArg Subtype.val heq) ▸ (hhit a2.1 a2.2).choose_spec.2
        have hv1 : v0 ∈ a1.1 := (mem_filter.mp a1.2).2
        have hv2 : v0 ∈ a2.1 := (mem_filter.mp a2.2).2
        have hxne : (f a1).1 ≠ v0 := fun h => hbv0 (h ▸ (f a1).2)
        have hsub : ({(f a1).1, v0} : Block13) ⊆ a1.1 ∩ a2.1 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1, hx2⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hv1, hv2⟩
        have h2 : 2 ≤ (a1.1 ∩ a2.1).card := by have := card_le_card hsub; rw [card_pair hxne] at this; exact this
        have h1 := hlin a1.1 (mem_filter.mp (hCL (mem_filter.mp a1.2).1)).1
          a2.1 (mem_filter.mp (hCL (mem_filter.mp a2.2).1)).1 hne
        omega
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    by_cases h5 : 5 ≤ dC v0
    · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Out.card)
      have h1 := hOut_ge4 b hb
      have h2 := hb4 b (mem_filter.mp (hCL (mem_filter.mp hb).1)).1
      omega
    · have h4 : dC v0 = 4 := by omega
      have hOut4 : Out ⊆ L.filter fun b => b.card = 4 := fun b hb => by
        have hbL := (mem_filter.mp (hCL (mem_filter.mp hb).1)).1
        have h1 := hOut_ge4 b hb; have h2 := hb4 b hbL
        exact mem_filter.mpr ⟨hbL, by omega⟩
      have := card_le_card hOut4; omega
  · have hd_le3 : ∀ v : Fin 13, dC v ≤ 3 := fun v => by have := hv0max v (mem_univ v); omega
    -- C has a 3-block A (since n_4 <= 2 < 8)
    have hex3 : ∃ A ∈ C, A.card = 3 := by
      by_contra hall; push Not at hall
      have hsub : C ⊆ L.filter fun b => b.card = 4 := fun b hb => by
        have hb3 := (mem_filter.mp (hCL hb)).2; have hbL := (mem_filter.mp (hCL hb)).1
        have hle4 := hb4 b hbL; have hne3 := hall b hb
        exact mem_filter.mpr ⟨hbL, by omega⟩
      have := card_le_card hsub; omega
    obtain ⟨A, hAC, hA3⟩ := hex3
    have hcovA : C.erase A ⊆ A.biUnion (fun x => (C.erase A).filter fun b => x ∈ b) := fun b hb => by
      obtain ⟨x, hx⟩ := hCint A hAC b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hb, (mem_inter.mp hx).2⟩⟩
    have hle : (C.erase A).card ≤ ∑ x ∈ A, ((C.erase A).filter fun b => x ∈ b).card :=
      (card_le_card hcovA).trans card_biUnion_le
    have hterm : ∀ x ∈ A, ((C.erase A).filter fun b => x ∈ b).card ≤ 2 := fun x hx => by
      have heq : (C.erase A).filter (fun b => x ∈ b) = (C.filter fun b => x ∈ b).erase A := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hAC, hx⟩)]
      have := hd_le3 x; dsimp only [dC] at this; omega
    have hsum_le : ∑ x ∈ A, ((C.erase A).filter fun b => x ∈ b).card ≤ 6 :=
      (sum_le_sum hterm).trans (by rw [sum_const, hA3, smul_eq_mul])
    rw [card_erase_of_mem hAC, hC8] at hle; omega

set_option maxHeartbeats 800000 in
/-- Every `K_7` in `L_3` with `n_4 ≤ 2` is a Fano plane on `F = {v | d_C(v) = 3}` (`|F| = 7`),
with `d_C(v) ≤ 1` outside `F`, `|B ∩ F| = 3` for all `B ∈ C`, and `|D ∩ F| ≤ 1` for all `D ∈ L_3 \ C`. -/
lemma Fano_of_K7_of_n4_le_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    F.card = 7 ∧
    (∀ v : Fin 13, v ∉ F → (C.filter fun b => v ∈ b).card ≤ 1) ∧
    (∀ B ∈ C, (B ∩ F).card = 3) ∧
    (∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C → (D ∩ F).card ≤ 1) := by
  let dC (v : Fin 13) : ℕ := (C.filter fun b => v ∈ b).card
  obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 13)) dC univ_nonempty
  have hd_le3 : ∀ v : Fin 13, dC v ≤ 3 := by
    intro v
    have hle0 := hv0max v (mem_univ v)
    suffices h : dC v0 ≤ 3 by omega
    by_contra hge4; push Not at hge4
    have hd_le6 : dC v0 ≤ 6 := by
      have h12 := deg_le_12_any L hsize hlin hcov v0
      have hsub : C.filter (fun b => v0 ∈ b) ⊆ (L.filter fun b => 3 ≤ b.card).filter (fun b => v0 ∈ b) :=
        filter_subset_filter _ hCL
      have := card_le_card hsub; dsimp only [dC]; omega
    let Star := C.filter fun b => v0 ∈ b
    let Out := C.filter fun b => v0 ∉ b
    have hOut_card : Out.card = 7 - dC v0 := by
      have hd : Disjoint Star Out := disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Star ∪ Out = C := by ext b; simp only [Star, Out, mem_union, mem_filter]; tauto
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hC7] at hc; dsimp only [dC, Star] at *; omega
    have hOut_ge : ∀ b ∈ Out, dC v0 ≤ b.card := fun b hb => by
      have hbC := (mem_filter.mp hb).1; have hbv0 := (mem_filter.mp hb).2
      have hhit : ∀ a ∈ Star, ∃ x ∈ b, x ∈ a := fun a ha => by
        obtain ⟨x, hx⟩ := hCint a (mem_filter.mp ha).1 b hbC (fun h => hbv0 (h ▸ (mem_filter.mp ha).2))
        exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
      let f : ↑Star → ↑b := fun a => ⟨(hhit a.1 a.2).choose, (hhit a.1 a.2).choose_spec.1⟩
      have hfinj : Function.Injective f := fun a1 a2 heq => by
        apply Subtype.ext; by_contra hne
        have hx1 : (f a1).1 ∈ a1.1 := (hhit a1.1 a1.2).choose_spec.2
        have hx2 : (f a1).1 ∈ a2.1 := by
          rw [congrArg Subtype.val heq]; exact (hhit a2.1 a2.2).choose_spec.2
        have hxne : (f a1).1 ≠ v0 := fun h => hbv0 (h ▸ (f a1).2)
        have hsub : ({(f a1).1, v0} : Block13) ⊆ a1.1 ∩ a2.1 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1, hx2⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp a1.2).2, (mem_filter.mp a2.2).2⟩
        have h2 : 2 ≤ (a1.1 ∩ a2.1).card := by have := card_le_card hsub; rw [card_pair hxne] at this; exact this
        have h1 := hlin a1.1 (mem_filter.mp (hCL (mem_filter.mp a1.2).1)).1
          a2.1 (mem_filter.mp (hCL (mem_filter.mp a2.2).1)).1 hne
        omega
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    by_cases h5 : 5 ≤ dC v0
    · obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Out.card)
      have := hOut_ge b hb; have := hb4 b (mem_filter.mp (hCL (mem_filter.mp hb).1)).1; omega
    · have h4 : dC v0 = 4 := by omega
      have hOut4 : Out ⊆ L.filter fun b => b.card = 4 := fun b hb => by
        have hbL := (mem_filter.mp (hCL (mem_filter.mp hb).1)).1
        have := hOut_ge b hb; have := hb4 b hbL; exact mem_filter.mpr ⟨hbL, by omega⟩
      have := card_le_card hOut4; omega
  -- Double count ordered pairs (a, b) in C.offDiag via their unique intersection vertex!
  have hsum_pairs : ∑ v : Fin 13, dC v * (dC v - 1) = 42 := by
    have hbij : (Finset.univ.biUnion fun v : Fin 13 => (C.filter fun b => v ∈ b).offDiag) = C.offDiag := by
      ext ⟨a, b⟩; simp only [mem_biUnion, mem_univ, true_and, mem_offDiag, mem_filter]
      constructor
      · rintro ⟨v, ⟨ha, _⟩, ⟨hb, _⟩, hne⟩; exact ⟨ha, hb, hne⟩
      · rintro ⟨ha, hb, hne⟩
        obtain ⟨v, hv⟩ := hCint a ha b hb hne
        exact ⟨v, ⟨ha, (mem_inter.mp hv).1⟩, ⟨hb, (mem_inter.mp hv).2⟩, hne⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 13)))
        (fun v : Fin 13 => (C.filter fun b => v ∈ b).offDiag) := by
      intro u _ v _ huv; rw [Function.onFun, disjoint_left]
      rintro ⟨a, b⟩ hu hv
      have hu' := mem_offDiag.mp hu; have hv' := mem_offDiag.mp hv
      have haL := (mem_filter.mp (hCL (mem_filter.mp hu'.1).1)).1
      have hbL := (mem_filter.mp (hCL (mem_filter.mp hu'.2.1).1)).1
      have hsub : ({u, v} : Block13) ⊆ a ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp hu'.1).2, (mem_filter.mp hu'.2.1).2⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp hv'.1).2, (mem_filter.mp hv'.2.1).2⟩
      have h2 : 2 ≤ (a ∩ b).card := by have := card_le_card hsub; rw [card_pair huv] at this; exact this
      have h1 := hlin a haL b hbL hu'.2.2; omega
    have hc := congrArg Finset.card hbij
    rw [card_biUnion hdisj, offDiag_card, hC7] at hc
    have hterm : ∀ v : Fin 13, (C.filter fun b => v ∈ b).offDiag.card = dC v * (dC v - 1) := fun v => by
      rw [offDiag_card]; dsimp only [dC]
      cases (C.filter fun b => v ∈ b).card with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
    rw [sum_congr rfl fun v _ => hterm v] at hc
    omega
  have hsum_deg : ∑ v : Fin 13, dC v ≤ 23 := by
    have hsw : ∑ v : Fin 13, dC v = ∑ b ∈ C, b.card := by
      dsimp only [dC]
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [hsw]
    have h4sub : C.filter (fun b => b.card = 4) ⊆ L.filter (fun b => b.card = 4) := fun b hb =>
      mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩
    have hc4 : (C.filter fun b => b.card = 4).card ≤ 2 := (card_le_card h4sub).trans hn4
    have hle : ∑ b ∈ C, b.card ≤ ∑ b ∈ C, (3 + if b.card = 4 then 1 else 0) :=
      sum_le_sum fun b hb => by have := hb4 b (mem_filter.mp (hCL hb)).1; split_ifs <;> omega
    rw [sum_add_distrib, sum_const, hC7, smul_eq_mul, sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_one] at hle
    omega
  let F := Finset.univ.filter fun v : Fin 13 => dC v = 3
  let G2 := Finset.univ.filter fun v : Fin 13 => dC v = 2
  have h62 : 6 * F.card + 2 * G2.card = 42 := by
    have heq : ∑ v : Fin 13, dC v * (dC v - 1) =
        (∑ v : Fin 13, if dC v = 3 then 6 else 0) + ∑ v : Fin 13, if dC v = 2 then 2 else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have hv := hd_le3 v
      rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
    have h1 : (∑ v : Fin 13, if dC v = 3 then 6 else 0) = 6 * F.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ v : Fin 13, if dC v = 2 then 2 else 0) = 2 * G2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [heq, h1, h2] at hsum_pairs; exact hsum_pairs
  have h32 : 3 * F.card + 2 * G2.card ≤ 23 := by
    have hle : (∑ v : Fin 13, if dC v = 3 then 3 else 0) + (∑ v : Fin 13, if dC v = 2 then 2 else 0) ≤
        ∑ v : Fin 13, dC v := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      have hv := hd_le3 v
      rcases (by omega : dC v = 0 ∨ dC v = 1 ∨ dC v = 2 ∨ dC v = 3) with h | h | h | h <;> simp [h]
    have h1 : (∑ v : Fin 13, if dC v = 3 then 3 else 0) = 3 * F.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ v : Fin 13, if dC v = 2 then 2 else 0) = 2 * G2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2] at hle; omega
  have hF7 : F.card = 7 := by omega
  have hG0 : G2.card = 0 := by omega
  have hnotF : ∀ v : Fin 13, v ∉ F → dC v ≤ 1 := fun v hv => by
    have hv3 : dC v ≠ 3 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
    have hv2 : dC v ≠ 2 := fun h => by
      have : 0 < G2.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
    have := hd_le3 v; omega
  have hBF3 : ∀ B ∈ C, (B ∩ F).card = 3 := by
    have hge3 : ∀ B ∈ C, 3 ≤ (B ∩ F).card := fun B hBC => by
      have hcovB : C.erase B ⊆ (B ∩ F).biUnion (fun x => (C.erase B).filter fun a => x ∈ a) := fun a ha => by
        obtain ⟨x, hx⟩ := hCint B hBC a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm
        have hxF : x ∈ F := by
          by_contra hxnF
          have hle1 := hnotF x hxnF
          have hsub : ({B, a} : Finset Block13) ⊆ C.filter fun b => x ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨hBC, (mem_inter.mp hx).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨mem_of_mem_erase ha, (mem_inter.mp hx).2⟩
          have h2 : 2 ≤ dC x := by have := card_le_card hsub; rw [card_pair (ne_of_mem_erase ha).symm] at this; exact this
          omega
        exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxF⟩, mem_filter.mpr ⟨ha, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hcovB).trans card_biUnion_le
      have hterm : ∀ x ∈ B ∩ F, ((C.erase B).filter fun a => x ∈ a).card ≤ 2 := fun x hx => by
        have heq : (C.erase B).filter (fun a => x ∈ a) = (C.filter fun a => x ∈ a).erase B := by
          ext a; simp only [mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hBC, (mem_inter.mp hx).1⟩)]
        have hx3 := (mem_filter.mp (mem_inter.mp hx).2).2; dsimp only [dC] at hx3; omega
      have hsum_le := (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul])
      rw [card_erase_of_mem hBC, hC7] at hle; omega
    have hsum21 : ∑ B ∈ C, (B ∩ F).card = 21 := by
      have h1 : ∀ B ∈ C, (B ∩ F).card = ∑ v ∈ F, if v ∈ B then 1 else 0 := fun B _ => by
        rw [← card_filter, filter_mem_eq_inter, inter_comm]
      have h2 : ∀ v ∈ F, (∑ B ∈ C, if v ∈ B then 1 else 0) = 3 := fun v hv => by
        rw [← card_filter]
        have hv3 := (mem_filter.mp hv).2
        dsimp only [dC] at hv3
        exact hv3
      calc ∑ B ∈ C, (B ∩ F).card
          = ∑ B ∈ C, ∑ v ∈ F, if v ∈ B then 1 else 0 := sum_congr rfl h1
        _ = ∑ v ∈ F, ∑ B ∈ C, if v ∈ B then 1 else 0 := sum_comm
        _ = ∑ _v ∈ F, 3 := sum_congr rfl h2
        _ = 21 := by rw [sum_const, hF7, smul_eq_mul]
    intro B hBC
    by_contra hne3
    have hgt : 4 ≤ (B ∩ F).card := by have := hge3 B hBC; omega
    have hrest : ∑ a ∈ C.erase B, (a ∩ F).card ≥ 3 * (C.erase B).card := by
      calc 3 * (C.erase B).card = ∑ _a ∈ C.erase B, 3 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ ∑ a ∈ C.erase B, (a ∩ F).card := sum_le_sum fun a ha => hge3 a (mem_of_mem_erase ha)
    rw [card_erase_of_mem hBC, hC7] at hrest
    have hsplit := add_sum_erase C (fun a => (a ∩ F).card) hBC
    omega
  refine ⟨hF7, hnotF, hBF3, ?_⟩
  -- Every pair of distinct vertices in F is covered by a block of C!
  have hF_cov : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∃ B ∈ C, u ∈ B ∧ v ∈ B := by
    have hbij : (C.biUnion fun B => (B ∩ F).offDiag) = F.offDiag := by
      apply eq_of_subset_of_card_le
      · exact biUnion_subset.mpr fun B _ p hp =>
          mem_offDiag.mpr ⟨(mem_inter.mp (mem_offDiag.mp hp).1).2,
            (mem_inter.mp (mem_offDiag.mp hp).2.1).2, (mem_offDiag.mp hp).2.2⟩
      · have hdisj : Set.PairwiseDisjoint (↑C) (fun B : Block13 => (B ∩ F).offDiag) := by
          intro B1 h1 B2 h2 hne; rw [Function.onFun, disjoint_left]
          rintro ⟨u, v⟩ hu hv
          have hu' := mem_offDiag.mp hu; have hv' := mem_offDiag.mp hv
          have hsub : ({u, v} : Block13) ⊆ B1 ∩ B2 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨(mem_inter.mp hu'.1).1, (mem_inter.mp hv'.1).1⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hu'.2.1).1, (mem_inter.mp hv'.2.1).1⟩
          have h2c : 2 ≤ (B1 ∩ B2).card := by have := card_le_card hsub; rw [card_pair hu'.2.2] at this; exact this
          have h1c := hlin B1 (mem_filter.mp (hCL h1)).1 B2 (mem_filter.mp (hCL h2)).1 hne; omega
        rw [card_biUnion hdisj, offDiag_card, hF7]
        have hterm : ∀ B ∈ C, (B ∩ F).offDiag.card = 6 := fun B hBC => by
          rw [offDiag_card, hBF3 B hBC]
        rw [sum_congr rfl hterm, sum_const, hC7, smul_eq_mul]
    intro u hu v hv huv
    have hmem : (u, v) ∈ C.biUnion (fun B => (B ∩ F).offDiag) := by
      rw [hbij]; exact mem_offDiag.mpr ⟨hu, hv, huv⟩
    obtain ⟨B, hBC, hBuv⟩ := mem_biUnion.mp hmem
    have h' := mem_offDiag.mp hBuv
    exact ⟨B, hBC, (mem_inter.mp h'.1).1, (mem_inter.mp h'.2.1).1⟩
  intro D hDL3 hDnC
  by_contra hgt; push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
  obtain ⟨B, hBC, huB, hvB⟩ := hF_cov u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 huv
  have hne : D ≠ B := fun h => hDnC (h ▸ hBC)
  have hsub : ({u, v} : Block13) ⊆ D ∩ B := fun z hz => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_inter.mpr ⟨(mem_inter.mp hu).1, huB⟩
    · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hvB⟩
  have h2 : 2 ≤ (D ∩ B).card := by have := card_le_card hsub; rw [card_pair huv] at this; exact this
  have h1 := hlin D (mem_filter.mp hDL3).1 B (mem_filter.mp (hCL hBC)).1 hne
  omega

/-- Helper: in any linear space with `b.card ≤ 4` and a Fano `K_7` (`C ⊆ L_3`, `F = {v | d_C(v) = 3}`),
every `v ∈ F` has `d_E(v) ≤ 3` (where `E = L_3 \ C`). -/
lemma Fano_deg_E_le3 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (v : Fin 13) (hv3 : (C.filter fun b => v ∈ b).card = 3) :
    (((L.filter fun b => 3 ≤ b.card) \ C).filter fun b => v ∈ b).card ≤ 3 := by
  have h12 := deg_le_12_any L hsize hlin hcov v
  let L3 := L.filter fun b => 3 ≤ b.card
  have hdisj : Disjoint (C.filter fun b => v ∈ b) ((L3 \ C).filter fun b => v ∈ b) :=
    disjoint_left.mpr fun b h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  have hsub : (C.filter fun b => v ∈ b) ∪ ((L3 \ C).filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b := by
    intro b hb; rcases mem_union.mp hb with h1 | h2
    · exact mem_filter.mpr ⟨hCL (mem_filter.mp h1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h2).1).1, (mem_filter.mp h2).2⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hv3] at hle
  dsimp only [L3] at hle
  omega

set_option maxHeartbeats 1200000 in
private lemma Fano_Hall_fail_c4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (eC : ↑C ≃ Fin 7)
    (hHall_fail : ¬ ∀ S : Finset ↑((L.filter fun b => 3 ≤ b.card) \ C),
      S.card ≤ (S.biUnion fun D => Finset.univ.filter fun c : Fin 7 => Disjoint D.1 (eC.symm c).1).card) :
    (C.filter fun B => B.card = 4).card = 2 ∧
    ((L.filter fun b => 3 ≤ b.card) \ C).card = 6 ∧
    ∃ c1 c2 : Fin 7, c1 ≠ c2 ∧
      (eC.symm c1).1 ∈ C.filter (fun B => B.card = 4) ∧
      (eC.symm c2).1 ∈ C.filter (fun B => B.card = 4) ∧
      ∀ D ∈ (L.filter fun b => 3 ≤ b.card) \ C,
        (D ∩ (eC.symm c1).1).Nonempty ∧ (D ∩ (eC.symm c2).1).Nonempty := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let E := L3 \ C
  have hE_le6 : E.card ≤ 6 := by
    have := card_sdiff_of_subset hCL; dsimp only [E, L3] at *; omega
  have hFano := Fano_of_K7_of_n4_le_2 L hsize hlin hcov hb4 hn4 C hCL hC7 hCint
  let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  obtain ⟨hF7, hnotF, hBF3, hDF1⟩ := hFano
  change F.card = 7 at hF7
  change ∀ v : Fin 13, v ∉ F → (C.filter fun b => v ∈ b).card ≤ 1 at hnotF
  change ∀ B ∈ C, (B ∩ F).card = 3 at hBF3
  change ∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1 at hDF1
  -- Bijection C ≃ Fin 7
  let Bof (c : Fin 7) : Block13 := (eC.symm c).1
  have hBof_mem : ∀ c : Fin 7, Bof c ∈ C := fun c => (eC.symm c).2
  have hBof_inj : Function.Injective Bof := fun c1 c2 h => eC.symm.injective (Subtype.ext h)
  -- Available colors in Fin 7 for each D ∈ E
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (Bof c)
  let hitC (D : Block13) : Finset Block13 := C.filter fun B => (D ∩ B).Nonempty
  have havail_card : ∀ D : Block13, (avail D).card + (hitC D).card = 7 := fun D => by
    have hbij : (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty).card = (hitC D).card := by
      refine card_bij (fun c _ => Bof c)
        (fun c hc => mem_filter.mpr ⟨hBof_mem c, (mem_filter.mp hc).2⟩)
        (fun c1 _ c2 _ h => hBof_inj h)
        (fun B hB => ⟨eC ⟨B, (mem_filter.mp hB).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Bof] using (mem_filter.mp hB).2⟩, by simp [Bof]⟩)
    have hdisj : Disjoint (avail D) (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨x, hx⟩ := (mem_filter.mp h2).2
        exact disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hun : avail D ∪ (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) = Finset.univ := by
      ext c; simp only [avail, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : (D ∩ Bof c).Nonempty
      · exact Or.inr h
      · exact Or.inl (disjoint_left.mpr fun x hx1 hx2 => h ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩)
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, hbij, card_univ, Fintype.card_fin] at hc
    exact hc
  -- Helper: bound # of blocks in E hitting two distinct blocks B1, B2 ∈ C!
  -- Each B ∈ C has B \ F of card <= 1 (and = 0 iff B.card = 3).
  have hB_sdiff_F : ∀ B ∈ C, (B \ F).card = B.card - 3 := fun B hBC => by
    have h1 := card_sdiff_add_card_inter B F; rw [hBF3 B hBC] at h1; omega
  -- Count of upgraded (4-block) lines in C is <= 2!
  let C4 := C.filter fun B => B.card = 4
  have hC4_le2 : C4.card ≤ 2 := by
    have hsub : C4 ⊆ L.filter fun b => b.card = 4 := fun B hB =>
      mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hB).1)).1, (mem_filter.mp hB).2⟩
    exact (card_le_card hsub).trans hn4
  -- Every block D ∈ E hits at most 3 blocks of C inside F, and at most 1 block of C at each vertex of D \ F
  -- (actually at most C4.card blocks of C outside F, and at most 1 block of E can contain 2 distinct upgraded vertices!).
  have hhit_le_5 : ∀ D ∈ E, (hitC D).card ≤ 3 + C4.card := fun D hDE => by
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hsub : hitC D ⊆ (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ∪ C4 := fun B hB => by
      have hBC := (mem_filter.mp hB).1
      obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
      by_cases hxF : x ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hBC, ?_⟩)
        have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
        have hs := hB_sdiff_F B hBC
        have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
        omega
    have hF_le3 : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
      by_cases hem : (D ∩ F).Nonempty
      · obtain ⟨x, hx⟩ := hem
        have hxF : x ∈ F := (mem_inter.mp hx).2
        have huniq : ∀ y ∈ D ∩ F, y = x := fun y hy => by
          by_contra hne
          have h2 : 2 ≤ (D ∩ F).card := by
            have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
            rw [card_pair hne] at this; exact this
          have := hDF1 D hDL3 hDnC; omega
        have hsubx : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
          obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
          have hyDF : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [huniq y hyDF] at hy
          exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
        exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
      · rw [not_nonempty_iff_eq_empty] at hem
        have hemp : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) = ∅ := by
          ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
          rintro _ ⟨y, hy⟩
          have : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [hem] at this; exact notMem_empty y this
        rw [hemp, card_empty]; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Helper: any two distinct blocks B1, B2 ∈ C share a unique vertex v* ∈ F!
  have hC_inter_F : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → ∃ v ∈ F, v ∈ B1 ∧ v ∈ B2 ∧
      ∀ w, w ∈ B1 → w ∈ B2 → w = v := fun B1 h1 B2 h2 hne => by
    obtain ⟨v, hv⟩ := hCint B1 h1 B2 h2 hne
    have hv1 : v ∈ B1 := (mem_inter.mp hv).1
    have hv2 : v ∈ B2 := (mem_inter.mp hv).2
    have hvF : v ∈ F := by
      by_contra hvnF
      have hle1 := hnotF v hvnF
      have hsub : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => v ∈ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨h1, hv1⟩
        · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨h2, hv2⟩
      have h2c : 2 ≤ (C.filter fun b => v ∈ b).card := by
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      omega
    refine ⟨v, hvF, hv1, hv2, fun w hw1 hw2 => ?_⟩
    by_contra hwnv
    have hsub : ({w, v} : Block13) ⊆ B1 ∩ B2 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hw1, hw2⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hv1, hv2⟩
    have h2c : 2 ≤ (B1 ∩ B2).card := by have := card_le_card hsub; rw [card_pair hwnv] at this; exact this
    have h1c := hlin B1 (mem_filter.mp (hCL h1)).1 B2 (mem_filter.mp (hCL h2)).1 hne
    omega
  -- Helper: at most 1 block in E contains two distinct vertices {u1, u2}
  have hE_pair_le1 : ∀ u1 u2 : Fin 13, u1 ≠ u2 → (E.filter fun D => u1 ∈ D ∧ u2 ∈ D).card ≤ 1 := fun u1 u2 hne =>
    card_le_one.mpr fun D1 h1 D2 h2 => by
      by_contra hDne
      have hsub : ({u1, u2} : Block13) ⊆ D1 ∩ D2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
      have h2c : 2 ≤ (D1 ∩ D2).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have h1c := hlin D1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
        D2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hDne
      omega
  -- Helper: for any B1 ≠ B2 ∈ C, count of D ∈ E hitting BOTH B1 and B2!
  -- If B1 ∉ C4 ∧ B2 ∉ C4: every such D must contain v* = B1 ∩ B2 ∈ F (since |D ∩ F| ≤ 1!), so <= 3!
  -- If B1 ∈ C4 ∧ B2 ∉ C4: D either contains v* (<= 3) or contains u1 ∈ B1\F AND some x ∈ (B2 ∩ F)\{v*} (card 2, <= 2!), total <= 5!
  have hhit_both_no4 : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → B1 ∉ C4 → B2 ∉ C4 →
      (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty).card ≤ 3 := by
    intro B1 h1 B2 h2 hne h1n4 h2n4
    obtain ⟨v, hvF, hv1, hv2, hvuniq⟩ := hC_inter_F B1 h1 B2 h2 hne
    have hB1F : B1 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B1 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B1 h1; have hle4 := hb4 B1 (mem_filter.mp (hCL h1)).1
      exact h1n4 (mem_filter.mpr ⟨h1, by omega⟩)
    have hB2F : B2 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B2 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B2 h2; have hle4 := hb4 B2 (mem_filter.mp (hCL h2)).1
      exact h2n4 (mem_filter.mpr ⟨h2, by omega⟩)
    have hsub : (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty) ⊆ E.filter fun D => v ∈ D := by
      intro D hD
      obtain ⟨hDE, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := mem_filter.mp hD
      have hx1D := (mem_inter.mp hx1).1; have hx1B := (mem_inter.mp hx1).2
      have hx2D := (mem_inter.mp hx2).1; have hx2B := (mem_inter.mp hx2).2
      have hx12 : x1 = x2 := by
        by_contra hne12
        have hsub2 : ({x1, x2} : Block13) ⊆ D ∩ F := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1D, hB1F hx1B⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hx2D, hB2F hx2B⟩
        have h2c : 2 ≤ (D ∩ F).card := by have := card_le_card hsub2; rw [card_pair hne12] at this; exact this
        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
      have hx1eq : x1 = v := hvuniq x1 hx1B (hx12 ▸ hx2B)
      exact mem_filter.mpr ⟨hDE, hx1eq ▸ hx1D⟩
    exact (card_le_card hsub).trans (Fano_deg_E_le3 L hsize hlin hcov C hCL v (mem_filter.mp hvF).2)
  have hhit_both_one4 : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → B1 ∈ C4 → B2 ∉ C4 →
      (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty).card ≤ 5 := by
    intro B1 h1 B2 h2 hne h14 h2n4
    obtain ⟨v, hvF, hv1, hv2, hvuniq⟩ := hC_inter_F B1 h1 B2 h2 hne
    have hB2F : B2 ⊆ F := fun x hx => by
      by_contra hxF
      have hpos : 0 < (B2 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
      have hs := hB_sdiff_F B2 h2; have hle4 := hb4 B2 (mem_filter.mp (hCL h2)).1
      exact h2n4 (mem_filter.mpr ⟨h2, by omega⟩)
    have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 h1, (mem_filter.mp h14).2]
    obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
    have hu1_in : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
    have hu1B1 : u1 ∈ B1 := (mem_sdiff.mp hu1_in).1
    have hu1nF : u1 ∉ F := (mem_sdiff.mp hu1_in).2
    have hsub : (E.filter fun D => (D ∩ B1).Nonempty ∧ (D ∩ B2).Nonempty) ⊆
        (E.filter fun D => v ∈ D) ∪ ((B2.erase v).biUnion fun y => E.filter fun D => u1 ∈ D ∧ y ∈ D) := by
      intro D hD
      obtain ⟨hDE, ⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := mem_filter.mp hD
      have hx1D := (mem_inter.mp hx1).1; have hx1B := (mem_inter.mp hx1).2
      have hx2D := (mem_inter.mp hx2).1; have hx2B := (mem_inter.mp hx2).2
      by_cases hx1F : x1 ∈ F
      · have hx12 : x1 = x2 := by
          by_contra hne12
          have hsub2 : ({x1, x2} : Block13) ⊆ D ∩ F := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨hx1D, hx1F⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hx2D, hB2F hx2B⟩
          have h2c : 2 ≤ (D ∩ F).card := by have := card_le_card hsub2; rw [card_pair hne12] at this; exact this
          have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
        exact mem_union_left _ (mem_filter.mpr ⟨hDE, (hvuniq x1 hx1B (hx12 ▸ hx2B)) ▸ hx1D⟩)
      · have hx1u1 : x1 = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨hx1B, hx1F⟩)
        by_cases hx2v : x2 = v
        · exact mem_union_left _ (mem_filter.mpr ⟨hDE, hx2v ▸ hx2D⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨x2, mem_erase.mpr ⟨hx2v, hx2B⟩,
            mem_filter.mpr ⟨hDE, hx1u1 ▸ hx1D, hx2D⟩⟩)
    have hB2_card : B2.card = 3 := by
      have h1 := (mem_filter.mp (hCL h2)).2; have h2' := hb4 B2 (mem_filter.mp (hCL h2)).1
      have hne4 : B2.card ≠ 4 := fun h => h2n4 (mem_filter.mpr ⟨h2, h⟩)
      omega
    have hbi_le : ((B2.erase v).biUnion fun y => E.filter fun D => u1 ∈ D ∧ y ∈ D).card ≤ 2 := by
      refine card_biUnion_le.trans ?_
      have hterm : ∀ y ∈ B2.erase v, (E.filter fun D => u1 ∈ D ∧ y ∈ D).card ≤ 1 := fun y hy =>
        hE_pair_le1 u1 y (fun h => hu1nF (h ▸ hB2F (mem_of_mem_erase hy)))
      exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hv2, hB2_card, smul_eq_mul])
    have hv_le : (E.filter fun b => v ∈ b).card ≤ 3 := Fano_deg_E_le3 L hsize hlin hcov C hCL v (mem_filter.mp hvF).2
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hHall : ¬ ∀ S : Finset ↑E, S.card ≤ (S.biUnion fun D => avail D.1).card := hHall_fail
  push Not at hHall
  obtain ⟨S, hSbad⟩ := hHall
  let U : Finset (Fin 7) := S.biUnion fun D => avail D.1
  have hU_lt_S : U.card < S.card := hSbad
  let Miss : Finset (Fin 7) := Finset.univ \ U
  have hU_add_Miss : U.card + Miss.card = 7 := by
    have := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) U
    rw [univ_inter, card_univ, Fintype.card_fin] at this; dsimp only [Miss]; omega
  have hS_le6 : S.card ≤ 6 := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_coe]; exact hE_le6)
  have hS_pos : 0 < S.card := by omega
  obtain ⟨D0, hD0S⟩ := card_pos.mp hS_pos
  have hU_ge2 : 2 ≤ U.card := by
    have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
    have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
  -- Every c ∈ Miss is hit by EVERY D ∈ S!
  have hMiss_hit : ∀ c ∈ Miss, ∀ D ∈ S, (D.1 ∩ Bof c).Nonempty := fun c hc D hDS => by
    by_contra hnd
    have hdisj : Disjoint D.1 (Bof c) := disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hcU : c ∈ U := mem_biUnion.mpr ⟨D, hDS, mem_filter.mpr ⟨mem_univ c, hdisj⟩⟩
    exact (mem_sdiff.mp hc).2 hcU
  -- Image of S in E has card S.card
  let SE : Finset Block13 := S.image Subtype.val
  have hSE_card : SE.card = S.card := card_image_of_injective S Subtype.val_injective
  have hSE_sub : SE ⊆ E := fun D hD => by obtain ⟨d, _, rfl⟩ := mem_image.mp hD; exact d.2
  -- Note Miss.card >= 2 (since U.card < S.card <= 6 => U.card <= 5 => Miss.card >= 2)
  have hMiss_ge2 : 2 ≤ Miss.card := by omega
  -- Prove Miss ⊆ {c | Bof c ∈ C4}!
  have hMiss_sub_C4 : ∀ c ∈ Miss, Bof c ∈ C4 := by
    intro c1 hc1
    by_contra hc1n4
    obtain ⟨c2, hc2, hc12⟩ := exists_mem_ne (by omega : 1 < Miss.card) c1
    by_cases hc24 : Bof c2 ∈ C4
    · -- Bof c2 ∈ C4, Bof c1 ∉ C4 => |SE| <= 5!
      have hSE_le5 : SE.card ≤ 5 := by
        have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c2).Nonempty ∧ (D ∩ Bof c1).Nonempty := fun D hD => by
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          exact mem_filter.mpr ⟨d.2, hMiss_hit c2 hc2 d hdS, hMiss_hit c1 hc1 d hdS⟩
        exact (card_le_card hsub).trans (hhit_both_one4 (Bof c2) (hBof_mem c2) (Bof c1) (hBof_mem c1)
          (fun h => hc12 (hBof_inj h)) hc24 hc1n4)
      -- Since |S| <= 5, U.card <= 4, so Miss.card >= 3!
      have hMiss_ge3 : 3 ≤ Miss.card := by omega
      -- If there is a 2nd non-C4 color c3 ∈ Miss \ {c1}, hhit_both_no4 gives |SE| <= 3!
      by_cases hex3 : ∃ c3 ∈ Miss, c3 ≠ c1 ∧ Bof c3 ∉ C4
      · obtain ⟨c3, hc3, hc31, hc3n4⟩ := hex3
        have hSE_le3 : SE.card ≤ 3 := by
          have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c3).Nonempty := fun D hD => by
            obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            exact mem_filter.mpr ⟨d.2, hMiss_hit c1 hc1 d hdS, hMiss_hit c3 hc3 d hdS⟩
          exact (card_le_card hsub).trans (hhit_both_no4 (Bof c1) (hBof_mem c1) (Bof c3) (hBof_mem c3)
            (fun h => hc31 (hBof_inj h).symm) hc1n4 hc3n4)
        -- Then |S| = 3, U.card = 2, Miss.card = 5 => at least 3 non-C4 colors in Miss, wait:
        -- Even simpler: |S| = 3 => U.card = 2 => EVERY D ∈ S hits >= 5 colors of C (in Miss!),
        -- so EVERY D ∈ S hits BOTH C4 colors outside F (else |hitC D| <= 4 => |avail D| >= 3 <= |U|)!
        -- Thus all 3 blocks of SE contain {u1, u2}, contradicting hE_pair_le1!
        have hS3 : S.card = 3 := by omega
        have hU2 : U.card = 2 := by omega
        have hMiss5 : Miss.card = 5 := by omega
        -- Since C4.card <= 2 and Miss.card = 5, every D ∈ S has hitC D >= 5 => C4.card = 2 and every D ∈ SE
        -- contains BOTH unique vertices u1 ∈ B1\F and u2 ∈ B2\F!
        have hC4_eq2 : C4.card = 2 := by
          have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
          have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
        obtain ⟨B1, B2, hB12, hC4eq⟩ := card_eq_two.mp hC4_eq2
        have hB1C4 : B1 ∈ C4 := hC4eq ▸ mem_insert_self B1 {B2}
        have hB2C4 : B2 ∈ C4 := hC4eq ▸ mem_insert_of_mem (mem_singleton_self B2)
        have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 (mem_filter.mp hB1C4).1, (mem_filter.mp hB1C4).2]
        have hB2s : (B2 \ F).card = 1 := by rw [hB_sdiff_F B2 (mem_filter.mp hB2C4).1, (mem_filter.mp hB2C4).2]
        obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
        obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB2s
        have hu12 : u1 ≠ u2 := by
          intro heq
          have hu1m : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
          have hu2m : u1 ∈ B2 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
          have hle1 := hnotF u1 (mem_sdiff.mp hu1m).2
          have hsub2 : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨(mem_filter.mp hB1C4).1, (mem_sdiff.mp hu1m).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨(mem_filter.mp hB2C4).1, (mem_sdiff.mp hu2m).1⟩
          have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
            have := card_le_card hsub2; rw [card_pair hB12] at this; exact this
          omega
        -- Every D ∈ SE must contain u1 AND u2 (else hitC D <= 4 => avail D >= 3 => U.card >= 3)!
        have hSE_u12 : SE ⊆ E.filter fun D => u1 ∈ D ∧ u2 ∈ D := by
          intro D hD
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          have hDhit5 : 5 ≤ (hitC d.1).card := by
            have h1 := havail_card d.1
            have h2 : (avail d.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E => avail x.1) hdS)
            omega
          refine mem_filter.mpr ⟨d.2, ?_, ?_⟩
          · by_contra hu1nD
            have hsub1 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B2} := fun B hB => by
              have hBC := (mem_filter.mp hB).1
              obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
              by_cases hxF : x ∈ F
              · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
              · have hBC4 : B ∈ C4 := by
                  have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                  have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                  exact mem_filter.mpr ⟨hBC, by omega⟩
                rw [hC4eq] at hBC4
                rcases mem_insert.mp hBC4 with rfl | hB2'
                · have hxu1 : x = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)
                  exact absurd (hxu1 ▸ (mem_inter.mp hx).1) hu1nD
                · exact mem_union_right _ hB2'
            have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
              by_cases hem : (d.1 ∩ F).Nonempty
              · obtain ⟨x, hx⟩ := hem
                have hxF := (mem_inter.mp hx).2
                have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
                  by_contra hne
                  have h2c : 2 ≤ (d.1 ∩ F).card := by
                    have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                    rw [card_pair hne] at this; exact this
                  have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
                  obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
                  rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
                  exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
                exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
              · rw [not_nonempty_iff_eq_empty] at hem
                have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
                  ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
                  rintro _ ⟨y, hy⟩
                  have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
                  rw [hem] at this; exact notMem_empty y this
                rw [hemp, card_empty]; omega
            have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub1).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
            omega
          · by_contra hu2nD
            have hsub2 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B1} := fun B hB => by
              have hBC := (mem_filter.mp hB).1
              obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
              by_cases hxF : x ∈ F
              · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
              · have hBC4 : B ∈ C4 := by
                  have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                  have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                  exact mem_filter.mpr ⟨hBC, by omega⟩
                rw [hC4eq] at hBC4
                rcases mem_insert.mp hBC4 with rfl | hB2'
                · exact mem_union_right _ (mem_singleton_self _)
                · rw [mem_singleton.mp hB2'] at hx
                  have hxu2 : x = u2 := mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)
                  exact absurd (hxu2 ▸ (mem_inter.mp hx).1) hu2nD
            have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
              by_cases hem : (d.1 ∩ F).Nonempty
              · obtain ⟨x, hx⟩ := hem
                have hxF := (mem_inter.mp hx).2
                have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
                  by_contra hne
                  have h2c : 2 ≤ (d.1 ∩ F).card := by
                    have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                    rw [card_pair hne] at this; exact this
                  have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
                  obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
                  rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
                  exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
                exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
              · rw [not_nonempty_iff_eq_empty] at hem
                have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
                  ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
                  rintro _ ⟨y, hy⟩
                  have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
                  rw [hem] at this; exact notMem_empty y this
                rw [hemp, card_empty]; omega
            have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub2).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
            omega
        have hle1 := (card_le_card hSE_u12).trans (hE_pair_le1 u1 u2 hu12)
        omega
      · -- Every c3 ∈ Miss.erase c1 has Bof c3 ∈ C4! Since Miss.card >= 3 and C4.card <= 2:
        -- Miss.card = 3, U.card = 4, S.card = 5, C4.card = 2, and Miss = {c1, c2, c3} with Bof c2, Bof c3 ∈ C4!
        push Not at hex3
        have hMiss_sub : (Miss.erase c1).image Bof ⊆ C4 := fun B hB => by
          obtain ⟨c3, hc3, rfl⟩ := mem_image.mp hB
          exact hex3 c3 (mem_of_mem_erase hc3) (ne_of_mem_erase hc3)
        have hMle3 : Miss.card ≤ 3 := by
          have h1 := card_le_card hMiss_sub
          rw [card_image_of_injective _ hBof_inj, card_erase_of_mem hc1] at h1; omega
        have hMiss3 : Miss.card = 3 := by omega
        have hS5 : S.card = 5 := by omega
        have hU4 : U.card = 4 := by omega
        have hC4_eq2 : C4.card = 2 := by
          have h1 := card_le_card hMiss_sub
          rw [card_image_of_injective _ hBof_inj, card_erase_of_mem hc1] at h1; omega
        obtain ⟨c3, hc3m, hc31, hc32⟩ : ∃ c3 ∈ Miss, c3 ≠ c1 ∧ c3 ≠ c2 := by
          have hpos : 0 < ((Miss.erase c1).erase c2).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hc12, hc2⟩), card_erase_of_mem hc1]; omega
          obtain ⟨c3, hc3⟩ := card_pos.mp hpos
          exact ⟨c3, mem_of_mem_erase (mem_of_mem_erase hc3),
            ne_of_mem_erase (mem_of_mem_erase hc3), ne_of_mem_erase hc3⟩
        have hc34 : Bof c3 ∈ C4 := hex3 c3 hc3m hc31
        -- Every D ∈ SE hits Bof c1 (non-C4, <= 3 verts in F), Bof c2 (C4, has u1), AND Bof c3 (C4, has u2)!
        -- Let v12 = Bof c1 ∩ Bof c2 ∈ F and v13 = Bof c1 ∩ Bof c3 ∈ F.
        -- Actually: Bof c1 ⊆ F (3 verts), and D ∈ SE hits Bof c1 in x ∈ Bof c1 (unique point of D ∩ F!).
        -- If x = v12 (= Bof c1 ∩ Bof c2): <= 3 blocks of E through v12!
        -- Wait: if x ≠ v12, D hits Bof c2 ONLY at u1 ∈ Bof c2 \ F!
        --   And if x ≠ v13, D ALSO hits Bof c3 ONLY at u2 ∈ Bof c3 \ F (<= 1 block containing {u1, u2}!).
        --   And if x = v13 (≠ v12): D contains {u1, v13} (<= 1 block by hE_pair_le1!).
        -- Total <= 3 + 1 + 1 = 5 — wait if v12 = v13, then x ≠ v12 forces BOTH u1 and u2 (<= 1), so 3 + 1 = 4 < 5!
        -- And if v12 ≠ v13, can D contain v12 AND hit Bof c3? ONLY at u2 (<= 1 block containing {v12, u2}!)!
        -- SO |SE| <= 1 ({v12, u2}) + 1 ({u1, v13}) + 1 ({u1, u2}) = 3 < 5!!
        obtain ⟨v12, hv12F, hv12_1, hv12_2, hv12u⟩ := hC_inter_F (Bof c1) (hBof_mem c1) (Bof c2) (hBof_mem c2) (fun h => hc12 (hBof_inj h).symm)
        obtain ⟨v13, hv13F, hv13_1, hv13_3, hv13u⟩ := hC_inter_F (Bof c1) (hBof_mem c1) (Bof c3) (hBof_mem c3) (fun h => hc31 (hBof_inj h).symm)
        have hB1F : Bof c1 ⊆ F := fun x hx => by
          by_contra hxF
          have hpos : 0 < (Bof c1 \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
          have hs := hB_sdiff_F (Bof c1) (hBof_mem c1); have hle4 := hb4 (Bof c1) (mem_filter.mp (hCL (hBof_mem c1))).1
          exact hc1n4 (mem_filter.mpr ⟨hBof_mem c1, by omega⟩)
        have hB2s : (Bof c2 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c2), (mem_filter.mp hc24).2]
        have hB3s : (Bof c3 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c3), (mem_filter.mp hc34).2]
        obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB2s
        obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB3s
        have hu1nF : u1 ∉ F := (mem_sdiff.mp (hu1eq ▸ mem_singleton_self u1)).2
        have hu2nF : u2 ∉ F := (mem_sdiff.mp (hu2eq ▸ mem_singleton_self u2)).2
        have hu12 : u1 ≠ u2 := by
          intro heq
          have hu1m : u1 ∈ Bof c2 \ F := hu1eq ▸ mem_singleton_self u1
          have hu2m : u1 ∈ Bof c3 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
          have hle1 := hnotF u1 hu1nF
          have hsub2 : ({Bof c2, Bof c3} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz'
            · exact mem_filter.mpr ⟨hBof_mem c2, (mem_sdiff.mp hu1m).1⟩
            · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨hBof_mem c3, (mem_sdiff.mp hu2m).1⟩
          have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
            have := card_le_card hsub2; rw [card_pair (fun h => hc32 (hBof_inj h).symm)] at this; exact this
          omega
        by_cases hv123 : v12 = v13
        · have hsub : SE ⊆ (E.filter fun D => v12 ∈ D) ∪ (E.filter fun D => u1 ∈ D ∧ u2 ∈ D) := by
            intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            obtain ⟨x1, hx1⟩ := hMiss_hit c1 hc1 d hdS
            obtain ⟨x2, hx2⟩ := hMiss_hit c2 hc2 d hdS
            obtain ⟨x3, hx3⟩ := hMiss_hit c3 hc3m d hdS
            have hx1F : x1 ∈ F := hB1F (mem_inter.mp hx1).2
            by_cases hx1v : x1 = v12
            · exact mem_union_left _ (mem_filter.mpr ⟨d.2, hx1v ▸ (mem_inter.mp hx1).1⟩)
            · refine mem_union_right _ (mem_filter.mpr ⟨d.2, ?_, ?_⟩)
              · by_cases hx2F : x2 ∈ F
                · have hx12 : x1 = x2 := by
                    by_contra hne
                    have h2c : 2 ≤ (d.1 ∩ F).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).1, hx2F⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                  exact absurd (hv12u x1 (mem_inter.mp hx1).2 (hx12 ▸ (mem_inter.mp hx2).2)) hx1v
                · have : x2 = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, hx2F⟩)
                  exact this ▸ (mem_inter.mp hx2).1
              · by_cases hx3F : x3 ∈ F
                · have hx13 : x1 = x3 := by
                    by_contra hne
                    have h2c : 2 ≤ (d.1 ∩ F).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx3).1, hx3F⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
                  exact absurd ((hv13u x1 (mem_inter.mp hx1).2 (hx13 ▸ (mem_inter.mp hx3).2)).trans hv123.symm) hx1v
                · have : x3 = u2 := mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
                  exact this ▸ (mem_inter.mp hx3).1
          have hle4 := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add (Fano_deg_E_le3 L hsize hlin hcov C hCL v12 (mem_filter.mp hv12F).2)
              (hE_pair_le1 u1 u2 hu12)))
          omega
        · have hsub : SE ⊆ (E.filter fun D => v12 ∈ D ∧ u2 ∈ D) ∪
              ((E.filter fun D => u1 ∈ D ∧ v13 ∈ D) ∪ (E.filter fun D => u1 ∈ D ∧ u2 ∈ D)) := by
            intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
            obtain ⟨x1, hx1⟩ := hMiss_hit c1 hc1 d hdS
            obtain ⟨x2, hx2⟩ := hMiss_hit c2 hc2 d hdS
            obtain ⟨x3, hx3⟩ := hMiss_hit c3 hc3m d hdS
            have hx1F : x1 ∈ F := hB1F (mem_inter.mp hx1).2
            have huniqF : ∀ y ∈ d.1, y ∈ F → y = x1 := fun y hyD hyF => by
              by_contra hne
              have h2c : 2 ≤ (d.1 ∩ F).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hyF⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)))
                rw [card_pair hne] at this; exact this
              have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
            by_cases hx1v12 : x1 = v12
            · have hx3u2 : x3 = u2 := by
                by_cases hx3F : x3 ∈ F
                · have hx31 := huniqF x3 (mem_inter.mp hx3).1 hx3F
                  have hx3v := hv13u x3 (hx31 ▸ (mem_inter.mp hx1).2) (mem_inter.mp hx3).2
                  exact absurd (hx1v12.symm.trans (hx31.symm.trans hx3v)) hv123
                · exact mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
              exact mem_union_left _ (mem_filter.mpr ⟨d.2, hx1v12 ▸ (mem_inter.mp hx1).1, hx3u2 ▸ (mem_inter.mp hx3).1⟩)
            · have hx2u1 : x2 = u1 := by
                by_cases hx2F : x2 ∈ F
                · have h12 := huniqF x2 (mem_inter.mp hx2).1 hx2F
                  exact absurd (hv12u x1 (mem_inter.mp hx1).2 (h12 ▸ (mem_inter.mp hx2).2)) hx1v12
                · exact mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, hx2F⟩)
              by_cases hx1v13 : x1 = v13
              · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨d.2, hx2u1 ▸ (mem_inter.mp hx2).1, hx1v13 ▸ (mem_inter.mp hx1).1⟩))
              · have hx3u2 : x3 = u2 := by
                  by_cases hx3F : x3 ∈ F
                  · have h13 := huniqF x3 (mem_inter.mp hx3).1 hx3F
                    exact absurd (hv13u x1 (mem_inter.mp hx1).2 (h13 ▸ (mem_inter.mp hx3).2)) hx1v13
                  · exact mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx3).2, hx3F⟩)
                exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨d.2, hx2u1 ▸ (mem_inter.mp hx2).1, hx3u2 ▸ (mem_inter.mp hx3).1⟩))
          have h1 := hE_pair_le1 v12 u2 (fun h => hu2nF (h ▸ hv12F))
          have h2 := hE_pair_le1 u1 v13 (fun h => hu1nF (h ▸ hv13F))
          have h3 := hE_pair_le1 u1 u2 hu12
          have hle3 := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _))
          omega
    · -- Both Bof c1, Bof c2 ∉ C4 => |SE| <= 3 => |S| = 3, U.card = 2, Miss.card = 5 => impossible since C4.card <= 2!
      have hSE_le3 : SE.card ≤ 3 := by
        have hsub : SE ⊆ E.filter fun D => (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c2).Nonempty := fun D hD => by
          obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
          exact mem_filter.mpr ⟨d.2, hMiss_hit c1 hc1 d hdS, hMiss_hit c2 hc2 d hdS⟩
        exact (card_le_card hsub).trans (hhit_both_no4 (Bof c1) (hBof_mem c1) (Bof c2) (hBof_mem c2)
          (fun h => hc12 (hBof_inj h).symm) hc1n4 hc24)
      have hS3 : S.card = 3 := by omega
      have hU2 : U.card = 2 := by omega
      have hC4_eq2 : C4.card = 2 := by
        have h1 : (avail D0.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun D : ↑E => avail D.1) hD0S)
        have h2 := havail_card D0.1; have h3 := hhit_le_5 D0.1 D0.2; omega
      obtain ⟨B1, B2, hB12, hC4eq⟩ := card_eq_two.mp hC4_eq2
      have hB1C4 : B1 ∈ C4 := hC4eq ▸ mem_insert_self B1 {B2}
      have hB2C4 : B2 ∈ C4 := hC4eq ▸ mem_insert_of_mem (mem_singleton_self B2)
      have hB1s : (B1 \ F).card = 1 := by rw [hB_sdiff_F B1 (mem_filter.mp hB1C4).1, (mem_filter.mp hB1C4).2]
      have hB2s : (B2 \ F).card = 1 := by rw [hB_sdiff_F B2 (mem_filter.mp hB2C4).1, (mem_filter.mp hB2C4).2]
      obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
      obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB2s
      have hu12 : u1 ≠ u2 := by
        intro heq
        have hu1m : u1 ∈ B1 \ F := hu1eq ▸ mem_singleton_self u1
        have hu2m : u1 ∈ B2 \ F := heq ▸ hu2eq ▸ mem_singleton_self u2
        have hle1 := hnotF u1 (mem_sdiff.mp hu1m).2
        have hsub2 : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_filter.mpr ⟨(mem_filter.mp hB1C4).1, (mem_sdiff.mp hu1m).1⟩
          · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨(mem_filter.mp hB2C4).1, (mem_sdiff.mp hu2m).1⟩
        have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
          have := card_le_card hsub2; rw [card_pair hB12] at this; exact this
        omega
      -- Same as above: every D ∈ SE has hitC D >= 5 => must contain u1 AND u2, contradicting hE_pair_le1!
      have hSE_u12 : SE ⊆ E.filter fun D => u1 ∈ D ∧ u2 ∈ D := by
        intro D hD; obtain ⟨d, hdS, rfl⟩ := mem_image.mp hD
        have hDhit5 : 5 ≤ (hitC d.1).card := by
          have h1 := havail_card d.1
          have h2 : (avail d.1).card ≤ U.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E => avail x.1) hdS)
          omega
        have hF_le3 : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
          by_cases hem : (d.1 ∩ F).Nonempty
          · obtain ⟨x, hx⟩ := hem
            have hxF := (mem_inter.mp hx).2
            have huniq : ∀ y ∈ d.1 ∩ F, y = x := fun y hy => by
              by_contra hne
              have h2c : 2 ≤ (d.1 ∩ F).card := by
                have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                rw [card_pair hne] at this; exact this
              have := hDF1 d.1 (mem_sdiff.mp d.2).1 (mem_sdiff.mp d.2).2; omega
            have hsubx : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
              obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
              rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
              exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
            exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
          · rw [not_nonempty_iff_eq_empty] at hem
            have hemp : (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) = ∅ := by
              ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
              rintro _ ⟨y, hy⟩
              have : y ∈ d.1 ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
              rw [hem] at this; exact notMem_empty y this
            rw [hemp, card_empty]; omega
        refine mem_filter.mpr ⟨d.2, ?_, ?_⟩
        · by_contra hu1nD
          have hsub1 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B2} := fun B hB => by
            have hBC := (mem_filter.mp hB).1; obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
            by_cases hxF : x ∈ F
            · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
            · have hBC4 : B ∈ C4 := by
                have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                exact mem_filter.mpr ⟨hBC, by omega⟩
              rw [hC4eq] at hBC4
              rcases mem_insert.mp hBC4 with rfl | hB2'
              · exact absurd (mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩) ▸ (mem_inter.mp hx).1) hu1nD
              · exact mem_union_right _ hB2'
          have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub1).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
          omega
        · by_contra hu2nD
          have hsub2 : hitC d.1 ⊆ (C.filter fun B => (d.1 ∩ (B ∩ F)).Nonempty) ∪ {B1} := fun B hB => by
            have hBC := (mem_filter.mp hB).1; obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
            by_cases hxF : x ∈ F
            · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
            · have hBC4 : B ∈ C4 := by
                have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
                have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
                exact mem_filter.mpr ⟨hBC, by omega⟩
              rw [hC4eq] at hBC4
              rcases mem_insert.mp hBC4 with rfl | hB2'
              · exact mem_union_right _ (mem_singleton_self _)
              · rw [mem_singleton.mp hB2'] at hx
                exact absurd (mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩) ▸ (mem_inter.mp hx).1) hu2nD
          have hle4 : (hitC d.1).card ≤ 4 := (card_le_card hsub2).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
          omega
      have hle1 := (card_le_card hSE_u12).trans (hE_pair_le1 u1 u2 hu12)
      omega
  -- NOW: Miss ⊆ {c | Bof c ∈ C4}, so Miss.card <= C4.card <= 2!
  -- Combined with Miss.card >= 2: Miss.card = 2, C4.card = 2, U.card = 5, S.card = 6, E.card = 6, SE = E!
  have hMiss_le2 : Miss.card ≤ 2 := by
    have h1 : Miss.image Bof ⊆ C4 := fun B hB => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hB; exact hMiss_sub_C4 c hc
    have h2 := (card_le_card h1).trans hC4_le2
    rwa [card_image_of_injective _ hBof_inj] at h2
  have hMiss2 : Miss.card = 2 := by omega
  have hC4_eq2 : C4.card = 2 := by
    have h1 : Miss.image Bof ⊆ C4 := fun B hB => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hB; exact hMiss_sub_C4 c hc
    have h2 := card_le_card h1; rw [card_image_of_injective _ hBof_inj] at h2; omega
  have hS6 : S.card = 6 := by omega
  have hE6 : E.card = 6 := by have := card_le_card hSE_sub; omega
  have hSE_eq : SE = E := eq_of_subset_of_card_le hSE_sub (by omega)
  obtain ⟨c1, c2, hc12, hMisseq⟩ := card_eq_two.mp hMiss2
  have hc1M : c1 ∈ Miss := hMisseq ▸ mem_insert_self c1 {c2}
  have hc2M : c2 ∈ Miss := hMisseq ▸ mem_insert_of_mem (mem_singleton_self c2)
  have hB1C4 : Bof c1 ∈ C4 := hMiss_sub_C4 c1 hc1M
  have hB2C4 : Bof c2 ∈ C4 := hMiss_sub_C4 c2 hc2M
  have hE_hit12 : ∀ D ∈ E, (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c2).Nonempty := fun D hDE => by
    have hDSE : D ∈ SE := hSE_eq ▸ hDE
    obtain ⟨d, hdS, rfl⟩ := mem_image.mp hDSE
    exact ⟨hMiss_hit c1 hc1M d hdS, hMiss_hit c2 hc2M d hdS⟩
  exact ⟨hC4_eq2, hE6, c1, c2, hc12, hB1C4, hB2C4, hE_hit12⟩

set_option maxHeartbeats 2000000 in
private lemma Fano_pair_and_color (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (_hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (eC : ↑C ≃ Fin 7)
    (hC4_eq2 : (C.filter fun B => B.card = 4).card = 2)
    (hE6 : ((L.filter fun b => 3 ≤ b.card) \ C).card = 6)
    (c1 c2 : Fin 7) (hc12 : c1 ≠ c2)
    (hB1C4 : (eC.symm c1).1 ∈ C.filter (fun B => B.card = 4))
    (hB2C4 : (eC.symm c2).1 ∈ C.filter (fun B => B.card = 4))
    (hE_hit12 : ∀ D ∈ (L.filter fun b => 3 ≤ b.card) \ C,
      (D ∩ (eC.symm c1).1).Nonempty ∧ (D ∩ (eC.symm c2).1).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let E := L3 \ C
    ∃ (D1 D2 : Block13) (c0 : Fin 7) (E' : Finset Block13) (f' : ↑E' → Fin 7),
      D1 ∈ E ∧ D2 ∈ E ∧ D1 ≠ D2 ∧ Disjoint D1 D2 ∧
      E' = (E.erase D1).erase D2 ∧
      Disjoint D1 (eC.symm c0).1 ∧ Disjoint D2 (eC.symm c0).1 ∧
      Function.Injective f' ∧
      (∀ d : ↑E', f' d ≠ c0 ∧ Disjoint d.1 (eC.symm (f' d)).1) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let E := L3 \ C
  have hE_le6 : E.card ≤ 6 := by
    have := card_sdiff_of_subset hCL; dsimp only [E, L3] at *; omega
  have hFano := Fano_of_K7_of_n4_le_2 L hsize hlin hcov hb4 hn4 C hCL hC7 hCint
  let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  obtain ⟨hF7, hnotF, hBF3, hDF1⟩ := hFano
  change F.card = 7 at hF7
  change ∀ v : Fin 13, v ∉ F → (C.filter fun b => v ∈ b).card ≤ 1 at hnotF
  change ∀ B ∈ C, (B ∩ F).card = 3 at hBF3
  change ∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1 at hDF1
  -- Bijection C ≃ Fin 7
  let Bof (c : Fin 7) : Block13 := (eC.symm c).1
  have hBof_mem : ∀ c : Fin 7, Bof c ∈ C := fun c => (eC.symm c).2
  have hBof_inj : Function.Injective Bof := fun c1 c2 h => eC.symm.injective (Subtype.ext h)
  -- Available colors in Fin 7 for each D ∈ E
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (Bof c)
  let hitC (D : Block13) : Finset Block13 := C.filter fun B => (D ∩ B).Nonempty
  have havail_card : ∀ D : Block13, (avail D).card + (hitC D).card = 7 := fun D => by
    have hbij : (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty).card = (hitC D).card := by
      refine card_bij (fun c _ => Bof c)
        (fun c hc => mem_filter.mpr ⟨hBof_mem c, (mem_filter.mp hc).2⟩)
        (fun c1 _ c2 _ h => hBof_inj h)
        (fun B hB => ⟨eC ⟨B, (mem_filter.mp hB).1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Bof] using (mem_filter.mp hB).2⟩, by simp [Bof]⟩)
    have hdisj : Disjoint (avail D) (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨x, hx⟩ := (mem_filter.mp h2).2
        exact disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hun : avail D ∪ (Finset.univ.filter fun c : Fin 7 => (D ∩ Bof c).Nonempty) = Finset.univ := by
      ext c; simp only [avail, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : (D ∩ Bof c).Nonempty
      · exact Or.inr h
      · exact Or.inl (disjoint_left.mpr fun x hx1 hx2 => h ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩)
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, hbij, card_univ, Fintype.card_fin] at hc
    exact hc
  -- Helper: bound # of blocks in E hitting two distinct blocks B1, B2 ∈ C!
  -- Each B ∈ C has B \ F of card <= 1 (and = 0 iff B.card = 3).
  have hB_sdiff_F : ∀ B ∈ C, (B \ F).card = B.card - 3 := fun B hBC => by
    have h1 := card_sdiff_add_card_inter B F; rw [hBF3 B hBC] at h1; omega
  -- Count of upgraded (4-block) lines in C is <= 2!
  let C4 := C.filter fun B => B.card = 4
  have hC4_le2 : C4.card ≤ 2 := by
    have hsub : C4 ⊆ L.filter fun b => b.card = 4 := fun B hB =>
      mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hB).1)).1, (mem_filter.mp hB).2⟩
    exact (card_le_card hsub).trans hn4
  -- Every block D ∈ E hits at most 3 blocks of C inside F, and at most 1 block of C at each vertex of D \ F
  -- (actually at most C4.card blocks of C outside F, and at most 1 block of E can contain 2 distinct upgraded vertices!).
  have hhit_le_5 : ∀ D ∈ E, (hitC D).card ≤ 3 + C4.card := fun D hDE => by
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hsub : hitC D ⊆ (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ∪ C4 := fun B hB => by
      have hBC := (mem_filter.mp hB).1
      obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
      by_cases hxF : x ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hBC, ?_⟩)
        have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
        have hs := hB_sdiff_F B hBC
        have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
        omega
    have hF_le3 : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
      by_cases hem : (D ∩ F).Nonempty
      · obtain ⟨x, hx⟩ := hem
        have hxF : x ∈ F := (mem_inter.mp hx).2
        have huniq : ∀ y ∈ D ∩ F, y = x := fun y hy => by
          by_contra hne
          have h2 : 2 ≤ (D ∩ F).card := by
            have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
            rw [card_pair hne] at this; exact this
          have := hDF1 D hDL3 hDnC; omega
        have hsubx : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
          obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
          have hyDF : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [huniq y hyDF] at hy
          exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
        exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
      · rw [not_nonempty_iff_eq_empty] at hem
        have hemp : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) = ∅ := by
          ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
          rintro _ ⟨y, hy⟩
          have : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
          rw [hem] at this; exact notMem_empty y this
        rw [hemp, card_empty]; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Helper: any two distinct blocks B1, B2 ∈ C share a unique vertex v* ∈ F!
  have hC_inter_F : ∀ B1 ∈ C, ∀ B2 ∈ C, B1 ≠ B2 → ∃ v ∈ F, v ∈ B1 ∧ v ∈ B2 ∧
      ∀ w, w ∈ B1 → w ∈ B2 → w = v := fun B1 h1 B2 h2 hne => by
    obtain ⟨v, hv⟩ := hCint B1 h1 B2 h2 hne
    have hv1 : v ∈ B1 := (mem_inter.mp hv).1
    have hv2 : v ∈ B2 := (mem_inter.mp hv).2
    have hvF : v ∈ F := by
      by_contra hvnF
      have hle1 := hnotF v hvnF
      have hsub : ({B1, B2} : Finset Block13) ⊆ C.filter fun b => v ∈ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨h1, hv1⟩
        · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨h2, hv2⟩
      have h2c : 2 ≤ (C.filter fun b => v ∈ b).card := by
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      omega
    refine ⟨v, hvF, hv1, hv2, fun w hw1 hw2 => ?_⟩
    by_contra hwnv
    have hsub : ({w, v} : Block13) ⊆ B1 ∩ B2 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hw1, hw2⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hv1, hv2⟩
    have h2c : 2 ≤ (B1 ∩ B2).card := by have := card_le_card hsub; rw [card_pair hwnv] at this; exact this
    have h1c := hlin B1 (mem_filter.mp (hCL h1)).1 B2 (mem_filter.mp (hCL h2)).1 hne
    omega
  -- Helper: at most 1 block in E contains two distinct vertices {u1, u2}
  have hE_pair_le1 : ∀ u1 u2 : Fin 13, u1 ≠ u2 → (E.filter fun D => u1 ∈ D ∧ u2 ∈ D).card ≤ 1 := fun u1 u2 hne =>
    card_le_one.mpr fun D1 h1 D2 h2 => by
      by_contra hDne
      have hsub : ({u1, u2} : Block13) ⊆ D1 ∩ D2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
      have h2c : 2 ≤ (D1 ∩ D2).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have h1c := hlin D1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1
        D2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1 hDne
      omega
  change Bof c1 ∈ C4 at hB1C4
  change Bof c2 ∈ C4 at hB2C4
  change C4.card = 2 at hC4_eq2
  change E.card = 6 at hE6
  change ∀ D ∈ E, (D ∩ Bof c1).Nonempty ∧ (D ∩ Bof c2).Nonempty at hE_hit12
  have hE_card3 : ∀ D ∈ E, D.card = 3 := fun D hDE => by
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have hge3 := (mem_filter.mp hDL3).2; have hle4 := hb4 D (mem_filter.mp hDL3).1
    by_contra hne3
    have hD4 : D.card = 4 := by omega
    have hsub4 : insert D C4 ⊆ L.filter fun b => b.card = 4 :=
      insert_subset (mem_filter.mpr ⟨(mem_filter.mp hDL3).1, hD4⟩)
        (fun B hB => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hB).1)).1, (mem_filter.mp hB).2⟩)
    have hDnC4 : D ∉ C4 := fun h => hDnC (mem_filter.mp h).1
    have h3 := card_le_card hsub4; rw [card_insert_of_notMem hDnC4, hC4_eq2] at h3; omega
  have hC4eq : C4 = {Bof c1, Bof c2} := eq_of_subset_of_card_le
    (fun B hB => by
      rcases mem_insert.mp hB with rfl | h2
      · exact hB1C4
      · rw [mem_singleton.mp h2]; exact hB2C4)
    (by rw [card_pair (fun h => hc12 (hBof_inj h)), hC4_eq2]) |>.symm
  obtain ⟨vstar, hvstarF, hvstar1, hvstar2, hvstaru⟩ :=
    hC_inter_F (Bof c1) (hBof_mem c1) (Bof c2) (hBof_mem c2) (fun h => hc12 (hBof_inj h))
  have hB1s : (Bof c1 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c1), (mem_filter.mp hB1C4).2]
  have hB2s : (Bof c2 \ F).card = 1 := by rw [hB_sdiff_F _ (hBof_mem c2), (mem_filter.mp hB2C4).2]
  obtain ⟨u1, hu1eq⟩ := card_eq_one.mp hB1s
  obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hB2s
  have hu1m : u1 ∈ Bof c1 \ F := hu1eq ▸ mem_singleton_self u1
  have hu2m : u2 ∈ Bof c2 \ F := hu2eq ▸ mem_singleton_self u2
  have hu1B1 : u1 ∈ Bof c1 := (mem_sdiff.mp hu1m).1
  have hu1nF : u1 ∉ F := (mem_sdiff.mp hu1m).2
  have hu2B2 : u2 ∈ Bof c2 := (mem_sdiff.mp hu2m).1
  have hu2nF : u2 ∉ F := (mem_sdiff.mp hu2m).2
  have hu12 : u1 ≠ u2 := by
    intro heq
    have hle1 := hnotF u1 hu1nF
    have hsub2 : ({Bof c1, Bof c2} : Finset Block13) ⊆ C.filter fun b => u1 ∈ b := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_filter.mpr ⟨hBof_mem c1, hu1B1⟩
      · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨hBof_mem c2, heq ▸ hu2B2⟩
    have h2c : 2 ≤ (C.filter fun b => u1 ∈ b).card := by
      have := card_le_card hsub2; rw [card_pair (fun h => hc12 (hBof_inj h))] at this; exact this
    omega
  let Ev := E.filter fun D => vstar ∈ D
  let E12 := E.filter fun D => u1 ∈ D ∧ u2 ∈ D
  let E1 := E.filter fun D => u1 ∈ D ∧ u2 ∉ D
  let E2 := E.filter fun D => u2 ∈ D ∧ u1 ∉ D
  have hEv_no_u : ∀ D ∈ Ev, u1 ∉ D ∧ u2 ∉ D := fun D hD => by
    have hDE := (mem_filter.mp hD).1; have hvD := (mem_filter.mp hD).2
    have hDL := (mem_filter.mp (mem_sdiff.mp hDE).1).1; have hDnC := (mem_sdiff.mp hDE).2
    constructor
    · intro hu1D
      have hsub : ({vstar, u1} : Block13) ⊆ D ∩ Bof c1 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hvD, hvstar1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hu1D, hu1B1⟩
      have h2c : 2 ≤ (D ∩ Bof c1).card := by
        have := card_le_card hsub; rw [card_pair (fun h : vstar = u1 => hu1nF (h ▸ hvstarF))] at this; exact this
      have h1c := hlin D hDL (Bof c1) (mem_filter.mp (hCL (hBof_mem c1))).1 (fun h => hDnC (h ▸ hBof_mem c1))
      omega
    · intro hu2D
      have hsub : ({vstar, u2} : Block13) ⊆ D ∩ Bof c2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hvD, hvstar2⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hu2D, hu2B2⟩
      have h2c : 2 ≤ (D ∩ Bof c2).card := by
        have := card_le_card hsub; rw [card_pair (fun h : vstar = u2 => hu2nF (h ▸ hvstarF))] at this; exact this
      have h1c := hlin D hDL (Bof c2) (mem_filter.mp (hCL (hBof_mem c2))).1 (fun h => hDnC (h ▸ hBof_mem c2))
      omega
  have hE_part : E = Ev ∪ (E12 ∪ (E1 ∪ E2)) := by
    ext D; simp only [Ev, E12, E1, E2, mem_union, mem_filter]
    constructor
    · intro hDE
      by_cases hv : vstar ∈ D
      · exact Or.inl ⟨hDE, hv⟩
      · obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := hE_hit12 D hDE
        have hx1D := (mem_inter.mp hx1).1; have hx1B := (mem_inter.mp hx1).2
        have hx2D := (mem_inter.mp hx2).1; have hx2B := (mem_inter.mp hx2).2
        by_cases hx1F : x1 ∈ F
        · by_cases hx2F : x2 ∈ F
          · have hx12 : x1 = x2 := by
              by_contra hne
              have h2c : 2 ≤ (D ∩ F).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hx1D, hx1F⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx2D, hx2F⟩)))
                rw [card_pair hne] at this; exact this
              have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
            exact absurd ((hvstaru x1 hx1B (hx12 ▸ hx2B)) ▸ hx1D) hv
          · have hx2u2 : x2 = u2 := mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨hx2B, hx2F⟩)
            by_cases hu1D : u1 ∈ D
            · exact Or.inr (Or.inl ⟨hDE, hu1D, hx2u2 ▸ hx2D⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨hDE, hx2u2 ▸ hx2D, hu1D⟩))
        · have hx1u1 : x1 = u1 := mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨hx1B, hx1F⟩)
          by_cases hu2D : u2 ∈ D
          · exact Or.inr (Or.inl ⟨hDE, hx1u1 ▸ hx1D, hu2D⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hDE, hx1u1 ▸ hx1D, hu2D⟩))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hE1_le2 : E1.card ≤ 2 := by
    have hsub : E1 ⊆ ((Bof c2 ∩ F).erase vstar).biUnion fun y => E.filter fun D => u1 ∈ D ∧ y ∈ D := by
      intro D hD; obtain ⟨hDE, hu1D, hu2nD⟩ := mem_filter.mp hD
      obtain ⟨x2, hx2⟩ := (hE_hit12 D hDE).2
      have hx2F : x2 ∈ F := by
        by_contra h
        exact hu2nD ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, h⟩)) ▸ (mem_inter.mp hx2).1)
      have hx2ne : x2 ≠ vstar := fun h => (hEv_no_u D (mem_filter.mpr ⟨hDE, h ▸ (mem_inter.mp hx2).1⟩)).1 hu1D
      exact mem_biUnion.mpr ⟨x2, mem_erase.mpr ⟨hx2ne, mem_inter.mpr ⟨(mem_inter.mp hx2).2, hx2F⟩⟩,
        mem_filter.mpr ⟨hDE, hu1D, (mem_inter.mp hx2).1⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hterm : ∀ y ∈ (Bof c2 ∩ F).erase vstar, (E.filter fun D => u1 ∈ D ∧ y ∈ D).card ≤ 1 := fun y hy =>
      hE_pair_le1 u1 y (fun h => hu1nF (h ▸ (mem_inter.mp (mem_of_mem_erase hy)).2))
    exact (sum_le_sum hterm).trans (by
      rw [sum_const, card_erase_of_mem (mem_inter.mpr ⟨hvstar2, hvstarF⟩), hBF3 _ (hBof_mem c2), smul_eq_mul])
  have hE2_le2 : E2.card ≤ 2 := by
    have hsub : E2 ⊆ ((Bof c1 ∩ F).erase vstar).biUnion fun y => E.filter fun D => u2 ∈ D ∧ y ∈ D := by
      intro D hD; obtain ⟨hDE, hu2D, hu1nD⟩ := mem_filter.mp hD
      obtain ⟨x1, hx1⟩ := (hE_hit12 D hDE).1
      have hx1F : x1 ∈ F := by
        by_contra h
        exact hu1nD ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, h⟩)) ▸ (mem_inter.mp hx1).1)
      have hx1ne : x1 ≠ vstar := fun h => (hEv_no_u D (mem_filter.mpr ⟨hDE, h ▸ (mem_inter.mp hx1).1⟩)).2 hu2D
      exact mem_biUnion.mpr ⟨x1, mem_erase.mpr ⟨hx1ne, mem_inter.mpr ⟨(mem_inter.mp hx1).2, hx1F⟩⟩,
        mem_filter.mpr ⟨hDE, hu2D, (mem_inter.mp hx1).1⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hterm : ∀ y ∈ (Bof c1 ∩ F).erase vstar, (E.filter fun D => u2 ∈ D ∧ y ∈ D).card ≤ 1 := fun y hy =>
      hE_pair_le1 u2 y (fun h => hu2nF (h ▸ (mem_inter.mp (mem_of_mem_erase hy)).2))
    exact (sum_le_sum hterm).trans (by
      rw [sum_const, card_erase_of_mem (mem_inter.mpr ⟨hvstar1, hvstarF⟩), hBF3 _ (hBof_mem c1), smul_eq_mul])
  have hE12_le1 : E12.card ≤ 1 := hE_pair_le1 u1 u2 hu12
  have hEv_le3 : Ev.card ≤ 3 := Fano_deg_E_le3 L hsize hlin hcov C hCL vstar (mem_filter.mp hvstarF).2
  have hEv_ge1 : 1 ≤ Ev.card := by
    have hc := card_le_card (subset_of_eq hE_part)
    have hle := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)) _))
    omega
  -- Every D1 ∈ Ev has avail D1 ⊆ U of card 4 (only misses the 3rd Fano line through vstar)!
  have hEv_avail4 : ∀ D1 ∈ Ev, (avail D1).card = 4 := fun D1 hD1 => by
    have hD1E := (mem_filter.mp hD1).1; have hvD1 := (mem_filter.mp hD1).2
    have hno := hEv_no_u D1 hD1
    have hhit_eq : hitC D1 = C.filter fun B => vstar ∈ B := by
      ext B; simp only [hitC, mem_filter]
      constructor
      · rintro ⟨hBC, x, hx⟩
        by_cases hxF : x ∈ F
        · have hxv : x = vstar := by
            by_contra hne
            have h2c : 2 ≤ (D1 ∩ F).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxF⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvD1, hvstarF⟩)))
              rw [card_pair hne] at this; exact this
            have := hDF1 D1 (mem_sdiff.mp hD1E).1 (mem_sdiff.mp hD1E).2; omega
          exact ⟨hBC, hxv ▸ (mem_inter.mp hx).2⟩
        · have hBC4 : B ∈ C4 := by
            have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
            have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
            exact mem_filter.mpr ⟨hBC, by omega⟩
          rw [hC4eq] at hBC4
          rcases mem_insert.mp hBC4 with rfl | h2
          · exact absurd ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)) ▸ (mem_inter.mp hx).1) hno.1
          · rw [mem_singleton.mp h2] at hx
            exact absurd ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)) ▸ (mem_inter.mp hx).1) hno.2
      · rintro ⟨hBC, hvB⟩; exact ⟨hBC, ⟨vstar, mem_inter.mpr ⟨hvD1, hvB⟩⟩⟩
    have hc := havail_card D1; rw [hhit_eq, (mem_filter.mp hvstarF).2] at hc; omega
  -- Find a disjoint pair (D1 ∈ Ev, D2 ∈ E \ Ev)!
  let OutF := (Finset.univ \ F).erase u1 |>.erase u2
  have hOutF4 : OutF.card = 4 := by
    have h1 : (Finset.univ \ F).card = 6 := by
      rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
    have hu1s : u1 ∈ Finset.univ \ F := mem_sdiff.mpr ⟨mem_univ _, hu1nF⟩
    have hu2s : u2 ∈ (Finset.univ \ F).erase u1 := mem_erase.mpr ⟨hu12.symm, mem_sdiff.mpr ⟨mem_univ _, hu2nF⟩⟩
    rw [card_erase_of_mem hu2s, card_erase_of_mem hu1s, h1]
  have hex_disj : ∃ D1 ∈ Ev, ∃ D2 ∈ E \ Ev, Disjoint D1 D2 := by
    by_cases h12ne : E12.Nonempty
    · obtain ⟨D2, hD2⟩ := h12ne
      obtain ⟨D1, hD1⟩ := card_pos.mp (by omega : 0 < Ev.card)
      have hD1E := (mem_filter.mp hD1).1; have hvD1 := (mem_filter.mp hD1).2
      have hD2E := (mem_filter.mp hD2).1; have hu1D2 := (mem_filter.mp hD2).2.1; have hu2D2 := (mem_filter.mp hD2).2.2
      have hD2nEv : D2 ∉ Ev := fun h => (hEv_no_u D2 h).1 hu1D2
      -- D2 has card 3, contains u1, u2, and 1 other vertex w.
      -- Can w ∈ D1? Wait: D1 \ {vstar} ⊆ OutF (since |D1 ∩ F| = 1 and u1,u2 ∉ D1).
      -- What if w ∈ D1 \ {vstar}? Wait: w could be in OutF! Then D2 ∩ D1 = {w}!
      -- WAIT: If Ev.card >= 2, two blocks D1, D1' ∈ Ev have (D1 \ {vstar}) ∩ (D1' \ {vstar}) = ∅ (by hlin!),
      -- so w can lie in AT MOST ONE of D1, D1', hence D2 is disjoint from the OTHER one!
      -- What if Ev.card = 1? Then E12.card = 1, E1.card = 2, E2.card = 2 (sum = 6)!
      -- And D1 \ {vstar} has 2 vertices in OutF (card 4), so OutF \ D1 has 2 vertices;
      -- wait: D1 = {vstar, p, q} (p, q ∈ OutF), and E1 has 2 blocks {u1, c, y1}, {u1, d, y2} (y1, y2 ∈ OutF),
      -- if ALL 5 blocks of E \ Ev hit {p, q}, then p and q would have d_E(p) + d_E(q) >= 1 + 1 + 5 = 7...
      -- Actually check: every block D ∈ E \ Ev has at most 1 vertex in OutF (u1, y_F ∈ D for E1; u2, y_F ∈ D for E2; u1, u2 ∈ D for E12),
      -- and at most 1 block in E12 has a vertex in OutF!
      -- WAIT: D1 \ {vstar} = {p, q}, and ANY block in E \ Ev that hits D1 MUST hit {p, q} (since vstar ∉ D2, u1,u2 ∉ D1,
      -- and D2 ∈ E1 ∪ E2 hits F at a point ≠ vstar, while D1 ∩ F = {vstar}!)!
      -- Wait: can ALL 5 blocks of E \ Ev hit {p, q}?!
      -- In E1 (2 blocks through u1): at most 1 block through {u1, p} and 1 through {u1, q} (2 blocks!).
      -- In E2 (2 blocks through u2): at most 1 block through {u2, p} and 1 through {u2, q} (2 blocks!).
      -- In E12 (1 block through {u1, u2}): hits p or q (1 block!).
      -- WAIT: then p has 1 (D1) + 1 (E1) + 1 (E2) + 1 (E12) = 4 blocks in E! That's legal!
      -- AHA!! Good catch! In that case D1 IS NOT disjoint from D2, so instead pick a disjoint pair from E1 × E2 (or Ev × E)!
      -- Wait: let's check D2 ∈ E12 = {u1, u2, p} vs E1 = {{u1, c, p? NO, {u1, p} already in D2!}}!
      -- OH!! {u1, p} IS ALREADY IN D2 ∈ E12!! SO NO BLOCK OF E1 CAN CONTAIN p (BY hlin!!),
      -- AND NO BLOCK OF E2 CAN CONTAIN p (BY hlin: {u2, p} ALREADY IN D2!!)!
      -- SO AT MOST 1 BLOCK OF E1 CAN CONTAIN q, AND AT MOST 1 BLOCK OF E2 CAN CONTAIN q!!
      -- THEREFORE AT LEAST ONE BLOCK OF E1 (AND ONE OF E2) AVOIDS BOTH p AND q — HENCE IS DISJOINT FROM D1!!
      by_cases hdisj12 : Disjoint D1 D2
      · exact ⟨D1, hD1, D2, mem_sdiff.mpr ⟨hD2E, hD2nEv⟩, hdisj12⟩
      · rw [Finset.not_disjoint_iff] at hdisj12
        obtain ⟨w, hw1, hw2⟩ := hdisj12
        have hwv : w ≠ vstar := fun h => hD2nEv (mem_filter.mpr ⟨hD2E, h ▸ hw2⟩)
        have hwu1 : w ≠ u1 := fun h => (hEv_no_u D1 hD1).1 (h ▸ hw1)
        have hwu2 : w ≠ u2 := fun h => (hEv_no_u D1 hD1).2 (h ▸ hw1)
        by_cases hEv2 : 2 ≤ Ev.card
        · obtain ⟨D1', hD1', hne1⟩ := exists_mem_ne (by omega : 1 < Ev.card) D1
          refine ⟨D1', hD1', D2, mem_sdiff.mpr ⟨hD2E, hD2nEv⟩, disjoint_left.mpr fun x hx1' hx2 => ?_⟩
          have hD2eq : D2 = {u1, u2, w} := eq_of_subset_of_card_le
            (insert_subset hu1D2 (insert_subset hu2D2 (singleton_subset_iff.mpr hw2)))
            (by rw [card_insert_of_notMem (by simp [hu12, hwu1.symm]), card_pair hwu2.symm, hE_card3 D2 hD2E]) |>.symm
          rw [hD2eq] at hx2
          rcases mem_insert.mp hx2 with rfl | hx2'
          · exact (hEv_no_u D1' hD1').1 hx1'
          · rcases mem_insert.mp hx2' with rfl | hx2''
            · exact (hEv_no_u D1' hD1').2 hx1'
            · have hxw : x = w := mem_singleton.mp hx2''
              have hsub2 : ({vstar, w} : Block13) ⊆ D1 ∩ D1' := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz'
                · exact mem_inter.mpr ⟨hvD1, (mem_filter.mp hD1').2⟩
                · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hw1, hxw ▸ hx1'⟩
              have h2c : 2 ≤ (D1 ∩ D1').card := by have := card_le_card hsub2; rw [card_pair hwv.symm] at this; exact this
              have h1c := hlin D1 (mem_filter.mp (mem_sdiff.mp hD1E).1).1
                D1' (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD1').1).1).1 hne1.symm
              omega
        · -- Ev.card = 1 => E1.card = 2!
          have hE1_2 : E1.card = 2 := by
            have hc := card_le_card (subset_of_eq hE_part)
            have hle := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
              (Nat.add_le_add_left (card_union_le _ _) _)) _))
            omega
          -- D1 = {vstar, w, q} for a unique q ∈ D1 \ {vstar, w}.
          have hD1_rem : ((D1.erase vstar).erase w).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hw1⟩), card_erase_of_mem hvD1, hE_card3 D1 hD1E]
          obtain ⟨q, hqeq⟩ := card_eq_one.mp hD1_rem
          have hqm : q ∈ (D1.erase vstar).erase w := hqeq ▸ mem_singleton_self q
          have hqD1 : q ∈ D1 := mem_of_mem_erase (mem_of_mem_erase hqm)
          have hqv : q ≠ vstar := ne_of_mem_erase (mem_of_mem_erase hqm)
          have hqw : q ≠ w := ne_of_mem_erase hqm
          have hqu1 : q ≠ u1 := fun h => (hEv_no_u D1 hD1).1 (h ▸ hqD1)
          -- At most 1 block of E1 contains q (since all blocks of E1 contain u1!), and 0 blocks of E1 contain w (since {u1,w} ⊆ D2 ∈ E12)!
          have hE1_q_le1 : (E1.filter fun D => q ∈ D).card ≤ 1 :=
            (card_le_card (fun D hD => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hD).1).1,
              (mem_filter.mp (mem_filter.mp hD).1).2.1, (mem_filter.mp hD).2⟩)).trans (hE_pair_le1 u1 q hqu1.symm)
          have hexD3 : ∃ D3 ∈ E1, q ∉ D3 := by
            by_contra hall; push Not at hall
            have hsub : E1 ⊆ E1.filter fun D => q ∈ D := fun D hD => mem_filter.mpr ⟨hD, hall D hD⟩
            have := (card_le_card hsub).trans hE1_q_le1; omega
          obtain ⟨D3, hD3, hqnD3⟩ := hexD3
          have hD3E := (mem_filter.mp hD3).1; have hu1D3 := (mem_filter.mp hD3).2.1; have hu2nD3 := (mem_filter.mp hD3).2.2
          have hD3nEv : D3 ∉ Ev := fun h => (hEv_no_u D3 h).1 hu1D3
          refine ⟨D1, hD1, D3, mem_sdiff.mpr ⟨hD3E, hD3nEv⟩, disjoint_left.mpr fun x hx1 hx3 => ?_⟩
          have hD1eq : D1 = {vstar, w, q} := eq_of_subset_of_card_le
            (insert_subset hvD1 (insert_subset hw1 (singleton_subset_iff.mpr hqD1)))
            (by rw [card_insert_of_notMem (by simp [hwv.symm, hqv.symm]), card_pair hqw.symm, hE_card3 D1 hD1E]) |>.symm
          rw [hD1eq] at hx1
          rcases mem_insert.mp hx1 with rfl | hx1'
          · exact hD3nEv (mem_filter.mpr ⟨hD3E, hx3⟩)
          · rcases mem_insert.mp hx1' with hxw | hx1''
            · rw [hxw] at hx3
              have hD3ne2 : D3 ≠ D2 := fun h => hu2nD3 (h ▸ hu2D2)
              have hsub2 : ({u1, w} : Block13) ⊆ D3 ∩ D2 := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz'
                · exact mem_inter.mpr ⟨hu1D3, hu1D2⟩
                · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hx3, hw2⟩
              have h2c : 2 ≤ (D3 ∩ D2).card := by have := card_le_card hsub2; rw [card_pair hwu1.symm] at this; exact this
              have h1c := hlin D3 (mem_filter.mp (mem_sdiff.mp hD3E).1).1
                D2 (mem_filter.mp (mem_sdiff.mp hD2E).1).1 hD3ne2
              omega
            · exact hqnD3 ((mem_singleton.mp hx1'') ▸ hx3)
    · -- E12 = ∅! Then Ev.card >= 2 (since E1 <= 2, E2 <= 2, total 6!), and E1 ∪ E2 is nonempty!
      rw [not_nonempty_iff_eq_empty] at h12ne
      have hEv_ge2 : 2 ≤ Ev.card := by
        have hc := card_le_card (subset_of_eq hE_part)
        rw [h12ne, empty_union] at hc
        have hle := hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
        omega
      have hE12_ne : (E1 ∪ E2).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
        have hc := congrArg Finset.card hE_part
        rw [h12ne, hem, union_empty, union_empty] at hc; omega
      obtain ⟨D2, hD2⟩ := hE12_ne
      have hD2E : D2 ∈ E := by rcases mem_union.mp hD2 with h | h <;> exact (mem_filter.mp h).1
      have hD2nEv : D2 ∉ Ev := fun h => by
        rcases mem_union.mp hD2 with h1 | h2
        · exact (hEv_no_u D2 h).1 (mem_filter.mp h1).2.1
        · exact (hEv_no_u D2 h).2 (mem_filter.mp h2).2.1
      -- D2 ∈ E1 ∪ E2 has 1 vertex in {u1, u2} and 1 vertex in F \ {vstar}, so ONLY 1 vertex in OutF!
      -- Since Ev has >= 2 blocks whose (D1 \ {vstar}) are pairwise disjoint subsets of OutF,
      -- at least one D1 ∈ Ev is disjoint from D2!
      obtain ⟨D1a, hD1a, D1b, hD1b, hnab⟩ := one_lt_card.mp (by omega : 1 < Ev.card)
      by_cases hda : Disjoint D1a D2
      · exact ⟨D1a, hD1a, D2, mem_sdiff.mpr ⟨hD2E, hD2nEv⟩, hda⟩
      · refine ⟨D1b, hD1b, D2, mem_sdiff.mpr ⟨hD2E, hD2nEv⟩, ?_⟩
        rw [Finset.not_disjoint_iff] at hda
        obtain ⟨wa, hwa1, hwa2⟩ := hda
        refine disjoint_left.mpr fun wb hwb1 hwb2 => ?_
        have hwa_nF : wa ∉ F := fun h => by
          have hv1a := (mem_filter.mp hD1a).2
          have hwa_eq : wa = vstar := by
            by_contra hne
            have h2c : 2 ≤ (D1a ∩ F).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨hwa1, h⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1a, hvstarF⟩)))
              rw [card_pair hne] at this; exact this
            have := hDF1 D1a (mem_sdiff.mp (mem_filter.mp hD1a).1).1 (mem_sdiff.mp (mem_filter.mp hD1a).1).2; omega
          exact hD2nEv (mem_filter.mpr ⟨hD2E, hwa_eq ▸ hwa2⟩)
        have hwb_nF : wb ∉ F := fun h => by
          have hv1b := (mem_filter.mp hD1b).2
          have hwb_eq : wb = vstar := by
            by_contra hne
            have h2c : 2 ≤ (D1b ∩ F).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨hwb1, h⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1b, hvstarF⟩)))
              rw [card_pair hne] at this; exact this
            have := hDF1 D1b (mem_sdiff.mp (mem_filter.mp hD1b).1).1 (mem_sdiff.mp (mem_filter.mp hD1b).1).2; omega
          exact hD2nEv (mem_filter.mpr ⟨hD2E, hwb_eq ▸ hwb2⟩)
        have hwab : wa = wb := by
          by_contra hne
          -- D2 has card 3, contains 1 vertex in {u1, u2} (not wa, wb!) and 1 vertex in F (not wa, wb!), PLUS wa and wb -> >= 4!
          have hex_u_F : ∃ u ∈ D2, ∃ y ∈ D2, u ≠ y ∧ u ≠ wa ∧ u ≠ wb ∧ y ≠ wa ∧ y ≠ wb := by
            rcases mem_union.mp hD2 with h1 | h2
            · obtain ⟨x2, hx2⟩ := (hE_hit12 D2 hD2E).2
              have hx2F : x2 ∈ F := by
                by_contra h
                exact (mem_filter.mp h1).2.2 ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, h⟩)) ▸ (mem_inter.mp hx2).1)
              exact ⟨u1, (mem_filter.mp h1).2.1, x2, (mem_inter.mp hx2).1,
                fun h => hu1nF (h ▸ hx2F), fun h => (hEv_no_u D1a hD1a).1 (h ▸ hwa1),
                fun h => (hEv_no_u D1b hD1b).1 (h ▸ hwb1), fun h => hwa_nF (h ▸ hx2F), fun h => hwb_nF (h ▸ hx2F)⟩
            · obtain ⟨x1, hx1⟩ := (hE_hit12 D2 hD2E).1
              have hx1F : x1 ∈ F := by
                by_contra h
                exact (mem_filter.mp h2).2.2 ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, h⟩)) ▸ (mem_inter.mp hx1).1)
              exact ⟨u2, (mem_filter.mp h2).2.1, x1, (mem_inter.mp hx1).1,
                fun h => hu2nF (h ▸ hx1F), fun h => (hEv_no_u D1a hD1a).2 (h ▸ hwa1),
                fun h => (hEv_no_u D1b hD1b).2 (h ▸ hwb1), fun h => hwa_nF (h ▸ hx1F), fun h => hwb_nF (h ▸ hx1F)⟩
          obtain ⟨u, huD, y, hyD, huy, hua, hub, hya, hyb⟩ := hex_u_F
          have hsub4 : ({u, y, wa, wb} : Block13) ⊆ D2 :=
            insert_subset huD (insert_subset hyD (insert_subset hwa2 (singleton_subset_iff.mpr hwb2)))
          have h4c := card_le_card hsub4
          rw [card_insert_of_notMem (by simp [huy, hua, hub]),
              card_insert_of_notMem (by simp [hya, hyb]), card_pair hne, hE_card3 D2 hD2E] at h4c
          omega
        -- wa = wb ∈ D1a ∩ D1b, plus vstar ∈ D1a ∩ D1b -> contradicts hlin!
        have hsub2 : ({vstar, wa} : Block13) ⊆ D1a ∩ D1b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(mem_filter.mp hD1a).2, (mem_filter.mp hD1b).2⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hwa1, hwab ▸ hwb1⟩
        have h2c : 2 ≤ (D1a ∩ D1b).card := by
          have := card_le_card hsub2; rw [card_pair (fun h : vstar = wa => hwa_nF (h ▸ hvstarF))] at this; exact this
        have h1c := hlin D1a (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD1a).1).1).1
          D1b (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hD1b).1).1).1 hnab
        omega
  -- NOW give {D1, D2} a common color c0 ∈ U, and match E' = E \ {D1, D2} (card 4) into U \ {c0} (card 4) by Hall!
  obtain ⟨D1, hD1Ev, D2, hD2s, hD12_disj⟩ := hex_disj
  have hD1E := (mem_filter.mp hD1Ev).1
  have hD2E := (mem_sdiff.mp hD2s).1
  have hD12_ne : D1 ≠ D2 := fun h => (mem_sdiff.mp hD2s).2 (h ▸ hD1Ev)
  let U : Finset (Fin 7) := (Finset.univ.erase c1).erase c2
  have hU5 : U.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hc1nU : c1 ∉ U := fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl
  have hc2nU : c2 ∉ U := fun h => ne_of_mem_erase h rfl
  have hav_sub_U : ∀ D ∈ E, avail D ⊆ U := fun D hDE c hc => by
    have hdisj := (mem_filter.mp hc).2
    have hcne1 : c ≠ c1 := fun h => by obtain ⟨x, hx⟩ := (hE_hit12 D hDE).1; exact disjoint_left.mp (h ▸ hdisj) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hcne2 : c ≠ c2 := fun h => by obtain ⟨x, hx⟩ := (hE_hit12 D hDE).2; exact disjoint_left.mp (h ▸ hdisj) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    exact mem_erase.mpr ⟨hcne2, mem_erase.mpr ⟨hcne1, mem_univ c⟩⟩
  have hav1_sub : avail D1 ⊆ U := hav_sub_U D1 hD1E
  have hav2_sub : avail D2 ⊆ U := hav_sub_U D2 hD2E
  have hcommon : (avail D1 ∩ avail D2).Nonempty := by
    rw [← card_pos]
    have hcu := card_union_add_card_inter (avail D1) (avail D2)
    have hun : (avail D1 ∪ avail D2).card ≤ U.card := card_le_card (union_subset hav1_sub hav2_sub)
    have h1 := hEv_avail4 D1 hD1Ev
    have h2 := havail_card D2; have h3 := hhit_le_5 D2 hD2E
    omega
  obtain ⟨c0, hc0⟩ := hcommon
  have hc01 : c0 ∈ avail D1 := (mem_inter.mp hc0).1
  have hc02 : c0 ∈ avail D2 := (mem_inter.mp hc0).2
  have hc0U : c0 ∈ U := hav1_sub hc01
  let E' : Finset Block13 := (E.erase D1).erase D2
  let av' (D : Block13) : Finset (Fin 7) := (avail D).erase c0
  have hE'4 : E'.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hD12_ne.symm, hD2E⟩), card_erase_of_mem hD1E, hE6]
  have hHall' : ∀ T : Finset ↑E', T.card ≤ (T.biUnion fun D => av' D.1).card := by
    intro T
    by_contra hlt; push Not at hlt
    have hT_le4 : T.card ≤ 4 := (card_le_card (subset_univ T)).trans (by rw [card_univ, Fintype.card_coe, hE'4])
    have hT_pos : 0 < T.card := by omega
    let UT : Finset (Fin 7) := T.biUnion fun D => av' D.1
    have hUT_lt_T : UT.card < T.card := hlt
    have hUT_sub : UT ⊆ U.erase c0 := biUnion_subset.mpr fun D _ c hc => by
      refine mem_erase.mpr ⟨ne_of_mem_erase hc, ?_⟩
      have hDE : D.1 ∈ E := mem_of_mem_erase (mem_of_mem_erase D.2)
      exact hav_sub_U D.1 hDE (mem_of_mem_erase hc)
    have hUT_le3 : UT.card ≤ 3 := by omega
    -- Helper: every D ∈ E' has |av' D| >= 1, and every D ∈ E' \ E12 has |av' D| >= 2!
    have hav'_ge1 : ∀ D ∈ E', 1 ≤ (av' D).card := fun D hD => by
      have hDE : D ∈ E := mem_of_mem_erase (mem_of_mem_erase hD)
      have h1 := havail_card D; have h2 := hhit_le_5 D hDE
      have h3 := card_erase_le (s := avail D) (a := c0)
      dsimp only [av']
      by_cases hc : c0 ∈ avail D
      · rw [card_erase_of_mem hc]; omega
      · rw [erase_eq_of_notMem hc]; omega
    have hav'_ge2_no12 : ∀ D ∈ E', D ∉ E12 → 2 ≤ (av' D).card := fun D hD hn12 => by
      have hDE : D ∈ E := mem_of_mem_erase (mem_of_mem_erase hD)
      have hhit_le4 : (hitC D).card ≤ 4 := by
        have hsub : hitC D ⊆ (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ∪
            (if u1 ∈ D then {Bof c1} else {Bof c2}) := fun B hB => by
          have hBC := (mem_filter.mp hB).1; obtain ⟨x, hx⟩ := (mem_filter.mp hB).2
          by_cases hxF : x ∈ F
          · exact mem_union_left _ (mem_filter.mpr ⟨hBC, ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩⟩⟩)
          · have hBC4 : B ∈ C4 := by
              have hpos : 0 < (B \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩⟩
              have hs := hB_sdiff_F B hBC; have hle4 := hb4 B (mem_filter.mp (hCL hBC)).1
              exact mem_filter.mpr ⟨hBC, by omega⟩
            rw [hC4eq] at hBC4
            rcases mem_insert.mp hBC4 with rfl | h2
            · have hu1D : u1 ∈ D := (mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)) ▸ (mem_inter.mp hx).1
              rw [if_pos hu1D]; exact mem_union_right _ (mem_singleton_self _)
            · rw [mem_singleton.mp h2] at hx ⊢
              have hu2D : u2 ∈ D := (mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxF⟩)) ▸ (mem_inter.mp hx).1
              have hu1nD : u1 ∉ D := fun h => hn12 (mem_filter.mpr ⟨hDE, h, hu2D⟩)
              rw [if_neg hu1nD]; exact mem_union_right _ (mem_singleton_self _)
        have hF_le3 : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty).card ≤ 3 := by
          by_cases hem : (D ∩ F).Nonempty
          · obtain ⟨x, hx⟩ := hem; have hxF := (mem_inter.mp hx).2
            have huniq : ∀ y ∈ D ∩ F, y = x := fun y hy => by
              by_contra hne
              have h2c : 2 ≤ (D ∩ F).card := by
                have := card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
                rw [card_pair hne] at this; exact this
              have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
            have hsubx : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) ⊆ C.filter fun B => x ∈ B := fun B hB => by
              obtain ⟨y, hy⟩ := (mem_filter.mp hB).2
              rw [huniq y (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩)] at hy
              exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩
            exact (card_le_card hsubx).trans (by rw [(mem_filter.mp hxF).2])
          · rw [not_nonempty_iff_eq_empty] at hem
            have hemp : (C.filter fun B => (D ∩ (B ∩ F)).Nonempty) = ∅ := by
              ext B; simp only [mem_filter, notMem_empty, iff_false, not_and]
              rintro _ ⟨y, hy⟩
              have : y ∈ D ∩ F := mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp (mem_inter.mp hy).2).2⟩
              rw [hem] at this; exact notMem_empty y this
            rw [hemp, card_empty]; omega
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        split_ifs at hle <;> rw [card_singleton] at hle <;> omega
      have h1 := havail_card D
      dsimp only [av']
      by_cases hc : c0 ∈ avail D
      · rw [card_erase_of_mem hc]; omega
      · rw [erase_eq_of_notMem hc]; omega
    -- Now T.card ∈ {1, 2, 3, 4}:
    -- T.card = 1: UT >= 1 (contradicts UT < 1)
    -- T.card = 2: since |E12| <= 1, at least 1 D ∈ T is ∉ E12, so UT >= 2 (contradicts UT < 2)
    -- T.card = 3: UT <= 2 => (U.erase c0) \ UT has >= 2 colors c3, c4 (both ∉ Miss = {c1, c2}, so Bof c3, Bof c4 ∉ C4!),
    --   and EVERY D ∈ T hits BOTH Bof c3 AND Bof c4! Since Bof c3, Bof c4 ∉ C4, they meet at x* ∈ F!
    --   Every D ∈ T must contain x*!
    --   If x* = vstar: D1 ∈ Ev \ E', so |E' ∩ Ev| <= 2 < 3 = |T|!
    --   If x* ≠ vstar: every D ∈ T hits F at x* ≠ vstar => D ∉ Ev!
    --     And since x* ∈ F \ {vstar}, at most 1 block in E1 (or E2) contains x* (depending on whether x* ∈ B2 or B1),
    --     plus at most 1 block in E12 => <= 2 < 3 = |T|!
    -- T.card = 4: UT <= 3 => ∃ c3 ∈ (U.erase c0) \ UT (so Bof c3 ∉ C4, Bof c3 ⊆ F, 3 vertices!),
    --   and EVERY D ∈ E' (all 4 blocks!) hits Bof c3 ⊆ F!
    --   For each y ∈ Bof c3:
    --     - if y = vstar: at most 2 blocks in E' (since D1 ∈ Ev \ E'!)
    --     - if y ∈ Bof c2 \ {vstar}: at most 1 block in E1 (hE_pair_le1 u1 y), 0 in E2 (since u2, y ∈ Bof c2!), 0 in Ev!
    --     - if y ∈ Bof c1 \ {vstar}: at most 1 block in E2, 0 in E1, 0 in Ev!
    --     - if y ∈ F \ (Bof c1 ∪ Bof c2): 0 in E1, 0 in E2, 0 in Ev, at most 1 in E12!
    --   Wait: Bof c3 meets Bof c1 in 1 pt, Bof c2 in 1 pt:
    --     - If vstar ∈ Bof c3: the other 2 pts of Bof c3 lie in F \ (Bof c1 ∪ Bof c2)!
    --       So total in E' hitting Bof c3 <= |Ev \ {D1}| (<= 2) + |E12| (<= 1) = 3 < 4!!
    --     - If vstar ∉ Bof c3: the 3 pts of Bof c3 are 1 in B1\{vstar} (<=1 in E2), 1 in B2\{vstar} (<=1 in E1),
    --       and 1 in F\(B1∪B2) (<=1 in E12) -> total <= 1 + 1 + 1 = 3 < 4!!
    by_cases hT1 : T.card = 1
    · obtain ⟨d, hdT⟩ := card_pos.mp hT_pos
      have h1 : (av' d.1).card ≤ UT.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E' => av' x.1) hdT)
      have := hav'_ge1 d.1 d.2; omega
    · by_cases hT2 : T.card = 2
      · have hex : ∃ d ∈ T, d.1 ∉ E12 := by
          by_contra hall; push Not at hall
          have hsub : T.image Subtype.val ⊆ E12 := fun D hD => by
            obtain ⟨d, hdT, rfl⟩ := mem_image.mp hD; exact hall d hdT
          have hle := card_le_card hsub
          rw [card_image_of_injective _ Subtype.val_injective] at hle; omega
        obtain ⟨d, hdT, hd12⟩ := hex
        have h1 : (av' d.1).card ≤ UT.card := card_le_card (subset_biUnion_of_mem (fun x : ↑E' => av' x.1) hdT)
        have := hav'_ge2_no12 d.1 d.2 hd12; omega
      · -- T.card ∈ {3, 4}: in BOTH cases, there exists c3 ∈ (U.erase c0) \ UT (and if T.card = 3, TWO such colors c3, c4)!
        have hUc0_card : (U.erase c0).card = 4 := by rw [card_erase_of_mem hc0U]; omega
        have hRem_card : ((U.erase c0) \ UT).card = 4 - UT.card := by
          rw [card_sdiff_of_subset hUT_sub, hUc0_card]
        have hc_hitT : ∀ c ∈ (U.erase c0) \ UT, Bof c ∉ C4 ∧ Bof c ⊆ F ∧
            ∀ d ∈ T, (d.1 ∩ Bof c).Nonempty := fun c hc => by
          have hcU : c ∈ U := mem_of_mem_erase (mem_sdiff.mp hc).1
          have hcne1 : c ≠ c1 := fun h => hc1nU (h ▸ hcU)
          have hcne2 : c ≠ c2 := fun h => hc2nU (h ▸ hcU)
          have hcn4 : Bof c ∉ C4 := fun h => by
            rw [hC4eq] at h
            rcases mem_insert.mp h with h1 | h2
            · exact hcne1 (hBof_inj h1)
            · exact hcne2 (hBof_inj (mem_singleton.mp h2))
          have hBF : Bof c ⊆ F := fun x hx => by
            by_contra hxF
            have hpos : 0 < (Bof c \ F).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxF⟩⟩
            have hs := hB_sdiff_F (Bof c) (hBof_mem c); have hle4 := hb4 (Bof c) (mem_filter.mp (hCL (hBof_mem c))).1
            exact hcn4 (mem_filter.mpr ⟨hBof_mem c, by omega⟩)
          refine ⟨hcn4, hBF, fun d hdT => ?_⟩
          by_contra hnd
          have hdisj : Disjoint d.1 (Bof c) := disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
          have hcav : c ∈ av' d.1 := mem_erase.mpr ⟨ne_of_mem_erase (mem_sdiff.mp hc).1, mem_filter.mpr ⟨mem_univ c, hdisj⟩⟩
          exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨d, hdT, hcav⟩)
        -- Helper: for ANY y ∈ F, bound #(E' ∩ {D | y ∈ D}) by its exact class!
        have hE'_Ev_le2 : (E'.filter fun D => vstar ∈ D).card ≤ 2 := by
          have hsub : E'.filter (fun D => vstar ∈ D) ⊆ Ev.erase D1 := fun D hD =>
            mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase (mem_filter.mp hD).1),
              mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hD).1), (mem_filter.mp hD).2⟩⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hD1Ev]; omega)
        have hE_notv_hit_y : ∀ y ∈ F, y ≠ vstar →
            (E.filter fun D => y ∈ D ∧ D ∉ E12).card ≤ 1 := fun y hyF hyv => by
          -- If D ∈ E \ E12 has y ∈ D (y ∈ F \ {vstar}), then D ∉ Ev (since |D ∩ F| <= 1!), so D ∈ E1 ∪ E2!
          -- Moreover D cannot be in BOTH E1 (requires y ∈ Bof c2) and E2 (requires y ∈ Bof c1), since Bof c1 ∩ Bof c2 = {vstar}!
          by_cases hyB2 : y ∈ Bof c2
          · have hsub : E.filter (fun D => y ∈ D ∧ D ∉ E12) ⊆ E.filter fun D => u1 ∈ D ∧ y ∈ D := by
              intro D hD; obtain ⟨hDE, hyD, hn12⟩ := mem_filter.mp hD
              have hDnEv : D ∉ Ev := fun hv => by
                have h2c : 2 ≤ (D ∩ F).card := by
                  have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hyF⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hv).2, hvstarF⟩)))
                  rw [card_pair hyv] at this; exact this
                have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
              have hmem := hE_part ▸ hDE
              rcases mem_union.mp hmem with h1 | hrest
              · exact absurd h1 hDnEv
              · rcases mem_union.mp hrest with h12 | hrest2
                · exact absurd h12 hn12
                · rcases mem_union.mp hrest2 with h1 | h2
                  · exact mem_filter.mpr ⟨hDE, (mem_filter.mp h1).2.1, hyD⟩
                  · -- D ∈ E2 => u2 ∈ D and y ∈ D, BOTH in Bof c2! Contradicts hlin!
                    have hsub2 : ({u2, y} : Block13) ⊆ D ∩ Bof c2 := fun z hz => by
                      rcases mem_insert.mp hz with rfl | hz'
                      · exact mem_inter.mpr ⟨(mem_filter.mp h2).2.1, hu2B2⟩
                      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hyD, hyB2⟩
                    have h2c : 2 ≤ (D ∩ Bof c2).card := by
                      have := card_le_card hsub2; rw [card_pair (fun h : u2 = y => hu2nF (h ▸ hyF))] at this; exact this
                    have h1c := hlin D (mem_filter.mp (mem_sdiff.mp hDE).1).1 (Bof c2)
                      (mem_filter.mp (hCL (hBof_mem c2))).1 (fun h => (mem_sdiff.mp hDE).2 (h ▸ hBof_mem c2))
                    omega
            exact (card_le_card hsub).trans (hE_pair_le1 u1 y (fun h => hu1nF (h ▸ hyF)))
          · by_cases hyB1 : y ∈ Bof c1
            · have hsub : E.filter (fun D => y ∈ D ∧ D ∉ E12) ⊆ E.filter fun D => u2 ∈ D ∧ y ∈ D := by
                intro D hD; obtain ⟨hDE, hyD, hn12⟩ := mem_filter.mp hD
                have hDnEv : D ∉ Ev := fun hv => by
                  have h2c : 2 ≤ (D ∩ F).card := by
                    have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hyF⟩)
                      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hv).2, hvstarF⟩)))
                    rw [card_pair hyv] at this; exact this
                  have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                have hmem := hE_part ▸ hDE
                rcases mem_union.mp hmem with h1 | hrest
                · exact absurd h1 hDnEv
                · rcases mem_union.mp hrest with h12 | hrest2
                  · exact absurd h12 hn12
                  · rcases mem_union.mp hrest2 with h1 | h2
                    · have hsub2 : ({u1, y} : Block13) ⊆ D ∩ Bof c1 := fun z hz => by
                        rcases mem_insert.mp hz with rfl | hz'
                        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.1, hu1B1⟩
                        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hyD, hyB1⟩
                      have h2c : 2 ≤ (D ∩ Bof c1).card := by
                        have := card_le_card hsub2; rw [card_pair (fun h : u1 = y => hu1nF (h ▸ hyF))] at this; exact this
                      have h1c := hlin D (mem_filter.mp (mem_sdiff.mp hDE).1).1 (Bof c1)
                        (mem_filter.mp (hCL (hBof_mem c1))).1 (fun h => (mem_sdiff.mp hDE).2 (h ▸ hBof_mem c1))
                      omega
                    · exact mem_filter.mpr ⟨hDE, (mem_filter.mp h2).2.1, hyD⟩
              exact (card_le_card hsub).trans (hE_pair_le1 u2 y (fun h => hu2nF (h ▸ hyF)))
            · -- y ∉ Bof c1 ∧ y ∉ Bof c2 => ZERO blocks in E \ E12 can contain y!
              have hemp : E.filter (fun D => y ∈ D ∧ D ∉ E12) = ∅ := by
                ext D; simp only [mem_filter, notMem_empty, iff_false, not_and]
                intro hDE hyD hn12
                have hDnEv : D ∉ Ev := fun hv => by
                  have h2c : 2 ≤ (D ∩ F).card := by
                    have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hyF⟩)
                      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hv).2, hvstarF⟩)))
                    rw [card_pair hyv] at this; exact this
                  have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                have hmem := hE_part ▸ hDE
                rcases mem_union.mp hmem with h1 | hrest
                · exact hDnEv h1
                · rcases mem_union.mp hrest with h12 | hrest2
                  · exact hn12 h12
                  · rcases mem_union.mp hrest2 with h1 | h2
                    · obtain ⟨x2, hx2⟩ := (hE_hit12 D hDE).2
                      have hx2F : x2 ∈ F := by
                        by_contra h
                        exact (mem_filter.mp h1).2.2 ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, h⟩)) ▸ (mem_inter.mp hx2).1)
                      have hxy : x2 = y := by
                        by_contra hne
                        have h2c : 2 ≤ (D ∩ F).card := by
                          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx2).1, hx2F⟩)
                            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hyF⟩)))
                          rw [card_pair hne] at this; exact this
                        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                      exact hyB2 (hxy ▸ (mem_inter.mp hx2).2)
                    · obtain ⟨x1, hx1⟩ := (hE_hit12 D hDE).1
                      have hx1F : x1 ∈ F := by
                        by_contra h
                        exact (mem_filter.mp h2).2.2 ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, h⟩)) ▸ (mem_inter.mp hx1).1)
                      have hxy : x1 = y := by
                        by_contra hne
                        have h2c : 2 ≤ (D ∩ F).card := by
                          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hyF⟩)))
                          rw [card_pair hne] at this; exact this
                        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                      exact hyB1 (hxy ▸ (mem_inter.mp hx1).2)
              rw [hemp, card_empty]; omega
        -- Now finish T.card = 3 and T.card = 4!
        by_cases hT3 : T.card = 3
        · have hR2 : 2 ≤ ((U.erase c0) \ UT).card := by omega
          obtain ⟨c3, hc3, c4, hc4, hc34⟩ := one_lt_card.mp (by omega : 1 < ((U.erase c0) \ UT).card)
          obtain ⟨_, hB3F, hT3hit⟩ := hc_hitT c3 hc3
          obtain ⟨_, hB4F, hT4hit⟩ := hc_hitT c4 hc4
          obtain ⟨xstar, hxstarF, hx3, hx4, hxuniq⟩ :=
            hC_inter_F (Bof c3) (hBof_mem c3) (Bof c4) (hBof_mem c4) (fun h => hc34 (hBof_inj h))
          have hT_sub_x : T.image Subtype.val ⊆ E'.filter fun D => xstar ∈ D := by
            intro D hD; obtain ⟨d, hdT, rfl⟩ := mem_image.mp hD
            obtain ⟨y3, hy3⟩ := hT3hit d hdT
            obtain ⟨y4, hy4⟩ := hT4hit d hdT
            have hy34 : y3 = y4 := by
              by_contra hne
              have h2c : 2 ≤ (d.1 ∩ F).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hy3).1, hB3F (mem_inter.mp hy3).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy4).1, hB4F (mem_inter.mp hy4).2⟩)))
                rw [card_pair hne] at this; exact this
              have := hDF1 d.1 (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase d.2))).1
                (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase d.2))).2; omega
            have hy3eq := hxuniq y3 (mem_inter.mp hy3).2 (hy34 ▸ (mem_inter.mp hy4).2)
            exact mem_filter.mpr ⟨d.2, hy3eq ▸ (mem_inter.mp hy3).1⟩
          have hle3 : 3 ≤ (E'.filter fun D => xstar ∈ D).card := by
            have := card_le_card hT_sub_x
            rw [card_image_of_injective _ Subtype.val_injective, hT3] at this; exact this
          by_cases hxv : xstar = vstar
          · rw [hxv] at hle3; omega
          · have hsub2 : (E'.filter fun D => xstar ∈ D) ⊆ (E.filter fun D => xstar ∈ D ∧ D ∉ E12) ∪ E12 := by
              intro D hD; have hDE := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hD).1)
              by_cases h12 : D ∈ E12
              · exact mem_union_right _ h12
              · exact mem_union_left _ (mem_filter.mpr ⟨hDE, (mem_filter.mp hD).2, h12⟩)
            have hle2 := (card_le_card hsub2).trans ((card_union_le _ _).trans
              (Nat.add_le_add (hE_notv_hit_y xstar hxstarF hxv) hE12_le1))
            omega
        · -- T.card = 4 (T.image Subtype.val = E'!), UT.card <= 3 => ∃ c3 ∈ (U.erase c0) \ UT!
          have hT4 : T.card = 4 := by omega
          obtain ⟨c3, hc3⟩ := card_pos.mp (by omega : 0 < ((U.erase c0) \ UT).card)
          obtain ⟨hB3n4, hB3F, hT3hit⟩ := hc_hitT c3 hc3
          have hB3_card : (Bof c3).card = 3 := by
            have h1 := hBF3 (Bof c3) (hBof_mem c3)
            have h2 : Bof c3 ∩ F = Bof c3 := inter_eq_left.mpr hB3F
            rw [h2] at h1; exact h1
          have hE'_hit : ∀ D ∈ E', (D ∩ Bof c3).Nonempty := fun D hDE' => by
            have hTeq : T.image Subtype.val = E' := eq_of_subset_of_card_le
              (fun x hx => by obtain ⟨d, _, rfl⟩ := mem_image.mp hx; exact d.2)
              (by rw [card_image_of_injective _ Subtype.val_injective, hT4, hE'4])
            have : D ∈ T.image Subtype.val := hTeq.symm ▸ hDE'
            obtain ⟨d, hdT, rfl⟩ := mem_image.mp this
            exact hT3hit d hdT
          -- Count E' by which vertex of Bof c3 it hits!
          by_cases hv3 : vstar ∈ Bof c3
          · -- Every y ∈ (Bof c3).erase vstar is outside Bof c1 AND outside Bof c2 (since Bof c3 ∩ Bof c1 = {vstar})!
            have hsub : E' ⊆ (E'.filter fun D => vstar ∈ D) ∪ E12 := by
              intro D hDE'; obtain ⟨y, hy⟩ := hE'_hit D hDE'
              have hyD := (mem_inter.mp hy).1; have hyB3 := (mem_inter.mp hy).2
              by_cases hyv : y = vstar
              · exact mem_union_left _ (mem_filter.mpr ⟨hDE', hyv ▸ hyD⟩)
              · refine mem_union_right _ ?_
                by_contra hn12
                have hyB1 : y ∉ Bof c1 := fun h => hyv (hvstaru y h
                  (by
                    have hne13 : Bof c1 ≠ Bof c3 := fun he => hc1nU ((hBof_inj he) ▸ mem_of_mem_erase (mem_sdiff.mp hc3).1)
                    -- Actually direct hlin on {vstar, y} ⊆ Bof c1 ∩ Bof c3!
                    have hsub2 : ({vstar, y} : Block13) ⊆ Bof c1 ∩ Bof c3 := fun z hz => by
                      rcases mem_insert.mp hz with rfl | hz'
                      · exact mem_inter.mpr ⟨hvstar1, hv3⟩
                      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h, hyB3⟩
                    have h2c : 2 ≤ (Bof c1 ∩ Bof c3).card := by have := card_le_card hsub2; rw [card_pair (Ne.symm hyv)] at this; exact this
                    have h1c := hlin (Bof c1) (mem_filter.mp (hCL (hBof_mem c1))).1
                      (Bof c3) (mem_filter.mp (hCL (hBof_mem c3))).1 hne13
                    omega))
                have hyB2 : y ∉ Bof c2 := fun h => by
                  have hne23 : Bof c2 ≠ Bof c3 := fun he => hc2nU ((hBof_inj he) ▸ mem_of_mem_erase (mem_sdiff.mp hc3).1)
                  have hsub2 : ({vstar, y} : Block13) ⊆ Bof c2 ∩ Bof c3 := fun z hz => by
                    rcases mem_insert.mp hz with rfl | hz'
                    · exact mem_inter.mpr ⟨hvstar2, hv3⟩
                    · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h, hyB3⟩
                  have h2c : 2 ≤ (Bof c2 ∩ Bof c3).card := by have := card_le_card hsub2; rw [card_pair (Ne.symm hyv)] at this; exact this
                  have h1c := hlin (Bof c2) (mem_filter.mp (hCL (hBof_mem c2))).1
                    (Bof c3) (mem_filter.mp (hCL (hBof_mem c3))).1 hne23
                  omega
                have hDE := mem_of_mem_erase (mem_of_mem_erase hDE')
                -- Same emptiness argument: D ∈ E \ E12 contains y ∈ F \ (Bof c1 ∪ Bof c2) is impossible!
                have hDnEv : D ∉ Ev := fun hv => by
                  have h2c : 2 ≤ (D ∩ F).card := by
                    have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)
                      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hv).2, hvstarF⟩)))
                    rw [card_pair hyv] at this; exact this
                  have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                rcases mem_union.mp (hE_part ▸ hDE) with h1 | hrest
                · exact hDnEv h1
                · rcases mem_union.mp hrest with h12 | hrest2
                  · exact hn12 h12
                  · rcases mem_union.mp hrest2 with h1 | h2
                    · obtain ⟨x2, hx2⟩ := (hE_hit12 D hDE).2
                      have hx2F : x2 ∈ F := by
                        by_contra h
                        exact (mem_filter.mp h1).2.2 ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, h⟩)) ▸ (mem_inter.mp hx2).1)
                      have hxy : x2 = y := by
                        by_contra hne
                        have h2c : 2 ≤ (D ∩ F).card := by
                          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx2).1, hx2F⟩)
                            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)))
                          rw [card_pair hne] at this; exact this
                        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                      exact hyB2 (hxy ▸ (mem_inter.mp hx2).2)
                    · obtain ⟨x1, hx1⟩ := (hE_hit12 D hDE).1
                      have hx1F : x1 ∈ F := by
                        by_contra h
                        exact (mem_filter.mp h2).2.2 ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, h⟩)) ▸ (mem_inter.mp hx1).1)
                      have hxy : x1 = y := by
                        by_contra hne
                        have h2c : 2 ≤ (D ∩ F).card := by
                          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)))
                          rw [card_pair hne] at this; exact this
                        have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                      exact hyB1 (hxy ▸ (mem_inter.mp hx1).2)
            have hle3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hE'_Ev_le2 hE12_le1))
            omega
          · -- vstar ∉ Bof c3! Bof c3 has 3 pts: 1 in B1\{vstar}, 1 in B2\{vstar}, 1 in F\(B1∪B2)!
            -- Wait: E' ⊆ ((Bof c3 ∩ (Bof c1 ∪ Bof c2)).biUnion (fun y => E.filter (y ∈ · ∧ · ∉ E12))) ∪ E12!
            -- And |(Bof c3 ∩ (Bof c1 ∪ Bof c2))| <= 2 (at most 1 in B1, 1 in B2 by hlin!), each has <= 1 block -> <= 2 + 1 = 3 < 4!!
            have hB3_12 : (Bof c3 ∩ (Bof c1 ∪ Bof c2)).card ≤ 2 := by
              have hsub : Bof c3 ∩ (Bof c1 ∪ Bof c2) ⊆ (Bof c3 ∩ Bof c1) ∪ (Bof c3 ∩ Bof c2) := by
                intro x hx; rw [mem_inter, mem_union] at hx; rcases hx.2 with h | h
                · exact mem_union_left _ (mem_inter.mpr ⟨hx.1, h⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨hx.1, h⟩)
              have hne13 : Bof c3 ≠ Bof c1 := fun he => hc1nU ((hBof_inj he.symm) ▸ mem_of_mem_erase (mem_sdiff.mp hc3).1)
              have hne23 : Bof c3 ≠ Bof c2 := fun he => hc2nU ((hBof_inj he.symm) ▸ mem_of_mem_erase (mem_sdiff.mp hc3).1)
              have h1 := hlin (Bof c3) (mem_filter.mp (hCL (hBof_mem c3))).1 (Bof c1) (mem_filter.mp (hCL (hBof_mem c1))).1 hne13
              have h2 := hlin (Bof c3) (mem_filter.mp (hCL (hBof_mem c3))).1 (Bof c2) (mem_filter.mp (hCL (hBof_mem c2))).1 hne23
              exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
            have hsub : E' ⊆ ((Bof c3 ∩ (Bof c1 ∪ Bof c2)).biUnion fun y => E.filter fun D => y ∈ D ∧ D ∉ E12) ∪ E12 := by
              intro D hDE'; have hDE := mem_of_mem_erase (mem_of_mem_erase hDE')
              by_cases h12 : D ∈ E12
              · exact mem_union_right _ h12
              · obtain ⟨y, hy⟩ := hE'_hit D hDE'
                have hyD := (mem_inter.mp hy).1; have hyB3 := (mem_inter.mp hy).2
                have hyv : y ≠ vstar := fun h => hv3 (h ▸ hyB3)
                have hy12 : y ∈ Bof c1 ∪ Bof c2 := by
                  by_contra hyno
                  have hyB1 : y ∉ Bof c1 := fun h => hyno (mem_union_left _ h)
                  have hyB2 : y ∉ Bof c2 := fun h => hyno (mem_union_right _ h)
                  have hDnEv : D ∉ Ev := fun hv => by
                    have h2c : 2 ≤ (D ∩ F).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hv).2, hvstarF⟩)))
                      rw [card_pair hyv] at this; exact this
                    have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                  rcases mem_union.mp (hE_part ▸ hDE) with h1 | hrest
                  · exact hDnEv h1
                  · rcases mem_union.mp hrest with h12' | hrest2
                    · exact h12 h12'
                    · rcases mem_union.mp hrest2 with h1 | h2
                      · obtain ⟨x2, hx2⟩ := (hE_hit12 D hDE).2
                        have hx2F : x2 ∈ F := by
                          by_contra h
                          exact (mem_filter.mp h1).2.2 ((mem_singleton.mp (hu2eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, h⟩)) ▸ (mem_inter.mp hx2).1)
                        have hxy : x2 = y := by
                          by_contra hne
                          have h2c : 2 ≤ (D ∩ F).card := by
                            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx2).1, hx2F⟩)
                              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)))
                            rw [card_pair hne] at this; exact this
                          have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                        exact hyB2 (hxy ▸ (mem_inter.mp hx2).2)
                      · obtain ⟨x1, hx1⟩ := (hE_hit12 D hDE).1
                        have hx1F : x1 ∈ F := by
                          by_contra h
                          exact (mem_filter.mp h2).2.2 ((mem_singleton.mp (hu1eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, h⟩)) ▸ (mem_inter.mp hx1).1)
                        have hxy : x1 = y := by
                          by_contra hne
                          have h2c : 2 ≤ (D ∩ F).card := by
                            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, hx1F⟩)
                              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyD, hB3F hyB3⟩)))
                            rw [card_pair hne] at this; exact this
                          have := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2; omega
                        exact hyB1 (hxy ▸ (mem_inter.mp hx1).2)
                exact mem_union_left _ (mem_biUnion.mpr ⟨y, mem_inter.mpr ⟨hyB3, hy12⟩, mem_filter.mpr ⟨hDE, hyD, h12⟩⟩)
            have hbi_le2 : ((Bof c3 ∩ (Bof c1 ∪ Bof c2)).biUnion fun y => E.filter fun D => y ∈ D ∧ D ∉ E12).card ≤ 2 := by
              refine card_biUnion_le.trans ?_
              have hterm : ∀ y ∈ Bof c3 ∩ (Bof c1 ∪ Bof c2), (E.filter fun D => y ∈ D ∧ D ∉ E12).card ≤ 1 := fun y hy =>
                hE_notv_hit_y y (hB3F (mem_inter.mp hy).1) (fun h => hv3 (h ▸ (mem_inter.mp hy).1))
              exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul]; omega)
            have hle3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hbi_le2 hE12_le1))
            omega
  -- Hall holds on (E', av')! Return the raw pairing data (D1, D2, c0, E', f') cleanly!
  obtain ⟨f', hf'inj, hf'av⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun D : ↑E' => av' D.1)).mp hHall'
  exact ⟨D1, D2, c0, E', f', hD1E, hD2E, hD12_ne, hD12_disj, rfl,
    (mem_filter.mp hc01).2, (mem_filter.mp hc02).2, hf'inj,
    fun d => ⟨ne_of_mem_erase (hf'av d), (mem_filter.mp (mem_of_mem_erase (hf'av d))).2⟩⟩

set_option maxHeartbeats 400000 in
/-- Assemble the structural 7-coloring from `Fano_pair_and_color`'s raw pairing `(D1, D2, c0, E', f')`. -/
private lemma Fano_pair_assemble (L : Finset Block13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (eC : ↑C ≃ Fin 7) (c1 c2 : Fin 7)
    (hE_hit12 : ∀ D ∈ (L.filter fun b => 3 ≤ b.card) \ C,
      (D ∩ (eC.symm c1).1).Nonempty ∧ (D ∩ (eC.symm c2).1).Nonempty)
    (D1 D2 : Block13) (c0 : Fin 7) (E' : Finset Block13) (f' : ↑E' → Fin 7)
    (hD1E : D1 ∈ (L.filter fun b => 3 ≤ b.card) \ C)
    (hD2E : D2 ∈ (L.filter fun b => 3 ≤ b.card) \ C)
    (hD12_ne : D1 ≠ D2) (hD12_disj : Disjoint D1 D2)
    (hE'_eq : E' = (((L.filter fun b => 3 ≤ b.card) \ C).erase D1).erase D2)
    (hc01 : Disjoint D1 (eC.symm c0).1) (hc02 : Disjoint D2 (eC.symm c0).1)
    (hf'inj : Function.Injective f')
    (hf'ok : ∀ d : ↑E', f' d ≠ c0 ∧ Disjoint d.1 (eC.symm (f' d)).1) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let E := L3 \ C
    ∃ c3 : ↑L3 → Fin 7,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ B (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = eC ⟨B, hB⟩) ∧
      c0 ≠ c1 ∧ c0 ≠ c2 ∧
      (∀ D (hDE : D ∈ E), c3 ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c1 ∧ c3 ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c2) ∧
      (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c0).card = 2 ∧
      ∀ c : Fin 7, c ≠ c0 → (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1 := by
  intro L3 E
  let Bof (c : Fin 7) : Block13 := (eC.symm c).1
  have hmemE' : ∀ {D : Block13}, D ∈ L3 → D ∉ C → ¬ (D = D1 ∨ D = D2) → D ∈ E' := fun hD hC h12 =>
    hE'_eq ▸ mem_erase.mpr ⟨fun h => h12 (Or.inr h), mem_erase.mpr ⟨fun h => h12 (Or.inl h), mem_sdiff.mpr ⟨hD, hC⟩⟩⟩
  let c3fun : ↑L3 → Fin 7 := fun A =>
    if hA : A.1 ∈ C then eC ⟨A.1, hA⟩
    else if h12 : A.1 = D1 ∨ A.1 = D2 then c0
    else f' ⟨A.1, hmemE' A.2 hA h12⟩
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3fun A ≠ c3fun B := by
    intro A B hne hinter heq
    dsimp only [c3fun] at heq
    by_cases hA : A.1 ∈ C
    · rw [dif_pos hA] at heq
      by_cases hB : B.1 ∈ C
      · rw [dif_pos hB] at heq
        exact hne (Subtype.ext (congrArg (Subtype.val : ↑C → Block13) (eC.injective heq)))
      · rw [dif_neg hB] at heq
        have hBeq : (eC.symm (eC ⟨A.1, hA⟩)).1 = A.1 := by simp
        by_cases hB12 : B.1 = D1 ∨ B.1 = D2
        · rw [dif_pos hB12] at heq
          have hdisj : Disjoint B.1 A.1 := by
            rw [← hBeq, heq]; rcases hB12 with h1 | h2
            · rw [h1]; exact hc01
            · rw [h2]; exact hc02
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
        · rw [dif_neg hB12] at heq
          have hdisj := (hf'ok ⟨B.1, hmemE' B.2 hB hB12⟩).2
          rw [← heq, hBeq] at hdisj
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
    · rw [dif_neg hA] at heq
      by_cases hB : B.1 ∈ C
      · rw [dif_pos hB] at heq
        have hBeq : (eC.symm (eC ⟨B.1, hB⟩)).1 = B.1 := by simp
        by_cases hA12 : A.1 = D1 ∨ A.1 = D2
        · rw [dif_pos hA12] at heq
          have hdisj : Disjoint A.1 B.1 := by
            rw [← hBeq, ← heq]; rcases hA12 with h1 | h2
            · rw [h1]; exact hc01
            · rw [h2]; exact hc02
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [dif_neg hA12] at heq
          have hdisj := (hf'ok ⟨A.1, hmemE' A.2 hA hA12⟩).2
          rw [heq, hBeq] at hdisj
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · rw [dif_neg hB] at heq
        by_cases hA12 : A.1 = D1 ∨ A.1 = D2
        · rw [dif_pos hA12] at heq
          by_cases hB12 : B.1 = D1 ∨ B.1 = D2
          · rw [dif_pos hB12] at heq
            rcases hA12 with hA1 | hA2 <;> rcases hB12 with hB1 | hB2
            · exact hne (Subtype.ext (hA1.trans hB1.symm))
            · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hD12_disj (hA1 ▸ (mem_inter.mp hx).1) (hB2 ▸ (mem_inter.mp hx).2)
            · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hD12_disj (hB1 ▸ (mem_inter.mp hx).2) (hA2 ▸ (mem_inter.mp hx).1)
            · exact hne (Subtype.ext (hA2.trans hB2.symm))
          · rw [dif_neg hB12] at heq
            exact (hf'ok ⟨B.1, hmemE' B.2 hB hB12⟩).1 heq.symm
        · rw [dif_neg hA12] at heq
          by_cases hB12 : B.1 = D1 ∨ B.1 = D2
          · rw [dif_pos hB12] at heq
            exact (hf'ok ⟨A.1, hmemE' A.2 hA hA12⟩).1 heq
          · rw [dif_neg hB12] at heq
            exact hne (Subtype.ext (congrArg (Subtype.val : ↑E' → Block13) (hf'inj heq)))
  have hc3_C : ∀ B (hB : B ∈ C), c3fun ⟨B, hCL hB⟩ = eC ⟨B, hB⟩ := fun B hB => by simp [c3fun, hB]
  have hc0_ne1 : c0 ≠ c1 := fun h => by
    rw [h] at hc01; obtain ⟨x, hx⟩ := (hE_hit12 D1 hD1E).1
    exact disjoint_left.mp hc01 (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hc0_ne2 : c0 ≠ c2 := fun h => by
    rw [h] at hc01; obtain ⟨x, hx⟩ := (hE_hit12 D1 hD1E).2
    exact disjoint_left.mp hc01 (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hc3_ne12 : ∀ D (hDE : D ∈ E), c3fun ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c1 ∧ c3fun ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c2 := fun D hDE => by
    have hDnC : D ∉ C := (mem_sdiff.mp hDE).2
    have h12 := hE_hit12 D hDE
    constructor
    · intro heq
      have hne : (⟨D, (mem_sdiff.mp hDE).1⟩ : ↑L3) ≠ ⟨Bof c1, hCL (eC.symm c1).2⟩ := fun h =>
        hDnC (Subtype.mk.inj h ▸ (eC.symm c1).2)
      have hcB1 : c3fun ⟨Bof c1, hCL (eC.symm c1).2⟩ = c1 := by simpa [Bof] using hc3_C (Bof c1) (eC.symm c1).2
      exact hc3_prop _ _ hne h12.1 (heq.trans hcB1.symm)
    · intro heq
      have hne : (⟨D, (mem_sdiff.mp hDE).1⟩ : ↑L3) ≠ ⟨Bof c2, hCL (eC.symm c2).2⟩ := fun h =>
        hDnC (Subtype.mk.inj h ▸ (eC.symm c2).2)
      have hcB2 : c3fun ⟨Bof c2, hCL (eC.symm c2).2⟩ = c2 := by simpa [Bof] using hc3_C (Bof c2) (eC.symm c2).2
      exact hc3_prop _ _ hne h12.2 (heq.trans hcB2.symm)
  have hc0_card : (E.filter fun D => ∃ hD : D ∈ L3, c3fun ⟨D, hD⟩ = c0).card = 2 := by
    have heq : (E.filter fun D => ∃ hD : D ∈ L3, c3fun ⟨D, hD⟩ = c0) = {D1, D2} := by
      ext D; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hDE, hD, hc⟩
        dsimp only [c3fun] at hc; rw [dif_neg (mem_sdiff.mp hDE).2] at hc
        by_cases h12 : D = D1 ∨ D = D2
        · exact h12
        · rw [dif_neg h12] at hc
          exact absurd hc (hf'ok ⟨D, hmemE' hD (mem_sdiff.mp hDE).2 h12⟩).1
      · rintro (rfl | rfl)
        · refine ⟨hD1E, (mem_sdiff.mp hD1E).1, ?_⟩
          dsimp only [c3fun]; rw [dif_neg (mem_sdiff.mp hD1E).2, dif_pos (Or.inl rfl)]
        · refine ⟨hD2E, (mem_sdiff.mp hD2E).1, ?_⟩
          dsimp only [c3fun]; rw [dif_neg (mem_sdiff.mp hD2E).2, dif_pos (Or.inr rfl)]
    rw [heq, card_pair hD12_ne]
  have hc_other_le1 : ∀ c : Fin 7, c ≠ c0 →
      (E.filter fun D => ∃ hD : D ∈ L3, c3fun ⟨D, hD⟩ = c).card ≤ 1 := fun c hne => by
    rw [Finset.card_le_one]
    intro A hA B hB
    obtain ⟨hAE, _, hcA⟩ := mem_filter.mp hA
    obtain ⟨hBE, _, hcB⟩ := mem_filter.mp hB
    dsimp only [c3fun] at hcA hcB
    rw [dif_neg (mem_sdiff.mp hAE).2] at hcA; rw [dif_neg (mem_sdiff.mp hBE).2] at hcB
    have hA12 : ¬ (A = D1 ∨ A = D2) := fun h => hne (by rw [dif_pos h] at hcA; exact hcA.symm)
    have hB12 : ¬ (B = D1 ∨ B = D2) := fun h => hne (by rw [dif_pos h] at hcB; exact hcB.symm)
    rw [dif_neg hA12] at hcA; rw [dif_neg hB12] at hcB
    exact congrArg Subtype.val (hf'inj (hcA.trans hcB.symm))
  exact ⟨c3fun, hc3_prop, hc3_C, hc0_ne1, hc0_ne2, hc3_ne12, hc0_card, hc_other_le1⟩

set_option maxHeartbeats 400000 in
/-- Structural 7-coloring of a Fano `K_7` linear space with `n_4 ≤ 2` and `|L_3| ≤ 13`:
either Hall passes (at most 1 `Ext` block per color) or Hall fails (`C4.card = 2`,
one paired color `c0` with 2 `Ext` blocks, `c1, c2` have 0 `Ext` blocks, all others `≤ 1`). -/
lemma exists_7col_of_K7_n4_le_2_struct (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let E := L3 \ C
    ∃ (eC : ↑C ≃ Fin 7) (c3 : ↑L3 → Fin 7),
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ B (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = eC ⟨B, hB⟩) ∧
      ((∀ c : Fin 7, (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1) ∨
       (∃ c0 c1 c2 : Fin 7, c1 ≠ c2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧
         (eC.symm c1).1.card = 4 ∧ (eC.symm c2).1.card = 4 ∧
         (∀ D (hDE : D ∈ E), c3 ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c1 ∧ c3 ⟨D, (mem_sdiff.mp hDE).1⟩ ≠ c2) ∧
         (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c0).card = 2 ∧
         ∀ c : Fin 7, c ≠ c0 → (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1)) := by
  intro L3 E
  let eC : ↑C ≃ Fin 7 := C.equivFin.trans (finCongr hC7)
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (eC.symm c).1
  by_cases hHall : ∀ S : Finset ↑E, S.card ≤ (S.biUnion fun D => avail D.1).card
  · obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun D : ↑E => avail D.1)).mp hHall
    let c3 : ↑L3 → Fin 7 := fun A => if hA : A.1 ∈ C then eC ⟨A.1, hA⟩ else f ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩
    refine ⟨eC, c3, ?_, fun B hB => by simp [c3, hB], Or.inl ?_⟩
    · intro A B hne hinter heq
      dsimp only [c3] at heq
      split_ifs at heq with hA hB hB
      · exact hne (Subtype.ext (congrArg (Subtype.val : ↑C → Block13) (eC.injective heq)))
      · have hdisj := (mem_filter.mp (hfav ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩)).2
        rw [← heq] at hdisj
        have hBeq : (eC.symm (eC ⟨A.1, hA⟩)).1 = A.1 := by simp
        rw [hBeq] at hdisj
        obtain ⟨x, hx⟩ := hinter
        exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
      · have hdisj := (mem_filter.mp (hfav ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩)).2
        rw [heq] at hdisj
        have hBeq : (eC.symm (eC ⟨B.1, hB⟩)).1 = B.1 := by simp
        rw [hBeq] at hdisj
        obtain ⟨x, hx⟩ := hinter
        exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · exact hne (Subtype.ext (congrArg (Subtype.val : ↑E → Block13) (hfinj heq)))
    · intro c; rw [Finset.card_le_one]
      intro A hA B hB
      obtain ⟨hAE, hAL3, hcA⟩ := mem_filter.mp hA
      obtain ⟨hBE, hBL3, hcB⟩ := mem_filter.mp hB
      dsimp only [c3] at hcA hcB
      rw [dif_neg (mem_sdiff.mp hAE).2] at hcA
      rw [dif_neg (mem_sdiff.mp hBE).2] at hcB
      exact congrArg Subtype.val (hfinj (hcA.trans hcB.symm))
  · obtain ⟨hC4_eq2, hE6, c1, c2, hc12, hB1C4, hB2C4, hE_hit12⟩ :=
      Fano_Hall_fail_c4 L hsize hlin hcov hb4 hn4 hL3_le13 C hCL hC7 hCint eC hHall
    obtain ⟨D1, D2, c0, E', f', hD1E, hD2E, hD12_ne, hD12_disj, hE'_eq, hc01, hc02, hf'inj, hf'ok⟩ :=
      Fano_pair_and_color L hsize hlin hcov hb4 hn4 hL3_le13 C hCL hC7 hCint eC hC4_eq2 hE6 c1 c2 hc12 hB1C4 hB2C4 hE_hit12
    obtain ⟨c3, hprop, hC_eq, hc01', hc02', hne12, hc0card, hoth⟩ :=
      Fano_pair_assemble L C hCL eC c1 c2 hE_hit12 D1 D2 c0 E' f' hD1E hD2E hD12_ne hD12_disj hE'_eq hc01 hc02 hf'inj hf'ok
    exact ⟨eC, c3, hprop, hC_eq, Or.inr ⟨c0, c1, c2, hc12, hc01', hc02',
      (mem_filter.mp hB1C4).2, (mem_filter.mp hB2C4).2, hne12, hc0card, hoth⟩⟩

set_option maxHeartbeats 400000 in
/-- Every linear space on `Fin 13` with `n_4 ≤ 2`, `|L_3| ≤ 13`, and a `K_7` admits a proper 7-coloring. -/
lemma exists_7col_of_K7_n4_le_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7)
    (hCint : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  obtain ⟨_, c3, hprop, _⟩ :=
    exists_7col_of_K7_n4_le_2_struct L hsize hlin hcov hb4 hn4 hL3_le13 C hCL hC7 hCint
  exact ⟨c3, hprop⟩

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- `H1`: Fano `K_7` with `k_4 = 0` (`b₁ ∉ C ∧ b₂ ∉ C`) and Hall-pass `7`-coloring of `L_3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 4) → L3.card ≤ 13 →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v => k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty → ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  ∀ (b₁ b₂ : Finset (Fin 13)), b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → b₁.card = 4 → b₂.card = 4 →
  (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (C : Finset (Finset (Fin 13))) (hCL : C ⊆ L3), C.card = 7 →
  let F := univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  F.card = 7 → (∀ B ∈ C, (B ∩ F).card = 3) → (∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1) →
  b₁ ∉ C → b₂ ∉ C → ∀ (eC : ↑C ≃ Fin 7) (c3 : ↑L3 → Fin 7),
  (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∀ B (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = eC ⟨B, hB⟩) →
  (∀ c : Fin 7, ((L3 \ C).filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1) → False

/-- `H2`: Fano `K_7` with `k_4 ∈ {1, 2}` (`b₁ ∈ C`) and Hall-pass or Hall-fail `7`-coloring of `L_3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → (∀ b ∈ L, b.card ≤ 4) → L3.card ≤ 13 →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v => k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty → ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  ∀ (b₁ b₂ : Finset (Fin 13)), b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → b₁.card = 4 → b₂.card = 4 →
  (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∀ (C : Finset (Finset (Fin 13))), C ⊆ L3 → C.card = 7 →
  let F := univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
  F.card = 7 → (∀ B ∈ C, (B ∩ F).card = 3) → (∀ D ∈ L3, D ∉ C → (D ∩ F).card ≤ 1) →
  b₁ ∈ C → ∀ (c3 : ↑L3 → Fin 7),
  (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  let cnt c := ((L3 \ C).filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = c).card
  ((∀ c : Fin 7, cnt c ≤ 1) ∨
    (b₂ ∈ C ∧ (∀ D ∈ L3 \ C, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty) ∧
      ∃ c0 : Fin 7, cnt c0 = 2 ∧ ∀ c : Fin 7, c ≠ c0 → cnt c ≤ 1)) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore _hge9 hle13 _hLlo _hLhi _hW12 hex4 _hexD _hleD _hno6 _hc7 hK7
  obtain ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩ := hex4
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hbL => by
    by_cases h1b : b = b₁
    · rw [h1b, hb1c]
    · by_cases h2b : b = b₂
      · rw [h2b, hb2c]
      · exact (hb3 b hbL h1b h2b).trans (by omega)
  have hn4 : (L.filter fun b => b.card = 4).card ≤ 2 := by
    have hsub : (L.filter fun b => b.card = 4) ⊆ {b₁, b₂} := fun b hb => by
      have hbL := (mem_filter.mp hb).1
      have hbc := (mem_filter.mp hb).2
      by_cases h1b : b = b₁
      · exact mem_insert.mpr (Or.inl h1b)
      · by_cases h2b : b = b₂
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h2b))
        · have := hb3 b hbL h1b h2b; omega
    exact (card_le_card hsub).trans (card_le_two)
  obtain ⟨C, hCL, hC7, hCint⟩ := hK7
  obtain ⟨hF7, _, hBF3, hDF1⟩ := Fano_of_K7_of_n4_le_2 L hsize hlin hcov hb4 hn4 C hCL hC7 hCint
  let eC : ↑C ≃ Fin 7 := C.equivFin.trans (finCongr hC7)
  let E := L3 \ C
  let avail (D : Block13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => Disjoint D (eC.symm c).1
  have hstruct_full : ∃ c3 : ↑L3 → Fin 7,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ B (hB : B ∈ C), c3 ⟨B, hCL hB⟩ = eC ⟨B, hB⟩) ∧
      ((∀ c : Fin 7, (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1) ∨
        (b₁ ∈ C ∧ b₂ ∈ C ∧ (∀ D ∈ E, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty) ∧
          ∃ c0 : Fin 7,
            (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c0).card = 2 ∧
            ∀ c : Fin 7, c ≠ c0 → (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c).card ≤ 1)) := by
    by_cases hHall : ∀ S : Finset ↑E, S.card ≤ (S.biUnion fun D => avail D.1).card
    · obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun D : ↑E => avail D.1)).mp hHall
      let c3 : ↑L3 → Fin 7 := fun A => if hA : A.1 ∈ C then eC ⟨A.1, hA⟩ else f ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩
      refine ⟨c3, ?_, fun B hB => by simp [c3, hB], Or.inl ?_⟩
      · intro A B hne hinter heq
        dsimp only [c3] at heq
        split_ifs at heq with hA hB hB
        · exact hne (Subtype.ext (congrArg (Subtype.val : ↑C → Block13) (eC.injective heq)))
        · have hdisj := (mem_filter.mp (hfav ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩)).2
          rw [← heq] at hdisj
          have hBeq : (eC.symm (eC ⟨A.1, hA⟩)).1 = A.1 := by simp
          rw [hBeq] at hdisj
          obtain ⟨x, hx⟩ := hinter
          exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
        · have hdisj := (mem_filter.mp (hfav ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩)).2
          rw [heq] at hdisj
          have hBeq : (eC.symm (eC ⟨B.1, hB⟩)).1 = B.1 := by simp
          rw [hBeq] at hdisj
          obtain ⟨x, hx⟩ := hinter
          exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (congrArg (Subtype.val : ↑E → Block13) (hfinj heq)))
      · intro c; rw [Finset.card_le_one]
        intro A hA B hB
        obtain ⟨hAE, hAL3, hcA⟩ := mem_filter.mp hA
        obtain ⟨hBE, hBL3, hcB⟩ := mem_filter.mp hB
        dsimp only [c3] at hcA hcB
        rw [dif_neg (mem_sdiff.mp hAE).2] at hcA
        rw [dif_neg (mem_sdiff.mp hBE).2] at hcB
        exact congrArg Subtype.val (hfinj (hcA.trans hcB.symm))
    · obtain ⟨hC4_eq2, hE6, c1, c2, hc12, hB1C4, hB2C4, hE_hit12⟩ :=
        Fano_Hall_fail_c4 L hsize hlin hcov hb4 hn4 hle13 C hCL hC7 hCint eC hHall
      obtain ⟨D1, D2, c0, E', f', hD1E, hD2E, hD12_ne, hD12_disj, hE'_eq, hc01, hc02, hf'inj, hf'ok⟩ :=
        Fano_pair_and_color L hsize hlin hcov hb4 hn4 hle13 C hCL hC7 hCint eC hC4_eq2 hE6 c1 c2 hc12 hB1C4 hB2C4 hE_hit12
      obtain ⟨c3, hprop, hC_eq, _hc01', _hc02', _hne12, hc0card, hoth⟩ :=
        Fano_pair_assemble L C hCL eC c1 c2 hE_hit12 D1 D2 c0 E' f' hD1E hD2E hD12_ne hD12_disj hE'_eq hc01 hc02 hf'inj hf'ok
      have hB1_eq : (eC.symm c1).1 = b₁ ∨ (eC.symm c1).1 = b₂ := by
        have hmemL := (mem_filter.mp (hCL (eC.symm c1).2)).1
        have h4 := (mem_filter.mp hB1C4).2
        by_contra h; push Not at h; have := hb3 _ hmemL h.1 h.2; omega
      have hB2_eq : (eC.symm c2).1 = b₁ ∨ (eC.symm c2).1 = b₂ := by
        have hmemL := (mem_filter.mp (hCL (eC.symm c2).2)).1
        have h4 := (mem_filter.mp hB2C4).2
        by_contra h; push Not at h; have := hb3 _ hmemL h.1 h.2; omega
      have hB12_ne : (eC.symm c1).1 ≠ (eC.symm c2).1 := fun heq =>
        hc12 (eC.symm.injective (Subtype.ext heq))
      have hb12C : b₁ ∈ C ∧ b₂ ∈ C ∧ ∀ D ∈ E, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty := by
        rcases hB1_eq with h1eq | h1eq <;> rcases hB2_eq with h2eq | h2eq
        · exact absurd (h1eq.trans h2eq.symm) hB12_ne
        · refine ⟨h1eq ▸ (eC.symm c1).2, h2eq ▸ (eC.symm c2).2, fun D hD => ?_⟩
          have hh := hE_hit12 D hD; rw [h1eq, h2eq] at hh; exact hh
        · refine ⟨h2eq ▸ (eC.symm c2).2, h1eq ▸ (eC.symm c1).2, fun D hD => ?_⟩
          have hh := hE_hit12 D hD; rw [h1eq, h2eq] at hh; exact ⟨hh.2, hh.1⟩
        · exact absurd (h1eq.trans h2eq.symm) hB12_ne
      exact ⟨c3, hprop, hC_eq, Or.inr ⟨hb12C.1, hb12C.2.1, hb12C.2.2, c0, hc0card, hoth⟩⟩
  obtain ⟨c3, hc3_prop, hc3_C, hst⟩ := hstruct_full
  have hfilt_eq : ∀ c : Fin 7,
      (E.filter fun D => ∃ A : ↑L3, A.1 = D ∧ c3 A = c) =
      (E.filter fun D => ∃ hD : D ∈ L3, c3 ⟨D, hD⟩ = c) := fun c => by
    ext D; simp only [mem_filter]
    exact ⟨fun ⟨h1, A, hAD, hAc⟩ => ⟨h1, hAD ▸ A.2, by rcases A with ⟨A1, hA2⟩; dsimp only at hAD; subst hAD; exact hAc⟩,
      fun ⟨h1, hD, hDc⟩ => ⟨h1, ⟨D, hD⟩, rfl, hDc⟩⟩
  by_cases hb1C : b₁ ∈ C
  · exfalso
    refine h2 L hsize hlin hcov hb4 hle13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C c3 hc3_prop ?_
    rcases hst with hpass | ⟨_, hb2C, hhit, c0, hc0, hoth⟩
    · exact Or.inl (fun c => (le_of_eq (congrArg Finset.card (hfilt_eq c))).trans (hpass c))
    · exact Or.inr ⟨hb2C, hhit, c0, (congrArg Finset.card (hfilt_eq c0)).trans hc0,
        fun c hc => (le_of_eq (congrArg Finset.card (hfilt_eq c))).trans (hoth c hc)⟩
  · by_cases hb2C : b₂ ∈ C
    · exfalso
      have hb3' : ∀ b ∈ L, b ≠ b₂ → b ≠ b₁ → b.card ≤ 3 := fun b hb h2' h1' => hb3 b hb h1' h2'
      refine h2 L hsize hlin hcov hb4 hle13 hMcore b₂ b₁ hb2L hb1L hb12.symm hb2c hb1c hb3' C hCL hC7 hF7 hBF3 hDF1 hb2C c3 hc3_prop ?_
      rcases hst with hpass | ⟨hb1C', _, _, _, _, _⟩
      · exact Or.inl (fun c => (le_of_eq (congrArg Finset.card (hfilt_eq c))).trans (hpass c))
      · exact absurd hb1C' hb1C
    · exfalso
      rcases hst with hpass | ⟨hb1C', _, _, _, _, _⟩
      · exact h1 L hsize hlin hcov hb4 hle13 hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C eC c3 hc3_prop hc3_C hpass
      · exact absurd hb1C' hb1C

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

end
