import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)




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
private theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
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
private lemma exists_col_of_disj_matching (F : Finset Block13) (k : ℕ)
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





/-! ## Section 1: Pure Ramsey & `C_5` structure on a triangle-free disjointness graph -/

/-- A subset `C` of blocks is `Ind3Free` if no 3 distinct blocks in `C` are pairwise disjoint. -/
private def Ind3Free (C : Finset Block13) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    Disjoint a b → Disjoint a c → Disjoint b c → False

/-- `HasClique C r` means `C` contains `r` pairwise-intersecting blocks. -/
private def HasClique (C : Finset Block13) (r : ℕ) : Prop :=
  ∃ K ⊆ C, K.card = r ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

private lemma hasClique_mono {C1 C2 : Finset Block13} (h : C1 ⊆ C2) {r : ℕ} (hK : HasClique C1 r) :
    HasClique C2 r := by
  obtain ⟨K, hKC, hKr, hKi⟩ := hK
  exact ⟨K, hKC.trans h, hKr, hKi⟩

private lemma ind3Free_mono {C1 C2 : Finset Block13} (h : C1 ⊆ C2) (hfree : Ind3Free C2) : Ind3Free C1 :=
  fun a ha b hb c hc => hfree a (h ha) b (h hb) c (h hc)

private lemma hasClique_one {C : Finset Block13} (h : 1 ≤ C.card) : HasClique C 1 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < C.card)
  exact ⟨{a}, singleton_subset_iff.mpr ha, card_singleton a, fun x hx y hy hne =>
    absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) hne⟩

private lemma disj_from_is_clique {C : Finset Block13} (hfree : Ind3Free C) {a : Block13} (ha : a ∈ C) :
    ∀ x ∈ (C.erase a).filter (fun b => Disjoint a b),
    ∀ y ∈ (C.erase a).filter (fun b => Disjoint a b),
      x ≠ y → (x ∩ y).Nonempty := by
  intro x hx y hy hne
  by_contra hnd
  have hdisj : Disjoint x y := disjoint_left.mpr fun z hz1 hz2 => hnd ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
  exact hfree a ha x (mem_of_mem_erase (mem_filter.mp hx).1) y (mem_of_mem_erase (mem_filter.mp hy).1)
    (ne_of_mem_erase (mem_filter.mp hx).1).symm (ne_of_mem_erase (mem_filter.mp hy).1).symm hne
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 hdisj

private lemma hasClique_of_disj_ge {C : Finset Block13} (hfree : Ind3Free C) {a : Block13} (ha : a ∈ C)
    {r : ℕ} (hr : r ≤ ((C.erase a).filter fun b => Disjoint a b).card) : HasClique C r := by
  obtain ⟨K, hKsub, hKr⟩ := exists_subset_card_eq hr
  refine ⟨K, fun b hb => mem_of_mem_erase (mem_filter.mp (hKsub hb)).1, hKr, fun x hx y hy hne =>
    disj_from_is_clique hfree ha x (hKsub hx) y (hKsub hy) hne⟩

private lemma hasClique_step {C : Finset Block13} {a : Block13} (ha : a ∈ C)
    {r : ℕ} (hK : HasClique ((C.erase a).filter fun b => (a ∩ b).Nonempty) r) :
    HasClique C (r + 1) := by
  obtain ⟨K, hKsub, hKr, hKi⟩ := hK
  have haK : a ∉ K := fun h => ne_of_mem_erase (mem_filter.mp (hKsub h)).1 rfl
  refine ⟨insert a K, insert_subset ha (fun b hb => mem_of_mem_erase (mem_filter.mp (hKsub hb)).1),
    by rw [card_insert_of_notMem haK, hKr], ?_⟩
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hxK <;> rcases mem_insert.mp hy with rfl | hyK
  · exact absurd rfl hne
  · exact (mem_filter.mp (hKsub hyK)).2
  · obtain ⟨z, hz⟩ := (mem_filter.mp (hKsub hxK)).2
    exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
  · exact hKi x hxK y hyK hne

private lemma part_erase_disj_inter (C : Finset Block13) {a : Block13} (ha : a ∈ C) :
    ((C.erase a).filter fun b => Disjoint a b).card +
    ((C.erase a).filter fun b => (a ∩ b).Nonempty).card = C.card - 1 := by
  have hd : Disjoint ((C.erase a).filter fun b => Disjoint a b) ((C.erase a).filter fun b => (a ∩ b).Nonempty) :=
    disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨x, hx⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hu : ((C.erase a).filter fun b => Disjoint a b) ∪ ((C.erase a).filter fun b => (a ∩ b).Nonempty) = C.erase a := by
    ext b; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb
      by_cases h : (a ∩ b).Nonempty
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, disjoint_left.mpr fun x hx1 hx2 => h ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩⟩
  have hc := congrArg Finset.card hu
  rw [card_union_of_disjoint hd, card_erase_of_mem ha] at hc
  exact hc

private lemma hasClique_two_of_card3 {C : Finset Block13} (hfree : Ind3Free C) (h3 : 3 ≤ C.card) :
    HasClique C 2 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < C.card)
  have hp := part_erase_disj_inter C ha
  by_cases hd : 2 ≤ ((C.erase a).filter fun b => Disjoint a b).card
  · exact hasClique_of_disj_ge hfree ha hd
  · exact hasClique_step ha (hasClique_one (by omega))

private lemma hasClique_three_of_card6 {C : Finset Block13} (hfree : Ind3Free C) (h6 : 6 ≤ C.card) :
    HasClique C 3 := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < C.card)
  have hp := part_erase_disj_inter C ha
  by_cases hd : 3 ≤ ((C.erase a).filter fun b => Disjoint a b).card
  · exact hasClique_of_disj_ge hfree ha hd
  · exact hasClique_step ha (hasClique_two_of_card3 (ind3Free_mono (fun b hb => mem_of_mem_erase (mem_filter.mp hb).1) hfree) (by omega))

private lemma hasClique_four_of_card9 {C : Finset Block13} (hfree : Ind3Free C) (h9 : 9 ≤ C.card) :
    HasClique C 4 := by
  -- R(3, 4) = 9: if some a has >= 4 disj neighbors -> K4; if some a has >= 6 inter neighbors -> K3 in nbhd -> K4.
  -- Otherwise EVERY a has exactly 3 disj neighbors and 5 inter neighbors -> 9 * 3 = 27 is odd (handshake contradiction)!
  by_cases hex : ∃ a ∈ C, 4 ≤ ((C.erase a).filter fun b => Disjoint a b).card ∨
      6 ≤ ((C.erase a).filter fun b => (a ∩ b).Nonempty).card
  · obtain ⟨a, ha, h1 | h2⟩ := hex
    · exact hasClique_of_disj_ge hfree ha h1
    · exact hasClique_step ha (hasClique_three_of_card6 (ind3Free_mono (fun b hb => mem_of_mem_erase (mem_filter.mp hb).1) hfree) h2)
  · push Not at hex
    have hC9 : C.card = 9 := by
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < C.card)
      have hp := part_erase_disj_inter C ha; have := hex a ha; omega
    have hdeg3 : ∀ a ∈ C, ((C.erase a).filter fun b => Disjoint a b).card = 3 := fun a ha => by
      have hp := part_erase_disj_inter C ha; have := hex a ha; omega
    -- Handshake: sum_{a ∈ C} deg_disj(a) = 27 is even!
    let P := C.offDiag.filter fun p => Disjoint p.1 p.2
    have hsum27 : P.card = 27 := by
      have h1 : P.card = ∑ a ∈ C, ((C.erase a).filter fun b => Disjoint a b).card := by
        have hbij : P = C.biUnion (fun a => ((C.erase a).filter fun b => Disjoint a b).image fun b => (a, b)) := by
          ext ⟨a, b⟩; simp only [P, mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_erase]
          constructor
          · rintro ⟨⟨ha, hb, hne⟩, hd⟩; exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hd⟩, rfl⟩
          · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hd⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨ha', hb', hne.symm⟩, hd⟩
        have hdisj : Set.PairwiseDisjoint (↑C) (fun a => ((C.erase a).filter fun b => Disjoint a b).image fun b => (a, b)) := by
          intro a1 _ a2 _ hne; rw [Function.onFun, disjoint_left]
          rintro ⟨x, y⟩ h1 h2
          obtain ⟨_, _, h1'⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2
          exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
        rw [hbij, card_biUnion hdisj]
        refine sum_congr rfl fun a _ => card_image_of_injective _ fun b1 b2 h => (Prod.mk.inj h).2
      rw [h1, sum_congr rfl hdeg3, sum_const, hC9, smul_eq_mul]
    have heven : Even P.card := by
      let G : SimpleGraph ↑C := {
        Adj := fun x y => Disjoint x.1 y.1 ∧ x ≠ y
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => h.2 rfl⟩
      }
      have hcard : P.card = ∑ v : ↑C, G.degree v := by
        have h1 : P.card = ∑ a ∈ C, ((C.erase a).filter fun b => Disjoint a b).card := by
          have hbij : P = C.biUnion (fun a => ((C.erase a).filter fun b => Disjoint a b).image fun b => (a, b)) := by
            ext ⟨a, b⟩; simp only [P, mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_erase]
            constructor
            · rintro ⟨⟨ha, hb, hne⟩, hd⟩; exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hd⟩, rfl⟩
            · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hd⟩, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨ha', hb', hne.symm⟩, hd⟩
          have hdisj : Set.PairwiseDisjoint (↑C) (fun a => ((C.erase a).filter fun b => Disjoint a b).image fun b => (a, b)) := by
            intro a1 _ a2 _ hne; rw [Function.onFun, disjoint_left]
            rintro ⟨x, y⟩ h1 h2
            obtain ⟨_, _, h1'⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2
            exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
          rw [hbij, card_biUnion hdisj]
          refine sum_congr rfl fun a _ => card_image_of_injective _ fun b1 b2 h => (Prod.mk.inj h).2
        rw [h1, ← Finset.sum_coe_sort C]
        refine sum_congr rfl fun a _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine card_bij (fun b hb => ⟨b, mem_of_mem_erase (mem_filter.mp hb).1⟩)
          (fun b hb => by
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨(mem_filter.mp hb).2, fun h => ne_of_mem_erase (mem_filter.mp hb).1 (congrArg Subtype.val h).symm⟩)
          (fun b1 _ b2 _ h => congrArg Subtype.val h)
          (fun b hb => by
            rw [SimpleGraph.mem_neighborFinset] at hb
            exact ⟨b.1, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hb.2 (Subtype.ext h.symm), b.2⟩, hb.1⟩, Subtype.ext rfl⟩)
      rw [hcard, SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact ⟨G.edgeFinset.card, by ring⟩
    rcases heven with ⟨k, hk⟩; omega

/-- If `C` has card 5, `Ind3Free C`, and `¬ HasClique C 3`, then `C` is a 5-cycle of disjointness:
there exist 5 distinct blocks `c : Fin 5 → Block13` with `C = {c 0, c 1, c 2, c 3, c 4}` such that
`c i` is disjoint from `c (i + 1)` and `c (i + 4)`, and intersects `c (i + 2)` and `c (i + 3)`. -/
private lemma C5_of_card5_ind3free_noK3 {C : Finset Block13} (h5 : C.card = 5)
    (hfree : Ind3Free C) (hnoK3 : ¬ HasClique C 3) :
    ∃ c : Fin 5 → Block13, Function.Injective c ∧ (∀ i, c i ∈ C) ∧
      (∀ i : Fin 5, Disjoint (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, (c i ∩ c (i + 2)).Nonempty) := by
  -- Every a ∈ C has exactly 2 disjoint neighbors and 2 intersecting neighbors in C.erase a!
  have hdeg2 : ∀ a ∈ C, ((C.erase a).filter fun b => Disjoint a b).card = 2 := fun a ha => by
    have hp := part_erase_disj_inter C ha
    have hle2 : ((C.erase a).filter fun b => Disjoint a b).card ≤ 2 := by
      by_contra h3; exact hnoK3 (hasClique_of_disj_ge hfree ha (by omega))
    have hile2 : ((C.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 2 := by
      by_contra h3
      exact hnoK3 (hasClique_step ha (hasClique_two_of_card3
        (ind3Free_mono (fun b hb => mem_of_mem_erase (mem_filter.mp hb).1) hfree) (by omega)))
    omega
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨c1, c4, h14, heq0⟩ := card_eq_two.mp (hdeg2 c0 hc0)
  have hc1m : c1 ∈ (C.erase c0).filter fun b => Disjoint c0 b := heq0 ▸ mem_insert_self c1 {c4}
  have hc4m : c4 ∈ (C.erase c0).filter fun b => Disjoint c0 b := heq0 ▸ mem_insert_of_mem (mem_singleton_self c4)
  have hc1C : c1 ∈ C := mem_of_mem_erase (mem_filter.mp hc1m).1
  have hc4C : c4 ∈ C := mem_of_mem_erase (mem_filter.mp hc4m).1
  have h01 : c0 ≠ c1 := (ne_of_mem_erase (mem_filter.mp hc1m).1).symm
  have h04 : c0 ≠ c4 := (ne_of_mem_erase (mem_filter.mp hc4m).1).symm
  have hd01 : Disjoint c0 c1 := (mem_filter.mp hc1m).2
  have hd04 : Disjoint c0 c4 := (mem_filter.mp hc4m).2
  have h14i : (c1 ∩ c4).Nonempty := disj_from_is_clique hfree hc0 c1 hc1m c4 hc4m h14
  -- c1 has 2 disjoint neighbors in C: one is c0, the other is c2 (∉ {c0, c1, c4} since c1 intersects c4)!
  have h0_in_d1 : c0 ∈ (C.erase c1).filter fun b => Disjoint c1 b :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h01, hc0⟩, hd01.symm⟩
  have hex_c2 : ∃ c2 ∈ (C.erase c1).filter fun b => Disjoint c1 b, c2 ≠ c0 := by
    have hpos : 0 < (((C.erase c1).filter fun b => Disjoint c1 b).erase c0).card := by
      rw [card_erase_of_mem h0_in_d1, hdeg2 c1 hc1C]; omega
    obtain ⟨c2, hc2⟩ := card_pos.mp hpos
    exact ⟨c2, mem_of_mem_erase hc2, ne_of_mem_erase hc2⟩
  obtain ⟨c2, hc2m, h20⟩ := hex_c2
  have hc2C : c2 ∈ C := mem_of_mem_erase (mem_filter.mp hc2m).1
  have h12 : c1 ≠ c2 := (ne_of_mem_erase (mem_filter.mp hc2m).1).symm
  have hd12 : Disjoint c1 c2 := (mem_filter.mp hc2m).2
  have h24 : c2 ≠ c4 := fun h => by
    obtain ⟨x, hx⟩ := h14i; exact disjoint_left.mp hd12 (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
  -- Similarly c4 has 2 disjoint neighbors: c0 and c3 (∉ {c0, c1, c4}, and c3 ≠ c2 because {c0, c2, c3}? Wait:
  -- if c3 = c2, then c0-c1-c2-c4-c0 is a 4-cycle and the 5th vertex c5 is non-adj to c0, c1, c4 -> {c0, c1, c5} is K3!
  -- Actually c2 intersects c0 (since c0 only has disj neighbors {c1, c4}!) and c3 intersects c0 and c1!
  have h0_in_d4 : c0 ∈ (C.erase c4).filter fun b => Disjoint c4 b :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h04, hc0⟩, hd04.symm⟩
  have hex_c3 : ∃ c3 ∈ (C.erase c4).filter fun b => Disjoint c4 b, c3 ≠ c0 := by
    have hpos : 0 < (((C.erase c4).filter fun b => Disjoint c4 b).erase c0).card := by
      rw [card_erase_of_mem h0_in_d4, hdeg2 c4 hc4C]; omega
    obtain ⟨c3, hc3⟩ := card_pos.mp hpos
    exact ⟨c3, mem_of_mem_erase hc3, ne_of_mem_erase hc3⟩
  obtain ⟨c3, hc3m, h30⟩ := hex_c3
  have hc3C : c3 ∈ C := mem_of_mem_erase (mem_filter.mp hc3m).1
  have h34 : c3 ≠ c4 := ne_of_mem_erase (mem_filter.mp hc3m).1
  have hd43 : Disjoint c4 c3 := (mem_filter.mp hc3m).2
  have h31 : c3 ≠ c1 := fun h => by
    obtain ⟨x, hx⟩ := h14i; exact disjoint_left.mp hd43 (mem_inter.mp hx).2 (h ▸ (mem_inter.mp hx).1)
  -- Prove c2 ≠ c3: if c2 = c3, then {c0, c1, c2, c4} has card 4, let c5 be the 5th element of C.
  -- Since c0, c1, c4, c2 ALREADY each have their 2 disjoint neighbors inside {c0, c1, c2, c4},
  -- c5 has 0 disjoint neighbors in C, contradicting hdeg2 c5 = 2!
  have h23 : c2 ≠ c3 := by
    intro heq
    have h4sub : ({c0, c1, c2, c4} : Finset Block13) ⊆ C :=
      insert_subset hc0 (insert_subset hc1C (insert_subset hc2C (singleton_subset_iff.mpr hc4C)))
    have h4card : ({c0, c1, c2, c4} : Finset Block13).card = 4 := by
      rw [card_insert_of_notMem (by simp [h01, h20.symm, h04]),
          card_insert_of_notMem (by simp [h12, h14]), card_pair h24]
    have hex5 : ∃ c5 ∈ C, c5 ∉ ({c0, c1, c2, c4} : Finset Block13) := by
      have hpos : 0 < (C \ {c0, c1, c2, c4}).card := by rw [card_sdiff_of_subset h4sub, h5, h4card]; omega
      obtain ⟨c5, hc5⟩ := card_pos.mp hpos
      exact ⟨c5, (mem_sdiff.mp hc5).1, (mem_sdiff.mp hc5).2⟩
    obtain ⟨c5, hc5C, hc5n⟩ := hex5
    -- c5 has 2 disjoint neighbors in C, pick one x ∈ {c0, c1, c2, c4}
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hdeg2 c5 hc5C]; omega : 0 < ((C.erase c5).filter fun b => Disjoint c5 b).card)
    have hxC := mem_of_mem_erase (mem_filter.mp hx).1
    have hxd := (mem_filter.mp hx).2
    have hxne5 := ne_of_mem_erase (mem_filter.mp hx).1
    have hCeq : C = insert c5 {c0, c1, c2, c4} := eq_of_subset_of_card_le
      (insert_subset hc5C h4sub) (by rw [card_insert_of_notMem hc5n, h4card, h5]) |>.symm
    have hx4 : x ∈ ({c0, c1, c2, c4} : Finset Block13) := by
      rw [hCeq] at hxC; rcases mem_insert.mp hxC with rfl | h'
      · exact absurd rfl hxne5
      · exact h'
    -- Each of c0, c1, c2, c4 already has 2 disj neighbors in {c0, c1, c2, c4}, so adding c5 gives >= 3!
    rcases mem_insert.mp hx4 with hx0 | hx'
    · rw [hx0] at hxne5 hxd
      have hsub3 : ({c1, c4, c5} : Finset Block13) ⊆ (C.erase c0).filter fun b => Disjoint c0 b :=
        insert_subset hc1m (insert_subset hc4m (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hxne5.symm, hc5C⟩, hxd.symm⟩)))
      have h3 := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [h14]; exact fun h => hc5n (by simp [h])),
          card_pair (fun h => hc5n (by simp [h])), hdeg2 c0 hc0] at h3; omega
    · rcases mem_insert.mp hx' with hx1 | hx''
      · rw [hx1] at hxne5 hxd
        have hsub3 : ({c0, c2, c5} : Finset Block13) ⊆ (C.erase c1).filter fun b => Disjoint c1 b :=
          insert_subset h0_in_d1 (insert_subset hc2m (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hxne5.symm, hc5C⟩, hxd.symm⟩)))
        have h3 := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [h20.symm]; exact fun h => hc5n (by simp [h])),
            card_pair (fun h => hc5n (by simp [h])), hdeg2 c1 hc1C] at h3; omega
      · rcases mem_insert.mp hx'' with hx2 | hx'''
        · rw [hx2] at hxne5 hxd
          have h1m : c1 ∈ (C.erase c2).filter fun b => Disjoint c2 b := mem_filter.mpr ⟨mem_erase.mpr ⟨h12, hc1C⟩, hd12.symm⟩
          have h4m : c4 ∈ (C.erase c2).filter fun b => Disjoint c2 b := mem_filter.mpr ⟨mem_erase.mpr ⟨h24.symm, hc4C⟩, heq ▸ hd43.symm⟩
          have hsub3 : ({c1, c4, c5} : Finset Block13) ⊆ (C.erase c2).filter fun b => Disjoint c2 b :=
            insert_subset h1m (insert_subset h4m (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hxne5.symm, hc5C⟩, hxd.symm⟩)))
          have h3 := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [h14]; exact fun h => hc5n (by simp [h])),
              card_pair (fun h => hc5n (by simp [h])), hdeg2 c2 hc2C] at h3; omega
        · rw [mem_singleton.mp hx'''] at hxne5 hxd
          have hsub3 : ({c0, c3, c5} : Finset Block13) ⊆ (C.erase c4).filter fun b => Disjoint c4 b :=
            insert_subset h0_in_d4 (insert_subset hc3m (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hxne5.symm, hc5C⟩, hxd.symm⟩)))
          have h3 := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [h30.symm]; exact fun h => hc5n (by simp [h])),
              card_pair (fun h => hc5n (by simp [← h, ← heq])), hdeg2 c4 hc4C] at h3; omega
  -- Now {c0, c1, c2, c3, c4} = C! And c2's 2nd disjoint neighbor (besides c1) MUST be c3!
  have hCeq : C = {c0, c1, c2, c3, c4} := by
    refine (eq_of_subset_of_card_le
      (insert_subset hc0 (insert_subset hc1C (insert_subset hc2C (insert_subset hc3C (singleton_subset_iff.mpr hc4C))))) ?_).symm
    rw [card_insert_of_notMem (by simp [h01, h20.symm, h30.symm, h04]),
        card_insert_of_notMem (by simp [h12, h31.symm, h14]),
        card_insert_of_notMem (by simp [h23, h24]), card_pair h34, h5]
  -- Check Disjoint c2 c3: c2 has 2 disj neighbors in C: c1, and one of {c0, c3, c4}.
  -- Can't be c0 (c0's 2 disj neighbors are c1, c4) or c4 (c4's 2 disj neighbors are c0, c3)!
  have hdisj_c0_eq : (C.erase c0).filter (fun b => Disjoint c0 b) = {c1, c4} :=
    (eq_of_subset_of_card_le (insert_subset hc1m (singleton_subset_iff.mpr hc4m))
      (by rw [card_pair h14, hdeg2 c0 hc0])).symm
  have hdisj_c4_eq : (C.erase c4).filter (fun b => Disjoint c4 b) = {c0, c3} :=
    (eq_of_subset_of_card_le (insert_subset h0_in_d4 (singleton_subset_iff.mpr hc3m))
      (by rw [card_pair h30.symm, hdeg2 c4 hc4C])).symm
  have hdisj_c1_eq : (C.erase c1).filter (fun b => Disjoint c1 b) = {c0, c2} :=
    (eq_of_subset_of_card_le (insert_subset h0_in_d1 (singleton_subset_iff.mpr hc2m))
      (by rw [card_pair h20.symm, hdeg2 c1 hc1C])).symm
  have hd23 : Disjoint c2 c3 := by
    have h1_in_d2 : c1 ∈ (C.erase c2).filter fun b => Disjoint c2 b := mem_filter.mpr ⟨mem_erase.mpr ⟨h12, hc1C⟩, hd12.symm⟩
    have hpos : 0 < (((C.erase c2).filter fun b => Disjoint c2 b).erase c1).card := by
      rw [card_erase_of_mem h1_in_d2, hdeg2 c2 hc2C]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hwm := mem_of_mem_erase hw; have hw1 := ne_of_mem_erase hw
    have hwC := mem_of_mem_erase (mem_filter.mp hwm).1
    have hw2 := ne_of_mem_erase (mem_filter.mp hwm).1
    have hdw := (mem_filter.mp hwm).2
    rw [hCeq] at hwC
    rcases mem_insert.mp hwC with rfl | hw'
    · have : c2 ∈ ({c1, c4} : Finset Block13) := hdisj_c0_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h20, hc2C⟩, hdw.symm⟩
      simp [h12.symm, h24] at this
    · rcases mem_insert.mp hw' with rfl | hw''
      · exact absurd rfl hw1
      · rcases mem_insert.mp hw'' with rfl | hw'''
        · exact absurd rfl hw2
        · rcases mem_insert.mp hw''' with rfl | hw''''
          · exact hdw
          · rw [mem_singleton.mp hw''''] at hdw
            have : c2 ∈ ({c0, c3} : Finset Block13) := hdisj_c4_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h24, hc2C⟩, hdw.symm⟩
            simp [h20, h23] at this
  -- Build c : Fin 5 → Block13
  let c : Fin 5 → Block13 := fun i =>
    match i.1 with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    fin_cases i <;> fin_cases j <;> simp [c] at heq ⊢
    all_goals first
      | exact absurd heq h01 | exact absurd heq h20.symm | exact absurd heq h30.symm | exact absurd heq h04
      | exact absurd heq h01.symm | exact absurd heq h12 | exact absurd heq h31.symm | exact absurd heq h14
      | exact absurd heq h20 | exact absurd heq h12.symm | exact absurd heq h23 | exact absurd heq h24
      | exact absurd heq h30 | exact absurd heq h31 | exact absurd heq h23.symm | exact absurd heq h34
      | exact absurd heq h04.symm | exact absurd heq h14.symm | exact absurd heq h24.symm | exact absurd heq h34.symm
  · intro i; fin_cases i <;> simp [c, hc0, hc1C, hc2C, hc3C, hc4C]
  · intro i; fin_cases i <;> simp [c, hd01, hd12, hd23, hd43.symm, hd04.symm]
  · intro i; fin_cases i
    · change (c0 ∩ c2).Nonempty; by_contra hnd
      have : c2 ∈ ({c1, c4} : Finset Block13) := hdisj_c0_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h20, hc2C⟩,
        disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩⟩
      simp [h12.symm, h24] at this
    · change (c1 ∩ c3).Nonempty; by_contra hnd
      have : c3 ∈ ({c0, c2} : Finset Block13) := hdisj_c1_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h31, hc3C⟩,
        disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩⟩
      simp [h30, h23.symm] at this
    · change (c2 ∩ c4).Nonempty; by_contra hnd
      have : c2 ∈ ({c0, c3} : Finset Block13) := hdisj_c4_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h24, hc2C⟩,
        disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩⟩
      simp [h20, h23] at this
    · change (c3 ∩ c0).Nonempty; by_contra hnd
      have : c3 ∈ ({c1, c4} : Finset Block13) := hdisj_c0_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨h30, hc3C⟩,
        disjoint_left.mpr fun x hx1 hx2 => hnd ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩⟩
      simp [h31, h34] at this
    · change (c4 ∩ c1).Nonempty
      obtain ⟨x, hx⟩ := h14i; exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩

/-! ## Section 2: `no_C5_K4` for `n_4 ≤ 2` -/

set_option maxHeartbeats 800000 in
/-- No induced 5-cycle `C_5` of disjointness can be hit by a clique `K_4` when `n_4 ≤ 2`. -/
private lemma no_C5_K4_of_n4_le_2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (c : Fin 5 → Block13) (hcL : ∀ i, c i ∈ L.filter fun b => 3 ≤ b.card)
    (hcinj : Function.Injective c)
    (hc_disj : ∀ i : Fin 5, Disjoint (c i) (c (i + 1)))
    (hc_inter : ∀ i : Fin 5, (c i ∩ c (i + 2)).Nonempty)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun b => 3 ≤ b.card)
    (hK4 : K.card = 4)
    (hKdisjC : ∀ k ∈ K, ∀ i : Fin 5, k ≠ c i)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hKhit : ∀ k ∈ K, ∀ i : Fin 5, (k ∩ c i).Nonempty) : False := by
  -- Define the 5 intersection vertices p i ∈ c i ∩ c (i + 2)!
  let p (i : Fin 5) : Fin 13 := (hc_inter i).choose
  have hp1 : ∀ i : Fin 5, p i ∈ c i := fun i => (mem_inter.mp (hc_inter i).choose_spec).1
  have hp2 : ∀ i : Fin 5, p i ∈ c (i + 2) := fun i => (mem_inter.mp (hc_inter i).choose_spec).2
  -- All 5 vertices p i are distinct (no vertex lies in 3 blocks of C_5 since any 3 contain an adjacent disjoint pair!)
  have hno3_C : ∀ v : Fin 13, ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l → v ∈ c i → v ∈ c j → v ∈ c l → False := by
    intro v i j l hij hil hjl hvi hvj hvl
    -- Any 3 distinct elements of Fin 5 contain a consecutive pair (a, a+1)!
    have hex : (j = i + 1 ∨ i = j + 1) ∨ (l = i + 1 ∨ i = l + 1) ∨ (l = j + 1 ∨ j = l + 1) := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
    rcases hex with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact disjoint_left.mp (hc_disj i) hvi hvj
    · exact disjoint_left.mp (hc_disj j) hvj hvi
    · exact disjoint_left.mp (hc_disj i) hvi hvl
    · exact disjoint_left.mp (hc_disj l) hvl hvi
    · exact disjoint_left.mp (hc_disj j) hvj hvl
    · exact disjoint_left.mp (hc_disj l) hvl hvj
  have hpinj : Function.Injective p := by
    intro i j heq; by_contra hij
    -- p i lies in c i, c (i+2), c j, c (j+2); at least 3 of those 4 indices are distinct!
    have hi2 : i ≠ i + 2 := by fin_cases i <;> decide
    by_cases hj1 : j = i + 2
    · have hj2 : j + 2 ≠ i := by subst hj1; fin_cases i <;> decide
      have hj2' : j + 2 ≠ i + 2 := by subst hj1; fin_cases i <;> decide
      exact hno3_C (p i) i (i + 2) (j + 2) hi2 hj2.symm hj2'.symm (hp1 i) (hp2 i) (heq ▸ hp2 j)
    · exact hno3_C (p i) i (i + 2) j hi2 hij (fun h => hj1 h.symm) (hp1 i) (hp2 i) (heq ▸ hp1 j)
  -- Membership of p j in c i: p j ∈ c i ↔ j = i ∨ j + 2 = i!
  have hp_mem_c : ∀ i j : Fin 5, p j ∈ c i ↔ j = i ∨ j + 2 = i := fun i j => by
    constructor
    · intro hmem
      by_contra hne; push Not at hne
      have hj2 : j ≠ j + 2 := by fin_cases j <;> decide
      exact hno3_C (p j) j (j + 2) i hj2 hne.1 hne.2 (hp1 j) (hp2 j) hmem
    · rintro (rfl | rfl); exact hp1 j; exact hp2 j
  -- Any block k ∈ K CANNOT contain p j and p (j + 2) (both lie in c (j + 2)!)
  have hK_no_adj_p : ∀ k ∈ K, ∀ j : Fin 5, ¬ (p j ∈ k ∧ p (j + 2) ∈ k) := fun k hk j ⟨h1, h2⟩ => by
    have hsub : ({p j, p (j + 2)} : Block13) ⊆ k ∩ c (j + 2) := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨h1, hp2 j⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h2, hp1 (j + 2)⟩
    have hne : p j ≠ p (j + 2) := fun h => by
      have := hpinj h; revert this; fin_cases j <;> decide
    have h2c : 2 ≤ (k ∩ c (j + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
    have h1c := hlin k (mem_filter.mp (hKL hk)).1 (c (j + 2)) (mem_filter.mp (hcL (j + 2))).1 (hKdisjC k hk (j + 2))
    omega
  -- Every vertex v ∈ Fin 13 outside P = univ.image p lies in at most 1 block c i!
  let P : Block13 := Finset.univ.image p
  have hv_uniq_c : ∀ v : Fin 13, v ∉ P → ∀ i j : Fin 5, v ∈ c i → v ∈ c j → i = j := by
    intro v hvP i j hvi hvj
    by_contra hij
    have hnot_adj : j ≠ i + 1 ∧ i ≠ j + 1 := ⟨fun h => disjoint_left.mp (hc_disj i) hvi (h ▸ hvj),
      fun h => disjoint_left.mp (hc_disj j) hvj (h ▸ hvi)⟩
    have hdist2 : j = i + 2 ∨ i = j + 2 := by
      revert hij hnot_adj; fin_cases i <;> fin_cases j <;> decide
    rcases hdist2 with rfl | rfl
    · have hvpi : v = p i := by
        by_contra hne
        have hsub : ({v, p i} : Block13) ⊆ c i ∩ c (i + 2) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hvi, hvj⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp1 i, hp2 i⟩
        have h2c : 2 ≤ (c i ∩ c (i + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hneC : c i ≠ c (i + 2) := fun h => by have := hcinj h; revert this; fin_cases i <;> decide
        have h1c := hlin (c i) (mem_filter.mp (hcL i)).1 (c (i + 2)) (mem_filter.mp (hcL (i + 2))).1 hneC
        omega
      exact hvP (hvpi ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    · have hvpj : v = p j := by
        by_contra hne
        have hsub : ({v, p j} : Block13) ⊆ c j ∩ c (j + 2) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hvj, hvi⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp1 j, hp2 j⟩
        have h2c : 2 ≤ (c j ∩ c (j + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hneC : c j ≠ c (j + 2) := fun h => by have := hcinj h; revert this; fin_cases j <;> decide
        have h1c := hlin (c j) (mem_filter.mp (hcL j)).1 (c (j + 2)) (mem_filter.mp (hcL (j + 2))).1 hneC
        omega
      exact hvP (hvpj ▸ mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  -- Every 3-block k ∈ K MUST contain a chord {p a, p (a + 1)} (for some a : Fin 5) AND a vertex x ∈ c (a + 4) \ P!
  have hK3_chord : ∀ k ∈ K, k.card = 3 → ∃ a : Fin 5, p a ∈ k ∧ p (a + 1) ∈ k ∧
      ∃ x ∈ k, x ∉ P ∧ x ∈ c (a + 4) ∧ k = {p a, p (a + 1), x} := by
    intro k hk hk3
    -- Count hits on Fin 5: each x ∈ k ∩ P covers 2 indices, each x ∈ k \ P covers <= 1 index!
    have hcov5 : 5 ≤ ∑ x ∈ k, (Finset.univ.filter fun i : Fin 5 => x ∈ c i).card := by
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ k.biUnion fun x => Finset.univ.filter fun i : Fin 5 => x ∈ c i := by
        intro i _; obtain ⟨x, hx⟩ := hKhit k hk i
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨mem_univ i, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans card_biUnion_le
      rwa [card_univ, Fintype.card_fin] at hle
    have hterm : ∀ x ∈ k, (Finset.univ.filter fun i : Fin 5 => x ∈ c i).card ≤ if x ∈ P then 2 else 1 := fun x _ => by
      split_ifs with hxP
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hxP
        have heq : (Finset.univ.filter fun i : Fin 5 => p j ∈ c i) = {j, j + 2} := by
          ext i; simp only [mem_filter, mem_univ, true_and, hp_mem_c, mem_insert, mem_singleton]; tauto
        rw [heq]; exact (card_insert_le _ _).trans (by rw [card_singleton])
      · exact card_le_one.mpr fun i1 h1 i2 h2 => hv_uniq_c x hxP i1 i2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsum_le : ∑ x ∈ k, (if x ∈ P then 2 else 1) = (k ∩ P).card + k.card := by
      have h1 : ∀ x ∈ k, (if x ∈ P then 2 else 1) = (if x ∈ P then 1 else 0) + 1 := fun x _ => by split_ifs <;> rfl
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter]
    have hkP_ge2 : 2 ≤ (k ∩ P).card := by
      have := hcov5.trans (sum_le_sum hterm); rw [hsum_le, hk3] at this; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (k ∩ P).card)
    obtain ⟨j1, _, rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨j2, _, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    have hj12 : j1 ≠ j2 := fun h => huv (congrArg p h)
    have hnot2 : j2 ≠ j1 + 2 ∧ j1 ≠ j2 + 2 :=
      ⟨fun h => hK_no_adj_p k hk j1 ⟨(mem_inter.mp hu).1, h ▸ (mem_inter.mp hv).1⟩,
       fun h => hK_no_adj_p k hk j2 ⟨(mem_inter.mp hv).1, h ▸ (mem_inter.mp hu).1⟩⟩
    have hcons : j2 = j1 + 1 ∨ j1 = j2 + 1 := by
      revert hj12 hnot2; fin_cases j1 <;> fin_cases j2 <;> decide
    -- Obtain a such that p a ∈ k ∧ p (a + 1) ∈ k
    have hex_a : ∃ a : Fin 5, p a ∈ k ∧ p (a + 1) ∈ k := by
      rcases hcons with rfl | rfl
      · exact ⟨j1, (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩
      · exact ⟨j2, (mem_inter.mp hv).1, (mem_inter.mp hu).1⟩
    obtain ⟨a, hpa, hpa1⟩ := hex_a
    -- k hits c (a + 4) at some x ∈ k ∩ c (a + 4)!
    obtain ⟨x, hx⟩ := hKhit k hk (a + 4)
    have hxK := (mem_inter.mp hx).1; have hxC4 := (mem_inter.mp hx).2
    have hxa : x ≠ p a := fun h => by
      have := (hp_mem_c (a + 4) a).mp (h ▸ hxC4); revert this; fin_cases a <;> decide
    have hxa1 : x ≠ p (a + 1) := fun h => by
      have := (hp_mem_c (a + 4) (a + 1)).mp (h ▸ hxC4); revert this; fin_cases a <;> decide
    have hpa_ne : p a ≠ p (a + 1) := fun h => by have := hpinj h; revert this; fin_cases a <;> decide
    have hxnP : x ∉ P := fun h => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      have hjm := (hp_mem_c (a + 4) j).mp hxC4
      rcases hjm with rfl | hj2
      · exact hK_no_adj_p k hk (a + 4) ⟨hxK, by have h1 : a + 4 + 2 = a + 1 := (by fin_cases a <;> decide); rw [h1]; exact hpa1⟩
      · have hj_eq : j = a + 2 := by revert hj2; fin_cases a <;> fin_cases j <;> decide
        exact hK_no_adj_p k hk a ⟨hpa, hj_eq ▸ hxK⟩
    have hkeq : k = {p a, p (a + 1), x} := by
      refine (eq_of_subset_of_card_le (insert_subset hpa (insert_subset hpa1 (singleton_subset_iff.mpr hxK))) ?_).symm
      rw [card_insert_of_notMem (by simp [hpa_ne, hxa.symm]), card_pair hxa1.symm, hk3]
    exact ⟨a, hpa, hpa1, x, hxK, hxnP, hxC4, hkeq⟩
  -- For ANY two distinct 3-blocks k1, k2 ∈ K with chords a1, a2: a1 ≠ a2 (by hlin) AND {a1, a1+1} ∩ {a2, a2+1} ≠ ∅!
  have hK3_chords_adj : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 →
      ∀ a1 a2 : Fin 5, p a1 ∈ k1 → p (a1 + 1) ∈ k1 →
      (∃ x1 ∈ k1, x1 ∉ P ∧ x1 ∈ c (a1 + 4) ∧ k1 = {p a1, p (a1 + 1), x1}) →
      p a2 ∈ k2 → p (a2 + 1) ∈ k2 →
      (∃ x2 ∈ k2, x2 ∉ P ∧ x2 ∈ c (a2 + 4) ∧ k2 = {p a2, p (a2 + 1), x2}) →
      a2 = a1 + 1 ∨ a1 = a2 + 1 := by
    intro k1 hk1 k2 hk2 hne a1 a2 hp1a hp1b ⟨x1, _, hx1nP, hx1c, hk1eq⟩ hp2a hp2b ⟨x2, _, hx2nP, hx2c, hk2eq⟩
    have ha12 : a1 ≠ a2 := by
      intro heq; subst heq
      have hsub : ({p a1, p (a1 + 1)} : Block13) ⊆ k1 ∩ k2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hp1a, hp2a⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp1b, hp2b⟩
      have hne_p : p a1 ≠ p (a1 + 1) := fun h => by have := hpinj h; revert this; fin_cases a1 <;> decide
      have h2c : 2 ≤ (k1 ∩ k2).card := by have := card_le_card hsub; rw [card_pair hne_p] at this; exact this
      have h1c := hlin k1 (mem_filter.mp (hKL hk1)).1 k2 (mem_filter.mp (hKL hk2)).1 hne; omega
    obtain ⟨w, hw⟩ := hKint k1 hk1 k2 hk2 hne
    have hw1 : w ∈ k1 := (mem_inter.mp hw).1; have hw2 : w ∈ k2 := (mem_inter.mp hw).2
    rw [hk1eq] at hw1; rw [hk2eq] at hw2
    rcases mem_insert.mp hw1 with rfl | hw1'
    · rcases mem_insert.mp hw2 with h | hw2'
      · exact absurd (hpinj h) ha12
      · rcases mem_insert.mp hw2' with h | h
        · exact Or.inr (hpinj h)
        · exact absurd (mem_singleton.mp h ▸ mem_image.mpr ⟨a1, mem_univ _, rfl⟩) hx2nP
    · rcases mem_insert.mp hw1' with rfl | hw1''
      · rcases mem_insert.mp hw2 with h | hw2'
        · exact Or.inl (hpinj h).symm
        · rcases mem_insert.mp hw2' with h | h
          · have : a1 + 1 = a2 + 1 := hpinj h
            exact absurd (by revert this; fin_cases a1 <;> fin_cases a2 <;> decide) ha12
          · exact absurd (mem_singleton.mp h ▸ mem_image.mpr ⟨a1 + 1, mem_univ _, rfl⟩) hx2nP
      · rw [mem_singleton.mp hw1''] at hw2
        rcases mem_insert.mp hw2 with h | hw2'
        · exact absurd (h ▸ mem_image.mpr ⟨a2, mem_univ _, rfl⟩) hx1nP
        · rcases mem_insert.mp hw2' with h | h
          · exact absurd (h ▸ mem_image.mpr ⟨a2 + 1, mem_univ _, rfl⟩) hx1nP
          · have hx12 : x1 = x2 := mem_singleton.mp h
            have hc_eq := hv_uniq_c x1 hx1nP (a1 + 4) (a2 + 4) hx1c (hx12 ▸ hx2c)
            exact absurd (by revert hc_eq; fin_cases a1 <;> fin_cases a2 <;> decide) ha12
  -- Therefore K contains AT MOST 2 three-blocks (since a 5-cycle has no triangle)!
  let K3 := K.filter fun k => k.card = 3
  let K4 := K.filter fun k => k.card = 4
  have hK3_le2 : K3.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨k1, hk1, k2, hk2, h12⟩ := one_lt_card.mp (by omega : 1 < K3.card)
    have hpos3 : 0 < ((K3.erase k1).erase k2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hk2⟩), card_erase_of_mem hk1]; omega
    obtain ⟨k3, hk3m⟩ := card_pos.mp hpos3
    have hk3 := mem_of_mem_erase (mem_of_mem_erase hk3m)
    have h31 := ne_of_mem_erase (mem_of_mem_erase hk3m)
    have h32 := ne_of_mem_erase hk3m
    obtain ⟨a1, ha11, ha12, h1ex⟩ := hK3_chord k1 (mem_filter.mp hk1).1 (mem_filter.mp hk1).2
    obtain ⟨a2, ha21, ha22, h2ex⟩ := hK3_chord k2 (mem_filter.mp hk2).1 (mem_filter.mp hk2).2
    obtain ⟨a3, ha31, ha32, h3ex⟩ := hK3_chord k3 (mem_filter.mp hk3).1 (mem_filter.mp hk3).2
    have h_12 := hK3_chords_adj k1 (mem_filter.mp hk1).1 k2 (mem_filter.mp hk2).1 h12 a1 a2 ha11 ha12 h1ex ha21 ha22 h2ex
    have h_13 := hK3_chords_adj k1 (mem_filter.mp hk1).1 k3 (mem_filter.mp hk3).1 h31.symm a1 a3 ha11 ha12 h1ex ha31 ha32 h3ex
    have h_23 := hK3_chords_adj k2 (mem_filter.mp hk2).1 k3 (mem_filter.mp hk3).1 h32.symm a2 a3 ha21 ha22 h2ex ha31 ha32 h3ex
    revert h_12 h_13 h_23; fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> decide
  have hK_part : K3.card + K4.card = 4 := by
    have hd : Disjoint K3 K4 := disjoint_left.mpr fun k h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : K3 ∪ K4 = K := by
      ext k; simp only [K3, K4, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hk; have h1 := (mem_filter.mp (hKL hk)).2; have h2 := hb4 k (mem_filter.mp (hKL hk)).1
        rcases (by omega : k.card = 3 ∨ k.card = 4) with h | h <;> [exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩]
    have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hK4] at hc; exact hc
  have hK4_le2 : K4.card ≤ 2 :=
    (card_le_card (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (hKL (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩)).trans hn4
  have hK3_eq2 : K3.card = 2 := by omega
  have hK4_eq2 : K4.card = 2 := by omega
  -- Since K4 already uses BOTH 4-blocks of L, ALL 5 blocks c i are 3-blocks!
  have hc_card3 : ∀ i : Fin 5, (c i).card = 3 := fun i => by
    have h1 := (mem_filter.mp (hcL i)).2; have h2 := hb4 (c i) (mem_filter.mp (hcL i)).1
    by_contra hne3
    have h4 : (c i).card = 4 := by omega
    have hnot : c i ∉ K4 := fun h => hKdisjC (c i) (mem_filter.mp h).1 i rfl
    have hsub : insert (c i) K4 ⊆ L.filter fun b => b.card = 4 :=
      insert_subset (mem_filter.mpr ⟨(mem_filter.mp (hcL i)).1, h4⟩)
        (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (hKL (mem_filter.mp hk).1)).1, (mem_filter.mp hk).2⟩)
    have h3 := card_le_card hsub; rw [card_insert_of_notMem hnot, hK4_eq2] at h3; omega
  -- Extract the two 3-blocks k1, k2 ∈ K3 and two 4-blocks k3, k4 ∈ K4!
  obtain ⟨k1, k2, h12, hK3eq⟩ := card_eq_two.mp hK3_eq2
  obtain ⟨k3, k4, h34, hK4eq⟩ := card_eq_two.mp hK4_eq2
  have hk1m : k1 ∈ K3 := hK3eq ▸ mem_insert_self k1 {k2}
  have hk2m : k2 ∈ K3 := hK3eq ▸ mem_insert_of_mem (mem_singleton_self k2)
  have hk3m : k3 ∈ K4 := hK4eq ▸ mem_insert_self k3 {k4}
  have hk4m : k4 ∈ K4 := hK4eq ▸ mem_insert_of_mem (mem_singleton_self k4)
  have hk1K : k1 ∈ K := (mem_filter.mp hk1m).1
  have hk2K : k2 ∈ K := (mem_filter.mp hk2m).1
  have hk3K : k3 ∈ K := (mem_filter.mp hk3m).1
  have hk4K : k4 ∈ K := (mem_filter.mp hk4m).1
  have hk1_3 : k1.card = 3 := (mem_filter.mp hk1m).2
  have hk2_3 : k2.card = 3 := (mem_filter.mp hk2m).2
  obtain ⟨a1, ha11, ha12, x1, hx1k, hx1nP, hx1c, hk1eq⟩ := hK3_chord k1 hk1K hk1_3
  obtain ⟨a2, ha21, ha22, x2, hx2k, hx2nP, hx2c, hk2eq⟩ := hK3_chord k2 hk2K hk2_3
  have hadj := hK3_chords_adj k1 hk1K k2 hk2K h12 a1 a2 ha11 ha12 ⟨x1, hx1k, hx1nP, hx1c, hk1eq⟩
    ha21 ha22 ⟨x2, hx2k, hx2nP, hx2c, hk2eq⟩
  -- WLOG let m0 = shared chord vertex index (so the two chords are {m0, m0+1} and {m0+4, m0}!)
  -- Both k3 and k4 MUST contain {x1, x2}, contradicting hlin!
  have hboth_x12 : ∀ b ∈ ({k3, k4} : Finset Block13), x1 ∈ b ∧ x2 ∈ b := by
    -- Helper: given a0, kA = {p a0, p (a0+1), xA} (xA ∈ c (a0+4)\P), kB = {p (a0+4), p a0, xB} (xB ∈ c (a0+3)\P),
    -- any b ∈ K \ {kA, kB} must contain BOTH xA and xB!
    have hcore : ∀ (a0 : Fin 5) (kA kB : Block13) (xA xB : Fin 13),
        kA ∈ K → kB ∈ K →
        xA ∉ P → xA ∈ c (a0 + 4) → kA = {p a0, p (a0 + 1), xA} →
        xB ∉ P → xB ∈ c (a0 + 3) → kB = {p (a0 + 4), p a0, xB} →
        ∀ b ∈ K, b ≠ kA → b ≠ kB → xA ∈ b ∧ xB ∈ b := by
      intro a0 kA kB xA xB hkAK hkBK hxAnP hxAc hkAeq hxBnP hxBc hkBeq b hbK hbA hbB
      -- First: c (a0 + 3) = {p (a0+1), p (a0+3), xB} and c (a0 + 4) = {p (a0+2), p (a0+4), xA}!
      have hc3_eq : c (a0 + 3) = {p (a0 + 1), p (a0 + 3), xB} := by
        have h1 : p (a0 + 1) ∈ c (a0 + 3) := by
          have : a0 + 1 + 2 = a0 + 3 := by fin_cases a0 <;> decide
          have h := hp2 (a0 + 1); rwa [this] at h
        have h2 : p (a0 + 3) ∈ c (a0 + 3) := hp1 (a0 + 3)
        have hne12 : p (a0 + 1) ≠ p (a0 + 3) := fun h => by have := hpinj h; revert this; fin_cases a0 <;> decide
        have hne1x : p (a0 + 1) ≠ xB := fun h => hxBnP (h ▸ mem_image.mpr ⟨a0 + 1, mem_univ _, rfl⟩)
        have hne2x : p (a0 + 3) ≠ xB := fun h => hxBnP (h ▸ mem_image.mpr ⟨a0 + 3, mem_univ _, rfl⟩)
        exact (eq_of_subset_of_card_le (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr hxBc)))
          (by rw [card_insert_of_notMem (by simp [hne12, hne1x]), card_pair hne2x, hc_card3 (a0 + 3)])).symm
      have hc4_eq : c (a0 + 4) = {p (a0 + 2), p (a0 + 4), xA} := by
        have h1 : p (a0 + 2) ∈ c (a0 + 4) := by
          have : a0 + 2 + 2 = a0 + 4 := by fin_cases a0 <;> decide
          have h := hp2 (a0 + 2); rwa [this] at h
        have h2 : p (a0 + 4) ∈ c (a0 + 4) := hp1 (a0 + 4)
        have hne12 : p (a0 + 2) ≠ p (a0 + 4) := fun h => by have := hpinj h; revert this; fin_cases a0 <;> decide
        have hne1x : p (a0 + 2) ≠ xA := fun h => hxAnP (h ▸ mem_image.mpr ⟨a0 + 2, mem_univ _, rfl⟩)
        have hne2x : p (a0 + 4) ≠ xA := fun h => hxAnP (h ▸ mem_image.mpr ⟨a0 + 4, mem_univ _, rfl⟩)
        exact (eq_of_subset_of_card_le (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr hxAc)))
          (by rw [card_insert_of_notMem (by simp [hne12, hne1x]), card_pair hne2x, hc_card3 (a0 + 4)])).symm
      -- Claim: p a0 ∉ b (otherwise b hits c (a0+3) = {p(a0+1), p(a0+3), xB}, ALL 3 already paired with p a0 in kA, c a0, kB)!
      have hpa0_not : p a0 ∉ b := by
        intro hpa0b
        obtain ⟨z, hz⟩ := hKhit b hbK (a0 + 3)
        have hzb := (mem_inter.mp hz).1; have hzc := (mem_inter.mp hz).2
        rw [hc3_eq] at hzc
        rcases mem_insert.mp hzc with rfl | hzc'
        · -- {p a0, p (a0+1)} ⊆ b ∩ kA!
          have hsub : ({p a0, p (a0 + 1)} : Block13) ⊆ b ∩ kA := fun y hy => by
            rcases mem_insert.mp hy with rfl | hy'
            · exact mem_inter.mpr ⟨hpa0b, hkAeq ▸ mem_insert_self _ _⟩
            · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hzb, hkAeq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩
          have hne : p a0 ≠ p (a0 + 1) := fun h => by have := hpinj h; revert this; fin_cases a0 <;> decide
          have h2c : 2 ≤ (b ∩ kA).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
          have h1c := hlin b (mem_filter.mp (hKL hbK)).1 kA (mem_filter.mp (hKL hkAK)).1 hbA; omega
        · rcases mem_insert.mp hzc' with rfl | hzc''
          · -- {p a0, p (a0+3)} ⊆ b ∩ c a0!
            have hpa03 : p (a0 + 3) ∈ c a0 := by
              have : a0 + 3 + 2 = a0 := by fin_cases a0 <;> decide
              have h := hp2 (a0 + 3); rwa [this] at h
            have hsub : ({p a0, p (a0 + 3)} : Block13) ⊆ b ∩ c a0 := fun y hy => by
              rcases mem_insert.mp hy with rfl | hy'
              · exact mem_inter.mpr ⟨hpa0b, hp1 a0⟩
              · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hzb, hpa03⟩
            have hne : p a0 ≠ p (a0 + 3) := fun h => by have := hpinj h; revert this; fin_cases a0 <;> decide
            have h2c : 2 ≤ (b ∩ c a0).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
            have h1c := hlin b (mem_filter.mp (hKL hbK)).1 (c a0) (mem_filter.mp (hcL a0)).1 (hKdisjC b hbK a0); omega
          · rw [mem_singleton.mp hzc''] at hzb
            -- {p a0, xB} ⊆ b ∩ kB!
            have hsub : ({p a0, xB} : Block13) ⊆ b ∩ kB := fun y hy => by
              rcases mem_insert.mp hy with rfl | hy'
              · exact mem_inter.mpr ⟨hpa0b, hkBeq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩
              · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hzb, hkBeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
            have hne : p a0 ≠ xB := fun h => hxBnP (h ▸ mem_image.mpr ⟨a0, mem_univ _, rfl⟩)
            have h2c : 2 ≤ (b ∩ kB).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
            have h1c := hlin b (mem_filter.mp (hKL hbK)).1 kB (mem_filter.mp (hKL hkBK)).1 hbB; omega
      -- Now b meets kA \ {p a0} = {p (a0+1), xA} and kB \ {p a0} = {p (a0+4), xB}!
      obtain ⟨yA, hyA⟩ := hKint b hbK kA hkAK hbA
      obtain ⟨yB, hyB⟩ := hKint b hbK kB hkBK hbB
      have hyAb := (mem_inter.mp hyA).1; have hyAk := (mem_inter.mp hyA).2
      have hyBb := (mem_inter.mp hyB).1; have hyBk := (mem_inter.mp hyB).2
      rw [hkAeq] at hyAk; rw [hkBeq] at hyBk
      have hyA_opt : yA = p (a0 + 1) ∨ yA = xA := by
        rcases mem_insert.mp hyAk with rfl | h1
        · exact absurd hyAb hpa0_not
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (mem_singleton.mp h2)
      have hyB_opt : yB = p (a0 + 4) ∨ yB = xB := by
        rcases mem_insert.mp hyBk with rfl | h1
        · exact Or.inl rfl
        · rcases mem_insert.mp h1 with rfl | h2
          · exact absurd hyBb hpa0_not
          · exact Or.inr (mem_singleton.mp h2)
      rcases hyA_opt with hyA_eq | hyA_eq <;> rcases hyB_opt with hyB_eq | hyB_eq
      · rw [hyA_eq] at hyAb; rw [hyB_eq] at hyBb
        -- {p (a0+1), p (a0+4)} ⊆ b ∩ c (a0+1)!
        have hpa4 : p (a0 + 4) ∈ c (a0 + 1) := by
          have : a0 + 4 + 2 = a0 + 1 := by fin_cases a0 <;> decide
          have h := hp2 (a0 + 4); rwa [this] at h
        have hsub : ({p (a0 + 1), p (a0 + 4)} : Block13) ⊆ b ∩ c (a0 + 1) := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hyAb, hp1 (a0 + 1)⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hyBb, hpa4⟩
        have hne : p (a0 + 1) ≠ p (a0 + 4) := fun h => by have := hpinj h; revert this; fin_cases a0 <;> decide
        have h2c : 2 ≤ (b ∩ c (a0 + 1)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have h1c := hlin b (mem_filter.mp (hKL hbK)).1 (c (a0 + 1)) (mem_filter.mp (hcL (a0 + 1))).1 (hKdisjC b hbK (a0 + 1)); omega
      · rw [hyA_eq] at hyAb; rw [hyB_eq] at hyBb
        -- {p (a0+1), xB} ⊆ b ∩ c (a0+3)!
        have hsub : ({p (a0 + 1), xB} : Block13) ⊆ b ∩ c (a0 + 3) := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hyAb, hc3_eq ▸ mem_insert_self _ _⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hyBb, hxBc⟩
        have hne : p (a0 + 1) ≠ xB := fun h => hxBnP (h ▸ mem_image.mpr ⟨a0 + 1, mem_univ _, rfl⟩)
        have h2c : 2 ≤ (b ∩ c (a0 + 3)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have h1c := hlin b (mem_filter.mp (hKL hbK)).1 (c (a0 + 3)) (mem_filter.mp (hcL (a0 + 3))).1 (hKdisjC b hbK (a0 + 3)); omega
      · rw [hyA_eq] at hyAb; rw [hyB_eq] at hyBb
        -- {xA, p (a0+4)} ⊆ b ∩ c (a0+4)!
        have hsub : ({xA, p (a0 + 4)} : Block13) ⊆ b ∩ c (a0 + 4) := fun y hy => by
          rcases mem_insert.mp hy with rfl | hy'
          · exact mem_inter.mpr ⟨hyAb, hxAc⟩
          · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hyBb, hp1 (a0 + 4)⟩
        have hne : xA ≠ p (a0 + 4) := fun h => hxAnP (h ▸ mem_image.mpr ⟨a0 + 4, mem_univ _, rfl⟩)
        have h2c : 2 ≤ (b ∩ c (a0 + 4)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have h1c := hlin b (mem_filter.mp (hKL hbK)).1 (c (a0 + 4)) (mem_filter.mp (hcL (a0 + 4))).1 (hKdisjC b hbK (a0 + 4)); omega
      · rw [hyA_eq] at hyAb; rw [hyB_eq] at hyBb; exact ⟨hyAb, hyBb⟩
    intro b hb
    have hbK : b ∈ K := by
      rcases mem_insert.mp hb with rfl | hb'
      · exact hk3K
      · rw [mem_singleton.mp hb']; exact hk4K
    have hb4c : b.card = 4 := by
      have hm : b ∈ K4 := hK4eq ▸ hb; exact (mem_filter.mp hm).2
    have hbne1 : b ≠ k1 := fun h => by rw [h] at hb4c; omega
    have hbne2 : b ≠ k2 := fun h => by rw [h] at hb4c; omega
    rcases hadj with ha2eq | ha1eq
    · -- a2 = a1 + 1 => a0 = a2, kA = k2, kB = k1
      have h_a1 : a1 = a2 + 4 := by revert ha2eq; fin_cases a1 <;> fin_cases a2 <;> decide
      have h_a14 : a1 + 4 = a2 + 3 := by revert ha2eq; fin_cases a1 <;> fin_cases a2 <;> decide
      have h_res := hcore a2 k2 k1 x2 x1 hk2K hk1K hx2nP hx2c hk2eq hx1nP (h_a14 ▸ hx1c)
        (by rw [hk1eq, ← ha2eq, h_a1]) b hbK hbne2 hbne1
      exact ⟨h_res.2, h_res.1⟩
    · -- a1 = a2 + 1 => a0 = a1, kA = k1, kB = k2
      have h_a2 : a2 = a1 + 4 := by revert ha1eq; fin_cases a1 <;> fin_cases a2 <;> decide
      have h_a24 : a2 + 4 = a1 + 3 := by revert ha1eq; fin_cases a1 <;> fin_cases a2 <;> decide
      exact hcore a1 k1 k2 x1 x2 hk1K hk2K hx1nP hx1c hk1eq hx2nP (h_a24 ▸ hx2c)
        (by rw [hk2eq, ← ha1eq, h_a2]) b hbK hbne1 hbne2
  -- Both k3 and k4 contain {x1, x2} (and x1 ≠ x2 since x1 ∈ c (a1+4)\P, x2 ∈ c (a2+4)\P, a1+4 ≠ a2+4)!
  have hx12 : x1 ≠ x2 := fun h => by
    have heq := hv_uniq_c x1 hx1nP (a1 + 4) (a2 + 4) hx1c (h ▸ hx2c)
    revert hadj heq; fin_cases a1 <;> fin_cases a2 <;> decide
  have h3x := hboth_x12 k3 (mem_insert_self _ _)
  have h4x := hboth_x12 k4 (mem_insert_of_mem (mem_singleton_self _))
  have hsub : ({x1, x2} : Block13) ⊆ k3 ∩ k4 := fun z hz => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_inter.mpr ⟨h3x.1, h4x.1⟩
    · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h3x.2, h4x.2⟩
  have h2c : 2 ≤ (k3 ∩ k4).card := by have := card_le_card hsub; rw [card_pair hx12] at this; exact this
  have h1c := hlin k3 (mem_filter.mp (hKL hk3K)).1 k4 (mem_filter.mp (hKL hk4K)).1 h34
  omega





/-! ## Section 1: `no_7comp_K3_of_n4_le_2` -/
/-! ## Section 3: `no_K6_D_I2_av3_of_n4_le_2` (for `k3 = 2, |av(D)| = 3`) -/

set_option maxHeartbeats 1200000 in
/-- No 7-block configuration `{b0, b1, b2, a0, a1, a2, D}` (where `b0,b1,b2` is a `K_3`,
`a0,a1,a2` is an independent triple, `D` avoids `b0,b1,b2` and hits `a0,a1,a2`, and `a_i` avoids `b_i`
while hitting `b_j` for `j ≠ i`) can be completely hit by a disjoint clique `K` of 3 blocks when `n_4 ≤ 2`. -/
private lemma no_K6_D_I2_av3_of_n4_le_2 (L : Finset Block13)
    (hlin : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x ∩ y).card ≤ 1)
    (hb4 : ∀ x ∈ L, x.card ≤ 4)
    (hn4 : (L.filter fun x => x.card = 4).card ≤ 2)
    (b a : Fin 3 → Block13) (D : Block13)
    (hbL : ∀ i, b i ∈ L.filter fun x => 3 ≤ x.card)
    (haL : ∀ i, a i ∈ L.filter fun x => 3 ≤ x.card)
    (hDL : D ∈ L.filter fun x => 3 ≤ x.card)
    (hb_int : ∀ i j : Fin 3, i ≠ j → (b i ∩ b j).Nonempty)
    (ha_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (a i) (a j))
    (hD_disj_b : ∀ i : Fin 3, Disjoint D (b i))
    (hD_hit_a : ∀ i : Fin 3, (D ∩ a i).Nonempty)
    (ha_disj_b : ∀ i : Fin 3, Disjoint (a i) (b i))
    (ha_hit_b : ∀ i j : Fin 3, i ≠ j → (a i ∩ b j).Nonempty)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun x => 3 ≤ x.card)
    (hK3 : K.card = 3)
    (hKint : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty)
    (hK_hit_b : ∀ k ∈ K, ∀ i : Fin 3, (k ∩ b i).Nonempty)
    (hK_hit_a : ∀ k ∈ K, ∀ i : Fin 3, (k ∩ a i).Nonempty)
    (hK_hit_D : ∀ k ∈ K, (k ∩ D).Nonempty)
    (hK_ne_b : ∀ k ∈ K, ∀ i : Fin 3, k ≠ b i)
    (hK_ne_a : ∀ k ∈ K, ∀ i : Fin 3, k ≠ a i)
    (hK_ne_D : ∀ k ∈ K, k ≠ D) : False := by
  -- Build C = {b 0, b 1, b 2, a 0, a 1, a 2, D} (7 distinct blocks!)
  have hb_inj : Function.Injective b := fun i j heq => by
    by_contra hne; obtain ⟨x, hx⟩ := ha_hit_b i j hne
    exact disjoint_left.mp (ha_disj_b i) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).2)
  have ha_inj : Function.Injective a := fun i j heq => by
    by_contra hne; obtain ⟨x, hx⟩ := hD_hit_a i
    exact disjoint_left.mp (ha_disj i j hne) (mem_inter.mp hx).2 (heq ▸ (mem_inter.mp hx).2)
  have hab_ne : ∀ i j, a i ≠ b j := fun i j heq => by
    obtain ⟨x, hx⟩ := hD_hit_a i; exact disjoint_left.mp (hD_disj_b j) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).2)
  have hDb_ne : ∀ i, D ≠ b i := fun i heq => by
    obtain ⟨x, hx⟩ := hD_hit_a i; exact disjoint_left.mp (hD_disj_b i) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).1)
  have hDa_ne : ∀ i, D ≠ a i := fun i heq => by
    obtain ⟨x, hx⟩ := ha_hit_b i (i + 1) (by fin_cases i <;> decide)
    exact disjoint_left.mp (hD_disj_b (i + 1)) (heq ▸ (mem_inter.mp hx).1) (mem_inter.mp hx).2
  let C : Finset Block13 := {b 0, b 1, b 2, a 0, a 1, a 2, D}
  have hC7 : C.card = 7 := by
    dsimp only [C]
    rw [card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [(hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [ha_inj.ne, (hDa_ne _).symm]),
        card_insert_of_notMem (by simp [ha_inj.ne, (hDa_ne _).symm]),
        card_pair (hDa_ne 2).symm]
  have hCL : C ⊆ L.filter fun x => 3 ≤ x.card := fun x hx => by
    dsimp only [C] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbL 0
    · exact hbL 1
    · exact hbL 2
    · exact haL 0
    · exact haL 1
    · exact haL 2
    · exact hDL
  have hKhit : ∀ k ∈ K, ∀ B ∈ C, (k ∩ B).Nonempty := fun k hk B hBC => by
    dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK_hit_b k hk 0
    · exact hK_hit_b k hk 1
    · exact hK_hit_b k hk 2
    · exact hK_hit_a k hk 0
    · exact hK_hit_a k hk 1
    · exact hK_hit_a k hk 2
    · exact hK_hit_D k hk
  have hKneC : ∀ k ∈ K, ∀ B ∈ C, k ≠ B := fun k hk B hBC => by
    dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK_ne_b k hk 0
    · exact hK_ne_b k hk 1
    · exact hK_ne_b k hk 2
    · exact hK_ne_a k hk 0
    · exact hK_ne_a k hk 1
    · exact hK_ne_a k hk 2
    · exact hK_ne_D k hk
  -- Key structural fact about ANY clique Q ⊆ C (e.g., C.filter (v ∈ ·)):
  -- (1) Q.card <= 3; (2) if D ∈ Q, then Q.card <= 2; (3) if Q.card = 3, then Q contains >= 2 of {b 0, b 1, b 2}!
  have hclique_struct : ∀ v : Fin 13, (C.filter fun B => v ∈ B).card ≤ 3 ∧
      (D ∈ C.filter (fun B => v ∈ B) → (C.filter fun B => v ∈ B).card ≤ 2) ∧
      ((C.filter fun B => v ∈ B).card = 3 → 2 ≤ ((C.filter fun B => v ∈ B) ∩ {b 0, b 1, b 2}).card) := by
    intro v
    let Q := C.filter fun B => v ∈ B
    have hD_not_b : v ∈ D → ∀ i : Fin 3, v ∉ b i := fun hvD i hvb => disjoint_left.mp (hD_disj_b i) hvD hvb
    have ha_at_most_1 : (Q ∩ {a 0, a 1, a 2}).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have hxQ := (mem_inter.mp hx).1; have hyQ := (mem_inter.mp hy).1
      have hxa := (mem_inter.mp hx).2; have hya := (mem_inter.mp hy).2
      simp only [mem_insert, mem_singleton] at hxa hya
      rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl
      all_goals first
        | rfl
        | exact absurd (mem_filter.mp hyQ).2 (disjoint_left.mp (ha_disj _ _ (by decide)) (mem_filter.mp hxQ).2)
    have hD_le2 : D ∈ Q → Q.card ≤ 2 := fun hDQ => by
      have hvD : v ∈ D := (mem_filter.mp hDQ).2
      have hsub : Q ⊆ {D} ∪ (Q ∩ {a 0, a 1, a 2}) := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hvB := (mem_filter.mp hB).2
        dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
        rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hvB (hD_not_b hvD 0)
        · exact absurd hvB (hD_not_b hvD 1)
        · exact absurd hvB (hD_not_b hvD 2)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_left _ (mem_singleton_self _)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
    have hQ_sub : Q ⊆ (Q ∩ {b 0, b 1, b 2}) ∪ (Q ∩ {a 0, a 1, a 2}) ∪ (Q ∩ {D}) := fun B hB => by
      have hBC := (mem_filter.mp hB).1
      dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
    -- Also if Q ∩ {a 0, a 1, a 2} is nonempty (say a i ∈ Q), then b i ∉ Q, so |(Q ∩ {b0,b1,b2})| <= 2!
    have hQ_le3 : Q.card ≤ 3 := by
      by_cases hDQ : D ∈ Q
      · exact (hD_le2 hDQ).trans (by omega)
      · have hQD0 : (Q ∩ {D}).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro B hB; exact hDQ (mem_singleton.mp (mem_inter.mp hB).2 ▸ (mem_inter.mp hB).1)
        by_cases haQ : (Q ∩ {a 0, a 1, a 2}).Nonempty
        · obtain ⟨x, hx⟩ := haQ
          have hxQ := (mem_inter.mp hx).1; have hxa := (mem_inter.mp hx).2
          have hb_le2 : (Q ∩ {b 0, b 1, b 2}).card ≤ 2 := by
            simp only [mem_insert, mem_singleton] at hxa
            rcases hxa with rfl | rfl | rfl
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 1, b 2} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with rfl | h1 | h2
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 0) (mem_filter.mp hxQ).2)
                · exact Or.inl h1
                · exact Or.inr h2
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 0, b 2} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with h0 | rfl | h2
                · exact Or.inl h0
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 1) (mem_filter.mp hxQ).2)
                · exact Or.inr h2
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 0, b 1} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with h0 | h1 | rfl
                · exact Or.inl h0
                · exact Or.inr h1
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 2) (mem_filter.mp hxQ).2)
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
          have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          omega
        · rw [not_nonempty_iff_eq_empty] at haQ
          have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have hb3 : (Q ∩ {b 0, b 1, b 2}).card ≤ 3 := (card_le_card inter_subset_right).trans
            ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _))
          rw [haQ, card_empty] at hle; omega
    refine ⟨hQ_le3, hD_le2, fun hQ3 => ?_⟩
    change Q.card = 3 at hQ3
    change 2 ≤ (Q ∩ {b 0, b 1, b 2}).card
    have hDnQ : D ∉ Q := fun h => by have := hD_le2 h; omega
    have hQD0 : (Q ∩ {D}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro B hB; exact hDnQ (mem_singleton.mp (mem_inter.mp hB).2 ▸ (mem_inter.mp hB).1)
    have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  -- Pick a 3-block k2 ∈ K (exists since K.card = 3 and n_4 <= 2)
  have hex_k2 : ∃ k2 ∈ K, k2.card = 3 := by
    by_contra hall; push Not at hall
    have hsub : K ⊆ L.filter fun x => x.card = 4 := fun k hk => by
      have hge := (mem_filter.mp (hKL hk)).2; have hle := hb4 k (mem_filter.mp (hKL hk)).1
      have hne := hall k hk
      exact mem_filter.mpr ⟨(mem_filter.mp (hKL hk)).1, by omega⟩
    have := (card_le_card hsub).trans hn4; omega
  obtain ⟨k2, hk2K, hk2_3⟩ := hex_k2
  have hKe : (K.erase k2).card = 2 := by rw [card_erase_of_mem hk2K, hK3]
  obtain ⟨k0, k1, hk01, hKe_eq⟩ := card_eq_two.mp hKe
  have hk0e : k0 ∈ K.erase k2 := hKe_eq ▸ mem_insert_self k0 {k1}
  have hk1e : k1 ∈ K.erase k2 := hKe_eq ▸ mem_insert_of_mem (mem_singleton_self k1)
  have hk0K : k0 ∈ K := mem_of_mem_erase hk0e; have hk1K : k1 ∈ K := mem_of_mem_erase hk1e
  have hk02 : k0 ≠ k2 := ne_of_mem_erase hk0e; have hk12 : k1 ≠ k2 := ne_of_mem_erase hk1e
  have hk0L : k0 ∈ L := (mem_filter.mp (hKL hk0K)).1
  have hk1L : k1 ∈ L := (mem_filter.mp (hKL hk1K)).1
  have hk2L : k2 ∈ L := (mem_filter.mp (hKL hk2K)).1
  -- Helper: any 3-element partition of C into 3 vertex-cliques C_x, C_y, C_z (of k2 = {x, y, z}) has sizes {3, 2, 2},
  -- with the size-3 clique containing >= 2 of {b 0, b 1, b 2} and NOT D!
  -- Even better: for ANY vertex v ∈ k2, C_v = C.filter (v ∈ ·) has card ∈ {2, 3}, and ONE has card 3, TWO have card 2!
  have hpart_k2 : ∀ x y z : Fin 13, x ≠ y → x ≠ z → y ≠ z → k2 = {x, y, z} →
      let Cx := C.filter fun B => x ∈ B
      let Cy := C.filter fun B => y ∈ B
      let Cz := C.filter fun B => z ∈ B
      Disjoint Cx Cy ∧ Disjoint Cx Cz ∧ Disjoint Cy Cz ∧ Cx ∪ (Cy ∪ Cz) = C ∧
      Cx.card + Cy.card + Cz.card = 7 ∧
      ((Cx.card = 3 ∧ Cy.card = 2 ∧ Cz.card = 2) ∨
       (Cy.card = 3 ∧ Cx.card = 2 ∧ Cz.card = 2) ∨
       (Cz.card = 3 ∧ Cx.card = 2 ∧ Cy.card = 2)) := by
    intro x y z hxy hxz hyz hk2eq
    let Cx := C.filter fun B => x ∈ B
    let Cy := C.filter fun B => y ∈ B
    let Cz := C.filter fun B => z ∈ B
    have hdxy : Disjoint Cx Cy := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_self _ _⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)))
        rw [card_pair hxy] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
    have hdxz : Disjoint Cx Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_self _ _⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
        rw [card_pair hxz] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
    have hdyz : Disjoint Cy Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
        rw [card_pair hyz] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
    have hu : Cx ∪ (Cy ∪ Cz) = C := by
      ext B; simp only [Cx, Cy, Cz, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hBC; obtain ⟨w, hw⟩ := hKhit k2 hk2K B hBC
        have hwk := (mem_inter.mp hw).1; have hwB := (mem_inter.mp hw).2
        rw [hk2eq] at hwk
        rcases mem_insert.mp hwk with rfl | h1
        · exact Or.inl ⟨hBC, hwB⟩
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨hBC, hwB⟩)
          · exact Or.inr (Or.inr ⟨hBC, (mem_singleton.mp h2) ▸ hwB⟩)
    have hsum : Cx.card + Cy.card + Cz.card = 7 := by
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdxy, hdxz⟩), card_union_of_disjoint hdyz, hC7] at hc
      omega
    have hx3 : Cx.card ≤ 3 := (hclique_struct x).1
    have hy3 : Cy.card ≤ 3 := (hclique_struct y).1
    have hz3 : Cz.card ≤ 3 := (hclique_struct z).1
    -- At most ONE of Cx, Cy, Cz can have card 3 (because each card-3 clique uses >= 2 of {b 0, b 1, b 2}, card 3)!
    have hno_two3 : ∀ (Q1 Q2 : Finset Block13), Disjoint Q1 Q2 →
        2 ≤ (Q1 ∩ {b 0, b 1, b 2}).card → 2 ≤ (Q2 ∩ {b 0, b 1, b 2}).card → False := fun Q1 Q2 hd h1 h2 => by
      have hd' : Disjoint (Q1 ∩ {b 0, b 1, b 2}) (Q2 ∩ {b 0, b 1, b 2}) :=
        disjoint_left.mpr fun B ha hb => disjoint_left.mp hd (mem_inter.mp ha).1 (mem_inter.mp hb).1
      have hsub : (Q1 ∩ {b 0, b 1, b 2}) ∪ (Q2 ∩ {b 0, b 1, b 2}) ⊆ {b 0, b 1, b 2} :=
        union_subset inter_subset_right inter_subset_right
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd'] at hle
      have h3 : ({b 0, b 1, b 2} : Finset Block13).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _)
      omega
    have hnot_xy : ¬ (Cx.card = 3 ∧ Cy.card = 3) := fun ⟨h1, h2⟩ =>
      hno_two3 Cx Cy hdxy ((hclique_struct x).2.2 h1) ((hclique_struct y).2.2 h2)
    have hnot_xz : ¬ (Cx.card = 3 ∧ Cz.card = 3) := fun ⟨h1, h2⟩ =>
      hno_two3 Cx Cz hdxz ((hclique_struct x).2.2 h1) ((hclique_struct z).2.2 h2)
    have hnot_yz : ¬ (Cy.card = 3 ∧ Cz.card = 3) := fun ⟨h1, h2⟩ =>
      hno_two3 Cy Cz hdyz ((hclique_struct y).2.2 h1) ((hclique_struct z).2.2 h2)
    refine ⟨hdxy, hdxz, hdyz, hu, hsum, ?_⟩
    dsimp only [Cx, Cy, Cz] at hx3 hy3 hz3 hnot_xy hnot_xz hnot_yz hsum ⊢
    omega
  -- Split K into Star vs Triangle!
  obtain ⟨v0, hv0⟩ := hKint k0 hk0K k1 hk1K hk01
  have hv0_0 : v0 ∈ k0 := (mem_inter.mp hv0).1; have hv0_1 : v0 ∈ k1 := (mem_inter.mp hv0).2
  by_cases hv0_2 : v0 ∈ k2
  · -- CASE 1: STAR at v0 ∈ k0 ∩ k1 ∩ k2!
    -- EVERY B ∈ C \ C0 that intersects ANY B0 ∈ C0 MUST have B.card = 4!
    -- (Because B hits k0\{v0}, k1\{v0}, k2\{v0} at 3 distinct vertices in UK, PLUS hits B0 outside UK!)
    -- AND for ANY choice of C0 among the 3 cliques of k2 (sizes 3, 2, 2), at least 3 blocks of C \ C0 hit C0 -> n_4 >= 3 > 2!!
    have hrem2 : (k2.erase v0).card = 2 := by rw [card_erase_of_mem hv0_2, hk2_3]
    obtain ⟨p, q, hpq, hpeq⟩ := card_eq_two.mp hrem2
    have hpm : p ∈ k2.erase v0 := hpeq ▸ mem_insert_self p {q}
    have hqm : q ∈ k2.erase v0 := hpeq ▸ mem_insert_of_mem (mem_singleton_self q)
    have hp2 : p ∈ k2 := mem_of_mem_erase hpm; have hpv : p ≠ v0 := ne_of_mem_erase hpm
    have hq2 : q ∈ k2 := mem_of_mem_erase hqm; have hqv : q ≠ v0 := ne_of_mem_erase hqm
    have hk2eq : k2 = {v0, p, q} := (eq_of_subset_of_card_le
      (insert_subset hv0_2 (insert_subset hp2 (singleton_subset_iff.mpr hq2)))
      (by rw [card_insert_of_notMem (by simp [hpv.symm, hqv.symm]), card_pair hpq, hk2_3])).symm
    obtain ⟨hd0p, hd0q, hdpq, huC, hsum7, hsizes⟩ := hpart_k2 v0 p q hpv.symm hqv.symm hpq hk2eq
    let C0 := C.filter fun B => v0 ∈ B
    let UK : Block13 := k0 ∪ (k1 ∪ k2)
    have hhit_C0_is_4 : ∀ B ∈ C, B ∉ C0 → (∃ B0 ∈ C0, (B ∩ B0).Nonempty) → B.card = 4 := by
      intro B hBC hBn0 ⟨B0, hB0, x, hx⟩
      have hv0nB : v0 ∉ B := fun h => hBn0 (mem_filter.mpr ⟨hBC, h⟩)
      have hB0C := (mem_filter.mp hB0).1; have hv0B0 := (mem_filter.mp hB0).2
      obtain ⟨x0, hx0⟩ := hKhit k0 hk0K B hBC
      obtain ⟨x1, hx1⟩ := hKhit k1 hk1K B hBC
      obtain ⟨x2, hx2⟩ := hKhit k2 hk2K B hBC
      have hx0v : x0 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx0).2)
      have hx1v : x1 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx1).2)
      have hx2v : x2 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx2).2)
      have hx01 : x0 ≠ x1 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_1⟩)))
          rw [card_pair hx0v] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      have hx02 : x0 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_2⟩)))
          rw [card_pair hx0v] at this; exact this
        have := hlin k0 hk0L k2 hk2L hk02; omega
      have hx12 : x1 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k1 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_1, hv0_2⟩)))
          rw [card_pair hx1v] at this; exact this
        have := hlin k1 hk1L k2 hk2L hk12; omega
      have hxv : x ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx).1)
      have hx_not_k : ∀ k ∈ K, v0 ∈ k → x ∉ k := fun k hk hv0k hxk => by
        have h2c : 2 ≤ (B0 ∩ k).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).2, hxk⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B0, hv0k⟩)))
          rw [card_pair hxv] at this; exact this
        have := hlin B0 (mem_filter.mp (hCL hB0C)).1 k (mem_filter.mp (hKL hk)).1 (hKneC k hk B0 hB0C).symm; omega
      have hxx0 : x ≠ x0 := fun h => hx_not_k k0 hk0K hv0_0 (h ▸ (mem_inter.mp hx0).1)
      have hxx1 : x ≠ x1 := fun h => hx_not_k k1 hk1K hv0_1 (h ▸ (mem_inter.mp hx1).1)
      have hxx2 : x ≠ x2 := fun h => hx_not_k k2 hk2K hv0_2 (h ▸ (mem_inter.mp hx2).1)
      have hsub4 : ({x, x0, x1, x2} : Block13) ⊆ B :=
        insert_subset (mem_inter.mp hx).1 (insert_subset (mem_inter.mp hx0).2
          (insert_subset (mem_inter.mp hx1).2 (singleton_subset_iff.mpr (mem_inter.mp hx2).2)))
      have h4c := card_le_card hsub4
      rw [card_insert_of_notMem (by simp [hxx0, hxx1, hxx2]),
          card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at h4c
      have hle := hb4 B (mem_filter.mp (hCL hBC)).1; omega
    -- Show at least 3 blocks of C \ C0 hit C0!
    -- Notice: EVERY block B ∈ C has AT LEAST 3 neighbors in C (D has 3: a0,a1,a2; a_i has 3: D, b_j, b_k; b_i has 4: b_j, b_k, a_j, a_k)!
    -- Wait: C0 has card >= 2 (by hsizes!).
    -- Even better: for EVERY B0 ∈ C0, B0 has >= 3 neighbors in C (by checking each of the 7 blocks of C!):
    --   - if |C0| = 2: pick ANY B0 ∈ C0; B0 has >= 3 neighbors in C, at most 1 of them is in C0, so >= 2 in C\C0!
    --     Wait: check specifically for |C0| = 2 (B0, B0' ∈ C0):
    --     If B0 = D: D hits a0, a1, a2 (3 blocks!), at most 1 in C0 -> >= 2 of {a0,a1,a2} in C\C0;
    --       and the OTHER block B0' ∈ C0 is some a_i (hits b_j, b_k, BOTH ∉ C0 since D ∈ C0!) -> >= 4 blocks in C\C0 hit C0!!
    --     If D ∉ C0: then SOME b_i ∈ C0 (since a_0,a_1,a_2 are pairwise disjoint, a clique of size >= 2 avoiding D MUST contain some b_i!)!
    --       AND b_i has FOUR neighbors in C (the other two b's + the other two a's)!
    --       - If |C0| = 2: b_i has 4 neighbors in C, at most 1 in C0 => >= 3 in C \ C0 hit b_i ∈ C0!!
    --       - If |C0| = 3: b_i has 4 neighbors in C, at most 2 in C0 => >= 2 in C \ C0 hit b_i ∈ C0;
    --         AND by hclique_struct, C0 contains TWO b's (say b_i, b_j) -> D is disjoint from b_i, b_j;
    --         if C0 = {b0, b1, b2}: ALL THREE of {a0, a1, a2} hit C0 (each hits 2 of {b0,b1,b2}!) -> 3 blocks!!
    --         if C0 = {b_i, b_j, a_k}: the 4 remaining blocks are {b_k, a_i, a_j, D}, ALL FOUR hit C0 (b_k hits b_i, a_i hits b_j, a_j hits b_i, D hits a_k!) -> 4 blocks!!
    -- OH!! THAT'S SO CLEAN! Every single B ∈ C \ C0 that hits C0 is in `Hits := (C \ C0).filter (fun B => ∃ B0 ∈ C0, (B ∩ B0).Nonempty)`!
    -- Show `3 ≤ Hits.card`!
    let Hits : Finset Block13 := (C \ C0).filter fun B => ∃ B0 ∈ C0, (B ∩ B0).Nonempty
    have hHits_le2 : Hits.card ≤ 2 := by
      have hsub : Hits ⊆ L.filter fun B => B.card = 4 := fun B hB => by
        have hm := mem_filter.mp hB; have hs := mem_sdiff.mp hm.1
        exact mem_filter.mpr ⟨(mem_filter.mp (hCL hs.1)).1, hhit_C0_is_4 B hs.1 hs.2 hm.2⟩
      exact (card_le_card hsub).trans hn4
    have hHits_ge3 : 3 ≤ Hits.card := by
      -- Every block B ∈ C is in {b0, b1, b2, a0, a1, a2, D}; check the 3 cases!
      have hC0_ge2 : 2 ≤ C0.card := by dsimp only [C0]; rcases hsizes with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
      by_cases hDC0 : D ∈ C0
      · -- D ∈ C0 => |C0| = 2 (by hclique_struct), and the other element of C0 is some a_i!
        have hC0_2 : C0.card = 2 := le_antisymm ((hclique_struct v0).2.1 hDC0) hC0_ge2
        have hbi_nC0 : ∀ i : Fin 3, b i ∉ C0 := fun i h =>
          disjoint_left.mp (hD_disj_b i) (mem_filter.mp hDC0).2 (mem_filter.mp h).2
        obtain ⟨B1, hB1, hB1D⟩ := exists_mem_ne (by omega : 1 < C0.card) D
        have hB1a : ∃ i : Fin 3, B1 = a i := by
          have hB1C := (mem_filter.mp hB1).1
          dsimp only [C] at hB1C; simp only [mem_insert, mem_singleton] at hB1C
          rcases hB1C with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hB1 (hbi_nC0 0)
          · exact absurd hB1 (hbi_nC0 1)
          · exact absurd hB1 (hbi_nC0 2)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact absurd rfl hB1D
        obtain ⟨i0, rfl⟩ := hB1a
        -- Then {a (i0+1), a (i0+2), b (i0+1)} ⊆ Hits (all 3 are ∉ C0 and hit D or a i0)!
        have hi1 : i0 + 1 ≠ i0 := by fin_cases i0 <;> decide
        have hi2 : i0 + 2 ≠ i0 := by fin_cases i0 <;> decide
        have hi12 : i0 + 1 ≠ i0 + 2 := by fin_cases i0 <;> decide
        have ha_nC0 : ∀ j : Fin 3, j ≠ i0 → a j ∉ C0 := fun j hj h =>
          disjoint_left.mp (ha_disj i0 j hj.symm) (mem_filter.mp hB1).2 (mem_filter.mp h).2
        have hmemC : ∀ j : Fin 3, a j ∈ C ∧ b j ∈ C := fun j => by
          fin_cases j <;> simp [C]
        have hsub3 : ({a (i0 + 1), a (i0 + 2), b (i0 + 1)} : Finset Block13) ⊆ Hits :=
          insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hmemC (i0 + 1)).1, ha_nC0 (i0 + 1) hi1⟩,
            ⟨D, hDC0, let ⟨x, hx⟩ := hD_hit_a (i0 + 1); ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩)
            (insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hmemC (i0 + 2)).1, ha_nC0 (i0 + 2) hi2⟩,
              ⟨D, hDC0, let ⟨x, hx⟩ := hD_hit_a (i0 + 2); ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hmemC (i0 + 1)).2, hbi_nC0 (i0 + 1)⟩,
                ⟨a i0, hB1, let ⟨x, hx⟩ := ha_hit_b i0 (i0 + 1) hi1.symm; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩)))
        have h3c := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [ha_inj.ne hi12, hab_ne]), card_pair (hab_ne _ _)] at h3c
        exact h3c
      · -- D ∉ C0! Show SOME b i0 ∈ C0!
        have hex_bi : ∃ i0 : Fin 3, b i0 ∈ C0 := by
          by_contra hno; push Not at hno
          have hsub : C0 ⊆ C0 ∩ {a 0, a 1, a 2} := fun B hB => by
            have hBC := (mem_filter.mp hB).1
            dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
            rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hB (hno 0)
            · exact absurd hB (hno 1)
            · exact absurd hB (hno 2)
            · exact mem_inter.mpr ⟨hB, by simp⟩
            · exact mem_inter.mpr ⟨hB, by simp⟩
            · exact mem_inter.mpr ⟨hB, by simp⟩
            · exact absurd hB hDC0
          have hle1 : (C0 ∩ {a 0, a 1, a 2}).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
            have hxa := (mem_inter.mp hx).2; have hya := (mem_inter.mp hy).2
            simp only [mem_insert, mem_singleton] at hxa hya
            rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl
            all_goals first
              | rfl
              | exact absurd (mem_filter.mp (mem_inter.mp hy).1).2 (disjoint_left.mp (ha_disj _ _ (by decide)) (mem_filter.mp (mem_inter.mp hx).1).2)
          have := (card_le_card hsub).trans hle1; omega
        obtain ⟨i0, hi0⟩ := hex_bi
        have hi1 : i0 + 1 ≠ i0 := by fin_cases i0 <;> decide
        have hi2 : i0 + 2 ≠ i0 := by fin_cases i0 <;> decide
        have hi12 : i0 + 1 ≠ i0 + 2 := by fin_cases i0 <;> decide
        have hmemC : ∀ j : Fin 3, a j ∈ C ∧ b j ∈ C := fun j => by fin_cases j <;> simp [C]
        -- b i0 has 4 neighbors in C: N4 = {b (i0+1), b (i0+2), a (i0+1), a (i0+2)} (card 4, all ∉ {b i0})!
        let N4 : Finset Block13 := {b (i0 + 1), b (i0 + 2), a (i0 + 1), a (i0 + 2)}
        have hN4_card : N4.card = 4 := by
          dsimp only [N4]
          rw [card_insert_of_notMem (by simp [hb_inj.ne hi12, (hab_ne _ _).symm]),
              card_insert_of_notMem (by simp [(hab_ne _ _).symm]), card_pair (ha_inj.ne hi12)]
        have hN4_hit : ∀ B ∈ N4, B ∈ C ∧ (B ∩ b i0).Nonempty := fun B hB => by
          dsimp only [N4] at hB; simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · exact ⟨(hmemC _).2, hb_int (i0 + 1) i0 hi1⟩
          · exact ⟨(hmemC _).2, hb_int (i0 + 2) i0 hi2⟩
          · exact ⟨(hmemC _).1, ha_hit_b (i0 + 1) i0 hi1⟩
          · exact ⟨(hmemC _).1, ha_hit_b (i0 + 2) i0 hi2⟩
        have hN4_sdiff : N4 \ C0 ⊆ Hits := fun B hB =>
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hN4_hit B (mem_sdiff.mp hB).1).1, (mem_sdiff.mp hB).2⟩,
            ⟨b i0, hi0, (hN4_hit B (mem_sdiff.mp hB).1).2⟩⟩
        by_cases hC0_2 : C0.card = 2
        · -- b i0 ∈ C0 \ N4, so |N4 ∩ C0| <= |C0.erase (b i0)| = 1 => |N4 \ C0| >= 3!
          have hbi0_nN4 : b i0 ∉ N4 := by
            dsimp only [N4]; simp [hb_inj.ne hi1.symm, hb_inj.ne hi2.symm, (hab_ne _ _).symm]
          have hle1 : (N4 ∩ C0).card ≤ 1 := by
            have hsub : N4 ∩ C0 ⊆ C0.erase (b i0) := fun B hB =>
              mem_erase.mpr ⟨fun h => hbi0_nN4 (h ▸ (mem_inter.mp hB).1), (mem_inter.mp hB).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hi0, hC0_2])
          have h1 := card_sdiff_add_card_inter N4 C0
          exact (by omega : 3 ≤ (N4 \ C0).card).trans (card_le_card hN4_sdiff)
        · -- |C0| = 3! Then C0 contains >= 2 of {b 0, b 1, b 2}; either C0 = {b0, b1, b2} (all 3 a_j ∈ Hits!)
          -- or C0 = {b i0, b j, a k} (so D ∈ Hits, AND N4 \ C0 has >= 2 elements ∉ {D}, total >= 3!)
          have hC0_3 : C0.card = 3 := by dsimp only [C0] at hC0_2 ⊢; rcases hsizes with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
          have hbi0_nN4 : b i0 ∉ N4 := by
            dsimp only [N4]; simp [hb_inj.ne hi1.symm, hb_inj.ne hi2.symm, (hab_ne _ _).symm]
          have hle2 : (N4 ∩ C0).card ≤ 2 := by
            have hsub : N4 ∩ C0 ⊆ C0.erase (b i0) := fun B hB =>
              mem_erase.mpr ⟨fun h => hbi0_nN4 (h ▸ (mem_inter.mp hB).1), (mem_inter.mp hB).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hi0, hC0_3])
          by_cases ha_in : (C0 ∩ {a 0, a 1, a 2}).Nonempty
          · -- Some a k ∈ C0 => D ∈ Hits (and D ∉ N4!), plus |N4 \ C0| >= 2 => |insert D (N4 \ C0)| >= 3!
            obtain ⟨ak, hak⟩ := ha_in
            have hak0 := (mem_inter.mp hak).1; have hakm := (mem_inter.mp hak).2
            have hD_hit_ak : (D ∩ ak).Nonempty := by
              simp only [mem_insert, mem_singleton] at hakm
              rcases hakm with rfl | rfl | rfl <;> exact hD_hit_a _
            have hD_Hits : D ∈ Hits := mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [C], hDC0⟩, ⟨ak, hak0, hD_hit_ak⟩⟩
            have hD_nN4 : D ∉ N4 \ C0 := fun h => by
              have hm := (mem_sdiff.mp h).1; dsimp only [N4] at hm; simp [hDb_ne, hDa_ne] at hm
            have hsub : insert D (N4 \ C0) ⊆ Hits := insert_subset hD_Hits hN4_sdiff
            have h1 := card_sdiff_add_card_inter N4 C0
            have hle := card_le_card hsub; rw [card_insert_of_notMem hD_nN4] at hle; omega
          · -- C0 ∩ {a 0, a 1, a 2} = ∅ and D ∉ C0 => C0 ⊆ {b 0, b 1, b 2} => C0 = {b 0, b 1, b 2}!
            -- So ALL THREE of {a 0, a 1, a 2} are in Hits!
            have hC0_eq_b : C0 = {b 0, b 1, b 2} := eq_of_subset_of_card_le
              (fun B hB => by
                have hBC := (mem_filter.mp hB).1; dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
                rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · simp
                · simp
                · simp
                · exact absurd ⟨a 0, mem_inter.mpr ⟨hB, by simp⟩⟩ ha_in
                · exact absurd ⟨a 1, mem_inter.mpr ⟨hB, by simp⟩⟩ ha_in
                · exact absurd ⟨a 2, mem_inter.mpr ⟨hB, by simp⟩⟩ ha_in
                · exact absurd hB hDC0)
              (by rw [hC0_3]; exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _))
            have hsub3 : ({a 0, a 1, a 2} : Finset Block13) ⊆ Hits :=
              insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [C], fun h => by rw [hC0_eq_b] at h; simp [hab_ne] at h⟩,
                ⟨b 1, hC0_eq_b ▸ by simp, ha_hit_b 0 1 (by decide)⟩⟩)
                (insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [C], fun h => by rw [hC0_eq_b] at h; simp [hab_ne] at h⟩,
                  ⟨b 2, hC0_eq_b ▸ by simp, ha_hit_b 1 2 (by decide)⟩⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [C], fun h => by rw [hC0_eq_b] at h; simp [hab_ne] at h⟩,
                    ⟨b 0, hC0_eq_b ▸ by simp, ha_hit_b 2 0 (by decide)⟩⟩)))
            have h3c := card_le_card hsub3
            rw [card_insert_of_notMem (by simp [ha_inj.ne]), card_pair (ha_inj.ne (by decide))] at h3c
            exact h3c
    omega
  · -- CASE 2: TRIANGLE! k0 ∩ k1 = {v0}, k1 ∩ k2 = {y}, k2 ∩ k0 = {z}, k2 = {y, z, w}!
    obtain ⟨y, hy⟩ := hKint k1 hk1K k2 hk2K hk12
    obtain ⟨z, hz⟩ := hKint k2 hk2K k0 hk0K hk02.symm
    have hy1 : y ∈ k1 := (mem_inter.mp hy).1; have hy2 : y ∈ k2 := (mem_inter.mp hy).2
    have hz2 : z ∈ k2 := (mem_inter.mp hz).1; have hz0 : z ∈ k0 := (mem_inter.mp hz).2
    have hv0y : v0 ≠ y := fun h => hv0_2 (h ▸ hy2)
    have hv0z : v0 ≠ z := fun h => hv0_2 (h ▸ hz2)
    have hyz : y ≠ z := fun h => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hv0_0, hv0_1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hz0, hy1⟩)))
        rw [card_pair hv0y] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    have hrem2 : ((k2.erase y).erase z).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hz2⟩), card_erase_of_mem hy2, hk2_3]
    obtain ⟨w, hweq⟩ := card_eq_one.mp hrem2
    have hwm : w ∈ (k2.erase y).erase z := hweq ▸ mem_singleton_self w
    have hw2 : w ∈ k2 := mem_of_mem_erase (mem_of_mem_erase hwm)
    have hwz : w ≠ z := ne_of_mem_erase hwm
    have hwy : w ≠ y := ne_of_mem_erase (mem_of_mem_erase hwm)
    have hwv0 : w ≠ v0 := fun h => hv0_2 (h ▸ hw2)
    have hk2eq : k2 = {y, z, w} := (eq_of_subset_of_card_le
      (insert_subset hy2 (insert_subset hz2 (singleton_subset_iff.mpr hw2)))
      (by rw [card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hk2_3])).symm
    have hy_n0 : y ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hy2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz0, hz2⟩)))
        rw [card_pair hyz] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hz_n1 : z ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hy1, hy2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hz2⟩)))
        rw [card_pair hyz] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hw_n0 : w ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz0, hz2⟩)))
        rw [card_pair hwz] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hw_n1 : w ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy2⟩)))
        rw [card_pair hwy] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    obtain ⟨hdyz, hdyw, hdzw, huC, hsum7, hsizes⟩ := hpart_k2 y z w hyz hwy.symm hwz.symm hk2eq
    let Cy := C.filter fun B => y ∈ B
    let Cz := C.filter fun B => z ∈ B
    let Cw := C.filter fun B => w ∈ B
    have hCpair_le1 : ∀ u1 u2 : Fin 13, u1 ≠ u2 → (C.filter fun B => u1 ∈ B ∧ u2 ∈ B).card ≤ 1 := fun u1 u2 hne =>
      card_le_one.mpr fun B1 h1 B2 h2 => by
        by_contra hBne
        have h2c : 2 ≤ (B1 ∩ B2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩)))
          rw [card_pair hne] at this; exact this
        have := hlin B1 (mem_filter.mp (hCL (mem_filter.mp h1).1)).1 B2 (mem_filter.mp (hCL (mem_filter.mp h2).1)).1 hBne; omega
    -- Bound Cy.card <= k0.card - 2 and Cz.card <= k1.card - 2!
    have hCy_le : Cy.card ≤ k0.card - 2 := by
      have hsub : Cy ⊆ ((k0.erase v0).erase z).biUnion fun x => C.filter fun B => y ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
        have hxv : x ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
            rw [card_pair hv0y] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
        have hxz : x ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hyB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      exact (sum_le_sum fun x hx => hCpair_le1 y x (fun h => hy_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))).trans
        (by rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hv0z.symm, hz0⟩), card_erase_of_mem hv0_0, smul_eq_mul, mul_one]; omega)
    have hCz_le : Cz.card ≤ k1.card - 2 := by
      have hsub : Cz ⊆ ((k1.erase v0).erase y).biUnion fun x => C.filter fun B => z ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
        have hxv : x ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
            rw [card_pair hv0z] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
        have hxy : x ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hzB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      exact (sum_le_sum fun x hx => hCpair_le1 z x (fun h => hz_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))).trans
        (by rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hv0y.symm, hy1⟩), card_erase_of_mem hv0_1, smul_eq_mul, mul_one]; omega)
    have hk0_le := hb4 k0 hk0L; have hk1_le := hb4 k1 hk1L
    have hCw_le3 : Cw.card ≤ 3 := (hclique_struct w).1
    change Cy.card + Cz.card + Cw.card = 7 at hsum7
    have hk0_4 : k0.card = 4 := by omega
    have hk1_4 : k1.card = 4 := by omega
    have hCy2 : Cy.card = 2 := by omega
    have hCz2 : Cz.card = 2 := by omega
    have hCw3 : Cw.card = 3 := by omega
    -- Cw has card 3, Cy has card 2, Cz has card 2!
    -- Therefore D ∈ Cy ∪ Cz (since D cannot be in a card-3 clique Cw!)!
    -- Moreover, let Cwout = Cw.filter (v0 ∉ ·): since |Cw.filter (v0 ∈ ·)| <= 1, |Cwout| >= 2!
    -- Every B ∈ Cwout hits BOTH (k0 \ {v0, z}) AND (k1 \ {v0, y}), so Cwout has card 2 (exact bijection with k0\{v0,z} AND k1\{v0,y})!
    -- AND every B ∈ Cy hits k0\{v0, z}, so EVERY B ∈ Cy hits SOME B' ∈ Cwout (in bijection with Cwout)!
    -- AND every B ∈ Cz hits k1\{v0, y}, so EVERY B ∈ Cz hits SOME B' ∈ Cwout (in bijection with Cwout)!
    let Cwout := Cw.filter fun B => v0 ∉ B
    have hCwout_ge2 : 2 ≤ Cwout.card := by
      have h1 : (Cw.filter fun B => v0 ∈ B).card ≤ 1 := by
        have hsub : Cw.filter (fun B => v0 ∈ B) ⊆ C.filter fun B => w ∈ B ∧ v0 ∈ B := fun B hB =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp (mem_filter.mp hB).1).2, (mem_filter.mp hB).2⟩
        exact (card_le_card hsub).trans (hCpair_le1 w v0 hwv0)
      have hd : Disjoint (Cw.filter fun B => v0 ∈ B) Cwout := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : (Cw.filter fun B => v0 ∈ B) ∪ Cwout = Cw := by
        ext B; simp only [Cwout, mem_union, mem_filter]
        by_cases h : v0 ∈ B <;> simp [h]
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hCw3] at hc; omega
    -- Every B ∈ Cwout hits a unique u ∈ (k0.erase v0).erase z AND a unique v ∈ (k1.erase v0).erase y!
    have h0rem : ((k0.erase v0).erase z).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hv0z.symm, hz0⟩), card_erase_of_mem hv0_0, hk0_4]
    have h1rem : ((k1.erase v0).erase y).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hv0y.symm, hy1⟩), card_erase_of_mem hv0_1, hk1_4]
    have hCwout_hits_u : ∀ u ∈ (k0.erase v0).erase z, ∃ B ∈ Cwout, u ∈ B := by
      intro u hu; by_contra hno; push Not at hno
      have hsub : Cwout ⊆ (((k0.erase v0).erase z).erase u).biUnion fun x => C.filter fun B => w ∈ B ∧ x ∈ B := fun B hB => by
        have hBw := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
        have hBC := (mem_filter.mp hBw).1; have hwB := (mem_filter.mp hBw).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
        have hxv : x ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hx).2)
        have hxz : x ≠ z := fun h => disjoint_left.mp hdzw (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hBw
        have hxu : x ≠ u := fun h => hno B hB (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hBC, hwB, (mem_inter.mp hx).2⟩⟩
      have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 w x (fun h => hw_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hu, h0rem, smul_eq_mul, mul_one])))
      omega
    have hCwout_hits_v : ∀ v ∈ (k1.erase v0).erase y, ∃ B ∈ Cwout, v ∈ B := by
      intro v hv; by_contra hno; push Not at hno
      have hsub : Cwout ⊆ (((k1.erase v0).erase y).erase v).biUnion fun x => C.filter fun B => w ∈ B ∧ x ∈ B := fun B hB => by
        have hBw := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
        have hBC := (mem_filter.mp hBw).1; have hwB := (mem_filter.mp hBw).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
        have hxv : x ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hx).2)
        have hxy : x ≠ y := fun h => disjoint_left.mp hdyw (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hBw
        have hxv' : x ≠ v := fun h => hno B hB (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxv', mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hBC, hwB, (mem_inter.mp hx).2⟩⟩
      have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 w x (fun h => hw_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hv, h1rem, smul_eq_mul, mul_one])))
      omega
    -- Therefore: EVERY B ∈ Cy hits SOME B' ∈ Cwout, AND EVERY B' ∈ Cwout hits SOME B ∈ Cz (AND symmetrically Cy <-> Cz)!
    have hCy_hits_Cwout : ∀ B ∈ Cy, ∃ B' ∈ Cwout, (B ∩ B').Nonempty := fun B hB => by
      have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
      obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
      have hxv : x ≠ v0 := fun h => by
        have h2c : 2 ≤ (B ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
          rw [card_pair hv0y] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
      have hxz : x ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
      obtain ⟨B', hB', hxB'⟩ := hCwout_hits_u x (mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩)
      exact ⟨B', hB', ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxB'⟩⟩⟩
    have hCz_hits_Cwout : ∀ B ∈ Cz, ∃ B' ∈ Cwout, (B ∩ B').Nonempty := fun B hB => by
      have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
      obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
      have hxv : x ≠ v0 := fun h => by
        have h2c : 2 ≤ (B ∩ k0).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
          rw [card_pair hv0z] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
      have hxy : x ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
      obtain ⟨B', hB', hxB'⟩ := hCwout_hits_v x (mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩)
      exact ⟨B', hB', ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxB'⟩⟩⟩
    -- And EVERY B' ∈ Cwout hits SOME B ∈ Cy AND SOME B ∈ Cz!
    have hCwout_hits_Cy : ∀ B' ∈ Cwout, ∃ B ∈ Cy, (B' ∩ B).Nonempty := by
      intro B' hB'
      have hB'w := (mem_filter.mp hB').1; have hB'C := (mem_filter.mp hB'w).1
      obtain ⟨x, hx⟩ := hKhit k0 hk0K B' hB'C
      have hxv : x ≠ v0 := fun h => (mem_filter.mp hB').2 (h ▸ (mem_inter.mp hx).2)
      have hxz : x ≠ z := fun h => disjoint_left.mp hdzw (mem_filter.mpr ⟨hB'C, h ▸ (mem_inter.mp hx).2⟩) hB'w
      have hxm : x ∈ (k0.erase v0).erase z := mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩
      -- Since Cy.card = 2 and each hits (k0.erase v0).erase z (card 2) at a distinct point, SOME B ∈ Cy contains x!
      by_contra hno; push Not at hno
      have hsub : Cy ⊆ (((k0.erase v0).erase z).erase x).biUnion fun u => C.filter fun B => y ∈ B ∧ u ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
        obtain ⟨u, hu⟩ := hKhit k0 hk0K B hBC
        have huv : u ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hu).2, hv0_1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
            rw [card_pair hv0y] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
        have huz : u ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩)
        have hux : u ≠ x := fun h => notMem_empty x ((hno B hB) ▸ mem_inter.mpr ⟨(mem_inter.mp hx).2, h ▸ (mem_inter.mp hu).2⟩)
        exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hux, mem_erase.mpr ⟨huz, mem_erase.mpr ⟨huv, (mem_inter.mp hu).1⟩⟩⟩,
          mem_filter.mpr ⟨hBC, hyB, (mem_inter.mp hu).2⟩⟩
      have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun u hu => hCpair_le1 y u (fun h => hy_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu))))).trans
          (by rw [sum_const, card_erase_of_mem hxm, h0rem, smul_eq_mul, mul_one])))
      omega
    have hCwout_hits_Cz : ∀ B' ∈ Cwout, ∃ B ∈ Cz, (B' ∩ B).Nonempty := by
      intro B' hB'
      have hB'w := (mem_filter.mp hB').1; have hB'C := (mem_filter.mp hB'w).1
      obtain ⟨x, hx⟩ := hKhit k1 hk1K B' hB'C
      have hxv : x ≠ v0 := fun h => (mem_filter.mp hB').2 (h ▸ (mem_inter.mp hx).2)
      have hxy : x ≠ y := fun h => disjoint_left.mp hdyw (mem_filter.mpr ⟨hB'C, h ▸ (mem_inter.mp hx).2⟩) hB'w
      have hxm : x ∈ (k1.erase v0).erase y := mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩
      by_contra hno; push Not at hno
      have hsub : Cz ⊆ (((k1.erase v0).erase y).erase x).biUnion fun u => C.filter fun B => z ∈ B ∧ u ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
        obtain ⟨u, hu⟩ := hKhit k1 hk1K B hBC
        have huv : u ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hu).2, hv0_0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
            rw [card_pair hv0z] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
        have huy : u ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩) hB
        have hux : u ≠ x := fun h => notMem_empty x ((hno B hB) ▸ mem_inter.mpr ⟨(mem_inter.mp hx).2, h ▸ (mem_inter.mp hu).2⟩)
        exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hux, mem_erase.mpr ⟨huy, mem_erase.mpr ⟨huv, (mem_inter.mp hu).1⟩⟩⟩,
          mem_filter.mpr ⟨hBC, hzB, (mem_inter.mp hu).2⟩⟩
      have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun u hu => hCpair_le1 z u (fun h => hz_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu))))).trans
          (by rw [sum_const, card_erase_of_mem hxm, h1rem, smul_eq_mul, mul_one])))
      omega
    -- NOW THE 5-LINE KILLER!
    -- D ∉ Cw (since Cw.card = 3), so D ∈ Cy ∨ D ∈ Cz!
    -- Say D ∈ Cy (symmetric for Cz!):
    --   1. By hCy_hits_Cwout, D hits SOME B' ∈ Cwout!
    --   2. Since D avoids b0, b1, b2, B' MUST be some a i0 (a i0 ∈ Cwout ⊆ Cw)!
    --   3. Since a i0 ∈ Cw, b i0 ∉ Cw (as a i0 and b i0 are disjoint)!
    --   4. Since Cw.card = 3, Cw contains the OTHER TWO b's: b (i0+1) and b (i0+2), so Cw = {a i0, b (i0+1), b (i0+2)}!
    --   5. Since D ∈ Cy, D avoids b i0, so b i0 ∉ Cy -> THEREFORE b i0 ∈ Cz!!
    --   6. Since Cy ∪ Cz = {D, a (i0+1), a (i0+2), b i0}: and b i0 ∈ Cz, the other block of Cz MUST be a (i0+1) or a (i0+2) —
    --      Wait: Cz has card 2, contains b i0, so its other block CANNOT be a i0 (in Cw) or D (in Cy), so Cz = {b i0, a j} (j ≠ i0)!
    --   7. NOW APPLY hCwout_hits_Cz to a i0 ∈ Cwout!!
    --      a i0 MUST hit SOME block of Cz = {b i0, a j}!!
    --      IMPOSSIBLE: a i0 is DISJOINT from b i0 AND DISJOINT from a j (j ≠ i0)!! BOOM!!
    have hDnCw : D ∉ Cw := fun h => by have h2 : Cw.card ≤ 2 := (hclique_struct w).2.1 h; omega
    have hDC : D ∈ C := by simp [C]
    have hD_yz : D ∈ Cy ∨ D ∈ Cz := by
      have hm := huC ▸ hDC
      rcases mem_union.mp hm with hy' | hzw
      · exact Or.inl hy'
      · rcases mem_union.mp hzw with hz' | hw'
        · exact Or.inr hz'
        · exact absurd hw' hDnCw
    -- Helper: symmetric killer given (C_D, C_other) ∈ {(Cy, Cz), (Cz, Cy)}!
    have hkill_D : ∀ (CD CO : Finset Block13),
        D ∈ CD → Disjoint CD CO → Disjoint CD Cw → Disjoint CO Cw →
        CD ∪ (CO ∪ Cw) = C → CO.card = 2 →
        (∃ B' ∈ Cwout, (D ∩ B').Nonempty) →
        (∀ B' ∈ Cwout, ∃ B ∈ CO, (B' ∩ B).Nonempty) → False := by
      intro CD CO hDCD hdDO hdDw hdOw hu' hCO2 ⟨B', hB'out, hDB'⟩ hhitO
      have hB'w := (mem_filter.mp hB'out).1
      have hB'C := (mem_filter.mp hB'w).1
      -- Since (D ∩ B').Nonempty and D ∉ Cw, B' = a i0 for some i0 : Fin 3!
      have hex_i0 : ∃ i0 : Fin 3, B' = a i0 := by
        dsimp only [C] at hB'C; simp only [mem_insert, mem_singleton] at hB'C
        rcases hB'C with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 0) (mem_inter.mp hx).1)
        · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 1) (mem_inter.mp hx).1)
        · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 2) (mem_inter.mp hx).1)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact absurd hB'w hDnCw
      obtain ⟨i0, rfl⟩ := hex_i0
      -- Since a i0 ∈ Cw, Cw cannot contain b i0, a (i0+1), a (i0+2), or D; so Cw ⊆ {a i0, b (i0+1), b (i0+2)}!
      -- Since Cw.card = 3, BOTH b (i0+1) and b (i0+2) ARE IN Cw!!
      have hCw_sub : Cw ⊆ {a i0, b (i0 + 1), b (i0 + 2)} := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hwB := (mem_filter.mp hB).2; have hwa := (mem_filter.mp hB'w).2
        have hbi_cases : ∀ i : Fin 3, i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 := fun i => by fin_cases i <;> fin_cases i0 <;> decide
        dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
        rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hbi_cases 0 with h | h | h
          · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
          · rw [h]; exact mem_insert_of_mem (mem_insert_self _ _)
          · rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · rcases hbi_cases 1 with h | h | h
          · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
          · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _)
          · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · rcases hbi_cases 2 with h | h | h
          · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
          · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _)
          · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · by_cases h0 : (0 : Fin 3) = i0
          · rw [h0]; exact mem_insert_self _ _
          · exact absurd hwB (disjoint_left.mp (ha_disj i0 0 (Ne.symm h0)) hwa)
        · by_cases h1 : (1 : Fin 3) = i0
          · rw [h1]; exact mem_insert_self _ _
          · exact absurd hwB (disjoint_left.mp (ha_disj i0 1 (Ne.symm h1)) hwa)
        · by_cases h2 : (2 : Fin 3) = i0
          · rw [h2]; exact mem_insert_self _ _
          · exact absurd hwB (disjoint_left.mp (ha_disj i0 2 (Ne.symm h2)) hwa)
        · exact absurd hB hDnCw
      have hCw_eq : Cw = {a i0, b (i0 + 1), b (i0 + 2)} := eq_of_subset_of_card_le hCw_sub (by
        rw [hCw3]; exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _))
      -- Now apply hhitO to a i0 ∈ Cwout: ∃ B ∈ CO with (a i0 ∩ B).Nonempty!
      obtain ⟨B, hBCO, x, hx⟩ := hhitO (a i0) hB'out
      have hBC : B ∈ C := hu' ▸ mem_union_right _ (mem_union_left _ hBCO)
      have hBnCw : B ∉ Cw := fun h => disjoint_left.mp hdOw hBCO h
      have hBnCD : B ∉ CD := fun h => disjoint_left.mp hdDO h hBCO
      have hbi_cases : ∀ i : Fin 3, i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 := fun i => by fin_cases i <;> fin_cases i0 <;> decide
      dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hbi_cases 0 with h | h | h
        · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
        · exact hBnCw (hCw_eq ▸ by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
        · exact hBnCw (hCw_eq ▸ by rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · rcases hbi_cases 1 with h | h | h
        · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
        · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _))
        · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · rcases hbi_cases 2 with h | h | h
        · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
        · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _))
        · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · by_cases h0 : (0 : Fin 3) = i0
        · exact hBnCw (hCw_eq ▸ by rw [h0]; exact mem_insert_self _ _)
        · exact disjoint_left.mp (ha_disj i0 0 (Ne.symm h0)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · by_cases h1 : (1 : Fin 3) = i0
        · exact hBnCw (hCw_eq ▸ by rw [h1]; exact mem_insert_self _ _)
        · exact disjoint_left.mp (ha_disj i0 1 (Ne.symm h1)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · by_cases h2 : (2 : Fin 3) = i0
        · exact hBnCw (hCw_eq ▸ by rw [h2]; exact mem_insert_self _ _)
        · exact disjoint_left.mp (ha_disj i0 2 (Ne.symm h2)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · exact hBnCD hDCD
    rcases hD_yz with hDy | hDz
    · exact hkill_D Cy Cz hDy hdyz hdyw hdzw huC hCz2 (hCy_hits_Cwout D hDy) hCwout_hits_Cz
    · have hu_sw : Cz ∪ (Cy ∪ Cw) = C := by
        rw [← huC]; ext B; simp only [mem_union]
        exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
               fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩
      exact hkill_D Cz Cy hDz hdyz.symm hdzw hdyw hu_sw hCy2 (hCz_hits_Cwout D hDz) hCwout_hits_Cy





/-! ## Section 1: `no_7comp_K3_of_n4_le_2` -/

set_option maxHeartbeats 1200000 in
/-- No 7-block `Ind3Free` family `C` with `¬ HasClique C 4` can be completely hit by a disjoint
clique `K` of 3 blocks when `n_4 ≤ 2`. -/
private lemma no_7comp_K3_of_n4_le_2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCfree : Ind3Free C) (hCno4 : ¬ HasClique C 4)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun b => 3 ≤ b.card)
    (hK3 : K.card = 3) (hKCdisj : Disjoint K C)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hKhit : ∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty) : False := by
  -- K has at least one 3-block k2 (since K.card = 3 and n_4 ≤ 2)
  have hex_k2 : ∃ k2 ∈ K, k2.card = 3 := by
    by_contra hall; push Not at hall
    have hsub : K ⊆ L.filter fun b => b.card = 4 := fun k hk => by
      have hge := (mem_filter.mp (hKL hk)).2; have hle := hb4 k (mem_filter.mp (hKL hk)).1
      have hne := hall k hk
      exact mem_filter.mpr ⟨(mem_filter.mp (hKL hk)).1, by omega⟩
    have := (card_le_card hsub).trans hn4; omega
  obtain ⟨k2, hk2K, hk2_3⟩ := hex_k2
  have hKe : (K.erase k2).card = 2 := by rw [card_erase_of_mem hk2K, hK3]
  obtain ⟨k0, k1, hk01, hKe_eq⟩ := card_eq_two.mp hKe
  have hk0e : k0 ∈ K.erase k2 := hKe_eq ▸ mem_insert_self k0 {k1}
  have hk1e : k1 ∈ K.erase k2 := hKe_eq ▸ mem_insert_of_mem (mem_singleton_self k1)
  have hk0K : k0 ∈ K := mem_of_mem_erase hk0e
  have hk1K : k1 ∈ K := mem_of_mem_erase hk1e
  have hk02 : k0 ≠ k2 := ne_of_mem_erase hk0e
  have hk12 : k1 ≠ k2 := ne_of_mem_erase hk1e
  have hk0L : k0 ∈ L := (mem_filter.mp (hKL hk0K)).1
  have hk1L : k1 ∈ L := (mem_filter.mp (hKL hk1K)).1
  have hk2L : k2 ∈ L := (mem_filter.mp (hKL hk2K)).1
  -- Helper: any vertex v has at most 3 blocks of C containing v (since C.filter (v ∈ ·) is a clique and ¬ HasClique C 4!)
  have hCv_le3 : ∀ v : Fin 13, (C.filter fun b => v ∈ b).card ≤ 3 := fun v => by
    by_contra h4; push Not at h4
    obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq h4
    exact hCno4 ⟨Q, fun b hb => (mem_filter.mp (hQsub hb)).1, hQ4, fun a ha b hb _ =>
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp (hQsub ha)).2, (mem_filter.mp (hQsub hb)).2⟩⟩⟩
  -- Helper: for any two distinct vertices u, w, at most 1 block of C contains both
  have hCpair_le1 : ∀ u w : Fin 13, u ≠ w → (C.filter fun b => u ∈ b ∧ w ∈ b).card ≤ 1 := fun u w huw =>
    card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have hsub : ({u, w} : Block13) ⊆ a ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
      have h2c : 2 ≤ (a ∩ b).card := by have := card_le_card hsub; rw [card_pair huw] at this; exact this
      have h1c := hlin a (mem_filter.mp (hCL (mem_filter.mp ha).1)).1 b (mem_filter.mp (hCL (mem_filter.mp hb).1)).1 hne
      omega
  -- Helper: any b ∈ C hits each of k0, k1, k2 in at most 1 vertex (since K is disjoint from C)
  have hK_ne_C : ∀ k ∈ K, ∀ b ∈ C, k ≠ b := fun k hk b hb h => disjoint_left.mp hKCdisj hk (h ▸ hb)
  -- Split into Star (∃ v0 ∈ k0 ∩ k1 ∩ k2) vs Triangle!
  obtain ⟨a, ha⟩ := hKint k0 hk0K k1 hk1K hk01
  have ha0 : a ∈ k0 := (mem_inter.mp ha).1; have ha1 : a ∈ k1 := (mem_inter.mp ha).2
  by_cases ha2 : a ∈ k2
  · -- CASE 1: STAR at v0 = a ∈ k0 ∩ k1 ∩ k2!
    have hrem2 : (k2.erase a).card = 2 := by rw [card_erase_of_mem ha2, hk2_3]
    obtain ⟨p, q, hpq, hkeq⟩ := card_eq_two.mp hrem2
    have hpm : p ∈ k2.erase a := hkeq ▸ mem_insert_self p {q}
    have hqm : q ∈ k2.erase a := hkeq ▸ mem_insert_of_mem (mem_singleton_self q)
    have hp2 : p ∈ k2 := mem_of_mem_erase hpm; have hpa : p ≠ a := ne_of_mem_erase hpm
    have hq2 : q ∈ k2 := mem_of_mem_erase hqm; have hqa : q ≠ a := ne_of_mem_erase hqm
    have hk2eq : k2 = {a, p, q} := (eq_of_subset_of_card_le
      (insert_subset ha2 (insert_subset hp2 (singleton_subset_iff.mpr hq2)))
      (by rw [card_insert_of_notMem (by simp [hpa.symm, hqa.symm]), card_pair hpq, hk2_3])).symm
    -- p, q ∉ k0 and p, q ∉ k1 (by hlin with k2!)
    have hp_n0 : p ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hp_n1 : p ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hq_n0 : q ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hq_n1 : q ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    -- Partition C into C0 (a ∈ b), Cp (p ∈ b), Cq (q ∈ b) (pairwise disjoint by hlin with k2!)
    let C0 := C.filter fun b => a ∈ b
    let Cp := C.filter fun b => p ∈ b
    let Cq := C.filter fun b => q ∈ b
    have hd0p : Disjoint C0 Cp := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, ha2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hd0q : Disjoint C0 Cq := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, ha2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hdpq : Disjoint Cp Cq := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hp2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hq2⟩)))
        rw [card_pair hpq] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hCeq : C0 ∪ (Cp ∪ Cq) = C := by
      ext b; simp only [C0, Cp, Cq, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hbC; obtain ⟨x, hx⟩ := hKhit k2 hk2K b hbC
        have hxk := (mem_inter.mp hx).1; have hxb := (mem_inter.mp hx).2
        rw [hk2eq] at hxk
        rcases mem_insert.mp hxk with rfl | h1
        · exact Or.inl ⟨hbC, hxb⟩
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨hbC, hxb⟩)
          · exact Or.inr (Or.inr ⟨hbC, (mem_singleton.mp h2) ▸ hxb⟩)
    have hsum7 : C0.card + Cp.card + Cq.card = 7 := by
      have hc := congrArg Finset.card hCeq
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd0p, hd0q⟩), card_union_of_disjoint hdpq, hC7] at hc
      omega
    have h0le3 : C0.card ≤ 3 := hCv_le3 a
    have hple3 : Cp.card ≤ 3 := hCv_le3 p
    have hqle3 : Cq.card ≤ 3 := hCv_le3 q
    -- Bound Cp.card <= k0.card - 1 and Cp.card <= k1.card - 1 (same for Cq)!
    have hCp_le : ∀ k ∈ ({k0, k1} : Finset Block13), Cp.card ≤ k.card - 1 ∧ Cq.card ≤ k.card - 1 := by
      intro k hk
      have hkK : k ∈ K := by rcases mem_insert.mp hk with rfl | h; exact hk0K; rw [mem_singleton.mp h]; exact hk1K
      have hak : a ∈ k := by rcases mem_insert.mp hk with rfl | h; exact ha0; rw [mem_singleton.mp h]; exact ha1
      have hpnk : p ∉ k := by rcases mem_insert.mp hk with rfl | h; exact hp_n0; rw [mem_singleton.mp h]; exact hp_n1
      have hqnk : q ∉ k := by rcases mem_insert.mp hk with rfl | h; exact hq_n0; rw [mem_singleton.mp h]; exact hq_n1
      constructor
      · have hsub : Cp ⊆ (k.erase a).biUnion fun x => C.filter fun b => p ∈ b ∧ x ∈ b := fun b hb => by
          have hbC := (mem_filter.mp hb).1; have hpb := (mem_filter.mp hb).2
          obtain ⟨x, hx⟩ := hKhit k hkK b hbC
          have hxa : x ≠ a := fun h => disjoint_left.mp hd0p (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx).2⟩) hb
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩, mem_filter.mpr ⟨hbC, hpb, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        have hterm : ∀ x ∈ k.erase a, (C.filter fun b => p ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
          hCpair_le1 p x (fun h => hpnk (h ▸ mem_of_mem_erase hx))
        exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hak, smul_eq_mul, mul_one])
      · have hsub : Cq ⊆ (k.erase a).biUnion fun x => C.filter fun b => q ∈ b ∧ x ∈ b := fun b hb => by
          have hbC := (mem_filter.mp hb).1; have hqb := (mem_filter.mp hb).2
          obtain ⟨x, hx⟩ := hKhit k hkK b hbC
          have hxa : x ≠ a := fun h => disjoint_left.mp hd0q (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx).2⟩) hb
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩, mem_filter.mpr ⟨hbC, hqb, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        have hterm : ∀ x ∈ k.erase a, (C.filter fun b => q ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
          hCpair_le1 q x (fun h => hqnk (h ▸ mem_of_mem_erase hx))
        exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hak, smul_eq_mul, mul_one])
    -- Since |Cp ∪ Cq| = 7 - |C0| >= 4 and ¬ HasClique C 4, ∃ bp ∈ Cp, bq ∈ Cq with Disjoint bp bq!
    have hex_disj_pq : ∃ bp ∈ Cp, ∃ bq ∈ Cq, Disjoint bp bq := by
      by_contra hall; push Not at hall
      have hge4 : 4 ≤ (Cp ∪ Cq).card := by rw [card_union_of_disjoint hdpq]; omega
      obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq hge4
      refine hCno4 ⟨Q, fun b hb => by rcases mem_union.mp (hQsub hb) with h | h <;> exact (mem_filter.mp h).1, hQ4, ?_⟩
      intro x hx y hy hxy
      rcases mem_union.mp (hQsub hx) with hx1 | hx2 <;> rcases mem_union.mp (hQsub hy) with hy1 | hy2
      · exact ⟨p, mem_inter.mpr ⟨(mem_filter.mp hx1).2, (mem_filter.mp hy1).2⟩⟩
      · by_contra hnd; exact hall x hx1 y hy2 (disjoint_left.mpr fun z h1 h2 => hnd ⟨z, mem_inter.mpr ⟨h1, h2⟩⟩)
      · by_contra hnd; exact hall y hy1 x hx2 (disjoint_left.mpr fun z h1 h2 => hnd ⟨z, mem_inter.mpr ⟨h2, h1⟩⟩)
      · exact ⟨q, mem_inter.mpr ⟨(mem_filter.mp hx2).2, (mem_filter.mp hy2).2⟩⟩
    obtain ⟨bp, hbp, bq, hbq, hdpqb⟩ := hex_disj_pq
    have hbpC := (mem_filter.mp hbp).1; have hbqC := (mem_filter.mp hbq).1
    -- Every b0 ∈ C0 is disjoint from (k0 ∪ k1 ∪ k2) \ {a}, AND must hit (bp ∪ bq) \ (k0 ∪ k1 ∪ k2) (else {b0, bp, bq} is ind3!)!
    let UK : Block13 := k0 ∪ (k1 ∪ k2)
    have hb0_disj_UK : ∀ b0 ∈ C0, ∀ x ∈ b0, x ∈ UK → x = a := fun b0 hb0 x hxb hxU => by
      by_contra hxa
      have hb0C := (mem_filter.mp hb0).1; have hab0 := (mem_filter.mp hb0).2
      have hmem : ∃ k ∈ L, x ∈ k ∧ a ∈ k ∧ b0 ≠ k := by
        rcases mem_union.mp hxU with h0 | h12
        · exact ⟨k0, hk0L, h0, ha0, (hK_ne_C k0 hk0K b0 hb0C).symm⟩
        · rcases mem_union.mp h12 with h1 | h2
          · exact ⟨k1, hk1L, h1, ha1, (hK_ne_C k1 hk1K b0 hb0C).symm⟩
          · exact ⟨k2, hk2L, h2, ha2, (hK_ne_C k2 hk2K b0 hb0C).symm⟩
      obtain ⟨k, hkL, hxk, hak, hne⟩ := hmem
      have h2c : 2 ≤ (b0 ∩ k).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, hxk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hab0, hak⟩)))
        rw [card_pair hxa] at this; exact this
      have := hlin b0 (mem_filter.mp (hCL hb0C)).1 k hkL hne; omega
    -- Every b ∈ Cp ∪ Cq has at least 3 vertices in UK (1 in k0\{a}, 1 in k1\{a}, 1 in {p, q} ⊆ k2\{a}), so |(b \ UK)| <= b.card - 3!
    have h_sdiff_UK : ∀ b ∈ C, b ∉ C0 → (b \ UK).card ≤ b.card - 3 := fun b hbC hbn0 => by
      have hab : a ∉ b := fun h => hbn0 (mem_filter.mpr ⟨hbC, h⟩)
      obtain ⟨x0, hx0⟩ := hKhit k0 hk0K b hbC
      obtain ⟨x1, hx1⟩ := hKhit k1 hk1K b hbC
      obtain ⟨x2, hx2⟩ := hKhit k2 hk2K b hbC
      have hx0a : x0 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx0).2)
      have hx1a : x1 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx1).2)
      have hx2a : x2 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx2).2)
      -- x0, x1, x2 are distinct (since k0 ∩ k1 = {a}, k0 ∩ k2 = {a}, k1 ∩ k2 = {a}!)
      have hx01 : x0 ≠ x1 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
          rw [card_pair hx0a] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      have hx02 : x0 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha2⟩)))
          rw [card_pair hx0a] at this; exact this
        have := hlin k0 hk0L k2 hk2L hk02; omega
      have hx12 : x1 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k1 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha1, ha2⟩)))
          rw [card_pair hx1a] at this; exact this
        have := hlin k1 hk1L k2 hk2L hk12; omega
      have hsub3 : ({x0, x1, x2} : Block13) ⊆ b ∩ UK :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).2, mem_union_left _ (mem_inter.mp hx0).1⟩)
          (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).2, mem_union_right _ (mem_union_left _ (mem_inter.mp hx1).1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).2, mem_union_right _ (mem_union_right _ (mem_inter.mp hx2).1)⟩)))
      have h3c : 3 ≤ (b ∩ UK).card := by
        have := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at this; exact this
      have := card_sdiff_add_card_inter b UK; omega
    -- Every b0 ∈ C0 must contain some x ∈ (bp \ UK) ∪ (bq \ UK), and each such x lies in <= 1 block of C0!
    have hC0_le_out : C0.card ≤ (bp \ UK).card + (bq \ UK).card := by
      have hsub : C0 ⊆ ((bp \ UK) ∪ (bq \ UK)).biUnion fun x => C.filter fun b => a ∈ b ∧ x ∈ b := fun b0 hb0 => by
        have hb0C := (mem_filter.mp hb0).1; have hab0 := (mem_filter.mp hb0).2
        have hb0np : b0 ≠ bp := fun h => disjoint_left.mp hd0p hb0 (h ▸ hbp)
        have hb0nq : b0 ≠ bq := fun h => disjoint_left.mp hd0q hb0 (h ▸ hbq)
        have hbpnq : bp ≠ bq := fun h => disjoint_left.mp hdpq hbp (h ▸ hbq)
        have hhit : (b0 ∩ bp).Nonempty ∨ (b0 ∩ bq).Nonempty := by
          by_contra hno; rw [not_or] at hno
          exact hCfree b0 hb0C bp hbpC bq hbqC hb0np hb0nq hbpnq
            (disjoint_left.mpr fun x h1 h2 => hno.1 ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
            (disjoint_left.mpr fun x h1 h2 => hno.2 ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩) hdpqb
        rcases hhit with ⟨x, hx⟩ | ⟨x, hx⟩
        · have hxU : x ∉ UK := fun hu => disjoint_left.mp hd0p
            (mem_filter.mpr ⟨hbpC, hb0_disj_UK b0 hb0 x (mem_inter.mp hx).1 hu ▸ (mem_inter.mp hx).2⟩) hbp
          exact mem_biUnion.mpr ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxU⟩),
            mem_filter.mpr ⟨hb0C, hab0, (mem_inter.mp hx).1⟩⟩
        · have hxU : x ∉ UK := fun hu => disjoint_left.mp hd0q
            (mem_filter.mpr ⟨hbqC, hb0_disj_UK b0 hb0 x (mem_inter.mp hx).1 hu ▸ (mem_inter.mp hx).2⟩) hbq
          exact mem_biUnion.mpr ⟨x, mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxU⟩),
            mem_filter.mpr ⟨hb0C, hab0, (mem_inter.mp hx).1⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (bp \ UK) ∪ (bq \ UK), (C.filter fun b => a ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
        hCpair_le1 a x (fun h => by
          rcases mem_union.mp hx with h1 | h2 <;>
            exact (mem_sdiff.mp (by assumption)).2 (h ▸ mem_union_left _ ha0))
      exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul, mul_one]; exact card_union_le _ _)
    -- Count total 4-blocks among {k0, k1, bp, bq} (ALL 4 are distinct!):
    have hbp_n0 : bp ∉ C0 := fun h => disjoint_left.mp hd0p h hbp
    have hbq_n0 : bq ∉ C0 := fun h => disjoint_left.mp hd0q h hbq
    have hbp_out := h_sdiff_UK bp hbpC hbp_n0
    have hbq_out := h_sdiff_UK bq hbqC hbq_n0
    have h4count : (if k0.card = 4 then 1 else 0) + (if k1.card = 4 then 1 else 0) +
        (if bp.card = 4 then 1 else 0) + (if bq.card = 4 then 1 else 0) ≤ 2 := by
      have hbp_ne_q : bp ≠ bq := fun h => disjoint_left.mp hdpq hbp (h ▸ hbq)
      let Q4 : Finset Block13 := ({k0, k1, bp, bq} : Finset Block13).filter fun b => b.card = 4
      have hQ4sub : Q4 ⊆ L.filter fun b => b.card = 4 := fun b hb => by
        have hbm := (mem_filter.mp hb).1; have hb4' := (mem_filter.mp hb).2
        refine mem_filter.mpr ⟨?_, hb4'⟩
        rcases mem_insert.mp hbm with rfl | h1
        · exact hk0L
        · rcases mem_insert.mp h1 with rfl | h2
          · exact hk1L
          · rcases mem_insert.mp h2 with rfl | h3
            · exact (mem_filter.mp (hCL hbpC)).1
            · rw [mem_singleton.mp h3]; exact (mem_filter.mp (hCL hbqC)).1
      have hQ4le : Q4.card ≤ 2 := (card_le_card hQ4sub).trans hn4
      have hcard_eq : Q4.card = (if k0.card = 4 then 1 else 0) + (if k1.card = 4 then 1 else 0) +
          (if bp.card = 4 then 1 else 0) + (if bq.card = 4 then 1 else 0) := by
        dsimp only [Q4]; rw [card_filter]
        rw [sum_insert (by simp [hk01, hK_ne_C k0 hk0K bp hbpC, hK_ne_C k0 hk0K bq hbqC]),
            sum_insert (by simp [hK_ne_C k1 hk1K bp hbpC, hK_ne_C k1 hk1K bq hbqC]),
            sum_pair hbp_ne_q]; omega
      omega
    have hk0_ge := (mem_filter.mp (hKL hk0K)).2; have hk0_le := hb4 k0 hk0L
    have hk1_ge := (mem_filter.mp (hKL hk1K)).2; have hk1_le := hb4 k1 hk1L
    have hbp_ge := (mem_filter.mp (hCL hbpC)).2; have hbp_le := hb4 bp (mem_filter.mp (hCL hbpC)).1
    have hbq_ge := (mem_filter.mp (hCL hbqC)).2; have hbq_le := hb4 bq (mem_filter.mp (hCL hbqC)).1
    have hCp0 := hCp_le k0 (mem_insert_self _ _)
    have hCp1 := hCp_le k1 (mem_insert_of_mem (mem_singleton_self _))
    split_ifs at h4count <;> omega
  · -- CASE 2: TRIANGLE! k0 ∩ k1 = {a}, k1 ∩ k2 = {b}, k2 ∩ k0 = {c}, a, b, c distinct, k2 = {b, c, z2}!
    obtain ⟨b, hb⟩ := hKint k1 hk1K k2 hk2K hk12
    obtain ⟨c, hc⟩ := hKint k2 hk2K k0 hk0K hk02.symm
    have hb1 : b ∈ k1 := (mem_inter.mp hb).1; have hb2 : b ∈ k2 := (mem_inter.mp hb).2
    have hc2 : c ∈ k2 := (mem_inter.mp hc).1; have hc0 : c ∈ k0 := (mem_inter.mp hc).2
    have hab : a ≠ b := fun h => ha2 (h ▸ hb2)
    have hac : a ≠ c := fun h => ha2 (h ▸ hc2)
    have hbc : b ≠ c := fun h => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hc0, hb1⟩)))
        rw [card_pair hab] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    have hrem2 : ((k2.erase b).erase c).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, hc2⟩), card_erase_of_mem hb2, hk2_3]
    obtain ⟨z2, hz2eq⟩ := card_eq_one.mp hrem2
    have hz2m : z2 ∈ (k2.erase b).erase c := hz2eq ▸ mem_singleton_self z2
    have hz2_2 : z2 ∈ k2 := mem_of_mem_erase (mem_of_mem_erase hz2m)
    have hz2c : z2 ≠ c := ne_of_mem_erase hz2m
    have hz2b : z2 ≠ b := ne_of_mem_erase (mem_of_mem_erase hz2m)
    have hz2a : z2 ≠ a := fun h => ha2 (h ▸ hz2_2)
    have hk2eq : k2 = {b, c, z2} := (eq_of_subset_of_card_le
      (insert_subset hb2 (insert_subset hc2 (singleton_subset_iff.mpr hz2_2)))
      (by rw [card_insert_of_notMem (by simp [hbc, hz2b.symm]), card_pair hz2c.symm, hk2_3])).symm
    -- b ∉ k0, c ∉ k1, z2 ∉ k0, z2 ∉ k1
    have hb_n0 : b ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hb2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hc_n1 : c ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hb1, hb2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hz2_n0 : z2 ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hz2_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0, hc2⟩)))
        rw [card_pair hz2c] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hz2_n1 : z2 ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hz2_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1, hb2⟩)))
        rw [card_pair hz2b] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    -- Partition C by intersection with k2 = {b, c, z2}: Cb (b ∈ B), Cc (c ∈ B), Cz (z2 ∈ B)!
    let Cb := C.filter fun B => b ∈ B
    let Cc := C.filter fun B => c ∈ B
    let Cz := C.filter fun B => z2 ∈ B
    have hdbc : Disjoint Cb Cc := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hb2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hdbz : Disjoint Cb Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hb2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hz2_2⟩)))
        rw [card_pair hz2b.symm] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hdcz : Disjoint Cc Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hc2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hz2_2⟩)))
        rw [card_pair hz2c.symm] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hCeq : Cb ∪ (Cc ∪ Cz) = C := by
      ext B; simp only [Cb, Cc, Cz, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hBC; obtain ⟨x, hx⟩ := hKhit k2 hk2K B hBC
        have hxk := (mem_inter.mp hx).1; have hxB := (mem_inter.mp hx).2
        rw [hk2eq] at hxk
        rcases mem_insert.mp hxk with rfl | h1
        · exact Or.inl ⟨hBC, hxB⟩
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨hBC, hxB⟩)
          · exact Or.inr (Or.inr ⟨hBC, (mem_singleton.mp h2) ▸ hxB⟩)
    have hsum7 : Cb.card + Cc.card + Cz.card = 7 := by
      have hc := congrArg Finset.card hCeq
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdbc, hdbz⟩), card_union_of_disjoint hdcz, hC7] at hc
      omega
    -- Bound Cb.card <= k0.card - 2 (hits k0 \ {a, c}!) and Cc.card <= k1.card - 2 (hits k1 \ {a, b}!)
    have hCb_le : Cb.card ≤ k0.card - 2 := by
      have hsub : Cb ⊆ ((k0.erase a).erase c).biUnion fun x => C.filter fun B => b ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hbB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (B ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbB, hb1⟩)))
            rw [card_pair hab] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hK_ne_C k1 hk1K B hBC).symm; omega
        have hxc : x ≠ c := fun h => disjoint_left.mp hdbc hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxc, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hbB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (k0.erase a).erase c, (C.filter fun B => b ∈ B ∧ x ∈ B).card ≤ 1 := fun x hx =>
        hCpair_le1 b x (fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))
      exact (sum_le_sum hterm).trans (by
        rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc0⟩), card_erase_of_mem ha0, smul_eq_mul, mul_one]; omega)
    have hCc_le : Cc.card ≤ k1.card - 2 := by
      have hsub : Cc ⊆ ((k1.erase a).erase b).biUnion fun x => C.filter fun B => c ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hcB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (B ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcB, hc0⟩)))
            rw [card_pair hac] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hK_ne_C k0 hk0K B hBC).symm; omega
        have hxb : x ≠ b := fun h => disjoint_left.mp hdbc (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hcB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (k1.erase a).erase b, (C.filter fun B => c ∈ B ∧ x ∈ B).card ≤ 1 := fun x hx =>
        hCpair_le1 c x (fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))
      exact (sum_le_sum hterm).trans (by
        rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb1⟩), card_erase_of_mem ha1, smul_eq_mul, mul_one]; omega)
    have hCz_le : Cz.card ≤ 3 := hCv_le3 z2
    have hk0_le := hb4 k0 hk0L; have hk1_le := hb4 k1 hk1L
    -- FORCES tri-443: k0.card = 4, k1.card = 4, Cb.card = 2, Cc.card = 2, Cz.card = 3, AND ALL blocks of C are 3-blocks!
    have hk0_4 : k0.card = 4 := by omega
    have hk1_4 : k1.card = 4 := by omega
    have hCb2 : Cb.card = 2 := by omega
    have hCc2 : Cc.card = 2 := by omega
    have hCz3 : Cz.card = 3 := by omega
    have hC_card3 : ∀ B ∈ C, B.card = 3 := fun B hBC => by
      have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
      by_contra hne3
      have hB4 : B.card = 4 := by omega
      have hsub : ({k0, k1, B} : Finset Block13) ⊆ L.filter fun x => x.card = 4 :=
        insert_subset (mem_filter.mpr ⟨hk0L, hk0_4⟩)
          (insert_subset (mem_filter.mpr ⟨hk1L, hk1_4⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (hCL hBC)).1, hB4⟩)))
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hk01, hK_ne_C k0 hk0K B hBC]),
          card_pair (hK_ne_C k1 hk1K B hBC)] at h3
      omega
    -- Name the 2 vertices of k0 \ {a, c} = {u1, u2} and k1 \ {a, b} = {v1, v2}
    have h0rem : ((k0.erase a).erase c).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc0⟩), card_erase_of_mem ha0, hk0_4]
    have h1rem : ((k1.erase a).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb1⟩), card_erase_of_mem ha1, hk1_4]
    obtain ⟨u1, u2, hu12, hu_eq⟩ := card_eq_two.mp h0rem
    obtain ⟨v1, v2, hv12, hv_eq⟩ := card_eq_two.mp h1rem
    -- Cz splits into Cza (a ∈ B, card <= 1) and Czout (a ∉ B, card >= 2)!
    let Cza := Cz.filter fun B => a ∈ B
    let Czout := Cz.filter fun B => a ∉ B
    have hCza_le1 : Cza.card ≤ 1 := by
      have hsub : Cza ⊆ C.filter fun B => z2 ∈ B ∧ a ∈ B := fun B hB =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp (mem_filter.mp hB).1).2, (mem_filter.mp hB).2⟩
      exact (card_le_card hsub).trans (hCpair_le1 z2 a hz2a)
    have hCz_sum : Cza.card + Czout.card = 3 := by
      have hd : Disjoint Cza Czout := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Cza ∪ Czout = Cz := by ext B; simp only [Cza, Czout, mem_union, mem_filter]; by_cases h : a ∈ B <;> simp [h]
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hCz3] at hc; exact hc
    -- Also Czout.card <= 2 (each hits {u1, u2} at a distinct point!) -> Czout.card = 2, Cza.card = 1!
    have hCzout_hit : ∀ B ∈ Czout, ∃ u ∈ (k0.erase a).erase c, ∃ v ∈ (k1.erase a).erase b, B = {z2, u, v} := by
      intro B hB
      have hBz := (mem_filter.mp hB).1; have haB := (mem_filter.mp hB).2
      have hBC := (mem_filter.mp hBz).1; have hzB := (mem_filter.mp hBz).2
      obtain ⟨u, hu⟩ := hKhit k0 hk0K B hBC
      obtain ⟨v, hv⟩ := hKhit k1 hk1K B hBC
      have hua : u ≠ a := fun h => haB (h ▸ (mem_inter.mp hu).2)
      have huc : u ≠ c := fun h => disjoint_left.mp hdcz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩) hBz
      have hva : v ≠ a := fun h => haB (h ▸ (mem_inter.mp hv).2)
      have hvb : v ≠ b := fun h => disjoint_left.mp hdbz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hv).2⟩) hBz
      have hum : u ∈ (k0.erase a).erase c := mem_erase.mpr ⟨huc, mem_erase.mpr ⟨hua, (mem_inter.mp hu).1⟩⟩
      have hvm : v ∈ (k1.erase a).erase b := mem_erase.mpr ⟨hvb, mem_erase.mpr ⟨hva, (mem_inter.mp hv).1⟩⟩
      have hzu : z2 ≠ u := fun h => hz2_n0 (h ▸ (mem_inter.mp hu).1)
      have hzv : z2 ≠ v := fun h => hz2_n1 (h ▸ (mem_inter.mp hv).1)
      have huv : u ≠ v := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu).1, h ▸ (mem_inter.mp hv).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
          rw [card_pair hua] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      have hBeq : B = {z2, u, v} := (eq_of_subset_of_card_le
        (insert_subset hzB (insert_subset (mem_inter.mp hu).2 (singleton_subset_iff.mpr (mem_inter.mp hv).2)))
        (by rw [card_insert_of_notMem (by simp [hzu, hzv]), card_pair huv, hC_card3 B hBC])).symm
      exact ⟨u, hum, v, hvm, hBeq⟩
    have hCzout_le2 : Czout.card ≤ 2 := by
      have hsub : Czout ⊆ ((k0.erase a).erase c).biUnion fun u => C.filter fun B => z2 ∈ B ∧ u ∈ B := fun B hB => by
        obtain ⟨u, hum, _, _, hBeq⟩ := hCzout_hit B hB
        exact mem_biUnion.mpr ⟨u, hum, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1,
          (mem_filter.mp (mem_filter.mp hB).1).2, hBeq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ u ∈ (k0.erase a).erase c, (C.filter fun B => z2 ∈ B ∧ u ∈ B).card ≤ 1 := fun u hu =>
        hCpair_le1 z2 u (fun h => hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hu)))
      exact (sum_le_sum hterm).trans (by rw [sum_const, h0rem, smul_eq_mul, mul_one])
    have hCzout2 : Czout.card = 2 := by omega
    have hCza1 : Cza.card = 1 := by omega
    -- Extract the 2 blocks of Czout (B1, B2), 1 block of Cza (Ba), 2 of Cb (Db1, Db2), 2 of Cc (Dc1, Dc2)!
    obtain ⟨B1, B2, hB12, hCzout_eq⟩ := card_eq_two.mp hCzout2
    obtain ⟨Ba, hCza_eq⟩ := card_eq_one.mp hCza1
    have hB1m : B1 ∈ Czout := hCzout_eq ▸ mem_insert_self B1 {B2}
    have hB2m : B2 ∈ Czout := hCzout_eq ▸ mem_insert_of_mem (mem_singleton_self B2)
    have hBam : Ba ∈ Cza := hCza_eq ▸ mem_singleton_self Ba
    obtain ⟨ub1, hub1m, vb1, hvb1m, hB1eq⟩ := hCzout_hit B1 hB1m
    obtain ⟨ub2, hub2m, vb2, hvb2m, hB2eq⟩ := hCzout_hit B2 hB2m
    have hB1C := (mem_filter.mp (mem_filter.mp hB1m).1).1
    have hB2C := (mem_filter.mp (mem_filter.mp hB2m).1).1
    have hBaC := (mem_filter.mp (mem_filter.mp hBam).1).1
    have hzBa : z2 ∈ Ba := (mem_filter.mp (mem_filter.mp hBam).1).2
    have haBa : a ∈ Ba := (mem_filter.mp hBam).2
    -- ub1 ≠ ub2 and vb1 ≠ vb2 (since z2 ∈ B1 ∩ B2)!
    have hub12 : ub1 ≠ ub2 := fun h => by
      have hzu : z2 ≠ ub1 := fun h' => hz2_n0 (h' ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
      have h2c : 2 ≤ (B1 ∩ B2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hB1eq ▸ mem_insert_self _ _, hB2eq ▸ mem_insert_self _ _⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hB1eq ▸ mem_insert_of_mem (mem_insert_self _ _),
            h ▸ hB2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)))
        rw [card_pair hzu] at this; exact this
      have := hlin B1 (mem_filter.mp (hCL hB1C)).1 B2 (mem_filter.mp (hCL hB2C)).1 hB12; omega
    have hvb12 : vb1 ≠ vb2 := fun h => by
      have hzv : z2 ≠ vb1 := fun h' => hz2_n1 (h' ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
      have h2c : 2 ≤ (B1 ∩ B2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hB1eq ▸ mem_insert_self _ _, hB2eq ▸ mem_insert_self _ _⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hB1eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            h ▸ hB2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
        rw [card_pair hzv] at this; exact this
      have := hlin B1 (mem_filter.mp (hCL hB1C)).1 B2 (mem_filter.mp (hCL hB2C)).1 hB12; omega
    -- So (k0.erase a).erase c = {ub1, ub2} and (k1.erase a).erase b = {vb1, vb2}!
    have hk0r_eq : (k0.erase a).erase c = {ub1, ub2} := (eq_of_subset_of_card_le
      (insert_subset hub1m (singleton_subset_iff.mpr hub2m)) (by rw [card_pair hub12, h0rem])).symm
    have hk1r_eq : (k1.erase a).erase b = {vb1, vb2} := (eq_of_subset_of_card_le
      (insert_subset hvb1m (singleton_subset_iff.mpr hvb2m)) (by rw [card_pair hvb12, h1rem])).symm
    -- Each of ub1, ub2 lies in a unique block of Cb (Db1, Db2); each of vb1, vb2 lies in a unique block of Cc (Dc1, Dc2)!
    have hex_Cb : ∀ u ∈ (k0.erase a).erase c, ∃ D ∈ Cb, u ∈ D := by
      intro u hu; by_contra hno; push Not at hno
      have hsub : Cb ⊆ (((k0.erase a).erase c).erase u).biUnion fun x => C.filter fun D => b ∈ D ∧ x ∈ D := fun D hD => by
        have hDC := (mem_filter.mp hD).1; have hbD := (mem_filter.mp hD).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K D hDC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (D ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbD, hb1⟩)))
            rw [card_pair hab] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k1 hk1L (hK_ne_C k1 hk1K D hDC).symm; omega
        have hxc : x ≠ c := fun h => disjoint_left.mp hdbc hD (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx).2⟩)
        have hxu : x ≠ u := fun h => hno D hD (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxc, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hDC, hbD, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 b x (fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hu, h0rem, smul_eq_mul, mul_one])))
      omega
    have hex_Cc : ∀ v ∈ (k1.erase a).erase b, ∃ D ∈ Cc, v ∈ D := by
      intro v hv; by_contra hno; push Not at hno
      have hsub : Cc ⊆ (((k1.erase a).erase b).erase v).biUnion fun x => C.filter fun D => c ∈ D ∧ x ∈ D := fun D hD => by
        have hDC := (mem_filter.mp hD).1; have hcD := (mem_filter.mp hD).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K D hDC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (D ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcD, hc0⟩)))
            rw [card_pair hac] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k0 hk0L (hK_ne_C k0 hk0K D hDC).symm; omega
        have hxb : x ≠ b := fun h => disjoint_left.mp hdbc (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx).2⟩) hD
        have hxv : x ≠ v := fun h => hno D hD (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hDC, hcD, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 c x (fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hv, h1rem, smul_eq_mul, mul_one])))
      omega
    obtain ⟨Db1, hDb1, hub1_Db1⟩ := hex_Cb ub1 hub1m
    obtain ⟨Db2, hDb2, hub2_Db2⟩ := hex_Cb ub2 hub2m
    obtain ⟨Dc1, hDc1, hvb1_Dc1⟩ := hex_Cc vb1 hvb1m
    obtain ⟨Dc2, hDc2, hvb2_Dc2⟩ := hex_Cc vb2 hvb2m
    have hDb1C := (mem_filter.mp hDb1).1; have hDb2C := (mem_filter.mp hDb2).1
    have hDc1C := (mem_filter.mp hDc1).1; have hDc2C := (mem_filter.mp hDc2).1
    -- For i ∈ {1, 2}: Db_i hits Dc_i? NO! Wait: if Db_i hits Dc_i, then {Db_i, Dc_i, B_i, Ba} might be K4 (or ind3 with Ba)!
    -- Look at Ba = {a, z2, w}: w ∉ k0 ∪ k1 ∪ k2!
    -- For i = 1: {B1, Db1, Dc1} is NOT K4 yet; wait: B1 hits Db1 (at ub1) and B1 hits Dc1 (at vb1)!
    --   And Ba hits B1 (at z2)!
    --   Can Ba hit Db1 AND Dc1?
    --   Wait: Db1 has card 3 = {b, ub1, y1}, Dc1 has card 3 = {c, vb1, w1}.
    --   Since a ∉ Db1, z2 ∉ Db1: Ba hits Db1 iff w ∈ Db1!
    --   Since a ∉ Dc1, z2 ∉ Dc1: Ba hits Dc1 iff w ∈ Dc1!
    --   If w ∈ Db1 AND w ∈ Dc1: then Db1 ∩ Dc1 = {w}, Ba ∩ Db1 = {w}, Ba ∩ Dc1 = {w}, Ba ∩ B1 = {z2}, B1 ∩ Db1 = {ub1}, B1 ∩ Dc1 = {vb1}
    --     => {Ba, B1, Db1, Dc1} IS A K_4 IN C, CONTRADICTING hCno4!!
    --   Same for i = 2: CANNOT have w ∈ Db2 AND w ∈ Dc2!
    --   AND look at {Ba, Db1, Dc2} (wait: Db1 and Dc2 might be disjoint, then if w ∉ Db1 and w ∉ Dc2 -> {Ba, Db1, Dc2} is IND3!)!
    --   WAIT: Can Db1 hit Dc2?! Db1 = {b, ub1, y1}, Dc2 = {c, vb2, w2}; since b ≠ c, ub1 ∉ k1, vb2 ∉ k0,
    --     Db1 hits Dc2 ONLY IF y1 = w2!
    --   Actually check the 2×2 matrix of (w ∈ Db1, w ∈ Db2, w ∈ Dc1, w ∈ Dc2)!!
    --   Since {b, w} can lie in AT MOST ONE block of Cb: w lies in AT MOST ONE of Db1, Db2!
    --   Since {c, w} can lie in AT MOST ONE block of Cc: w lies in AT MOST ONE of Dc1, Dc2!
    --   Let's check:
    --     If w ∉ Db1 AND w ∉ Dc1: then Ba is disjoint from Db1 AND disjoint from Dc1!
    --       If Db1 is disjoint from Dc1 -> {Ba, Db1, Dc1} is IND3! Contradicts hCfree!
    --       So Db1 hits Dc1 (at y1 = w1)!
    --   Wait: THAT'S EVEN SIMPLER!!
    --   For ANY Db ∈ Cb and Dc ∈ Cc:
    --     - If Ba hits BOTH Db and Dc: they MUST share w (since a, z2 ∉ Db ∪ Dc), so Db hits Dc at w!
    --       If (Db, Dc) = (Db1, Dc1), then {Ba, B1, Db1, Dc1} is a K_4!
    --       If (Db, Dc) = (Db2, Dc2), then {Ba, B2, Db2, Dc2} is a K_4!
    --     - If Ba is disjoint from BOTH Db and Dc: by hCfree on {Ba, Db, Dc}, Db MUST hit Dc!
    --   Now w lies in AT MOST ONE of {Db1, Db2} AND AT MOST ONE of {Dc1, Dc2}!
    --   Wait: let y1 be the 3rd vertex of Db1, y2 of Db2, w1 of Dc1, w2 of Dc2!
    --   By hlin at b: y1 ≠ y2! By hlin at c: w1 ≠ w2!
    --   So among (Db1, Dc1), (Db1, Dc2), (Db2, Dc1), (Db2, Dc2):
    --     At most TWO pairs can share their 3rd vertex (y_i = w_j is a matching of size <= 2)!
    --     Even stronger: if w ∉ Db1 ∧ w ∉ Db2, then w ∉ Dc1 or w ∉ Dc2, say w ∉ Dc1 -> Ba disj from Db1, Db2, Dc1 -> BOTH Db1 and Db2 must hit Dc1 -> y1 = w1 = y2, contradicting y1 ≠ y2!!
    --     If w ∈ Db1 (so w ∉ Db2): then w ∉ Dc1 (else {Ba, B1, Db1, Dc1} = K_4!)!
    --       Can w ∈ Dc2? Wait: if w ∈ Db1 AND w ∈ Dc2, then w ∉ Db2 AND w ∉ Dc1 -> Ba disj from Db2 and Dc1 -> Db2 hits Dc1 (y2 = w1).
    --       Wait: what about {B1, Db2, Dc2}? B1 = {z2, ub1, vb1}, Db2 = {b, ub2, y2}, Dc2 = {c, vb2, w}!
    --       ARE B1, Db2, Dc2 PAIRWISE DISJOINT?!
    --         B1 ∩ Db2: z2 ∉ Db2, ub1 ≠ ub2 (and ub1 ∈ k0 ⇒ ub1 ∉ Db2 since Db2 ∩ k0 = {ub2}!), vb1 ∈ k1 \ {a, b} ⇒ vb1 ∉ Db2 (since Db2 ∩ k1 = {b}!) -> DISJOINT!
    --         B1 ∩ Dc2: z2 ∉ Dc2, vb1 ≠ vb2 ⇒ vb1 ∉ Dc2, ub1 ∈ k0 \ {a, c} ⇒ ub1 ∉ Dc2 (since Dc2 ∩ k0 = {c}!) -> DISJOINT!
    --         Wait: Db2 ∩ Dc2: y2 = w1 ≠ w (since w ∈ Dc2 and w ∉ Dc1, so w2 = w ≠ w1 = y2!) -> DISJOINT!!
    --       SO {B1, Db2, Dc2} IS AN INDEPENDENT TRIPLE, CONTRADICTING hCfree!!
    --     AND symmetric if w ∈ Db2 (replace 1 <-> 2)!
    --   WHOA!! CHECK THAT LAST STEP FOR w ∉ Dc2 TOO:
    --     If w ∈ Db1 AND w ∉ Dc1 AND w ∉ Dc2: then Ba is disjoint from Db2, Dc1, Dc2 -> Db2 must hit BOTH Dc1 and Dc2 -> y2 = w1 AND y2 = w2, contradicting w1 ≠ w2!!
    -- OH!! THAT COVERS EVERY CASE IN 20 LINES!!
    have hBa_rem : ((Ba.erase a).erase z2).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hz2a, hzBa⟩), card_erase_of_mem haBa, hC_card3 Ba hBaC]
    obtain ⟨w, hweq⟩ := card_eq_one.mp hBa_rem
    have hwm : w ∈ (Ba.erase a).erase z2 := hweq ▸ mem_singleton_self w
    have hwBa : w ∈ Ba := mem_of_mem_erase (mem_of_mem_erase hwm)
    have hwz : w ≠ z2 := ne_of_mem_erase hwm
    have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hwm)
    have hBaeq : Ba = {a, z2, w} := (eq_of_subset_of_card_le
      (insert_subset haBa (insert_subset hzBa (singleton_subset_iff.mpr hwBa)))
      (by rw [card_insert_of_notMem (by simp [hz2a.symm, hwa.symm]), card_pair hwz.symm, hC_card3 Ba hBaC])).symm
    -- Helper: a, z2 ∉ D for any D ∈ Cb ∪ Cc, so (Ba ∩ D).Nonempty ↔ w ∈ D!
    have hBa_hit_iff : ∀ D ∈ Cb ∪ Cc, (Ba ∩ D).Nonempty ↔ w ∈ D := fun D hD => by
      have hDC : D ∈ C := by rcases mem_union.mp hD with h | h <;> exact (mem_filter.mp h).1
      have hzD : z2 ∉ D := fun hz => by
        rcases mem_union.mp hD with h1 | h2
        · exact disjoint_left.mp hdbz h1 (mem_filter.mpr ⟨hDC, hz⟩)
        · exact disjoint_left.mp hdcz h2 (mem_filter.mpr ⟨hDC, hz⟩)
      have haD : a ∉ D := fun ha' => by
        rcases mem_union.mp hD with h1 | h2
        · have h2c : 2 ≤ (D ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨ha', ha1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, hb1⟩)))
            rw [card_pair hab] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k1 hk1L (hK_ne_C k1 hk1K D hDC).symm; omega
        · have h2c : 2 ≤ (D ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨ha', ha0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hc0⟩)))
            rw [card_pair hac] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k0 hk0L (hK_ne_C k0 hk0K D hDC).symm; omega
      constructor
      · rintro ⟨x, hx⟩
        have hxBa := (mem_inter.mp hx).1; have hxD := (mem_inter.mp hx).2
        rw [hBaeq] at hxBa
        rcases mem_insert.mp hxBa with rfl | h1
        · exact absurd hxD haD
        · rcases mem_insert.mp h1 with rfl | h2
          · exact absurd hxD hzD
          · exact (mem_singleton.mp h2) ▸ hxD
      · intro hwD; exact ⟨w, mem_inter.mpr ⟨hwBa, hwD⟩⟩
    -- Helper: Db1 ≠ Db2 and Dc1 ≠ Dc2, and w cannot lie in both Db1, Db2 (nor both Dc1, Dc2)!
    have hDb12 : Db1 ≠ Db2 := fun h => by
      have h2c : 2 ≤ (Db1 ∩ k0).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hub1_Db1, mem_of_mem_erase (mem_of_mem_erase hub1m)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hub2_Db2, mem_of_mem_erase (mem_of_mem_erase hub2m)⟩)))
        rw [card_pair hub12] at this; exact this
      have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 k0 hk0L (hK_ne_C k0 hk0K Db1 hDb1C).symm; omega
    have hDc12 : Dc1 ≠ Dc2 := fun h => by
      have h2c : 2 ≤ (Dc1 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hvb1_Dc1, mem_of_mem_erase (mem_of_mem_erase hvb1m)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hvb2_Dc2, mem_of_mem_erase (mem_of_mem_erase hvb2m)⟩)))
        rw [card_pair hvb12] at this; exact this
      have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 k1 hk1L (hK_ne_C k1 hk1K Dc1 hDc1C).symm; omega
    have hw_not_b12 : ¬ (w ∈ Db1 ∧ w ∈ Db2) := fun ⟨h1, h2⟩ => by
      have hwb : w ≠ b := fun h => disjoint_left.mp hdbz (mem_filter.mpr ⟨hBaC, h ▸ hwBa⟩) (mem_filter.mp hBam).1
      have h2c : 2 ≤ (Db1 ∩ Db2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDb1).2, (mem_filter.mp hDb2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, h2⟩)))
        rw [card_pair hwb.symm] at this; exact this
      have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 Db2 (mem_filter.mp (hCL hDb2C)).1 hDb12; omega
    have hw_not_c12 : ¬ (w ∈ Dc1 ∧ w ∈ Dc2) := fun ⟨h1, h2⟩ => by
      have hwc : w ≠ c := fun h => disjoint_left.mp hdcz (mem_filter.mpr ⟨hBaC, h ▸ hwBa⟩) (mem_filter.mp hBam).1
      have h2c : 2 ≤ (Dc1 ∩ Dc2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDc1).2, (mem_filter.mp hDc2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, h2⟩)))
        rw [card_pair hwc.symm] at this; exact this
      have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 Dc2 (mem_filter.mp (hCL hDc2C)).1 hDc12; omega
    -- Helper: no block of Cb can hit BOTH Dc1 and Dc2 (since any vertex of Db ∩ Dc is outside k0 ∪ k1 ∪ k2,
    -- and Db only has ONE vertex outside {b, u_i}!)
    have hDb_hits_at_most_one_Dc : ∀ D ∈ Cb, ∀ u ∈ (k0.erase a).erase c, u ∈ D →
        ¬ ((D ∩ Dc1).Nonempty ∧ (D ∩ Dc2).Nonempty) := fun D hD u hum huD ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ => by
      have hDC := (mem_filter.mp hD).1; have hbD := (mem_filter.mp hD).2
      have hbu : b ≠ u := fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hum))
      -- D = {b, u, y}, and neither b nor u can lie in Dc1 or Dc2!
      have hb_nDc : ∀ Dc ∈ Cc, b ∉ Dc := fun Dc hDc h => disjoint_left.mp hdbc (mem_filter.mpr ⟨(mem_filter.mp hDc).1, h⟩) hDc
      have hu_nDc : ∀ Dc ∈ Cc, u ∉ Dc := fun Dc hDc h => by
        have hDcC := (mem_filter.mp hDc).1
        have huc : u ≠ c := ne_of_mem_erase hum
        have h2c : 2 ≤ (Dc ∩ k0).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h, mem_of_mem_erase (mem_of_mem_erase hum)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDc).2, hc0⟩)))
          rw [card_pair huc] at this; exact this
        have := hlin Dc (mem_filter.mp (hCL hDcC)).1 k0 hk0L (hK_ne_C k0 hk0K Dc hDcC).symm; omega
      have hx12 : x1 = x2 := by
        by_contra hne
        have hsub4 : ({b, u, x1, x2} : Block13) ⊆ D :=
          insert_subset hbD (insert_subset huD (insert_subset (mem_inter.mp hx1).1 (singleton_subset_iff.mpr (mem_inter.mp hx2).1)))
        have h4c := card_le_card hsub4
        have hx1b : x1 ≠ b := fun h => hb_nDc Dc1 hDc1 (h ▸ (mem_inter.mp hx1).2)
        have hx2b : x2 ≠ b := fun h => hb_nDc Dc2 hDc2 (h ▸ (mem_inter.mp hx2).2)
        have hx1u : x1 ≠ u := fun h => hu_nDc Dc1 hDc1 (h ▸ (mem_inter.mp hx1).2)
        have hx2u : x2 ≠ u := fun h => hu_nDc Dc2 hDc2 (h ▸ (mem_inter.mp hx2).2)
        rw [card_insert_of_notMem (by simp [hbu, hx1b.symm, hx2b.symm]),
            card_insert_of_notMem (by simp [hx1u.symm, hx2u.symm]), card_pair hne, hC_card3 D hDC] at h4c
        omega
      -- x1 = x2 ∈ Dc1 ∩ Dc2, plus c ∈ Dc1 ∩ Dc2 -> contradicts hlin!
      have hx1c : x1 ≠ c := fun h => disjoint_left.mp hdbc hD (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx1).1⟩)
      have h2c : 2 ≤ (Dc1 ∩ Dc2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDc1).2, (mem_filter.mp hDc2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx1).2, hx12 ▸ (mem_inter.mp hx2).2⟩)))
        rw [card_pair hx1c.symm] at this; exact this
      have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 Dc2 (mem_filter.mp (hCL hDc2C)).1 hDc12; omega
    have hDc_hits_at_most_one_Db : ∀ D ∈ Cc, ∀ v ∈ (k1.erase a).erase b, v ∈ D →
        ¬ ((D ∩ Db1).Nonempty ∧ (D ∩ Db2).Nonempty) := fun D hD v hvm hvD ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ => by
      have hDC := (mem_filter.mp hD).1; have hcD := (mem_filter.mp hD).2
      have hcv : c ≠ v := fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvm))
      have hc_nDb : ∀ Db ∈ Cb, c ∉ Db := fun Db hDb h => disjoint_left.mp hdbc hDb (mem_filter.mpr ⟨(mem_filter.mp hDb).1, h⟩)
      have hv_nDb : ∀ Db ∈ Cb, v ∉ Db := fun Db hDb h => by
        have hDbC := (mem_filter.mp hDb).1
        have hvb : v ≠ b := ne_of_mem_erase hvm
        have h2c : 2 ≤ (Db ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h, mem_of_mem_erase (mem_of_mem_erase hvm)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDb).2, hb1⟩)))
          rw [card_pair hvb] at this; exact this
        have := hlin Db (mem_filter.mp (hCL hDbC)).1 k1 hk1L (hK_ne_C k1 hk1K Db hDbC).symm; omega
      have hx12 : x1 = x2 := by
        by_contra hne
        have hsub4 : ({c, v, x1, x2} : Block13) ⊆ D :=
          insert_subset hcD (insert_subset hvD (insert_subset (mem_inter.mp hx1).1 (singleton_subset_iff.mpr (mem_inter.mp hx2).1)))
        have h4c := card_le_card hsub4
        have hx1c : x1 ≠ c := fun h => hc_nDb Db1 hDb1 (h ▸ (mem_inter.mp hx1).2)
        have hx2c : x2 ≠ c := fun h => hc_nDb Db2 hDb2 (h ▸ (mem_inter.mp hx2).2)
        have hx1v : x1 ≠ v := fun h => hv_nDb Db1 hDb1 (h ▸ (mem_inter.mp hx1).2)
        have hx2v : x2 ≠ v := fun h => hv_nDb Db2 hDb2 (h ▸ (mem_inter.mp hx2).2)
        rw [card_insert_of_notMem (by simp [hcv, hx1c.symm, hx2c.symm]),
            card_insert_of_notMem (by simp [hx1v.symm, hx2v.symm]), card_pair hne, hC_card3 D hDC] at h4c
        omega
      have hx1b : x1 ≠ b := fun h => disjoint_left.mp hdbc (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx1).1⟩) hD
      have h2c : 2 ≤ (Db1 ∩ Db2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDb1).2, (mem_filter.mp hDb2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx1).2, hx12 ▸ (mem_inter.mp hx2).2⟩)))
        rw [card_pair hx1b.symm] at this; exact this
      have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 Db2 (mem_filter.mp (hCL hDb2C)).1 hDb12; omega
    -- Helper: if w ∉ Db and w ∉ Dc, then (Db ∩ Dc).Nonempty (by hCfree on {Ba, Db, Dc})!
    have hno_w_hits : ∀ Db ∈ Cb, ∀ Dc ∈ Cc, w ∉ Db → w ∉ Dc → (Db ∩ Dc).Nonempty := fun Db hDb Dc hDc hnb hnc => by
      by_contra hnd
      have hDbC := (mem_filter.mp hDb).1; have hDcC := (mem_filter.mp hDc).1
      have hBa_b : Ba ≠ Db := fun h => disjoint_left.mp hdbz (h ▸ hDb) (mem_filter.mp hBam).1
      have hBa_c : Ba ≠ Dc := fun h => disjoint_left.mp hdcz (h ▸ hDc) (mem_filter.mp hBam).1
      have hbc_ne : Db ≠ Dc := fun h => disjoint_left.mp hdbc hDb (h ▸ hDc)
      exact hCfree Ba hBaC Db hDbC Dc hDcC hBa_b hBa_c hbc_ne
        (disjoint_left.mpr fun x h1 h2 => hnb ((hBa_hit_iff Db (mem_union_left _ hDb)).mp ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩))
        (disjoint_left.mpr fun x h1 h2 => hnc ((hBa_hit_iff Dc (mem_union_right _ hDc)).mp ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩))
        (disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
    -- Helper: CANNOT have (w ∈ Db1 ∧ w ∈ Dc1) (gives K4 = {Ba, B1, Db1, Dc1}!), nor (w ∈ Db2 ∧ w ∈ Dc2)!
    have hno_k4_1 : ¬ (w ∈ Db1 ∧ w ∈ Dc1) := fun ⟨h1, h2⟩ => by
      have hne1 : Ba ≠ B1 := fun h => (mem_filter.mp hB1m).2 (h ▸ haBa)
      have hne2 : Ba ≠ Db1 := fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hBam).1
      have hne3 : Ba ≠ Dc1 := fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hBam).1
      have hne4 : B1 ≠ Db1 := fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hB1m).1
      have hne5 : B1 ≠ Dc1 := fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hB1m).1
      have hne6 : Db1 ≠ Dc1 := fun h => disjoint_left.mp hdbc hDb1 (h ▸ hDc1)
      refine hCno4 ⟨{Ba, B1, Db1, Dc1}, insert_subset hBaC (insert_subset hB1C (insert_subset hDb1C (singleton_subset_iff.mpr hDc1C))),
        by rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]), card_insert_of_notMem (by simp [hne4, hne5]), card_pair hne6], ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases mem_insert.mp hy' with rfl | hy''
        · exact ⟨z2, mem_inter.mpr ⟨hzBa, hB1eq ▸ mem_insert_self _ _⟩⟩
        · rcases mem_insert.mp hy'' with rfl | hy'''
          · exact ⟨w, mem_inter.mpr ⟨hwBa, h1⟩⟩
          · rw [mem_singleton.mp hy''']; exact ⟨w, mem_inter.mpr ⟨hwBa, h2⟩⟩
      · rcases mem_insert.mp hx' with rfl | hx''
        · exact ⟨z2, mem_inter.mpr ⟨hB1eq ▸ mem_insert_self _ _, hzBa⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx'''
          · exact ⟨w, mem_inter.mpr ⟨h1, hwBa⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨w, mem_inter.mpr ⟨h2, hwBa⟩⟩
      · rcases mem_insert.mp hx' with rfl | hx'' <;> rcases mem_insert.mp hy' with rfl | hy''
        · exact absurd rfl hxy
        · rcases mem_insert.mp hy'' with rfl | hy'''
          · exact ⟨ub1, mem_inter.mpr ⟨hB1eq ▸ mem_insert_of_mem (mem_insert_self _ _), hub1_Db1⟩⟩
          · rw [mem_singleton.mp hy''']; exact ⟨vb1, mem_inter.mpr ⟨hB1eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvb1_Dc1⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx'''
          · exact ⟨ub1, mem_inter.mpr ⟨hub1_Db1, hB1eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨vb1, mem_inter.mpr ⟨hvb1_Dc1, hB1eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx''' <;> rcases mem_insert.mp hy'' with rfl | hy'''
          · exact absurd rfl hxy
          · rw [mem_singleton.mp hy''']; exact ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨w, mem_inter.mpr ⟨h2, h1⟩⟩
          · rw [mem_singleton.mp hx''', mem_singleton.mp hy'''] at hxy; exact absurd rfl hxy
    have hno_k4_2 : ¬ (w ∈ Db2 ∧ w ∈ Dc2) := fun ⟨h1, h2⟩ => by
      have hne1 : Ba ≠ B2 := fun h => (mem_filter.mp hB2m).2 (h ▸ haBa)
      have hne2 : Ba ≠ Db2 := fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hBam).1
      have hne3 : Ba ≠ Dc2 := fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hBam).1
      have hne4 : B2 ≠ Db2 := fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hB2m).1
      have hne5 : B2 ≠ Dc2 := fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hB2m).1
      have hne6 : Db2 ≠ Dc2 := fun h => disjoint_left.mp hdbc hDb2 (h ▸ hDc2)
      refine hCno4 ⟨{Ba, B2, Db2, Dc2}, insert_subset hBaC (insert_subset hB2C (insert_subset hDb2C (singleton_subset_iff.mpr hDc2C))),
        by rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]), card_insert_of_notMem (by simp [hne4, hne5]), card_pair hne6], ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases mem_insert.mp hy' with rfl | hy''
        · exact ⟨z2, mem_inter.mpr ⟨hzBa, hB2eq ▸ mem_insert_self _ _⟩⟩
        · rcases mem_insert.mp hy'' with rfl | hy'''
          · exact ⟨w, mem_inter.mpr ⟨hwBa, h1⟩⟩
          · rw [mem_singleton.mp hy''']; exact ⟨w, mem_inter.mpr ⟨hwBa, h2⟩⟩
      · rcases mem_insert.mp hx' with rfl | hx''
        · exact ⟨z2, mem_inter.mpr ⟨hB2eq ▸ mem_insert_self _ _, hzBa⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx'''
          · exact ⟨w, mem_inter.mpr ⟨h1, hwBa⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨w, mem_inter.mpr ⟨h2, hwBa⟩⟩
      · rcases mem_insert.mp hx' with rfl | hx'' <;> rcases mem_insert.mp hy' with rfl | hy''
        · exact absurd rfl hxy
        · rcases mem_insert.mp hy'' with rfl | hy'''
          · exact ⟨ub2, mem_inter.mpr ⟨hB2eq ▸ mem_insert_of_mem (mem_insert_self _ _), hub2_Db2⟩⟩
          · rw [mem_singleton.mp hy''']; exact ⟨vb2, mem_inter.mpr ⟨hB2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hvb2_Dc2⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx'''
          · exact ⟨ub2, mem_inter.mpr ⟨hub2_Db2, hB2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨vb2, mem_inter.mpr ⟨hvb2_Dc2, hB2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
        · rcases mem_insert.mp hx'' with rfl | hx''' <;> rcases mem_insert.mp hy'' with rfl | hy'''
          · exact absurd rfl hxy
          · rw [mem_singleton.mp hy''']; exact ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩
          · rw [mem_singleton.mp hx''']; exact ⟨w, mem_inter.mpr ⟨h2, h1⟩⟩
          · rw [mem_singleton.mp hx''', mem_singleton.mp hy'''] at hxy; exact absurd rfl hxy
    -- Helper: Disjoint B1 Db2, Disjoint B1 Dc2, Disjoint B2 Db1, Disjoint B2 Dc1!
    have hdisj_B1_Db2 : Disjoint B1 Db2 := disjoint_left.mpr fun x h1 h2 => by
      rw [hB1eq] at h1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact disjoint_left.mp hdbz hDb2 (mem_filter.mpr ⟨hDb2C, h2⟩)
      · rcases mem_insert.mp h1' with rfl | h1''
        · have h2c : 2 ≤ (Db2 ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hub1m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hub2_Db2, mem_of_mem_erase (mem_of_mem_erase hub2m)⟩)))
            rw [card_pair hub12] at this; exact this
          have := hlin Db2 (mem_filter.mp (hCL hDb2C)).1 k0 hk0L (hK_ne_C k0 hk0K Db2 hDb2C).symm; omega
        · rw [mem_singleton.mp h1''] at h2
          have h2c : 2 ≤ (Db2 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hvb1m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDb2).2, hb1⟩)))
            rw [card_pair (ne_of_mem_erase hvb1m)] at this; exact this
          have := hlin Db2 (mem_filter.mp (hCL hDb2C)).1 k1 hk1L (hK_ne_C k1 hk1K Db2 hDb2C).symm; omega
    have hdisj_B1_Dc2 : Disjoint B1 Dc2 := disjoint_left.mpr fun x h1 h2 => by
      rw [hB1eq] at h1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact disjoint_left.mp hdcz hDc2 (mem_filter.mpr ⟨hDc2C, h2⟩)
      · rcases mem_insert.mp h1' with rfl | h1''
        · have h2c : 2 ≤ (Dc2 ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hub1m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDc2).2, hc0⟩)))
            rw [card_pair (ne_of_mem_erase hub1m)] at this; exact this
          have := hlin Dc2 (mem_filter.mp (hCL hDc2C)).1 k0 hk0L (hK_ne_C k0 hk0K Dc2 hDc2C).symm; omega
        · rw [mem_singleton.mp h1''] at h2
          have h2c : 2 ≤ (Dc2 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hvb1m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb2_Dc2, mem_of_mem_erase (mem_of_mem_erase hvb2m)⟩)))
            rw [card_pair hvb12] at this; exact this
          have := hlin Dc2 (mem_filter.mp (hCL hDc2C)).1 k1 hk1L (hK_ne_C k1 hk1K Dc2 hDc2C).symm; omega
    have hdisj_B2_Db1 : Disjoint B2 Db1 := disjoint_left.mpr fun x h1 h2 => by
      rw [hB2eq] at h1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact disjoint_left.mp hdbz hDb1 (mem_filter.mpr ⟨hDb1C, h2⟩)
      · rcases mem_insert.mp h1' with rfl | h1''
        · have h2c : 2 ≤ (Db1 ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hub2m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hub1_Db1, mem_of_mem_erase (mem_of_mem_erase hub1m)⟩)))
            rw [card_pair hub12.symm] at this; exact this
          have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 k0 hk0L (hK_ne_C k0 hk0K Db1 hDb1C).symm; omega
        · rw [mem_singleton.mp h1''] at h2
          have h2c : 2 ≤ (Db1 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hvb2m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDb1).2, hb1⟩)))
            rw [card_pair (ne_of_mem_erase hvb2m)] at this; exact this
          have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 k1 hk1L (hK_ne_C k1 hk1K Db1 hDb1C).symm; omega
    have hdisj_B2_Dc1 : Disjoint B2 Dc1 := disjoint_left.mpr fun x h1 h2 => by
      rw [hB2eq] at h1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact disjoint_left.mp hdcz hDc1 (mem_filter.mpr ⟨hDc1C, h2⟩)
      · rcases mem_insert.mp h1' with rfl | h1''
        · have h2c : 2 ≤ (Dc1 ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hub2m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hDc1).2, hc0⟩)))
            rw [card_pair (ne_of_mem_erase hub2m)] at this; exact this
          have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 k0 hk0L (hK_ne_C k0 hk0K Dc1 hDc1C).symm; omega
        · rw [mem_singleton.mp h1''] at h2
          have h2c : 2 ≤ (Dc1 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h2, mem_of_mem_erase (mem_of_mem_erase hvb2m)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb1_Dc1, mem_of_mem_erase (mem_of_mem_erase hvb1m)⟩)))
            rw [card_pair hvb12.symm] at this; exact this
          have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 k1 hk1L (hK_ne_C k1 hk1K Dc1 hDc1C).symm; omega
    -- Now case split on w ∈ Db1, w ∈ Db2, w ∈ Dc1, w ∈ Dc2!
    by_cases hwb1 : w ∈ Db1
    · have hwb2 : w ∉ Db2 := fun h => hw_not_b12 ⟨hwb1, h⟩
      have hwc1 : w ∉ Dc1 := fun h => hno_k4_1 ⟨hwb1, h⟩
      by_cases hwc2 : w ∈ Dc2
      · -- Db2 hits Dc1 (by hno_w_hits), AND Db2 hits Dc2 (else {B1, Db2, Dc2} is ind3!) -> contradicts hDb_hits_at_most_one_Dc!
        have hhit1 : (Db2 ∩ Dc1).Nonempty := hno_w_hits Db2 hDb2 Dc1 hDc1 hwb2 hwc1
        have hhit2 : (Db2 ∩ Dc2).Nonempty := by
          by_contra hnd
          exact hCfree B1 hB1C Db2 hDb2C Dc2 hDc2C
            (fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hB1m).1)
            (fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hB1m).1)
            (fun h => disjoint_left.mp hdbc hDb2 (h ▸ hDc2))
            hdisj_B1_Db2 hdisj_B1_Dc2 (disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
        exact hDb_hits_at_most_one_Dc Db2 hDb2 ub2 hub2m hub2_Db2 ⟨hhit1, hhit2⟩
      · exact hDb_hits_at_most_one_Dc Db2 hDb2 ub2 hub2m hub2_Db2
          ⟨hno_w_hits Db2 hDb2 Dc1 hDc1 hwb2 hwc1, hno_w_hits Db2 hDb2 Dc2 hDc2 hwb2 hwc2⟩
    · by_cases hwb2 : w ∈ Db2
      · have hwc2 : w ∉ Dc2 := fun h => hno_k4_2 ⟨hwb2, h⟩
        by_cases hwc1 : w ∈ Dc1
        · have hhit2 : (Db1 ∩ Dc2).Nonempty := hno_w_hits Db1 hDb1 Dc2 hDc2 hwb1 hwc2
          have hhit1 : (Db1 ∩ Dc1).Nonempty := by
            by_contra hnd
            exact hCfree B2 hB2C Db1 hDb1C Dc1 hDc1C
              (fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hB2m).1)
              (fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hB2m).1)
              (fun h => disjoint_left.mp hdbc hDb1 (h ▸ hDc1))
              hdisj_B2_Db1 hdisj_B2_Dc1 (disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
          exact hDb_hits_at_most_one_Dc Db1 hDb1 ub1 hub1m hub1_Db1 ⟨hhit1, hhit2⟩
        · exact hDb_hits_at_most_one_Dc Db1 hDb1 ub1 hub1m hub1_Db1
            ⟨hno_w_hits Db1 hDb1 Dc1 hDc1 hwb1 hwc1, hno_w_hits Db1 hDb1 Dc2 hDc2 hwb1 hwc2⟩
      · -- w ∉ Db1 ∧ w ∉ Db2; at least one of Dc1, Dc2 avoids w (by hw_not_c12)!
        by_cases hwc1 : w ∈ Dc1
        · have hwc2 : w ∉ Dc2 := fun h => hw_not_c12 ⟨hwc1, h⟩
          have h1 := hno_w_hits Db1 hDb1 Dc2 hDc2 hwb1 hwc2
          have h2 := hno_w_hits Db2 hDb2 Dc2 hDc2 hwb2 hwc2
          exact hDc_hits_at_most_one_Db Dc2 hDc2 vb2 hvb2m hvb2_Dc2
            ⟨⟨h1.choose, mem_inter.mpr ⟨(mem_inter.mp h1.choose_spec).2, (mem_inter.mp h1.choose_spec).1⟩⟩,
             ⟨h2.choose, mem_inter.mpr ⟨(mem_inter.mp h2.choose_spec).2, (mem_inter.mp h2.choose_spec).1⟩⟩⟩
        · have h1 := hno_w_hits Db1 hDb1 Dc1 hDc1 hwb1 hwc1
          have h2 := hno_w_hits Db2 hDb2 Dc1 hDc1 hwb2 hwc1
          exact hDc_hits_at_most_one_Db Dc1 hDc1 vb1 hvb1m hvb1_Dc1
            ⟨⟨h1.choose, mem_inter.mpr ⟨(mem_inter.mp h1.choose_spec).2, (mem_inter.mp h1.choose_spec).1⟩⟩,
             ⟨h2.choose, mem_inter.mpr ⟨(mem_inter.mp h2.choose_spec).2, (mem_inter.mp h2.choose_spec).1⟩⟩⟩

/-! ## Section 2: `no_11comp_K2_of_n4_le_2` -/

set_option maxHeartbeats 1200000 in
/-- No 11-block `Ind3Free` family `C` with `¬ HasClique C 5` can be completely hit by a disjoint
clique `K` of 2 blocks when `n_4 ≤ 2`. -/
private lemma no_11comp_K2_of_n4_le_2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC11 : C.card = 11) (hCfree : Ind3Free C) (hCno5 : ¬ HasClique C 5)
    (a b : Block13) (haL : a ∈ L.filter fun x => 3 ≤ x.card) (hbL : b ∈ L.filter fun x => 3 ≤ x.card)
    (hab_ne : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C)
    (hab_int : (a ∩ b).Nonempty)
    (ha_hit : ∀ B ∈ C, (a ∩ B).Nonempty) (hb_hit : ∀ B ∈ C, (b ∩ B).Nonempty) : False := by
  obtain ⟨v0, hv0⟩ := hab_int
  have hv0a : v0 ∈ a := (mem_inter.mp hv0).1
  have hv0b : v0 ∈ b := (mem_inter.mp hv0).2
  -- Helper: any vertex v has d_C(v) <= 4 (since ¬ HasClique C 5!)
  have hCv_le4 : ∀ v : Fin 13, (C.filter fun B => v ∈ B).card ≤ 4 := fun v => by
    by_contra h5; push Not at h5
    obtain ⟨Q, hQsub, hQ5⟩ := exists_subset_card_eq h5
    exact hCno5 ⟨Q, fun B hB => (mem_filter.mp (hQsub hB)).1, hQ5, fun x hx y hy _ =>
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp (hQsub hx)).2, (mem_filter.mp (hQsub hy)).2⟩⟩⟩
  have hCpair_le1 : ∀ u w : Fin 13, u ≠ w → (C.filter fun B => u ∈ B ∧ w ∈ B).card ≤ 1 := fun u w huw =>
    card_le_one.mpr fun x hx y hy => by
      by_contra hne
      have h2c : 2 ≤ (x ∩ y).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx).2.2, (mem_filter.mp hy).2.2⟩)))
        rw [card_pair huw] at this; exact this
      have := hlin x (mem_filter.mp (hCL (mem_filter.mp hx).1)).1 y (mem_filter.mp (hCL (mem_filter.mp hy).1)).1 hne
      omega
  -- Partition C into C0 (v0 ∈ B) and Cg (v0 ∉ B)!
  let C0 := C.filter fun B => v0 ∈ B
  let Cg := C.filter fun B => v0 ∉ B
  have hC_sum : C0.card + Cg.card = 11 := by
    have hd : Disjoint C0 Cg := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu : C0 ∪ Cg = C := by ext B; simp only [C0, Cg, mem_union, mem_filter]; by_cases h : v0 ∈ B <;> simp [h]
    have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hC11] at hc; exact hc
  -- Every B ∈ Cg hits (a.erase v0) × (b.erase v0) at a unique pair!
  have hCg_le : Cg.card ≤ (a.card - 1) * (b.card - 1) := by
    have hsub : Cg ⊆ ((a.erase v0).product (b.erase v0)).biUnion fun p => C.filter fun B => p.1 ∈ B ∧ p.2 ∈ B := fun B hB => by
      have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
      obtain ⟨x, hx⟩ := ha_hit B hBC; obtain ⟨y, hy⟩ := hb_hit B hBC
      have hxv : x ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hx).2)
      have hyv : y ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hy).2)
      exact mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩,
        mem_erase.mpr ⟨hyv, (mem_inter.mp hy).1⟩⟩, mem_filter.mpr ⟨hBC, (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hterm : ∀ p ∈ (a.erase v0).product (b.erase v0), (C.filter fun B => p.1 ∈ B ∧ p.2 ∈ B).card ≤ 1 := fun p hp => by
      have h1 := mem_product.mp hp
      refine hCpair_le1 p.1 p.2 fun heq => ?_
      have h2c : 2 ≤ (a ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1.1, heq ▸ mem_of_mem_erase h1.2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
        rw [card_pair (ne_of_mem_erase h1.1)] at this; exact this
      have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
    exact (sum_le_sum hterm).trans (by
      rw [sum_const, smul_eq_mul, mul_one, Finset.product_eq_sprod, Finset.card_product, card_erase_of_mem hv0a, card_erase_of_mem hv0b])
  have hC0_le4 : C0.card ≤ 4 := hCv_le4 v0
  have ha_ge := (mem_filter.mp haL).2; have hb_ge := (mem_filter.mp hbL).2
  have ha_le4 := hb4 a (mem_filter.mp haL).1; have hb_le4 := hb4 b (mem_filter.mp hbL).1
  -- FORCES a.card = 4 AND b.card = 4 (else (a.card-1)*(b.card-1) <= 6, so C0 + Cg <= 4 + 6 = 10 < 11!)
  have hprod_ge7 : 7 ≤ (a.card - 1) * (b.card - 1) := by omega
  have ha4 : a.card = 4 := by
    by_contra hne; have : a.card - 1 ≤ 2 := by omega
    have : b.card - 1 ≤ 3 := by omega
    have := Nat.mul_le_mul ‹a.card - 1 ≤ 2› ‹b.card - 1 ≤ 3›; omega
  have hb4' : b.card = 4 := by
    by_contra hne; have : a.card - 1 ≤ 3 := by omega
    have : b.card - 1 ≤ 2 := by omega
    have := Nat.mul_le_mul ‹a.card - 1 ≤ 3› ‹b.card - 1 ≤ 2›; omega
  -- Since a, b use BOTH 4-blocks of L, EVERY block of C is a 3-block!
  have hC_card3 : ∀ B ∈ C, B.card = 3 := fun B hBC => by
    have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
    by_contra hne3
    have hB4 : B.card = 4 := by omega
    have hsub : ({a, b, B} : Finset Block13) ⊆ L.filter fun x => x.card = 4 :=
      insert_subset (mem_filter.mpr ⟨(mem_filter.mp haL).1, ha4⟩)
        (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hbL).1, hb4'⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (hCL hBC)).1, hB4⟩)))
    have h3 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab_ne]; exact fun h => haC (h ▸ hBC)),
        card_pair (fun h : b = B => hbC (h ▸ hBC))] at h3
    omega
  -- Z = Finset.univ \ (a ∪ b) has card 6!
  let Z : Block13 := Finset.univ \ (a ∪ b)
  have hab_u7 : (a ∪ b).card = 7 := by
    have h1 := card_union_add_card_inter a b
    have h2 : (a ∩ b).card = 1 := le_antisymm (hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne)
      (card_pos.mpr ⟨v0, mem_inter.mpr ⟨hv0a, hv0b⟩⟩)
    omega
  have hZ6 : Z.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hab_u7]
  -- Every B ∈ C0 has B \ {v0} ⊆ Z of card 2, pairwise disjoint across C0! So C0.card <= 3!
  have hC0_subZ : ∀ B ∈ C0, B.erase v0 ⊆ Z ∧ (B.erase v0).card = 2 := fun B hB => by
    have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
    refine ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hu => ?_⟩, by rw [card_erase_of_mem hv0B, hC_card3 B hBC]⟩
    have hxv := ne_of_mem_erase hx; have hxB := mem_of_mem_erase hx
    rcases mem_union.mp hu with hxa | hxb
    · have h2c : 2 ≤ (B ∩ a).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxB, hxa⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B, hv0a⟩)))
        rw [card_pair hxv] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
    · have h2c : 2 ≤ (B ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxB, hxb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B, hv0b⟩)))
        rw [card_pair hxv] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega
  have hC0_disj : Set.PairwiseDisjoint (↑C0) (fun B : Block13 => B.erase v0) := by
    intro B1 h1 B2 h2 hne; rw [Function.onFun, disjoint_left]
    intro x hx1 hx2
    have h2c : 2 ≤ (B1 ∩ B2).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hx1, mem_of_mem_erase hx2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)))
      rw [card_pair (ne_of_mem_erase hx1)] at this; exact this
    have := hlin B1 (mem_filter.mp (hCL (mem_filter.mp h1).1)).1 B2 (mem_filter.mp (hCL (mem_filter.mp h2).1)).1 hne
    omega
  have hC0_le3 : C0.card ≤ 3 := by
    have hsub : C0.biUnion (fun B => B.erase v0) ⊆ Z := biUnion_subset.mpr fun B hB => (hC0_subZ B hB).1
    have hle := card_le_card hsub
    rw [card_biUnion hC0_disj, sum_congr rfl fun B hB => (hC0_subZ B hB).2, sum_const, smul_eq_mul, hZ6] at hle
    omega
  -- So C0.card ∈ {2, 3}, Cg.card ∈ {9, 8}!
  have hCg_ge8 : 8 ≤ Cg.card := by omega
  -- Every B ∈ Cg has a unique (x, y, z) ∈ (a.erase v0) × (b.erase v0) × Z with B = {x, y, z}!
  have hCg_struct : ∀ B ∈ Cg, ∃ x ∈ a.erase v0, ∃ y ∈ b.erase v0, ∃ z ∈ Z, B = {x, y, z} := by
    intro B hB
    have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
    obtain ⟨x, hx⟩ := ha_hit B hBC; obtain ⟨y, hy⟩ := hb_hit B hBC
    have hxm : x ∈ a.erase v0 := mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
    have hym : y ∈ b.erase v0 := mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
    have hxy : x ≠ y := fun h => by
      have h2c : 2 ≤ (a ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).1, h ▸ (mem_inter.mp hy).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
        rw [card_pair (ne_of_mem_erase hxm)] at this; exact this
      have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
    have hrem : ((B.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, (mem_inter.mp hy).2⟩),
          card_erase_of_mem (mem_inter.mp hx).2, hC_card3 B hBC]
    obtain ⟨z, hzeq⟩ := card_eq_one.mp hrem
    have hzm : z ∈ (B.erase x).erase y := hzeq ▸ mem_singleton_self z
    have hzB : z ∈ B := mem_of_mem_erase (mem_of_mem_erase hzm)
    have hzy : z ≠ y := ne_of_mem_erase hzm
    have hzx : z ≠ x := ne_of_mem_erase (mem_of_mem_erase hzm)
    have hzZ : z ∈ Z := mem_sdiff.mpr ⟨mem_univ z, fun hu => by
      rcases mem_union.mp hu with hza | hzb
      · have h2c : 2 ≤ (B ∩ a).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB, hza⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩)))
          rw [card_pair hzx] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
      · have h2c : 2 ≤ (B ∩ b).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB, hzb⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_inter.mp hy).1⟩)))
          rw [card_pair hzy] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega⟩
    have hBeq : B = {x, y, z} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mp hx).2 (insert_subset (mem_inter.mp hy).2 (singleton_subset_iff.mpr hzB)))
      (by rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm, hC_card3 B hBC])).symm
    exact ⟨x, hxm, y, hym, z, hzZ, hBeq⟩
  -- Key lemma: if B1, B2 ∈ Cg have x1 ≠ x2 AND y1 ≠ y2 AND z1 ≠ z2, then B1, B2 are DISJOINT,
  -- so EVERY D ∈ C0 MUST intersect B1 ∪ B2 (at z1 or z2)!
  -- Consequently, for ANY two such blocks B1, B2 ∈ Cg with x1 ≠ x2 ∧ y1 ≠ y2:
  --   if C0 has 3 blocks, z1 and z2 MUST belong to the SAME block D ∈ C0 (since if z1 ∈ D1, z2 ∈ D2 distinct, the 3rd D3 ∈ C0 is disjoint from both B1 and B2 -> ind3!)!
  --   if C0 has 2 blocks {D1, D2}: NEITHER z1 nor z2 can be outside D1 ∪ D2 if the other is in D1 (else D2 is disjoint from both -> ind3)!
  --   In fact: if B1 = {x1,y1,z1} and B2 = {x2,y2,z2} with x1 ≠ x2, y1 ≠ y2, then
  --     ∀ D ∈ C0, z1 ∈ D ∨ z2 ∈ D!
  have hCg_diag_hit_C0 : ∀ B1 ∈ Cg, ∀ B2 ∈ Cg, ∀ x1 y1 z1 x2 y2 z2,
      x1 ∈ a.erase v0 → y1 ∈ b.erase v0 → z1 ∈ Z → B1 = {x1, y1, z1} →
      x2 ∈ a.erase v0 → y2 ∈ b.erase v0 → z2 ∈ Z → B2 = {x2, y2, z2} →
      x1 ≠ x2 → y1 ≠ y2 → z1 ≠ z2 → ∀ D ∈ C0, z1 ∈ D ∨ z2 ∈ D := by
    intro B1 h1 B2 h2 x1 y1 z1 x2 y2 z2 hx1 hy1 hz1 hB1 hx2 hy2 hz2 hB2 hxne hyne hzne D hD
    have hBC1 := (mem_filter.mp h1).1; have hBC2 := (mem_filter.mp h2).1; have hDC := (mem_filter.mp hD).1
    have hDsub := (hC0_subZ D hD).1
    have hB12_disj : Disjoint B1 B2 := disjoint_left.mpr fun v hv1 hv2 => by
      rw [hB1] at hv1; rw [hB2] at hv2
      have hdisj_ab : ∀ u ∈ a.erase v0, ∀ w ∈ b.erase v0, u ≠ w := fun u hu w hw heq => by
        have h2c : 2 ≤ (a ∩ b).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hu, heq ▸ mem_of_mem_erase hw⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
          rw [card_pair (ne_of_mem_erase hu)] at this; exact this
        have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
      have hne_aZ : ∀ u ∈ a.erase v0, ∀ z ∈ Z, u ≠ z := fun u hu z hz heq =>
        (mem_sdiff.mp hz).2 (heq ▸ mem_union_left _ (mem_of_mem_erase hu))
      have hne_bZ : ∀ w ∈ b.erase v0, ∀ z ∈ Z, w ≠ z := fun w hw z hz heq =>
        (mem_sdiff.mp hz).2 (heq ▸ mem_union_right _ (mem_of_mem_erase hw))
      rcases mem_insert.mp hv1 with rfl | h1'
      · rcases mem_insert.mp hv2 with rfl | h2'
        · exact hxne rfl
        · rcases mem_insert.mp h2' with rfl | h2''
          · exact hdisj_ab _ hx1 _ hy2 rfl
          · exact hne_aZ _ hx1 _ hz2 (mem_singleton.mp h2'')
      · rcases mem_insert.mp h1' with rfl | h1''
        · rcases mem_insert.mp hv2 with rfl | h2'
          · exact hdisj_ab _ hx2 _ hy1 rfl
          · rcases mem_insert.mp h2' with rfl | h2''
            · exact hyne rfl
            · exact hne_bZ _ hy1 _ hz2 (mem_singleton.mp h2'')
        · rw [mem_singleton.mp h1''] at hv2
          rcases mem_insert.mp hv2 with h2' | h2'
          · exact hne_aZ _ hx2 _ hz1 h2'.symm
          · rcases mem_insert.mp h2' with h2'' | h2''
            · exact hne_bZ _ hy2 _ hz1 h2''.symm
            · exact hzne (mem_singleton.mp h2'')
    by_contra hno; push Not at hno
    have hdisj1 : Disjoint D B1 := disjoint_left.mpr fun v hvD hv1 => by
      have hv0ne : v ≠ v0 := fun h => (mem_filter.mp h1).2 (h ▸ hv1)
      have hvZ : v ∈ Z := hDsub (mem_erase.mpr ⟨hv0ne, hvD⟩)
      rw [hB1] at hv1
      rcases mem_insert.mp hv1 with rfl | h1'
      · exact (mem_sdiff.mp hvZ).2 (mem_union_left _ (mem_of_mem_erase hx1))
      · rcases mem_insert.mp h1' with rfl | h1''
        · exact (mem_sdiff.mp hvZ).2 (mem_union_right _ (mem_of_mem_erase hy1))
        · exact hno.1 ((mem_singleton.mp h1'') ▸ hvD)
    have hdisj2 : Disjoint D B2 := disjoint_left.mpr fun v hvD hv2 => by
      have hv0ne : v ≠ v0 := fun h => (mem_filter.mp h2).2 (h ▸ hv2)
      have hvZ : v ∈ Z := hDsub (mem_erase.mpr ⟨hv0ne, hvD⟩)
      rw [hB2] at hv2
      rcases mem_insert.mp hv2 with rfl | h2'
      · exact (mem_sdiff.mp hvZ).2 (mem_union_left _ (mem_of_mem_erase hx2))
      · rcases mem_insert.mp h2' with rfl | h2''
        · exact (mem_sdiff.mp hvZ).2 (mem_union_right _ (mem_of_mem_erase hy2))
        · exact hno.2 ((mem_singleton.mp h2'') ▸ hvD)
    exact hCfree D hDC B1 hBC1 B2 hBC2
      (fun h => (mem_filter.mp h1).2 (h ▸ (mem_filter.mp hD).2))
      (fun h => (mem_filter.mp h2).2 (h ▸ (mem_filter.mp hD).2))
      (fun h => hxne (by
        have : x1 ∈ B2 := h ▸ hB1 ▸ mem_insert_self _ _
        rw [hB2] at this
        rcases mem_insert.mp this with rfl | h'
        · rfl
        · rcases mem_insert.mp h' with rfl | h''
          · exfalso; have h2c : 2 ≤ (a ∩ b).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hx1, mem_of_mem_erase hy2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
              rw [card_pair (ne_of_mem_erase hx1)] at this; exact this
            have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
          · exact absurd ((mem_singleton.mp h'') ▸ mem_union_left _ (mem_of_mem_erase hx1)) (mem_sdiff.mp hz2).2))
      hdisj1 hdisj2 hB12_disj
  -- Biject a.erase v0 ≃ Fin 3 and b.erase v0 ≃ Fin 3!
  let ea : ↑(a.erase v0) ≃ Fin 3 := (a.erase v0).equivFin.trans (finCongr (by rw [card_erase_of_mem hv0a, ha4]))
  let eb : ↑(b.erase v0) ≃ Fin 3 := (b.erase v0).equivFin.trans (finCongr (by rw [card_erase_of_mem hv0b, hb4']))
  let ax (i : Fin 3) : Fin 13 := (ea.symm i).1
  let by_ (j : Fin 3) : Fin 13 := (eb.symm j).1
  have hax_m : ∀ i, ax i ∈ a.erase v0 := fun i => (ea.symm i).2
  have hby_m : ∀ j, by_ j ∈ b.erase v0 := fun j => (eb.symm j).2
  have hax_inj : Function.Injective ax := fun i j h => ea.symm.injective (Subtype.ext h)
  have hby_inj : Function.Injective by_ := fun i j h => eb.symm.injective (Subtype.ext h)
  -- Define filled cells G ⊆ Fin 3 × Fin 3 and their block/z-label!
  let cell (i j : Fin 3) : Finset Block13 := Cg.filter fun B => ax i ∈ B ∧ by_ j ∈ B
  have hcell_le1 : ∀ i j, (cell i j).card ≤ 1 := fun i j => by
    have hsub : cell i j ⊆ C.filter fun B => ax i ∈ B ∧ by_ j ∈ B := fun B hB =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
    refine (card_le_card hsub).trans (hCpair_le1 (ax i) (by_ j) fun heq => ?_)
    have h2c : 2 ≤ (a ∩ b).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (hax_m i), heq ▸ mem_of_mem_erase (hby_m j)⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
      rw [card_pair (ne_of_mem_erase (hax_m i))] at this; exact this
    have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
  let filled : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => (cell p.1 p.2).Nonempty
  have hfilled_card : filled.card = Cg.card := by
    have hbij : Cg = filled.biUnion fun p => cell p.1 p.2 := by
      ext B; simp only [filled, cell, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · intro hB; obtain ⟨x, hxm, y, hym, _, _, hBeq⟩ := hCg_struct B hB
        refine ⟨(ea ⟨x, hxm⟩, eb ⟨y, hym⟩), ⟨B, mem_filter.mpr ⟨hB, by simp [ax, hBeq], by simp [by_, hBeq]⟩⟩,
          hB, by simp [ax, hBeq], by simp [by_, hBeq]⟩
      · rintro ⟨_, _, hB, _, _⟩; exact hB
    have hdisj : Set.PairwiseDisjoint (↑filled) (fun p : Fin 3 × Fin 3 => cell p.1 p.2) := by
      intro p1 _ p2 _ hne; rw [Function.onFun, disjoint_left]
      intro B h1 h2; have hBC := (mem_filter.mp (mem_filter.mp h1).1).1
      have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
      have hp1 : p1.1 = p2.1 := by
        by_contra hne1
        have h2c : 2 ≤ (B ∩ a).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h1'.1, mem_of_mem_erase (hax_m p1.1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2'.1, mem_of_mem_erase (hax_m p2.1)⟩)))
          rw [card_pair (fun h => hne1 (hax_inj h))] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
      have hp2 : p1.2 = p2.2 := by
        by_contra hne2
        have h2c : 2 ≤ (B ∩ b).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h1'.2, mem_of_mem_erase (hby_m p1.2)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2'.2, mem_of_mem_erase (hby_m p2.2)⟩)))
          rw [card_pair (fun h => hne2 (hby_inj h))] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega
      exact hne (Prod.ext hp1 hp2)
    have hc := congrArg Finset.card hbij
    rw [card_biUnion hdisj] at hc
    have hterm : ∀ p ∈ filled, (cell p.1 p.2).card = 1 := fun p hp =>
      le_antisymm (hcell_le1 p.1 p.2) (card_pos.mpr (mem_filter.mp hp).2)
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_one] at hc
    exact hc.symm
  -- For each filled cell p, get its unique block B(p) ∈ Cg and unique z(p) ∈ Z with B(p) = {ax p.1, by_ p.2, z(p)}!
  have hcell_z : ∀ p ∈ filled, ∃ B ∈ Cg, ∃ z ∈ Z, B = {ax p.1, by_ p.2, z} := fun p hp => by
    obtain ⟨B, hB⟩ := (mem_filter.mp hp).2
    have hBCg := (mem_filter.mp hB).1; have haxB := (mem_filter.mp hB).2.1; have hbyB := (mem_filter.mp hB).2.2
    obtain ⟨x, hxm, y, hym, z, hzZ, hBeq⟩ := hCg_struct B hBCg
    have hBC := (mem_filter.mp hBCg).1
    have hxe : x = ax p.1 := by
      by_contra hne
      have h2c : 2 ≤ (B ∩ a).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hBeq ▸ mem_insert_self _ _, mem_of_mem_erase hxm⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨haxB, mem_of_mem_erase (hax_m p.1)⟩)))
        rw [card_pair hne] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
    have hye : y = by_ p.2 := by
      by_contra hne
      have h2c : 2 ≤ (B ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hBeq ▸ mem_insert_of_mem (mem_insert_self _ _), mem_of_mem_erase hym⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbyB, mem_of_mem_erase (hby_m p.2)⟩)))
        rw [card_pair hne] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega
    exact ⟨B, hBCg, z, hzZ, hxe ▸ hye ▸ hBeq⟩
  -- Split into C0.card = 3 (Cg.card = 8) vs C0.card = 2 (Cg.card = 9)!
  by_cases hC03 : C0.card = 3
  · -- SUBCASE A: C0.card = 3, filled.card = 8!
    -- Any two filled cells p1, p2 with p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2 MUST have z(p1), z(p2) in the SAME block D ∈ C0!
    -- (Because if z(p1) ∈ D1, z(p2) ∈ D2 distinct, the 3rd block D3 ∈ C0 contains NEITHER z(p1) nor z(p2), contradicting hCg_diag_hit_C0!)
    -- And the rook-complement graph on ANY 8 cells of Fin 3 × Fin 3 is CONNECTED, so ALL 8 cells have z(p) in the SAME block D* ∈ C0!
    -- Since |D* \ {v0}| = 2, some z* ∈ D* \ {v0} appears in >= 4 cells of Cg PLUS D* ∈ C0 => d_C(z*) >= 5, contradicting hCv_le4!
    have hfilled8 : filled.card = 8 := by omega
    have hC0_covZ : ∀ z ∈ Z, ∃ D ∈ C0, z ∈ D := by
      have hsub : C0.biUnion (fun B => B.erase v0) ⊆ Z := biUnion_subset.mpr fun B hB => (hC0_subZ B hB).1
      have heq : C0.biUnion (fun B => B.erase v0) = Z := eq_of_subset_of_card_le hsub (by
        rw [card_biUnion hC0_disj, sum_congr rfl fun B hB => (hC0_subZ B hB).2, sum_const, smul_eq_mul, hC03, hZ6])
      intro z hz; obtain ⟨D, hD, hzD⟩ := mem_biUnion.mp (heq.symm ▸ hz)
      exact ⟨D, hD, mem_of_mem_erase hzD⟩
    have hdiag_sameD : ∀ p1 ∈ filled, ∀ p2 ∈ filled, p1.1 ≠ p2.1 → p1.2 ≠ p2.2 →
        ∀ D ∈ C0, (∃ B1 ∈ Cg, ∃ z1 ∈ Z, B1 = {ax p1.1, by_ p1.2, z1} ∧ z1 ∈ D) →
        ∀ B2 ∈ Cg, ∀ z2 ∈ Z, B2 = {ax p2.1, by_ p2.2, z2} → z2 ∈ D := by
      rintro p1 hp1 p2 hp2 h1ne h2ne D hD ⟨B1, hB1, z1, hz1, hB1eq, hz1D⟩ B2 hB2 z2 hz2 hB2eq
      by_cases hz12 : z1 = z2
      · exact hz12 ▸ hz1D
      · obtain ⟨D2, hD2, hz2D2⟩ := hC0_covZ z2 hz2
        by_cases hDD2 : D = D2
        · exact hDD2 ▸ hz2D2
        · -- Pick the 3rd block D3 ∈ C0 \ {D, D2}!
          have hpos : 0 < ((C0.erase D).erase D2).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hDD2, hD2⟩), card_erase_of_mem hD, hC03]; omega
          obtain ⟨D3, hD3m⟩ := card_pos.mp hpos
          have hD3 := mem_of_mem_erase (mem_of_mem_erase hD3m)
          have hD3ne1 : D3 ≠ D := ne_of_mem_erase (mem_of_mem_erase hD3m)
          have hD3ne2 : D3 ≠ D2 := ne_of_mem_erase hD3m
          have hhit := hCg_diag_hit_C0 B1 hB1 B2 hB2 (ax p1.1) (by_ p1.2) z1 (ax p2.1) (by_ p2.2) z2
            (hax_m p1.1) (hby_m p1.2) hz1 hB1eq (hax_m p2.1) (hby_m p2.2) hz2 hB2eq
            (fun h => h1ne (hax_inj h)) (fun h => h2ne (hby_inj h)) hz12 D3 hD3
          rcases hhit with hz1D3 | hz2D3
          · exfalso; exact disjoint_left.mp (hC0_disj hD3 hD hD3ne1)
              (mem_erase.mpr ⟨fun h : z1 = v0 => (mem_sdiff.mp hz1).2 (h ▸ mem_union_left _ hv0a), hz1D3⟩)
              (mem_erase.mpr ⟨fun h : z1 = v0 => (mem_sdiff.mp hz1).2 (h ▸ mem_union_left _ hv0a), hz1D⟩)
          · exfalso; exact disjoint_left.mp (hC0_disj hD3 hD2 hD3ne2)
              (mem_erase.mpr ⟨fun h : z2 = v0 => (mem_sdiff.mp hz2).2 (h ▸ mem_union_left _ hv0a), hz2D3⟩)
              (mem_erase.mpr ⟨fun h : z2 = v0 => (mem_sdiff.mp hz2).2 (h ▸ mem_union_left _ hv0a), hz2D2⟩)
    -- Every cell p ∈ filled is connected by <= 2 diagonal hops in filled to any other cell!
    -- Pick a missing cell m0 (the unique cell of univ \ filled) and a filled cell p0!
    have hmiss1 : ((Finset.univ : Finset (Fin 3 × Fin 3)) \ filled).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin, hfilled8]
    obtain ⟨m0, hm0eq⟩ := card_eq_one.mp hmiss1
    have hfilled_iff : ∀ p : Fin 3 × Fin 3, p ∈ filled ↔ p ≠ m0 := fun p => by
      constructor
      · intro hp h; exact (mem_sdiff.mp (hm0eq ▸ mem_singleton_self m0)).2 (h ▸ hp)
      · intro hne; by_contra hnf
        exact hne (mem_singleton.mp (hm0eq ▸ mem_sdiff.mpr ⟨mem_univ p, hnf⟩))
    -- Pick p0 = (m0.1 + 1, m0.2 + 1) ∈ filled, get D* ∈ C0 containing z(p0)!
    let p0 : Fin 3 × Fin 3 := (m0.1 + 1, m0.2 + 1)
    have hp0 : p0 ∈ filled := (hfilled_iff p0).mpr fun h => by
      have h1 : m0.1 + 1 = m0.1 := congrArg Prod.fst h
      revert h1; generalize m0.1 = x; fin_cases x <;> decide
    obtain ⟨B0, hB0, z0, hz0Z, hB0eq⟩ := hcell_z p0 hp0
    obtain ⟨Dstar, hDstar, hz0D⟩ := hC0_covZ z0 hz0Z
    -- Prove EVERY p ∈ filled has its z(p) ∈ Dstar! (In Fin 3 × Fin 3 \ {m0}, every p ≠ m0 has a path of <= 3 diag hops from p0!)
    have hall_in_Dstar : ∀ p ∈ filled, ∀ B ∈ Cg, ∀ z ∈ Z, B = {ax p.1, by_ p.2, z} → z ∈ Dstar := by
      -- Helper: any p with p.1 ≠ p0.1 ∧ p.2 ≠ p0.2 is 1 hop from p0!
      have hhop1 : ∀ p ∈ filled, p.1 ≠ p0.1 → p.2 ≠ p0.2 →
          ∀ B ∈ Cg, ∀ z ∈ Z, B = {ax p.1, by_ p.2, z} → z ∈ Dstar := fun p hp h1 h2 B hB z hz hBeq =>
        hdiag_sameD p0 hp0 p hp h1.symm h2.symm Dstar hDstar ⟨B0, hB0, z0, hz0Z, hB0eq, hz0D⟩ B hB z hz hBeq
      -- Wait: every cell p ≠ m0 is either p0, or 1 diag hop from p0, or 2 diag hops from p0, or 3 diag hops from p0!
      -- Specifically:
      --   p1 = (m0.1 + 2, m0.2 + 2) is 1 hop from p0!
      --   p2 = (m0.1 + 2, m0.2) is 1 hop from p0!
      --   p3 = (m0.1, m0.2 + 2) is 1 hop from p0!
      --   (m0.1 + 1, m0.2) is 1 hop from p3!
      --   (m0.1, m0.2 + 1) is 1 hop from p2!
      --   (m0.1 + 1, m0.2 + 2) is 1 hop from (m0.1, m0.2 + 1)!
      --   (m0.1 + 2, m0.2 + 1) is 1 hop from (m0.1 + 1, m0.2)!
      have hne_add : ∀ x : Fin 3, x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 1 ≠ x + 2 := fun x => by fin_cases x <;> decide
      have hf_ne : ∀ a1 a2 : Fin 3, (a1, a2) ≠ m0 → (a1, a2) ∈ filled := fun a1 a2 h => (hfilled_iff _).mpr h
      let q2 : Fin 3 × Fin 3 := (m0.1 + 2, m0.2)
      let q3 : Fin 3 × Fin 3 := (m0.1, m0.2 + 2)
      let r1 : Fin 3 × Fin 3 := (m0.1 + 1, m0.2)
      let r2 : Fin 3 × Fin 3 := (m0.1, m0.2 + 1)
      have hq2 : q2 ∈ filled := hf_ne _ _ fun h => (hne_add m0.1).2.1 (congrArg Prod.fst h)
      have hq3 : q3 ∈ filled := hf_ne _ _ fun h => (hne_add m0.2).2.1 (congrArg Prod.snd h)
      have hr1 : r1 ∈ filled := hf_ne _ _ fun h => (hne_add m0.1).1 (congrArg Prod.fst h)
      have hr2 : r2 ∈ filled := hf_ne _ _ fun h => (hne_add m0.2).1 (congrArg Prod.snd h)
      obtain ⟨Bq2, hBq2, zq2, hzq2, hBq2e⟩ := hcell_z q2 hq2
      obtain ⟨Bq3, hBq3, zq3, hzq3, hBq3e⟩ := hcell_z q3 hq3
      obtain ⟨Br1, hBr1, zr1, hzr1, hBr1e⟩ := hcell_z r1 hr1
      obtain ⟨Br2, hBr2, zr2, hzr2, hBr2e⟩ := hcell_z r2 hr2
      have hz_q2 : zq2 ∈ Dstar := hhop1 q2 hq2 (hne_add m0.1).2.2.symm (hne_add m0.2).1.symm Bq2 hBq2 zq2 hzq2 hBq2e
      have hz_q3 : zq3 ∈ Dstar := hhop1 q3 hq3 (hne_add m0.1).1.symm (hne_add m0.2).2.2.symm Bq3 hBq3 zq3 hzq3 hBq3e
      have hz_r1 : zr1 ∈ Dstar := hdiag_sameD q3 hq3 r1 hr1 (hne_add m0.1).1.symm (hne_add m0.2).2.1 Dstar hDstar
        ⟨Bq3, hBq3, zq3, hzq3, hBq3e, hz_q3⟩ Br1 hBr1 zr1 hzr1 hBr1e
      have hz_r2 : zr2 ∈ Dstar := hdiag_sameD q2 hq2 r2 hr2 (hne_add m0.1).2.1 (hne_add m0.2).1.symm Dstar hDstar
        ⟨Bq2, hBq2, zq2, hzq2, hBq2e, hz_q2⟩ Br2 hBr2 zr2 hzr2 hBr2e
      intro p hp B hB z hz hBeq
      -- Case split on (p.1 - m0.1, p.2 - m0.2) ∈ Fin 3 × Fin 3!
      have hcases : p = p0 ∨ p = (m0.1 + 2, m0.2 + 2) ∨ p = q2 ∨ p = q3 ∨ p = r1 ∨ p = r2 ∨
          p = (m0.1 + 1, m0.2 + 2) ∨ p = (m0.1 + 2, m0.2 + 1) := by
        have hpm := (hfilled_iff p).mp hp
        rcases p with ⟨i, j⟩; rcases m0 with ⟨mi, mj⟩
        have hi : i = mi ∨ i = mi + 1 ∨ i = mi + 2 := by fin_cases i <;> fin_cases mi <;> decide
        have hj : j = mj ∨ j = mj + 1 ∨ j = mj + 2 := by fin_cases j <;> fin_cases mj <;> decide
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        · exact absurd rfl hpm
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · exact Or.inr (Or.inl rfl)
      rcases hcases with rfl | h | rfl | rfl | rfl | rfl | h | h
      · -- p = p0 => B = B0 => z = z0 ∈ Dstar!
        have hB_in : B ∈ cell p0.1 p0.2 :=
          mem_filter.mpr ⟨hB, hBeq ▸ mem_insert_self _ _, hBeq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩
        have hB0_in : B0 ∈ cell p0.1 p0.2 :=
          mem_filter.mpr ⟨hB0, hB0eq ▸ mem_insert_self _ _, hB0eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩
        have hBe : B = B0 := card_le_one.mp (hcell_le1 p0.1 p0.2) B hB_in B0 hB0_in
        have hzm : z ∈ B0 := hBe ▸ hBeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        rw [hB0eq] at hzm
        rcases mem_insert.mp hzm with rfl | h1
        · exact absurd (mem_union_left _ (mem_of_mem_erase (hax_m p0.1))) (mem_sdiff.mp hz).2
        · rcases mem_insert.mp h1 with rfl | h2
          · exact absurd (mem_union_right _ (mem_of_mem_erase (hby_m p0.2))) (mem_sdiff.mp hz).2
          · exact (mem_singleton.mp h2) ▸ hz0D
      · rw [h] at hp hBeq
        exact hhop1 _ hp (hne_add m0.1).2.2.symm (hne_add m0.2).2.2.symm B hB z hz hBeq
      · exact hhop1 q2 hq2 (hne_add m0.1).2.2.symm (hne_add m0.2).1.symm B hB z hz hBeq
      · exact hhop1 q3 hq3 (hne_add m0.1).1.symm (hne_add m0.2).2.2.symm B hB z hz hBeq
      · exact hdiag_sameD q3 hq3 r1 hr1 (hne_add m0.1).1.symm (hne_add m0.2).2.1 Dstar hDstar
          ⟨Bq3, hBq3, zq3, hzq3, hBq3e, hz_q3⟩ B hB z hz hBeq
      · exact hdiag_sameD q2 hq2 r2 hr2 (hne_add m0.1).2.1 (hne_add m0.2).1.symm Dstar hDstar
          ⟨Bq2, hBq2, zq2, hzq2, hBq2e, hz_q2⟩ B hB z hz hBeq
      · rw [h] at hp hBeq
        exact hdiag_sameD r2 hr2 _ hp (hne_add m0.1).1.symm (hne_add m0.2).2.2 Dstar hDstar
          ⟨Br2, hBr2, zr2, hzr2, hBr2e, hz_r2⟩ B hB z hz hBeq
      · rw [h] at hp hBeq
        exact hdiag_sameD r1 hr1 _ hp (hne_add m0.1).2.2 (hne_add m0.2).1.symm Dstar hDstar
          ⟨Br1, hBr1, zr1, hzr1, hBr1e, hz_r1⟩ B hB z hz hBeq
    -- Now ALL 8 blocks of Cg hit Dstar.erase v0 (card 2)! So some z ∈ Dstar.erase v0 lies in >= 4 blocks of Cg PLUS Dstar => d_C(z) >= 5!
    have hCg_cov : Cg ⊆ (Dstar.erase v0).biUnion fun z => Cg.filter fun B => z ∈ B := fun B hB => by
      obtain ⟨x, hxm, y, hym, z, hzZ, hBeq⟩ := hCg_struct B hB
      let p : Fin 3 × Fin 3 := (ea ⟨x, hxm⟩, eb ⟨y, hym⟩)
      have hp : p ∈ filled := mem_filter.mpr ⟨mem_univ p, ⟨B, mem_filter.mpr ⟨hB, by simp [p, ax, hBeq], by simp [p, by_, hBeq]⟩⟩⟩
      have hBeq' : B = {ax p.1, by_ p.2, z} := by simp [p, ax, by_, hBeq]
      have hzD : z ∈ Dstar := hall_in_Dstar p hp B hB z hzZ hBeq'
      have hzv : z ≠ v0 := fun h => (mem_sdiff.mp hzZ).2 (h ▸ mem_union_left _ hv0a)
      exact mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hzv, hzD⟩, mem_filter.mpr ⟨hB, hBeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    have hterm_le3 : ∀ z ∈ Dstar.erase v0, (Cg.filter fun B => z ∈ B).card ≤ 3 := fun z hz => by
      have hsub : insert Dstar (Cg.filter fun B => z ∈ B) ⊆ C.filter fun B => z ∈ B :=
        insert_subset (mem_filter.mpr ⟨(mem_filter.mp hDstar).1, mem_of_mem_erase hz⟩)
          (fun B hB => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩)
      have hnot : Dstar ∉ Cg.filter fun B => z ∈ B := fun h => (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp hDstar).2
      have hle := (card_le_card hsub).trans (hCv_le4 z)
      rw [card_insert_of_notMem hnot] at hle; omega
    have hle6 := (card_le_card hCg_cov).trans (card_biUnion_le.trans
      ((sum_le_sum hterm_le3).trans (by rw [sum_const, (hC0_subZ Dstar hDstar).2, smul_eq_mul])))
    omega
  · -- SUBCASE B: C0.card = 2, filled.card = 9 (ALL 9 cells of Fin 3 × Fin 3 are filled!)!
    have hCg_le9 : Cg.card ≤ 9 := by rw [ha4, hb4'] at hCg_le; exact hCg_le
    have hC02 : C0.card = 2 := by omega
    have hfilled9 : filled.card = 9 := by omega
    have hfilled_all : ∀ p : Fin 3 × Fin 3, p ∈ filled := fun p =>
      (eq_univ_of_card filled (by rw [Fintype.card_prod, Fintype.card_fin, hfilled9])).symm ▸ mem_univ p
    -- Extract the 2 blocks D1, D2 ∈ C0! Their union (D1 \ {v0}) ∪ (D2 \ {v0}) = U4 ⊆ Z has card 4!
    obtain ⟨D1, D2, hD12, hC0eq⟩ := card_eq_two.mp hC02
    have hD1 : D1 ∈ C0 := hC0eq ▸ mem_insert_self D1 {D2}
    have hD2 : D2 ∈ C0 := hC0eq ▸ mem_insert_of_mem (mem_singleton_self D2)
    let U4 : Block13 := (D1.erase v0) ∪ (D2.erase v0)
    have hU4_card : U4.card = 4 := by
      rw [card_union_of_disjoint (hC0_disj hD1 hD2 hD12), (hC0_subZ D1 hD1).2, (hC0_subZ D2 hD2).2]
    -- Choose canonical B(i, j) ∈ Cg and z(i, j) ∈ Z for each (i, j) : Fin 3 × Fin 3!
    let getB (i j : Fin 3) : Block13 := (hcell_z (i, j) (hfilled_all (i, j))).choose
    have hgetB_spec : ∀ i j, getB i j ∈ Cg ∧ ∃ z ∈ Z, getB i j = {ax i, by_ j, z} := fun i j =>
      (hcell_z (i, j) (hfilled_all (i, j))).choose_spec
    let getZ (i j : Fin 3) : Fin 13 := (hgetB_spec i j).2.choose
    have hgetZ_Z : ∀ i j, getZ i j ∈ Z := fun i j => (hgetB_spec i j).2.choose_spec.1
    have hgetB_eq : ∀ i j, getB i j = {ax i, by_ j, getZ i j} := fun i j => (hgetB_spec i j).2.choose_spec.2
    -- Note getZ is injective on every row AND every column (by hlin on {ax i, z} or {by_ j, z})!
    have hZ_row_inj : ∀ i j1 j2, j1 ≠ j2 → getZ i j1 ≠ getZ i j2 := fun i j1 j2 hne heq => by
      have hBne : getB i j1 ≠ getB i j2 := fun h => by
        have h2c : 2 ≤ (getB i j1 ∩ b).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hgetB_eq i j1 ▸ mem_insert_of_mem (mem_insert_self _ _), mem_of_mem_erase (hby_m j1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hgetB_eq i j2 ▸ mem_insert_of_mem (mem_insert_self _ _), mem_of_mem_erase (hby_m j2)⟩)))
          rw [card_pair (fun h' => hne (hby_inj h'))] at this; exact this
        have := hlin (getB i j1) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i j1).1).1)).1 b (mem_filter.mp hbL).1
          (fun h' => hbC (h' ▸ (mem_filter.mp (hgetB_spec i j1).1).1)); omega
      have haxz : ax i ≠ getZ i j1 := fun h => (mem_sdiff.mp (hgetZ_Z i j1)).2 (h ▸ mem_union_left _ (mem_of_mem_erase (hax_m i)))
      have h2c : 2 ≤ (getB i j1 ∩ getB i j2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hgetB_eq i j1 ▸ mem_insert_self _ _, hgetB_eq i j2 ▸ mem_insert_self _ _⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgetB_eq i j1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            heq ▸ hgetB_eq i j2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
        rw [card_pair haxz] at this; exact this
      have := hlin (getB i j1) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i j1).1).1)).1
        (getB i j2) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i j2).1).1)).1 hBne; omega
    have hZ_col_inj : ∀ i1 i2 j, i1 ≠ i2 → getZ i1 j ≠ getZ i2 j := fun i1 i2 j hne heq => by
      have hBne : getB i1 j ≠ getB i2 j := fun h => by
        have h2c : 2 ≤ (getB i1 j ∩ a).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hgetB_eq i1 j ▸ mem_insert_self _ _, mem_of_mem_erase (hax_m i1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hgetB_eq i2 j ▸ mem_insert_self _ _, mem_of_mem_erase (hax_m i2)⟩)))
          rw [card_pair (fun h' => hne (hax_inj h'))] at this; exact this
        have := hlin (getB i1 j) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i1 j).1).1)).1 a (mem_filter.mp haL).1
          (fun h' => haC (h' ▸ (mem_filter.mp (hgetB_spec i1 j).1).1)); omega
      have hbyz : by_ j ≠ getZ i1 j := fun h => (mem_sdiff.mp (hgetZ_Z i1 j)).2 (h ▸ mem_union_right _ (mem_of_mem_erase (hby_m j)))
      have h2c : 2 ≤ (getB i1 j ∩ getB i2 j).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hgetB_eq i1 j ▸ mem_insert_of_mem (mem_insert_self _ _),
            hgetB_eq i2 j ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgetB_eq i1 j ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
            heq ▸ hgetB_eq i2 j ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
        rw [card_pair hbyz] at this; exact this
      have := hlin (getB i1 j) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i1 j).1).1)).1
        (getB i2 j) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i2 j).1).1)).1 hBne; omega
    -- Claim 1: EVERY (i, j) has getZ i j ∈ U4!
    -- Proof: suppose getZ i j ∉ U4. For ANY (i', j') with i' ≠ i ∧ j' ≠ j:
    --   if getZ i' j' ≠ getZ i j, then by hCg_diag_hit_C0, BOTH D1 and D2 must contain getZ i' j' (since neither contains getZ i j!),
    --   contradicting D1 ∩ D2 = {v0}!
    --   So ALL FOUR cells (i', j') with i' ≠ i, j' ≠ j MUST have getZ i' j' = getZ i j, contradicting hZ_row_inj on the 2 columns j' ≠ j!
    have hall_U4 : ∀ i j : Fin 3, getZ i j ∈ U4 := by
      intro i j; by_contra hnot
      have hnotD1 : getZ i j ∉ D1 := fun h => hnot (mem_union_left _ (mem_erase.mpr ⟨fun h' => (mem_sdiff.mp (hgetZ_Z i j)).2 (h' ▸ mem_union_left _ hv0a), h⟩))
      have hnotD2 : getZ i j ∉ D2 := fun h => hnot (mem_union_right _ (mem_erase.mpr ⟨fun h' => (mem_sdiff.mp (hgetZ_Z i j)).2 (h' ▸ mem_union_left _ hv0a), h⟩))
      have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
      have hne2 : j + 1 ≠ j := by fin_cases j <;> decide
      have hne3 : j + 2 ≠ j := by fin_cases j <;> decide
      have hne23 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
      have hforce : ∀ j' : Fin 3, j' ≠ j → getZ (i + 1) j' = getZ i j := fun j' hj' => by
        by_contra hne
        have h1 := hCg_diag_hit_C0 (getB i j) (hgetB_spec i j).1 (getB (i + 1) j') (hgetB_spec (i + 1) j').1
          (ax i) (by_ j) (getZ i j) (ax (i + 1)) (by_ j') (getZ (i + 1) j')
          (hax_m i) (hby_m j) (hgetZ_Z i j) (hgetB_eq i j) (hax_m (i + 1)) (hby_m j') (hgetZ_Z (i + 1) j') (hgetB_eq (i + 1) j')
          (fun h => hne1.symm (hax_inj h)) (fun h => hj'.symm (hby_inj h)) (Ne.symm hne) D1 hD1
        have h2 := hCg_diag_hit_C0 (getB i j) (hgetB_spec i j).1 (getB (i + 1) j') (hgetB_spec (i + 1) j').1
          (ax i) (by_ j) (getZ i j) (ax (i + 1)) (by_ j') (getZ (i + 1) j')
          (hax_m i) (hby_m j) (hgetZ_Z i j) (hgetB_eq i j) (hax_m (i + 1)) (hby_m j') (hgetZ_Z (i + 1) j') (hgetB_eq (i + 1) j')
          (fun h => hne1.symm (hax_inj h)) (fun h => hj'.symm (hby_inj h)) (Ne.symm hne) D2 hD2
        have hzD1 : getZ (i + 1) j' ∈ D1 := h1.resolve_left hnotD1
        have hzD2 : getZ (i + 1) j' ∈ D2 := h2.resolve_left hnotD2
        exact disjoint_left.mp (hC0_disj hD1 hD2 hD12)
          (mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hgetZ_Z (i + 1) j')).2 (h ▸ mem_union_left _ hv0a), hzD1⟩)
          (mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hgetZ_Z (i + 1) j')).2 (h ▸ mem_union_left _ hv0a), hzD2⟩)
      exact hZ_row_inj (i + 1) (j + 1) (j + 2) hne23 ((hforce (j + 1) hne2).trans (hforce (j + 2) hne3).symm)
    -- Claim 2: NO transversal {(0, σ 0), (1, σ 1), (2, σ 2)} can have 3 pairwise DISTINCT getZ values (else ind3 -> contradicts hCfree)!
    have hno_trans_3 : ∀ σ : Equiv.Perm (Fin 3), ¬ (getZ 0 (σ 0) ≠ getZ 1 (σ 1) ∧ getZ 0 (σ 0) ≠ getZ 2 (σ 2) ∧ getZ 1 (σ 1) ≠ getZ 2 (σ 2)) := by
      rintro σ ⟨h01, h02, h12⟩
      have hdisj : ∀ i1 i2 : Fin 3, i1 ≠ i2 → getZ i1 (σ i1) ≠ getZ i2 (σ i2) → Disjoint (getB i1 (σ i1)) (getB i2 (σ i2)) := by
        intro i1 i2 hi hz
        refine disjoint_left.mpr fun v hv1 hv2 => ?_
        rw [hgetB_eq i1 (σ i1)] at hv1; rw [hgetB_eq i2 (σ i2)] at hv2
        have hdisj_ab : ∀ u ∈ a.erase v0, ∀ w ∈ b.erase v0, u ≠ w := fun u hu w hw heq => by
          have h2c : 2 ≤ (a ∩ b).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hu, heq ▸ mem_of_mem_erase hw⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
            rw [card_pair (ne_of_mem_erase hu)] at this; exact this
          have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
        have hne_aZ : ∀ u ∈ a.erase v0, ∀ z ∈ Z, u ≠ z := fun u hu z hz' heq =>
          (mem_sdiff.mp hz').2 (heq ▸ mem_union_left _ (mem_of_mem_erase hu))
        have hne_bZ : ∀ w ∈ b.erase v0, ∀ z ∈ Z, w ≠ z := fun w hw z hz' heq =>
          (mem_sdiff.mp hz').2 (heq ▸ mem_union_right _ (mem_of_mem_erase hw))
        rcases mem_insert.mp hv1 with rfl | h1'
        · rcases mem_insert.mp hv2 with h2' | h2'
          · exact hi (hax_inj h2')
          · rcases mem_insert.mp h2' with h2'' | h2''
            · exact hdisj_ab _ (hax_m i1) _ (hby_m (σ i2)) h2''
            · exact hne_aZ _ (hax_m i1) _ (hgetZ_Z i2 (σ i2)) (mem_singleton.mp h2'')
        · rcases mem_insert.mp h1' with rfl | h1''
          · rcases mem_insert.mp hv2 with h2' | h2'
            · exact hdisj_ab _ (hax_m i2) _ (hby_m (σ i1)) h2'.symm
            · rcases mem_insert.mp h2' with h2'' | h2''
              · exact hi (σ.injective (hby_inj h2''))
              · exact hne_bZ _ (hby_m (σ i1)) _ (hgetZ_Z i2 (σ i2)) (mem_singleton.mp h2'')
          · rw [mem_singleton.mp h1''] at hv2
            rcases mem_insert.mp hv2 with h2' | h2'
            · exact hne_aZ _ (hax_m i2) _ (hgetZ_Z i1 (σ i1)) h2'.symm
            · rcases mem_insert.mp h2' with h2'' | h2''
              · exact hne_bZ _ (hby_m (σ i2)) _ (hgetZ_Z i1 (σ i1)) h2''.symm
              · exact hz (mem_singleton.mp h2'')
      have hneB : ∀ i1 i2 : Fin 3, i1 ≠ i2 → getB i1 (σ i1) ≠ getB i2 (σ i2) := fun i1 i2 hi heq => by
        have h2c : 2 ≤ (getB i1 (σ i1) ∩ a).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hgetB_eq i1 (σ i1) ▸ mem_insert_self _ _, mem_of_mem_erase (hax_m i1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hgetB_eq i2 (σ i2) ▸ mem_insert_self _ _, mem_of_mem_erase (hax_m i2)⟩)))
          rw [card_pair (fun h => hi (hax_inj h))] at this; exact this
        have := hlin (getB i1 (σ i1)) (mem_filter.mp (hCL (mem_filter.mp (hgetB_spec i1 (σ i1)).1).1)).1 a (mem_filter.mp haL).1
          (fun h => haC (h ▸ (mem_filter.mp (hgetB_spec i1 (σ i1)).1).1)); omega
      exact hCfree (getB 0 (σ 0)) (mem_filter.mp (hgetB_spec 0 (σ 0)).1).1
        (getB 1 (σ 1)) (mem_filter.mp (hgetB_spec 1 (σ 1)).1).1
        (getB 2 (σ 2)) (mem_filter.mp (hgetB_spec 2 (σ 2)).1).1
        (hneB 0 1 (by decide)) (hneB 0 2 (by decide)) (hneB 1 2 (by decide))
        (hdisj 0 1 (by decide) h01) (hdisj 0 2 (by decide) h02) (hdisj 1 2 (by decide) h12)
    -- FINITE COMBINATORIAL CONTRADICTION on a 3×3 Latin-row-col array valued in U4 (card 4):
    -- Sum over z ∈ U4 of #cells(z) = 9, so some z1 ∈ U4 appears >= 3 times (at 3 cells in distinct rows AND cols, i.e. a permutation τ)!
    have hex_z1 : ∃ z1 ∈ U4, 3 ≤ (Finset.univ.filter fun p : Fin 3 × Fin 3 => getZ p.1 p.2 = z1).card := by
      by_contra hall; push Not at hall
      have hsum : ∑ z ∈ U4, (Finset.univ.filter fun p : Fin 3 × Fin 3 => getZ p.1 p.2 = z).card = 9 := by
        have h1 : (Finset.univ : Finset (Fin 3 × Fin 3)) = U4.biUnion fun z => Finset.univ.filter fun p : Fin 3 × Fin 3 => getZ p.1 p.2 = z := by
          ext p; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
          exact ⟨getZ p.1 p.2, hall_U4 p.1 p.2, rfl⟩
        have hd : Set.PairwiseDisjoint (↑U4) (fun z => Finset.univ.filter fun p : Fin 3 × Fin 3 => getZ p.1 p.2 = z) := by
          intro x _ y _ hne; rw [Function.onFun, disjoint_left]
          intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hc := congrArg Finset.card h1
        rw [card_biUnion hd, card_univ, Fintype.card_prod, Fintype.card_fin] at hc; exact hc.symm
      have hle8 := (sum_le_sum fun z hz => Nat.le_of_lt_succ (hall z hz)).trans (by rw [sum_const, hU4_card, smul_eq_mul])
      omega
    obtain ⟨z1, hz1U, hz1_3⟩ := hex_z1
    -- Since getZ is row- and col-injective, each row i ∈ Fin 3 has a unique col f(i) with getZ i (f i) = z1, and f is a permutation!
    have hf_row : ∀ i : Fin 3, ∃ j : Fin 3, getZ i j = z1 := by
      intro i; by_contra hno; push Not at hno
      have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 => getZ p.1 p.2 = z1) ⊆
          ((Finset.univ : Finset (Fin 3)).erase i).biUnion fun i' =>
            Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 = i' ∧ getZ p.1 p.2 = z1 := fun p hp => by
        have hpi : p.1 ≠ i := fun h => hno p.2 (h ▸ (mem_filter.mp hp).2)
        exact mem_biUnion.mpr ⟨p.1, mem_erase.mpr ⟨hpi, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hp).2⟩⟩
      have hterm : ∀ i' ∈ (Finset.univ : Finset (Fin 3)).erase i,
          (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 = i' ∧ getZ p.1 p.2 = z1).card ≤ 1 := fun i' _ =>
        card_le_one.mpr fun p1 h1 p2 h2 => by
          have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
          have h12 : p1.1 = p2.1 := hp1.1.trans hp2.1.symm
          have h22 : p1.2 = p2.2 := by
            by_contra hne; exact hZ_row_inj p1.1 p1.2 p2.2 hne (hp1.2.trans (h12 ▸ hp2.2).symm)
          exact Prod.ext h12 h22
      have hle2 := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, mul_one])))
      omega
    let f : Fin 3 → Fin 3 := fun i => (hf_row i).choose
    have hf_spec : ∀ i, getZ i (f i) = z1 := fun i => (hf_row i).choose_spec
    have hf_inj : Function.Injective f := fun i1 i2 heq => by
      by_contra hne; exact hZ_col_inj i1 i2 (f i1) hne ((hf_spec i1).trans (heq ▸ (hf_spec i2)).symm)
    let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hτ : ∀ i, getZ i (τ i) = z1 := hf_spec
    -- Look at the shifted transversal σ_1(i) = τ(i + 1) (3 cells, NONE has value z1!):
    -- By hno_trans_3 on σ_1, two of {getZ 0 (τ 1), getZ 1 (τ 2), getZ 2 (τ 0)} MUST be equal (call it z2 ≠ z1)!
    -- WLOG (checking all 3 equal pairs!) if getZ a0 (τ (a0+1)) = getZ (a0+1) (τ (a0+2)) = z2:
    -- Look at the transversal T = {(a0, τ (a0+1)), (a0+1, τ a0), (a0+2, τ (a0+2))}:
    --   - (a0, τ (a0+1)) has value z2 (≠ z1)
    --   - (a0+2, τ (a0+2)) has value z1
    --   - (a0+1, τ a0) is in row (a0+1) (where (a0+1, τ (a0+1)) has z1 and (a0+1, τ (a0+2)) has z2!),
    --     so by hZ_row_inj, getZ (a0+1) (τ a0) ∉ {z1, z2}!!
    --   => T HAS 3 PAIRWISE DISTINCT VALUES, CONTRADICTING hno_trans_3!!
    let shift1 : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
    let σ1 : Equiv.Perm (Fin 3) := shift1.trans τ
    have hσ1_eq : getZ 0 (τ 1) = getZ 1 (τ 2) ∨ getZ 1 (τ 2) = getZ 2 (τ 0) ∨ getZ 2 (τ 0) = getZ 0 (τ 1) := by
      by_contra hno; push Not at hno
      exact hno_trans_3 σ1 ⟨by simpa [σ1, shift1] using hno.1, by simpa [σ1, shift1] using hno.2.2.symm,
        by simpa [σ1, shift1] using hno.2.1⟩
    -- Helper: given a0 : Fin 3 with getZ a0 (τ (a0 + 1)) = getZ (a0 + 1) (τ (a0 + 2)), derive False!
    have hkill_pair : ∀ a0 : Fin 3, getZ a0 (τ (a0 + 1)) = getZ (a0 + 1) (τ (a0 + 2)) → False := fun a0 heq => by
      let sw : Equiv.Perm (Fin 3) := Equiv.swap a0 (a0 + 1)
      let σT : Equiv.Perm (Fin 3) := sw.trans τ
      have hne1 : a0 ≠ a0 + 1 := by fin_cases a0 <;> decide
      have hne2 : a0 ≠ a0 + 2 := by fin_cases a0 <;> decide
      have hne3 : a0 + 1 ≠ a0 + 2 := by fin_cases a0 <;> decide
      have hv_a0 : getZ a0 (σT a0) = getZ a0 (τ (a0 + 1)) := by simp [σT, sw]
      have hv_a1 : getZ (a0 + 1) (σT (a0 + 1)) = getZ (a0 + 1) (τ a0) := by simp [σT, sw]
      have hv_a2 : getZ (a0 + 2) (σT (a0 + 2)) = z1 := by
        have hfix : sw (a0 + 2) = a0 + 2 := Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm
        simp [σT, hfix, hτ]
      have hz2_ne_z1 : getZ a0 (τ (a0 + 1)) ≠ z1 := by
        rw [← hτ a0]; exact hZ_row_inj a0 (τ (a0 + 1)) (τ a0) (fun h => hne1 (τ.injective h).symm)
      have hv1_ne_z1 : getZ (a0 + 1) (τ a0) ≠ z1 := by
        rw [← hτ (a0 + 1)]; exact hZ_row_inj (a0 + 1) (τ a0) (τ (a0 + 1)) (fun h => hne1 (τ.injective h))
      have hv1_ne_z2 : getZ (a0 + 1) (τ a0) ≠ getZ a0 (τ (a0 + 1)) := by
        rw [heq]; exact hZ_row_inj (a0 + 1) (τ a0) (τ (a0 + 2)) (fun h => hne2 (τ.injective h))
      -- Therefore getZ 0 (σT 0), getZ 1 (σT 1), getZ 2 (σT 2) are pairwise distinct!
      refine hno_trans_3 σT ?_
      have hpair : ∀ i j : Fin 3, i ≠ j → getZ i (σT i) ≠ getZ j (σT j) := by
        intro i j hij
        have hci : i = a0 ∨ i = a0 + 1 ∨ i = a0 + 2 := by fin_cases i <;> fin_cases a0 <;> decide
        have hcj : j = a0 ∨ j = a0 + 1 ∨ j = a0 + 2 := by fin_cases j <;> fin_cases a0 <;> decide
        rcases hci with rfl | rfl | rfl <;> rcases hcj with rfl | rfl | rfl
        · exact absurd rfl hij
        · rw [hv_a0, hv_a1]; exact hv1_ne_z2.symm
        · rw [hv_a0, hv_a2]; exact hz2_ne_z1
        · rw [hv_a1, hv_a0]; exact hv1_ne_z2
        · exact absurd rfl hij
        · rw [hv_a1, hv_a2]; exact hv1_ne_z1
        · rw [hv_a2, hv_a0]; exact hz2_ne_z1.symm
        · rw [hv_a2, hv_a1]; exact hv1_ne_z1.symm
        · exact absurd rfl hij
      exact ⟨hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide)⟩
    rcases hσ1_eq with h0 | h1 | h2
    · exact hkill_pair 0 h0
    · exact hkill_pair 1 h1
    · exact hkill_pair 2 h2





/-! ## Section 1: `k3 = 2` (`exists_7col_of_two_ind3_no_K7`) -/

/-- Helper: any family `H` of `≤ 7` blocks with `¬ HasClique H 7` either admits a proper 5-coloring
or contains a `K_6`. -/
private lemma exists_5col_or_hasClique6 (H : Finset Block13)
    (hH_le7 : H.card ≤ 7) (hno7 : ¬ HasClique H 7) :
    (∃ c : ↑H → Fin 5, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨ HasClique H 6 := by
  -- Helper: from a coloring using a merged independent set S ⊆ H and an injection on H \ S
  have hcol_of_pair : ∀ (a b : Block13), a ∈ H → b ∈ H → a ≠ b → Disjoint a b → H.card ≤ 6 →
      ∃ c : ↑H → Fin 5, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro a b ha hb hab hdisj hle6
    let R := (H.erase a).erase b
    have hR : R.card ≤ 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]; omega
    let eR : ↑R ≃ Fin R.card := R.equivFin
    refine ⟨fun X => if h : X.1 = a ∨ X.1 = b then ⟨4, by omega⟩
      else ⟨(eR ⟨X.1, mem_erase.mpr ⟨fun h2 => h (Or.inr h2), mem_erase.mpr ⟨fun h1 => h (Or.inl h1), X.2⟩⟩⟩).1,
        lt_of_lt_of_le (eR _).2 (by omega)⟩, ?_⟩
    intro A B hne hinter heq
    dsimp only at heq
    split_ifs at heq with hA hB hB'
    · rcases hA with hA1 | hA2 <;> rcases hB with hB1 | hB2
      · exact hne (Subtype.ext (hA1.trans hB1.symm))
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (hA1 ▸ (mem_inter.mp hx).1) (hB2 ▸ (mem_inter.mp hx).2)
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (hB1 ▸ (mem_inter.mp hx).2) (hA2 ▸ (mem_inter.mp hx).1)
      · exact hne (Subtype.ext (hA2.trans hB2.symm))
    · have hv := congrArg Fin.val heq; dsimp only at hv
      have := (eR ⟨B.1, mem_erase.mpr ⟨fun h2 => hB (Or.inr h2), mem_erase.mpr ⟨fun h1 => hB (Or.inl h1), B.2⟩⟩⟩).2
      omega
    · have hv := congrArg Fin.val heq; dsimp only at hv
      have := (eR ⟨A.1, mem_erase.mpr ⟨fun h2 => hA (Or.inr h2), mem_erase.mpr ⟨fun h1 => hA (Or.inl h1), A.2⟩⟩⟩).2
      omega
    · have hv : eR ⟨A.1, mem_erase.mpr ⟨fun h2 => hA (Or.inr h2), mem_erase.mpr ⟨fun h1 => hA (Or.inl h1), A.2⟩⟩⟩ =
          eR ⟨B.1, mem_erase.mpr ⟨fun h2 => hB' (Or.inr h2), mem_erase.mpr ⟨fun h1 => hB' (Or.inl h1), B.2⟩⟩⟩ :=
        Fin.ext (by simpa using congrArg Fin.val heq)
      exact hne (Subtype.ext (congrArg (Subtype.val : ↑R → Block13) (eR.injective hv)))
  have hcol_of_two_pairs : ∀ (a b c d : Block13), a ∈ H → b ∈ H → c ∈ H → d ∈ H →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → Disjoint a b → Disjoint c d →
      ∃ f : ↑H → Fin 5, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd hdab hdcd
    let R := (((H.erase a).erase b).erase c).erase d
    have hR : R.card ≤ 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcd.symm, mem_erase.mpr ⟨hbd.symm, mem_erase.mpr ⟨had.symm, hd⟩⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hc⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]; omega
    let eR : ↑R ≃ Fin R.card := R.equivFin
    refine ⟨fun X => if h1 : X.1 = a ∨ X.1 = b then ⟨3, by omega⟩
      else if h2 : X.1 = c ∨ X.1 = d then ⟨4, by omega⟩
      else ⟨(eR ⟨X.1, mem_erase.mpr ⟨fun h => h2 (Or.inr h), mem_erase.mpr ⟨fun h => h2 (Or.inl h),
        mem_erase.mpr ⟨fun h => h1 (Or.inr h), mem_erase.mpr ⟨fun h => h1 (Or.inl h), X.2⟩⟩⟩⟩⟩).1,
        lt_of_lt_of_le (eR _).2 (by omega)⟩, ?_⟩
    intro A B hne hinter heq
    dsimp only at heq
    split_ifs at heq with hA1 hB1 hB2 hA2 hB1' hB2' hB1'' hB2''
    · rcases hA1 with rfl | rfl <;> rcases hB1 with h1 | h2
      · exact hne (Subtype.ext h1.symm)
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdab (mem_inter.mp hx).1 (h2 ▸ (mem_inter.mp hx).2)
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdab (h1 ▸ (mem_inter.mp hx).2) (mem_inter.mp hx).1
      · exact hne (Subtype.ext h2.symm)
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · rcases hA2 with rfl | rfl <;> rcases hB2' with h1 | h2
      · exact hne (Subtype.ext h1.symm)
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdcd (mem_inter.mp hx).1 (h2 ▸ (mem_inter.mp hx).2)
      · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdcd (h1 ▸ (mem_inter.mp hx).2) (mem_inter.mp hx).1
      · exact hne (Subtype.ext h2.symm)
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv : eR ⟨A.1, mem_erase.mpr ⟨fun h => hA2 (Or.inr h), mem_erase.mpr ⟨fun h => hA2 (Or.inl h),
          mem_erase.mpr ⟨fun h => hA1 (Or.inr h), mem_erase.mpr ⟨fun h => hA1 (Or.inl h), A.2⟩⟩⟩⟩⟩ =
          eR ⟨B.1, mem_erase.mpr ⟨fun h => hB2'' (Or.inr h), mem_erase.mpr ⟨fun h => hB2'' (Or.inl h),
          mem_erase.mpr ⟨fun h => hB1'' (Or.inr h), mem_erase.mpr ⟨fun h => hB1'' (Or.inl h), B.2⟩⟩⟩⟩⟩ :=
        Fin.ext (by simpa using congrArg Fin.val heq)
      exact hne (Subtype.ext (congrArg (Subtype.val : ↑R → Block13) (eR.injective hv)))
  by_cases hle5 : H.card ≤ 5
  · left
    let eH : ↑H ≃ Fin H.card := H.equivFin
    refine ⟨fun X => ⟨(eH X).1, lt_of_lt_of_le (eH X).2 hle5⟩, fun A B hne _ heq => ?_⟩
    exact hne (eH.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
  · by_cases h6 : H.card = 6
    · by_cases hcl : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty
      · exact Or.inr ⟨H, subset_rfl, h6, hcl⟩
      · push Not at hcl
        obtain ⟨a, ha, b, hb, hab, hemp⟩ := hcl
        exact Or.inl (hcol_of_pair a b ha hb hab
          (disjoint_left.mpr fun x h1 h2 => notMem_empty x (hemp ▸ mem_inter.mpr ⟨h1, h2⟩)) (by omega))
    · have h7 : H.card = 7 := by omega
      have hnotcl7 : ¬ ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty := fun h => hno7 ⟨H, subset_rfl, h7, h⟩
      push Not at hnotcl7
      obtain ⟨a, ha, b, hb, hab, hab_emp⟩ := hnotcl7
      have hdab : Disjoint a b := disjoint_left.mpr fun x h1 h2 => notMem_empty x (hab_emp ▸ mem_inter.mpr ⟨h1, h2⟩)
      let H' := (H.erase a).erase b
      have hH'5 : H'.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, h7]
      by_cases hH'cl : ∀ x ∈ H', ∀ y ∈ H', x ≠ y → (x ∩ y).Nonempty
      · -- H' is a K_5!
        by_cases ha_all : ∀ x ∈ H', (a ∩ x).Nonempty
        · right
          have hanH' : a ∉ H' := fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl
          refine ⟨insert a H', insert_subset ha (fun x hx => mem_of_mem_erase (mem_of_mem_erase hx)),
            by rw [card_insert_of_notMem hanH', hH'5], ?_⟩
          intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact ha_all y hy'
          · obtain ⟨z, hz⟩ := ha_all x hx'; exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
          · exact hH'cl x hx' y hy' hxy
        · push Not at ha_all
          obtain ⟨c, hcH', hac_emp⟩ := ha_all
          have hdac : Disjoint a c := disjoint_left.mpr fun x h1 h2 => notMem_empty x (hac_emp ▸ mem_inter.mpr ⟨h1, h2⟩)
          by_cases hb_all : ∀ x ∈ H', (b ∩ x).Nonempty
          · right
            have hbnH' : b ∉ H' := fun h => ne_of_mem_erase h rfl
            refine ⟨insert b H', insert_subset hb (fun x hx => mem_of_mem_erase (mem_of_mem_erase hx)),
              by rw [card_insert_of_notMem hbnH', hH'5], ?_⟩
            intro x hx y hy hxy
            rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hb_all y hy'
            · obtain ⟨z, hz⟩ := hb_all x hx'; exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
            · exact hH'cl x hx' y hy' hxy
          · push Not at hb_all
            obtain ⟨d, hdH', hbd_emp⟩ := hb_all
            have hdbd : Disjoint b d := disjoint_left.mpr fun x h1 h2 => notMem_empty x (hbd_emp ▸ mem_inter.mpr ⟨h1, h2⟩)
            have hcH : c ∈ H := mem_of_mem_erase (mem_of_mem_erase hcH')
            have hdH : d ∈ H := mem_of_mem_erase (mem_of_mem_erase hdH')
            have hac : a ≠ c := (ne_of_mem_erase (mem_of_mem_erase hcH')).symm
            have hbc : b ≠ c := (ne_of_mem_erase hcH').symm
            have had : a ≠ d := (ne_of_mem_erase (mem_of_mem_erase hdH')).symm
            have hbd : b ≠ d := (ne_of_mem_erase hdH').symm
            by_cases hcd : c = d
            · -- {a, b, c} is an independent triple! Color {a, b, c} -> 4, H'.erase c (card 4) -> 0..3!
              left
              let R := H'.erase c
              have hR4 : R.card = 4 := by rw [card_erase_of_mem hcH', hH'5]
              let eR : ↑R ≃ Fin 4 := R.equivFin.trans (finCongr hR4)
              have hdbc : Disjoint b c := hcd ▸ hdbd
              refine ⟨fun X => if h : X.1 = a ∨ X.1 = b ∨ X.1 = c then ⟨4, by omega⟩
                else ⟨(eR ⟨X.1, mem_erase.mpr ⟨fun h3 => h (Or.inr (Or.inr h3)),
                  mem_erase.mpr ⟨fun h2 => h (Or.inr (Or.inl h2)),
                    mem_erase.mpr ⟨fun h1 => h (Or.inl h1), X.2⟩⟩⟩⟩).1,
                  lt_trans (eR _).2 (by omega)⟩, ?_⟩
              intro A B hne hinter heq
              dsimp only at heq
              split_ifs at heq with hA hB hB'
              · rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
                · exact hne (Subtype.ext (hA.trans hB.symm))
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdab (hA ▸ (mem_inter.mp hx).1) (hB ▸ (mem_inter.mp hx).2)
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdac (hA ▸ (mem_inter.mp hx).1) (hB ▸ (mem_inter.mp hx).2)
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdab (hB ▸ (mem_inter.mp hx).2) (hA ▸ (mem_inter.mp hx).1)
                · exact hne (Subtype.ext (hA.trans hB.symm))
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdbc (hA ▸ (mem_inter.mp hx).1) (hB ▸ (mem_inter.mp hx).2)
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdac (hB ▸ (mem_inter.mp hx).2) (hA ▸ (mem_inter.mp hx).1)
                · obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdbc (hB ▸ (mem_inter.mp hx).2) (hA ▸ (mem_inter.mp hx).1)
                · exact hne (Subtype.ext (hA.trans hB.symm))
              · have hv := congrArg Fin.val heq; dsimp only at hv; omega
              · have hv := congrArg Fin.val heq; dsimp only at hv; omega
              · have hv : eR ⟨A.1, mem_erase.mpr ⟨fun h3 => hA (Or.inr (Or.inr h3)),
                    mem_erase.mpr ⟨fun h2 => hA (Or.inr (Or.inl h2)), mem_erase.mpr ⟨fun h1 => hA (Or.inl h1), A.2⟩⟩⟩⟩ =
                    eR ⟨B.1, mem_erase.mpr ⟨fun h3 => hB' (Or.inr (Or.inr h3)),
                    mem_erase.mpr ⟨fun h2 => hB' (Or.inr (Or.inl h2)), mem_erase.mpr ⟨fun h1 => hB' (Or.inl h1), B.2⟩⟩⟩⟩ :=
                  Fin.ext (by simpa using congrArg Fin.val heq)
                exact hne (Subtype.ext (congrArg (Subtype.val : ↑R → Block13) (eR.injective hv)))
            · exact Or.inl (hcol_of_two_pairs a c b d ha hcH hb hdH hac hab had hbc.symm hcd hbd hdac hdbd)
      · push Not at hH'cl
        obtain ⟨c, hcH', d, hdH', hcd, hcd_emp⟩ := hH'cl
        have hdcd : Disjoint c d := disjoint_left.mpr fun x h1 h2 => notMem_empty x (hcd_emp ▸ mem_inter.mpr ⟨h1, h2⟩)
        exact Or.inl (hcol_of_two_pairs a b c d ha hb
          (mem_of_mem_erase (mem_of_mem_erase hcH')) (mem_of_mem_erase (mem_of_mem_erase hdH'))
          hab (ne_of_mem_erase (mem_of_mem_erase hcH')).symm (ne_of_mem_erase (mem_of_mem_erase hdH')).symm
          (ne_of_mem_erase hcH').symm (ne_of_mem_erase hdH').symm hcd hdab hdcd)

set_option maxHeartbeats 1200000 in
/-- If `L_3` (`|L_3| ≤ 13`, `n_4 ≤ 2`) has `¬ HasClique L_3 7` and contains two disjoint independent
triples `I1, I2`, then `L_3` admits a proper 7-coloring. -/
private lemma exists_7col_of_two_ind3_no_K7 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno7 : ¬ HasClique (L.filter fun b => 3 ≤ b.card) 7)
    (I1 I2 : Finset Block13)
    (hI1sub : I1 ⊆ L.filter fun b => 3 ≤ b.card) (hI1_3 : I1.card = 3)
    (hI1_disj : ∀ a ∈ I1, ∀ b ∈ I1, a ≠ b → Disjoint a b)
    (hI2sub : I2 ⊆ L.filter fun b => 3 ≤ b.card) (hI2_3 : I2.card = 3)
    (hI2_disj : ∀ a ∈ I2, ∀ b ∈ I2, a ≠ b → Disjoint a b)
    (hI12 : Disjoint I1 I2) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∃ c : Fin 7, 3 ≤ (Finset.univ.filter fun B => c3 B = c).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let H := L3 \ (I1 ∪ I2)
  have hH_le7 : H.card ≤ 7 := by
    have hsub : I1 ∪ I2 ⊆ L3 := union_subset hI1sub hI2sub
    have h1 := card_sdiff_of_subset hsub
    rw [card_union_of_disjoint hI12, hI1_3, hI2_3] at h1
    dsimp only [H, L3] at *; omega
  have hno7H : ¬ HasClique H 7 := fun h => hno7 (hasClique_mono sdiff_subset h)
  rcases exists_5col_or_hasClique6 H hH_le7 hno7H with ⟨f, hf⟩ | ⟨C6, hC6H, hC6_6, hC6int⟩
  · -- H is 5-colorable! Give I1 color 5, I2 color 6!
    have hI1_sub_f : (Finset.univ.filter fun B : ↑L3 => B.1 ∈ I1).card = 3 := by
      rw [← hI1_3]
      refine card_bij (fun B _ => B.1) (fun B hB => (mem_filter.mp hB).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hI1sub hb⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
    refine ⟨fun X => if h1 : X.1 ∈ I1 then ⟨5, by omega⟩
      else if h2 : X.1 ∈ I2 then ⟨6, by omega⟩
      else ⟨(f ⟨X.1, mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩⟩).1,
        lt_trans (f _).2 (by omega)⟩, ?_, ⟨⟨5, by omega⟩, by
        refine hI1_sub_f.ge.trans (card_le_card fun B hB => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only; rw [dif_pos (mem_filter.mp hB).2]⟩⟩
    intro A B hne hinter heq
    dsimp only at heq
    split_ifs at heq with hA1 hB1 hB2 hA2 hB1' hB2' hB1'' hB2''
    · obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp (hI1_disj A.1 hA1 B.1 hB1 (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp (hI2_disj A.1 hA2 B.1 hB2' (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hAH : A.1 ∈ H := mem_sdiff.mpr ⟨A.2, fun hu => by rcases mem_union.mp hu with h | h; exact hA1 h; exact hA2 h⟩
      have hBH : B.1 ∈ H := mem_sdiff.mpr ⟨B.2, fun hu => by rcases mem_union.mp hu with h | h; exact hB1'' h; exact hB2'' h⟩
      have hv : f ⟨A.1, hAH⟩ = f ⟨B.1, hBH⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
      exact hf ⟨A.1, hAH⟩ ⟨B.1, hBH⟩ (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑H → Block13) h))) hinter hv
  · -- H contains a K_6 = C6!
    let e6 : ↑C6 ≃ Fin 6 := C6.equivFin.trans (finCongr hC6_6)
    let B6 (c : Fin 6) : Block13 := (e6.symm c).1
    have hB6_mem : ∀ c, B6 c ∈ C6 := fun c => (e6.symm c).2
    have hB6_inj : Function.Injective B6 := fun c1 c2 h => e6.symm.injective (Subtype.ext h)
    have hC6L : C6 ⊆ L3 := hC6H.trans sdiff_subset
    -- Every block X ∈ L3 \ C6 is disjoint from at least one B6 c (else insert X C6 is K_7!)
    have hex_disj_C6 : ∀ X ∈ L3, X ∉ C6 → ∃ c : Fin 6, Disjoint X (B6 c) := fun X hXL hXnC => by
      by_contra hall; push Not at hall
      refine hno7 ⟨insert X C6, insert_subset hXL hC6L, by rw [card_insert_of_notMem hXnC, hC6_6], ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · by_contra hnd
        have hdisj : Disjoint a (B6 (e6 ⟨b, hb'⟩)) := by
          have : B6 (e6 ⟨b, hb'⟩) = b := by simp [B6]
          rw [this]; exact disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
        exact hall (e6 ⟨b, hb'⟩) hdisj
      · by_contra hnd
        have hdisj : Disjoint b (B6 (e6 ⟨a, ha'⟩)) := by
          have : B6 (e6 ⟨a, ha'⟩) = a := by simp [B6]
          rw [this]; exact disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩
        exact hall (e6 ⟨a, ha'⟩) hdisj
      · exact hC6int a ha' b hb' hab
    have hC6_disj_I1 : Disjoint C6 I1 := disjoint_left.mpr fun B h1 h2 => (mem_sdiff.mp (hC6H h1)).2 (mem_union_left _ h2)
    have hC6_disj_I2 : Disjoint C6 I2 := disjoint_left.mpr fun B h1 h2 => (mem_sdiff.mp (hC6H h1)).2 (mem_union_right _ h2)
    by_cases hH6 : H = C6
    · -- H = C6: color C6 -> e6, I1 -> 6, each B ∈ I2 -> any c : Fin 6 with Disjoint B (B6 c)!
      have hI2_col : ∀ B : Block13, B ∈ I2 → ∃ c : Fin 6, Disjoint B (B6 c) := fun B hB =>
        hex_disj_C6 B (hI2sub hB) (fun h => disjoint_left.mp hC6_disj_I2 h hB)
      have hI1_sub_f : (Finset.univ.filter fun B : ↑L3 => B.1 ∈ I1).card = 3 := by
        rw [← hI1_3]
        refine card_bij (fun B _ => B.1) (fun B hB => (mem_filter.mp hB).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hI1sub hb⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
      refine ⟨fun X => if hC : X.1 ∈ C6 then ⟨(e6 ⟨X.1, hC⟩).1, lt_trans (e6 _).2 (by omega)⟩
        else if h1 : X.1 ∈ I1 then ⟨6, by omega⟩
        else ⟨((hI2_col X.1 (by
          by_contra h2; exact hC (hH6 ▸ mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩))).choose).1,
          lt_trans (Fin.is_lt _) (by omega)⟩, ?_, ⟨⟨6, by omega⟩, by
        refine hI1_sub_f.ge.trans (card_le_card fun B hB => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        have hBI1 : B.1 ∈ I1 := (mem_filter.mp hB).2
        have hBnC : B.1 ∉ C6 := fun h => disjoint_left.mp hC6_disj_I1 h hBI1
        dsimp only; rw [dif_neg hBnC, dif_pos hBI1]⟩⟩
      intro A B hne hinter heq
      dsimp only at heq
      split_ifs at heq with hAC hBC hB1 hA1 hBC' hB1' hBC'' hB1''
      · exact hne (Subtype.ext (congrArg (Subtype.val : ↑C6 → Block13) (e6.injective (Fin.ext (by simpa using congrArg Fin.val heq)))))
      · have hv := congrArg Fin.val heq; dsimp only at hv; have := (e6 ⟨A.1, hAC⟩).2; omega
      · have hB2 : B.1 ∈ I2 := by
          by_contra h2; exact hBC (hH6 ▸ mem_sdiff.mpr ⟨B.2, fun hu => by rcases mem_union.mp hu with h | h; exact hB1 h; exact h2 h⟩)
        have hdisj := (hI2_col B.1 hB2).choose_spec
        have hceq : e6 ⟨A.1, hAC⟩ = (hI2_col B.1 hB2).choose := Fin.ext (by simpa using congrArg Fin.val heq)
        have hBeq : B6 (e6 ⟨A.1, hAC⟩) = A.1 := by simp [B6]
        rw [← hceq, hBeq] at hdisj
        obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
      · have hv := congrArg Fin.val heq; dsimp only at hv; have := (e6 ⟨B.1, hBC'⟩).2; omega
      · obtain ⟨x, hx⟩ := hinter
        exact disjoint_left.mp (hI1_disj A.1 hA1 B.1 hB1' (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · have hB2 : B.1 ∈ I2 := by
          by_contra h2; exact hBC' (hH6 ▸ mem_sdiff.mpr ⟨B.2, fun hu => by rcases mem_union.mp hu with h | h; exact hB1' h; exact h2 h⟩)
        have hv := congrArg Fin.val heq; dsimp only at hv; have := ((hI2_col B.1 hB2).choose).2; omega
      · have hA2 : A.1 ∈ I2 := by
          by_contra h2; exact hAC (hH6 ▸ mem_sdiff.mpr ⟨A.2, fun hu => by rcases mem_union.mp hu with h | h; exact hA1 h; exact h2 h⟩)
        have hdisj := (hI2_col A.1 hA2).choose_spec
        have hceq : (hI2_col A.1 hA2).choose = e6 ⟨B.1, hBC''⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
        have hBeq : B6 (e6 ⟨B.1, hBC''⟩) = B.1 := by simp [B6]
        rw [hceq, hBeq] at hdisj
        obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · have hA2 : A.1 ∈ I2 := by
          by_contra h2; exact hAC (hH6 ▸ mem_sdiff.mpr ⟨A.2, fun hu => by rcases mem_union.mp hu with h | h; exact hA1 h; exact h2 h⟩)
        have hv := congrArg Fin.val heq; dsimp only at hv; have := ((hI2_col A.1 hA2).choose).2; omega
      · have hA2 : A.1 ∈ I2 := by
          by_contra h2; exact hAC (hH6 ▸ mem_sdiff.mpr ⟨A.2, fun hu => by rcases mem_union.mp hu with h | h; exact hA1 h; exact h2 h⟩)
        have hB2 : B.1 ∈ I2 := by
          by_contra h2; exact hBC'' (hH6 ▸ mem_sdiff.mpr ⟨B.2, fun hu => by rcases mem_union.mp hu with h | h; exact hB1'' h; exact h2 h⟩)
        obtain ⟨x, hx⟩ := hinter
        exact disjoint_left.mp (hI2_disj A.1 hA2 B.1 hB2 (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · -- H \ C6 has card 1 = {D}!
      have hHC_card : (H \ C6).card = 1 := by
        have h1 := card_sdiff_of_subset hC6H
        have hpos : 0 < (H \ C6).card := by
          rw [card_pos]; by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
          exact hH6 (eq_of_subset_of_card_le hC6H (by
            have := card_sdiff_of_subset hC6H; rw [hem, card_empty] at this; omega)).symm
        omega
      obtain ⟨D, hDeq⟩ := card_eq_one.mp hHC_card
      have hDm : D ∈ H \ C6 := hDeq ▸ mem_singleton_self D
      have hDH : D ∈ H := (mem_sdiff.mp hDm).1
      have hDnC6 : D ∉ C6 := (mem_sdiff.mp hDm).2
      have hDL3 : D ∈ L3 := (mem_sdiff.mp hDH).1
      have hDnI1 : D ∉ I1 := fun h => (mem_sdiff.mp hDH).2 (mem_union_left _ h)
      have hDnI2 : D ∉ I2 := fun h => (mem_sdiff.mp hDH).2 (mem_union_right _ h)
      have hH_eq : H = insert D C6 := (eq_of_subset_of_card_le (insert_subset hDH hC6H) (by
        have := card_sdiff_of_subset hC6H; rw [card_insert_of_notMem hDnC6, hC6_6] at *; omega)).symm
      let avD : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => Disjoint D (B6 c)
      have havD_pos : avD.Nonempty := by
        obtain ⟨c, hc⟩ := hex_disj_C6 D hDL3 hDnC6; exact ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
      by_cases hgood : ∃ cD ∈ avD, ∀ B ∈ I2, ∃ c : Fin 6, Disjoint B (B6 c) ∧ (c = cD → Disjoint B D)
      · obtain ⟨cD, hcD, hI2ok⟩ := hgood
        have hdisj_DcD : Disjoint D (B6 cD) := (mem_filter.mp hcD).2
        have hI1_sub_f : (Finset.univ.filter fun B : ↑L3 => B.1 ∈ I1).card = 3 := by
          rw [← hI1_3]
          refine card_bij (fun B _ => B.1) (fun B hB => (mem_filter.mp hB).2)
            (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hI1sub hb⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
        refine ⟨fun X => if hC : X.1 ∈ C6 then ⟨(e6 ⟨X.1, hC⟩).1, lt_trans (e6 _).2 (by omega)⟩
          else if hD : X.1 = D then ⟨cD.1, lt_trans cD.2 (by omega)⟩
          else if h1 : X.1 ∈ I1 then ⟨6, by omega⟩
          else ⟨((hI2ok X.1 (by
            by_contra h2
            have hXH : X.1 ∈ H := mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩
            rw [hH_eq] at hXH; rcases mem_insert.mp hXH with rfl | h'; exact hD rfl; exact hC h')).choose).1,
            lt_trans (Fin.is_lt _) (by omega)⟩, ?_, ⟨⟨6, by omega⟩, by
          refine hI1_sub_f.ge.trans (card_le_card fun B hB => mem_filter.mpr ⟨mem_univ _, ?_⟩)
          have hBI1 : B.1 ∈ I1 := (mem_filter.mp hB).2
          have hBnC : B.1 ∉ C6 := fun h => disjoint_left.mp hC6_disj_I1 h hBI1
          have hBnD : B.1 ≠ D := fun h => hDnI1 (h ▸ hBI1)
          dsimp only; rw [dif_neg hBnC, dif_neg hBnD, dif_pos hBI1]⟩⟩
        intro A B hne hinter heq
        dsimp only at heq
        have hgetI2 : ∀ X : ↑L3, X.1 ∉ C6 → X.1 ≠ D → X.1 ∉ I1 → X.1 ∈ I2 := fun X hC hD h1 => by
          by_contra h2
          have hXH : X.1 ∈ H := mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩
          rw [hH_eq] at hXH; rcases mem_insert.mp hXH with h' | h'; exact hD h'; exact hC h'
        split_ifs at heq with hAC hBC hBD hB1 hAD hBC' hBD' hB1' hA1 hBC'' hBD'' hB1'' hBC''' hBD''' hB1'''
        · exact hne (Subtype.ext (congrArg (Subtype.val : ↑C6 → Block13) (e6.injective (Fin.ext (by simpa using congrArg Fin.val heq)))))
        · have hceq : e6 ⟨A.1, hAC⟩ = cD := Fin.ext (by simpa using congrArg Fin.val heq)
          have hBeq : B6 (e6 ⟨A.1, hAC⟩) = A.1 := by simp [B6]
          have hdisj : Disjoint D A.1 := hBeq ▸ hceq ▸ hdisj_DcD
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (hBD ▸ (mem_inter.mp hx).2) (mem_inter.mp hx).1
        · have hv := congrArg Fin.val heq; dsimp only at hv; have := (e6 ⟨A.1, hAC⟩).2; omega
        · have hB2 := hgetI2 B hBC hBD hB1
          have hspec := (hI2ok B.1 hB2).choose_spec
          have hceq : e6 ⟨A.1, hAC⟩ = (hI2ok B.1 hB2).choose := Fin.ext (by simpa using congrArg Fin.val heq)
          have hBeq : B6 (e6 ⟨A.1, hAC⟩) = A.1 := by simp [B6]
          have hdisj : Disjoint B.1 A.1 := hBeq ▸ hceq ▸ hspec.1
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (mem_inter.mp hx).1
        · have hceq : cD = e6 ⟨B.1, hBC'⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
          have hBeq : B6 (e6 ⟨B.1, hBC'⟩) = B.1 := by simp [B6]
          have hdisj : Disjoint D B.1 := hBeq ▸ hceq ▸ hdisj_DcD
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (hAD ▸ (mem_inter.mp hx).1) (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hAD.trans hBD'.symm))
        · have hv := congrArg Fin.val heq; dsimp only at hv; have := cD.2; omega
        · have hB2 := hgetI2 B hBC' hBD' hB1'
          have hspec := (hI2ok B.1 hB2).choose_spec
          have hceq : (hI2ok B.1 hB2).choose = cD := Fin.ext (by simpa using (congrArg Fin.val heq).symm)
          have hdisj : Disjoint B.1 D := hspec.2 hceq
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).2 (hAD ▸ (mem_inter.mp hx).1)
        · have hv := congrArg Fin.val heq; dsimp only at hv; have := (e6 ⟨B.1, hBC''⟩).2; omega
        · have hv := congrArg Fin.val heq; dsimp only at hv; have := cD.2; omega
        · obtain ⟨x, hx⟩ := hinter
          exact disjoint_left.mp (hI1_disj A.1 hA1 B.1 hB1'' (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · have hB2 := hgetI2 B hBC'' hBD'' hB1''
          have hv := congrArg Fin.val heq; dsimp only at hv; have := ((hI2ok B.1 hB2).choose).2; omega
        · have hA2 := hgetI2 A hAC hAD hA1
          have hspec := (hI2ok A.1 hA2).choose_spec
          have hceq : (hI2ok A.1 hA2).choose = e6 ⟨B.1, hBC'''⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
          have hBeq : B6 (e6 ⟨B.1, hBC'''⟩) = B.1 := by simp [B6]
          have hdisj : Disjoint A.1 B.1 := hBeq ▸ hceq ▸ hspec.1
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · have hA2 := hgetI2 A hAC hAD hA1
          have hspec := (hI2ok A.1 hA2).choose_spec
          have hceq : (hI2ok A.1 hA2).choose = cD := Fin.ext (by simpa using congrArg Fin.val heq)
          have hdisj : Disjoint A.1 D := hspec.2 hceq
          obtain ⟨x, hx⟩ := hinter; exact disjoint_left.mp hdisj (mem_inter.mp hx).1 (hBD''' ▸ (mem_inter.mp hx).2)
        · have hA2 := hgetI2 A hAC hAD hA1
          have hv := congrArg Fin.val heq; dsimp only at hv; have := ((hI2ok A.1 hA2).choose).2; omega
        · have hA2 := hgetI2 A hAC hAD hA1
          have hB2 := hgetI2 B hBC''' hBD''' hB1'''
          obtain ⟨x, hx⟩ := hinter
          exact disjoint_left.mp (hI2_disj A.1 hA2 B.1 hB2 (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · -- OBSTRUCTION: ∀ cD ∈ avD, ∃ B ∈ I2 avoiding ONLY B6 cD and hitting ALL other B6 c AND D!
        exfalso
        push Not at hgood
        have hbad : ∀ cD ∈ avD, ∃ B ∈ I2, Disjoint B (B6 cD) ∧ (B ∩ D).Nonempty ∧
            ∀ c : Fin 6, c ≠ cD → (B ∩ B6 c).Nonempty := fun cD hcD => by
          obtain ⟨B, hBI2, hall⟩ := hgood cD hcD
          have hhit_ne : ∀ c : Fin 6, c ≠ cD → (B ∩ B6 c).Nonempty := fun c hne => by
            by_contra hnd
            exact hne (hall c (disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)).1
          obtain ⟨c0, hc0⟩ := hex_disj_C6 B (hI2sub hBI2) (fun h => disjoint_left.mp hC6_disj_I2 h hBI2)
          have hc0eq : c0 = cD := by
            by_contra hne; obtain ⟨x, hx⟩ := hhit_ne c0 hne
            exact disjoint_left.mp hc0 (mem_inter.mp hx).1 (mem_inter.mp hx).2
          have hBD : (B ∩ D).Nonempty := by
            by_contra hnd; exact (hall cD (hc0eq ▸ hc0)).2 (disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
          exact ⟨B, hBI2, hc0eq ▸ hc0, hBD, hhit_ne⟩
        -- Injection avD → I2 gives avD.card ≤ 3!
        let fB (cD : ↑avD) : Block13 := (hbad cD.1 cD.2).choose
        have hfB_spec : ∀ cD : ↑avD, fB cD ∈ I2 ∧ Disjoint (fB cD) (B6 cD.1) ∧ (fB cD ∩ D).Nonempty ∧
            ∀ c : Fin 6, c ≠ cD.1 → (fB cD ∩ B6 c).Nonempty := fun cD => (hbad cD.1 cD.2).choose_spec
        have hfB_inj : Function.Injective fB := fun x y heq => by
          by_contra hne
          have hne1 : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
          obtain ⟨z, hz⟩ := (hfB_spec x).2.2.2 y.1 hne1.symm
          exact disjoint_left.mp (heq ▸ (hfB_spec y).2.1) (mem_inter.mp hz).1 (mem_inter.mp hz).2
        have havD_le3 : avD.card ≤ 3 := by
          have hsub : Finset.univ.image fB ⊆ I2 := fun B hB => by obtain ⟨x, _, rfl⟩ := mem_image.mp hB; exact (hfB_spec x).1
          have hle := card_le_card hsub
          rw [card_image_of_injective _ hfB_inj, card_univ, Fintype.card_coe, hI2_3] at hle; exact hle
        have havD_ge1 : 1 ≤ avD.card := card_pos.mpr havD_pos
        -- Split into avD.card = 1, 2, 3!
        by_cases h1 : avD.card = 1
        · obtain ⟨cD, hcDeq⟩ := card_eq_one.mp h1
          have hcDm : cD ∈ avD := hcDeq ▸ mem_singleton_self cD
          obtain ⟨B, hBI2, _, hBD, hBhit⟩ := hbad cD hcDm
          -- (C6.erase (B6 cD)) ∪ {D, B} is a K_7 in L3!
          have hD_hit_rest : ∀ c : Fin 6, c ≠ cD → (D ∩ B6 c).Nonempty := fun c hne => by
            by_contra hnd
            have hcm : c ∈ avD := mem_filter.mpr ⟨mem_univ c, disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
            exact hne (mem_singleton.mp (hcDeq ▸ hcm))
          have hDB_ne : D ≠ B := fun h => hDnI2 (h ▸ hBI2)
          have hBnC6 : B ∉ C6 := fun h => disjoint_left.mp hC6_disj_I2 h hBI2
          refine hno7 ⟨insert D (insert B (C6.erase (B6 cD))),
            insert_subset hDL3 (insert_subset (hI2sub hBI2) (fun x hx => hC6L (mem_of_mem_erase hx))),
            by rw [card_insert_of_notMem (by simp [hDB_ne, hDnC6]),
                   card_insert_of_notMem (fun h => hBnC6 (mem_of_mem_erase h)),
                   card_erase_of_mem (hB6_mem cD), hC6_6], ?_⟩
          intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · rcases mem_insert.mp hy' with rfl | hy''
            · obtain ⟨z, hz⟩ := hBD; exact ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
            · have hye : e6 ⟨y, mem_of_mem_erase hy''⟩ ≠ cD := fun h => ne_of_mem_erase hy'' (by simpa [B6] using congrArg B6 h)
              simpa [B6] using hD_hit_rest (e6 ⟨y, mem_of_mem_erase hy''⟩) hye
          · rcases mem_insert.mp hx' with rfl | hx''
            · exact hBD
            · have hxe : e6 ⟨x, mem_of_mem_erase hx''⟩ ≠ cD := fun h => ne_of_mem_erase hx'' (by simpa [B6] using congrArg B6 h)
              obtain ⟨z, hz⟩ := hD_hit_rest (e6 ⟨x, mem_of_mem_erase hx''⟩) hxe
              exact ⟨z, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
          · rcases mem_insert.mp hx' with rfl | hx'' <;> rcases mem_insert.mp hy' with rfl | hy''
            · exact absurd rfl hxy
            · have hye : e6 ⟨y, mem_of_mem_erase hy''⟩ ≠ cD := fun h => ne_of_mem_erase hy'' (by simpa [B6] using congrArg B6 h)
              simpa [B6] using hBhit (e6 ⟨y, mem_of_mem_erase hy''⟩) hye
            · have hxe : e6 ⟨x, mem_of_mem_erase hx''⟩ ≠ cD := fun h => ne_of_mem_erase hx'' (by simpa [B6] using congrArg B6 h)
              obtain ⟨z, hz⟩ := hBhit (e6 ⟨x, mem_of_mem_erase hx''⟩) hxe
              exact ⟨z, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hz).2, (mem_inter.mp hz).1⟩⟩
            · exact hC6int x (mem_of_mem_erase hx'') y (mem_of_mem_erase hy'') hxy
        · by_cases h2 : avD.card = 2
          · -- C_5 = [B6 c1, B1, B2, B6 c2, D] + K_4 = (C6.erase (B6 c1)).erase (B6 c2) -> no_C5_K4_of_n4_le_2!
            obtain ⟨c1, c2, hc12, hav_eq⟩ := card_eq_two.mp h2
            have hc1m : c1 ∈ avD := hav_eq ▸ mem_insert_self c1 {c2}
            have hc2m : c2 ∈ avD := hav_eq ▸ mem_insert_of_mem (mem_singleton_self c2)
            let B1 := fB ⟨c1, hc1m⟩
            let B2 := fB ⟨c2, hc2m⟩
            have hB1s := hfB_spec ⟨c1, hc1m⟩
            have hB2s := hfB_spec ⟨c2, hc2m⟩
            have hB12 : B1 ≠ B2 := fun h => hc12 (congrArg Subtype.val (hfB_inj h))
            have hB12_disj : Disjoint B1 B2 := hI2_disj B1 hB1s.1 B2 hB2s.1 hB12
            let cyc : Fin 5 → Block13 := fun i =>
              match i.1 with
              | 0 => B6 c1 | 1 => B1 | 2 => B2 | 3 => B6 c2 | _ => D
            let K4 := (C6.erase (B6 c1)).erase (B6 c2)
            have hK4_card : K4.card = 4 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hc12 (hB6_inj h).symm, hB6_mem c2⟩),
                  card_erase_of_mem (hB6_mem c1), hC6_6]
            have hD_hit_K4 : ∀ k ∈ K4, (k ∩ D).Nonempty := fun k hk => by
              have hkC := mem_of_mem_erase (mem_of_mem_erase hk)
              have hkc1 : e6 ⟨k, hkC⟩ ≠ c1 := fun h => ne_of_mem_erase (mem_of_mem_erase hk) (by simpa [B6] using congrArg B6 h)
              have hkc2 : e6 ⟨k, hkC⟩ ≠ c2 := fun h => ne_of_mem_erase hk (by simpa [B6] using congrArg B6 h)
              by_contra hnd
              have hm : e6 ⟨k, hkC⟩ ∈ avD := mem_filter.mpr ⟨mem_univ _, by
                have hBk : B6 (e6 ⟨k, hkC⟩) = k := by simp [B6]
                rw [hBk]; exact disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩⟩
              rw [hav_eq] at hm; simp [hkc1, hkc2] at hm
            refine no_C5_K4_of_n4_le_2 L hlin hb4 hn4 cyc ?_ ?_ ?_ ?_ K4
              (fun k hk => hC6L (mem_of_mem_erase (mem_of_mem_erase hk))) hK4_card ?_
              (fun x hx y hy hxy => hC6int x (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy)) hxy) ?_
            · intro i; fin_cases i
              · exact hC6L (hB6_mem c1)
              · exact hI2sub hB1s.1
              · exact hI2sub hB2s.1
              · exact hC6L (hB6_mem c2)
              · exact hDL3
            · intro i j heq
              have hne_C_I2 : ∀ c B, B ∈ I2 → B6 c ≠ B := fun c B hB h => disjoint_left.mp hC6_disj_I2 (hB6_mem c) (h ▸ hB)
              have hne_C_D : ∀ c, B6 c ≠ D := fun c h => hDnC6 (h ▸ hB6_mem c)
              have hne_I2_D : ∀ B, B ∈ I2 → B ≠ D := fun B hB h => hDnI2 (h ▸ hB)
              fin_cases i <;> fin_cases j <;> simp [cyc] at heq ⊢
              all_goals first
                | exact absurd heq (hne_C_I2 c1 B1 hB1s.1) | exact absurd heq (hne_C_I2 c1 B2 hB2s.1)
                | exact absurd heq (fun h => hc12 (hB6_inj h)) | exact absurd heq (hne_C_D c1)
                | exact absurd heq (hne_C_I2 c1 B1 hB1s.1).symm | exact absurd heq hB12
                | exact absurd heq (hne_C_I2 c2 B1 hB1s.1).symm | exact absurd heq (hne_I2_D B1 hB1s.1)
                | exact absurd heq (hne_C_I2 c1 B2 hB2s.1).symm | exact absurd heq hB12.symm
                | exact absurd heq (hne_C_I2 c2 B2 hB2s.1).symm | exact absurd heq (hne_I2_D B2 hB2s.1)
                | exact absurd heq (fun h => hc12 (hB6_inj h).symm) | exact absurd heq (hne_C_I2 c2 B1 hB1s.1)
                | exact absurd heq (hne_C_I2 c2 B2 hB2s.1) | exact absurd heq (hne_C_D c2)
                | exact absurd heq (hne_C_D c1).symm | exact absurd heq (hne_I2_D B1 hB1s.1).symm
                | exact absurd heq (hne_I2_D B2 hB2s.1).symm | exact absurd heq (hne_C_D c2).symm
            · intro i; fin_cases i
              · exact hB1s.2.1.symm
              · exact hB12_disj
              · exact hB2s.2.1
              · exact (mem_filter.mp hc2m).2.symm
              · exact (mem_filter.mp hc1m).2
            · intro i; fin_cases i
              · obtain ⟨x, hx⟩ := hB2s.2.2.2 c1 hc12; exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
              · exact hB1s.2.2.2 c2 hc12.symm
              · exact hB2s.2.2.1
              · exact hC6int (B6 c2) (hB6_mem c2) (B6 c1) (hB6_mem c1) (fun h => hc12 (hB6_inj h).symm)
              · obtain ⟨x, hx⟩ := hB1s.2.2.1; exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
            · intro k hk i; fin_cases i
              · exact ne_of_mem_erase (mem_of_mem_erase hk)
              · exact fun h => disjoint_left.mp hC6_disj_I2 (mem_of_mem_erase (mem_of_mem_erase hk)) (h ▸ hB1s.1)
              · exact fun h => disjoint_left.mp hC6_disj_I2 (mem_of_mem_erase (mem_of_mem_erase hk)) (h ▸ hB2s.1)
              · exact ne_of_mem_erase hk
              · exact fun h : k = D => hDnC6 (h ▸ mem_of_mem_erase (mem_of_mem_erase hk))
            · intro k hk i
              have hkC := mem_of_mem_erase (mem_of_mem_erase hk)
              have hkc1 : e6 ⟨k, hkC⟩ ≠ c1 := fun h => ne_of_mem_erase (mem_of_mem_erase hk) (by simpa [B6] using congrArg B6 h)
              have hkc2 : e6 ⟨k, hkC⟩ ≠ c2 := fun h => ne_of_mem_erase hk (by simpa [B6] using congrArg B6 h)
              fin_cases i
              · exact hC6int k hkC (B6 c1) (hB6_mem c1) (ne_of_mem_erase (mem_of_mem_erase hk))
              · obtain ⟨x, hx⟩ := hB1s.2.2.2 (e6 ⟨k, hkC⟩) hkc1
                exact ⟨x, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
              · obtain ⟨x, hx⟩ := hB2s.2.2.2 (e6 ⟨k, hkC⟩) hkc2
                exact ⟨x, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
              · exact hC6int k hkC (B6 c2) (hB6_mem c2) (ne_of_mem_erase hk)
              · exact hD_hit_K4 k hk
          · -- avD.card = 3 -> no_K6_D_I2_av3_of_n4_le_2!
            have h3 : avD.card = 3 := by omega
            let eav : ↑avD ≃ Fin 3 := avD.equivFin.trans (finCongr h3)
            let b3 (i : Fin 3) : Block13 := B6 (eav.symm i).1
            let a3 (i : Fin 3) : Block13 := fB (eav.symm i)
            let K3 : Finset Block13 := C6 \ Finset.univ.image b3
            have hb3_sub : Finset.univ.image b3 ⊆ C6 := fun x hx => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hB6_mem _
            have hb3_inj : Function.Injective b3 := fun i j h => eav.symm.injective (Subtype.ext (hB6_inj h))
            have hK3_card : K3.card = 3 := by
              rw [card_sdiff_of_subset hb3_sub, card_image_of_injective _ hb3_inj, card_univ, Fintype.card_fin, hC6_6]
            have hK3_not_av : ∀ k (hk : k ∈ K3), e6 ⟨k, (mem_sdiff.mp hk).1⟩ ∉ avD := fun k hk hm => by
              have hmem : k ∈ Finset.univ.image b3 := mem_image.mpr ⟨eav ⟨e6 ⟨k, (mem_sdiff.mp hk).1⟩, hm⟩, mem_univ _, by simp [b3, B6]⟩
              exact (mem_sdiff.mp hk).2 hmem
            refine no_K6_D_I2_av3_of_n4_le_2 L hlin hb4 hn4 b3 a3 D
              (fun i => hC6L (hB6_mem _)) (fun i => hI2sub (hfB_spec _).1) hDL3
              (fun i j hij => hC6int (b3 i) (hB6_mem _) (b3 j) (hB6_mem _) (fun h => hij (hb3_inj h)))
              (fun i j hij => hI2_disj (a3 i) (hfB_spec _).1 (a3 j) (hfB_spec _).1 (fun h => hij (eav.symm.injective (hfB_inj h))))
              (fun i => (mem_filter.mp (eav.symm i).2).2)
              (fun i => let ⟨x, hx⟩ := (hfB_spec (eav.symm i)).2.2.1; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
              (fun i => (hfB_spec (eav.symm i)).2.1)
              (fun i j hij => (hfB_spec (eav.symm i)).2.2.2 (eav.symm j).1 (fun h => hij (eav.symm.injective (Subtype.ext h)).symm))
              K3 (fun k hk => hC6L (mem_sdiff.mp hk).1) hK3_card
              (fun x hx y hy hxy => hC6int x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy)
              (fun k hk i => hC6int k (mem_sdiff.mp hk).1 (b3 i) (hB6_mem _)
                (fun h => (mem_sdiff.mp hk).2 (h ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)))
              (fun k hk i => by
                have hkC := (mem_sdiff.mp hk).1
                have hne : e6 ⟨k, hkC⟩ ≠ (eav.symm i).1 := fun h => hK3_not_av k hk (h ▸ (eav.symm i).2)
                obtain ⟨x, hx⟩ := (hfB_spec (eav.symm i)).2.2.2 (e6 ⟨k, hkC⟩) hne
                exact ⟨x, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
              (fun k hk => by
                by_contra hnd
                have hkC := (mem_sdiff.mp hk).1
                refine hK3_not_av k hk (mem_filter.mpr ⟨mem_univ _, ?_⟩)
                have hBk : B6 (e6 ⟨k, hkC⟩) = k := by simp [B6]
                rw [hBk]; exact disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩)
              (fun k hk i h => (mem_sdiff.mp hk).2 (h ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩))
              (fun k hk i h => disjoint_left.mp hC6_disj_I2 (mem_sdiff.mp hk).1 (h ▸ (hfB_spec (eav.symm i)).1))
              (fun k hk h => hDnC6 (h ▸ (mem_sdiff.mp hk).1))

/-! ## Section 2: Unified Tutte + Ramsey (`k = 7` for `|H| ≤ 13` and `k = 6` for `|H| ≤ 10`) -/

set_option maxHeartbeats 1200000 in
/-- Unified Tutte step: for `H ⊆ L_3` with `¬ HasClique L_3 7` and either `(k = 7, |H| ≤ 13)`
or `(k = 6, |H| ≤ 10)`, either `H` is `k`-colorable or `H` contains an independent triple. -/
private lemma tutte_ind3_or_col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (H : Finset Block13) (hHL : H ⊆ L.filter fun b => 3 ≤ b.card)
    (hno7 : ¬ HasClique H 7)
    (k : ℕ) (hk : (k = 7 ∧ H.card ≤ 13) ∨ (k = 6 ∧ H.card ≤ 10)) :
    (∃ c : ↑H → Fin k, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨
    (∃ I ⊆ H, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint a b) := by
  by_contra hboth; rw [not_or] at hboth
  obtain ⟨hnocol, hnoind3⟩ := hboth
  -- H is Ind3Free!
  have hHfree : Ind3Free H := fun a ha b hb c hc hab hac hbc hdab hdac hdbc => by
    refine hnoind3 ⟨{a, b, c}, insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),
      by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc], ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · rcases mem_insert.mp hy' with rfl | hy''; exact hdab; rw [mem_singleton.mp hy'']; exact hdac
    · rcases mem_insert.mp hx' with rfl | hx''; exact hdab.symm; rw [mem_singleton.mp hx'']; exact hdac.symm
    · rcases mem_insert.mp hx' with rfl | hx'' <;> rcases mem_insert.mp hy' with rfl | hy''
      · exact absurd rfl hxy
      · rw [mem_singleton.mp hy'']; exact hdbc
      · rw [mem_singleton.mp hx'']; exact hdbc.symm
      · rw [mem_singleton.mp hx'', mem_singleton.mp hy''] at hxy; exact absurd rfl hxy
  -- Run Tutte on the disjointness graph G of H with d = 2 * k - H.card!
  let G : SimpleGraph ↑H := {
    Adj := fun a b => Disjoint a.1 b.1 ∧ a ≠ b
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩
  }
  have hH_le_2k : H.card ≤ 2 * k := by rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  let d : ℕ := 2 * k - H.card
  -- Since hnocol, Tutte's condition must fail for some S : Finset ↑H!
  have hex_S : ∃ S : Finset ↑H,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑H)).coe
      S.card + d < ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset ↑H)}).ncard := by
    by_contra hall; push Not at hall
    obtain ⟨M, hM, huncov⟩ := tutte_cover_with_deficiency G Finset.univ d (fun S => not_lt.mp (hall S))
    exact hnocol (exists_col_of_disj_matching H k G (fun _ _ => Iff.rfl) M hM (by dsimp only [d] at huncov; omega))
  obtain ⟨S, hSbad⟩ := hex_S
  let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑H)).coe
  let Vrem := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑H)).verts
  have hodd_gt : S.card + d < GS.oddComponents.ncard := by
    have hsub : {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset ↑H)} ⊆ GS.oddComponents := fun _ h => h.1
    exact lt_of_lt_of_le hSbad (Set.ncard_le_ncard hsub (Set.toFinite _))
  -- Cardinality of Vrem = H.card - S.card!
  have hVrem_card : Fintype.card Vrem = H.card - S.card := by
    have h1 : Vrem = ((Finset.univ \ S : Finset ↑H) : Set ↑H) := by
      ext x; simp [Vrem]
    rw [← Nat.card_eq_fintype_card, h1, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_coe]
  -- Parity: GS.oddComponents.ncard ≡ Fintype.card Vrem = H.card - S.card (mod 2)!
  have hpar : GS.oddComponents.ncard % 2 = (H.card - S.card) % 2 := by
    have hodd := SimpleGraph.odd_ncard_oddComponents (G := GS)
    rw [Nat.card_eq_fintype_card, hVrem_card] at hodd
    by_cases h1 : Odd GS.oddComponents.ncard
    · have h2 := hodd.mp h1; rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
    · have h2 : ¬ Odd (H.card - S.card) := fun h => h1 (hodd.mpr h)
      rw [Nat.not_odd_iff_even] at h1 h2; rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
  have hS_le_H : S.card ≤ H.card := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_coe])
  have hmt_add_q : (H.card - S.card) + GS.oddComponents.ncard ≥ 2 * k + 2 := by
    dsimp only [d] at hodd_gt; omega
  -- Lift each connected component c : GS.ConnectedComponent to a Finset Block13!
  let compSet (c : GS.ConnectedComponent) : Finset Block13 :=
    (Finset.univ.filter fun x : Vrem => GS.connectedComponentMk x = c).image fun x => x.1.1
  have hcomp_sub : ∀ c, compSet c ⊆ H := fun c B hB => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hB; exact x.1.2
  have hcomp_card : ∀ c, (compSet c).card = (Finset.univ.filter fun x : Vrem => GS.connectedComponentMk x = c).card := fun c =>
    card_image_of_injective _ fun x y h => Subtype.ext (Subtype.ext h)
  have hcomp_nonempty : ∀ c, 1 ≤ (compSet c).card := fun c => by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    rw [hcomp_card]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx⟩⟩
  have hcomp_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset GS.ConnectedComponent)) compSet := by
    intro c1 _ c2 _ hne; rw [Function.onFun, disjoint_left]
    intro B h1 h2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1; obtain ⟨x2, hx2, heq⟩ := mem_image.mp h2
    have hx12 : x1 = x2 := Subtype.ext (Subtype.ext heq.symm)
    exact hne ((mem_filter.mp hx1).2.symm.trans (hx12 ▸ (mem_filter.mp hx2).2))
  -- Distinct components are COMPLETELY INTERSECTING!
  have hcomp_inter : ∀ c1 c2 : GS.ConnectedComponent, c1 ≠ c2 →
      ∀ B1 ∈ compSet c1, ∀ B2 ∈ compSet c2, (B1 ∩ B2).Nonempty := by
    intro c1 c2 hne B1 h1 B2 h2
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp h2
    by_contra hnd
    have hdisj : Disjoint x1.1.1 x2.1.1 := disjoint_left.mpr fun z hz1 hz2 => hnd ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
    have hxne : x1.1 ≠ x2.1 := fun h => hne ((mem_filter.mp hx1).2.symm.trans ((Subtype.ext h) ▸ (mem_filter.mp hx2).2))
    have hadj : GS.Adj x1 x2 := SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨by simp, x1.2.2, by simp, x2.2.2, show G.Adj x1.1 x2.1 from ⟨hdisj, hxne⟩⟩)
    have heq : GS.connectedComponentMk x1 = GS.connectedComponentMk x2 :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hne ((mem_filter.mp hx1).2.symm.trans (heq.trans (mem_filter.mp hx2).2))
  -- Sum of |compSet c| = H.card - S.card, and sum of odd indicator = GS.oddComponents.ncard!
  have hsum_card : ∑ c : GS.ConnectedComponent, (compSet c).card = H.card - S.card := by
    rw [← hVrem_card]
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Vrem => GS.connectedComponentMk x)
      (s := (Finset.univ : Finset Vrem)) (t := (Finset.univ : Finset GS.ConnectedComponent)) (fun _ _ => mem_univ _)
    rw [card_univ] at h1; rw [h1]
    exact sum_congr rfl fun c _ => hcomp_card c
  have hodd_iff : ∀ c : GS.ConnectedComponent, c ∈ GS.oddComponents ↔ Odd (compSet c).card := fun c => by
    rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq, hcomp_card c]
    have hset : c.supp = ((Finset.univ.filter fun x : Vrem => GS.connectedComponentMk x = c : Finset Vrem) : Set Vrem) := by
      ext x; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset, Set.ncard_coe_finset]
  have hsum_odd : ∑ c : GS.ConnectedComponent, (if Odd (compSet c).card then 1 else 0) = GS.oddComponents.ncard := by
    rw [← card_filter]
    have hset : GS.oddComponents = ((Finset.univ.filter fun c : GS.ConnectedComponent => Odd (compSet c).card : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent) := by
      ext c; simp [hodd_iff]
    rw [hset, Set.ncard_coe_finset]
  -- Define clique number ω(c) = max r <= 6 such that HasClique (compSet c) r!
  let om (c : GS.ConnectedComponent) : ℕ :=
    if HasClique (compSet c) 6 then 6
    else if HasClique (compSet c) 5 then 5
    else if HasClique (compSet c) 4 then 4
    else if HasClique (compSet c) 3 then 3
    else if HasClique (compSet c) 2 then 2
    else 1
  have hom_has : ∀ c, HasClique (compSet c) (om c) := fun c => by
    dsimp only [om]; split_ifs with h6 h5 h4 h3 h2
    · exact h6
    · exact h5
    · exact h4
    · exact h3
    · exact h2
    · exact hasClique_one (hcomp_nonempty c)
  -- For ANY subset T of components, their max-cliques combine into a clique of size ∑_{c ∈ T} om c!
  have hcombine : ∀ T : Finset GS.ConnectedComponent,
      ∃ K ⊆ T.biUnion compSet, K.card = ∑ c ∈ T, om c ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty := by
    intro T
    let Kc (c : GS.ConnectedComponent) : Finset Block13 := (hom_has c).choose
    have hKc_spec : ∀ c, Kc c ⊆ compSet c ∧ (Kc c).card = om c ∧ ∀ a ∈ Kc c, ∀ b ∈ Kc c, a ≠ b → (a ∩ b).Nonempty :=
      fun c => (hom_has c).choose_spec
    have hd : Set.PairwiseDisjoint (↑T) Kc := fun c1 _ c2 _ hne =>
      disjoint_left.mpr fun x hx1 hx2 =>
        disjoint_left.mp (hcomp_disj (mem_univ c1) (mem_univ c2) hne) ((hKc_spec c1).1 hx1) ((hKc_spec c2).1 hx2)
    refine ⟨T.biUnion Kc, biUnion_subset.mpr fun c hc => (hKc_spec c).1.trans (subset_biUnion_of_mem compSet hc),
      by rw [card_biUnion hd]; exact sum_congr rfl fun c _ => (hKc_spec c).2.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨c1, _, ha1⟩ := mem_biUnion.mp ha; obtain ⟨c2, _, hb2⟩ := mem_biUnion.mp hb
    by_cases hc : c1 = c2
    · exact (hKc_spec c1).2.2 a ha1 b (hc ▸ hb2) hab
    · exact hcomp_inter c1 c2 hc a ((hKc_spec c1).1 ha1) b ((hKc_spec c2).1 hb2)
  -- Therefore ∑ c, om c ≤ 6 (since ¬ HasClique H 7)!
  have hsum_om_le6 : ∑ c : GS.ConnectedComponent, om c ≤ 6 := by
    by_contra hge7; push Not at hge7
    obtain ⟨K, hKsub, hKcard, hKint⟩ := hcombine Finset.univ
    obtain ⟨K7, hK7sub, hK7card⟩ := exists_subset_card_eq (by omega : 7 ≤ K.card)
    exact hno7 ⟨K7, hK7sub.trans (hKsub.trans (biUnion_subset.mpr fun c _ => hcomp_sub c)), hK7card,
      fun a ha b hb hab => hKint a (hK7sub ha) b (hK7sub hb) hab⟩
  -- Helper: Ramsey lower bounds on om c from (compSet c).card!
  have hom_ge2 : ∀ c, 3 ≤ (compSet c).card → 2 ≤ om c := fun c h3 => by
    have hcl := hasClique_two_of_card3 (ind3Free_mono (hcomp_sub c) hHfree) h3
    dsimp only [om]; split_ifs <;> omega
  have hom_ge3 : ∀ c, 6 ≤ (compSet c).card → 3 ≤ om c := fun c h6 => by
    have hcl := hasClique_three_of_card6 (ind3Free_mono (hcomp_sub c) hHfree) h6
    dsimp only [om]; split_ifs <;> omega
  have hom_ge4 : ∀ c, 9 ≤ (compSet c).card → 4 ≤ om c := fun c h9 => by
    have hcl := hasClique_four_of_card9 (ind3Free_mono (hcomp_sub c) hHfree) h9
    dsimp only [om]; split_ifs <;> omega
  -- Helper: from c0 with (compSet c0).card = 5 ∧ om c0 = 2 ∧ ∑_{c ≠ c0} om c ≥ 4, derive False via no_C5_K4!
  have hno_C5 : ∀ c0 : GS.ConnectedComponent, (compSet c0).card = 5 → om c0 = 2 →
      4 ≤ ∑ c ∈ (Finset.univ : Finset GS.ConnectedComponent).erase c0, om c → False := by
    intro c0 h5 hom2 hrest4
    have hnoK3 : ¬ HasClique (compSet c0) 3 := fun h3 => by
      dsimp only [om] at hom2; split_ifs at hom2 <;> omega
    obtain ⟨cyc, hcycinj, hcycmem, hcycdisj, hcycint⟩ :=
      C5_of_card5_ind3free_noK3 h5 (ind3Free_mono (hcomp_sub c0) hHfree) hnoK3
    obtain ⟨K, hKsub, hKcard, hKint⟩ := hcombine ((Finset.univ : Finset GS.ConnectedComponent).erase c0)
    obtain ⟨K4, hK4sub, hK4card⟩ := exists_subset_card_eq (by omega : 4 ≤ K.card)
    refine no_C5_K4_of_n4_le_2 L hlin hb4 hn4 cyc (fun i => hHL (hcomp_sub c0 (hcycmem i)))
      hcycinj hcycdisj hcycint K4
      (fun x hx => by obtain ⟨c, _, hx'⟩ := mem_biUnion.mp (hKsub (hK4sub hx)); exact hHL (hcomp_sub c hx'))
      hK4card ?_ (fun x hx y hy hxy => hKint x (hK4sub hx) y (hK4sub hy) hxy) ?_
    · intro x hx i heq
      obtain ⟨c, hc, hx'⟩ := mem_biUnion.mp (hKsub (hK4sub hx))
      exact disjoint_left.mp (hcomp_disj (mem_univ c) (mem_univ c0) (ne_of_mem_erase hc)) hx' (heq ▸ hcycmem i)
    · intro x hx i
      obtain ⟨c, hc, hx'⟩ := mem_biUnion.mp (hKsub (hK4sub hx))
      exact hcomp_inter c c0 (ne_of_mem_erase hc) x hx' (cyc i) (hcycmem i)
  -- Helper: from c0 with (compSet c0).card = 7 ∧ om c0 = 3 ∧ ∑_{c ≠ c0} om c ≥ 3, derive False via no_7comp_K3!
  have hno_7 : ∀ c0 : GS.ConnectedComponent, (compSet c0).card = 7 → om c0 = 3 →
      3 ≤ ∑ c ∈ (Finset.univ : Finset GS.ConnectedComponent).erase c0, om c → False := by
    intro c0 h7 hom3 hrest3
    have hnoK4 : ¬ HasClique (compSet c0) 4 := fun h4 => by
      dsimp only [om] at hom3; split_ifs at hom3 <;> omega
    obtain ⟨K, hKsub, hKcard, hKint⟩ := hcombine ((Finset.univ : Finset GS.ConnectedComponent).erase c0)
    obtain ⟨K3, hK3sub, hK3card⟩ := exists_subset_card_eq (by omega : 3 ≤ K.card)
    refine no_7comp_K3_of_n4_le_2 L hlin hb4 hn4 (compSet c0) ((hcomp_sub c0).trans hHL) h7
      (ind3Free_mono (hcomp_sub c0) hHfree) hnoK4 K3
      (fun x hx => by obtain ⟨c, _, hx'⟩ := mem_biUnion.mp (hKsub (hK3sub hx)); exact hHL (hcomp_sub c hx'))
      hK3card ?_ (fun x hx y hy hxy => hKint x (hK3sub hx) y (hK3sub hy) hxy) ?_
    · refine disjoint_left.mpr fun x hx hxc0 => ?_
      obtain ⟨c, hc, hx'⟩ := mem_biUnion.mp (hKsub (hK3sub hx))
      exact disjoint_left.mp (hcomp_disj (mem_univ c) (mem_univ c0) (ne_of_mem_erase hc)) hx' hxc0
    · intro x hx b hb
      obtain ⟨c, hc, hx'⟩ := mem_biUnion.mp (hKsub (hK3sub hx))
      exact hcomp_inter c c0 (ne_of_mem_erase hc) x hx' b hb
  -- Helper: from c0 with (compSet c0).card = 11 ∧ om c0 = 4 ∧ ∑_{c ≠ c0} om c ≥ 2, derive False via no_11comp_K2!
  have hno_11 : ∀ c0 : GS.ConnectedComponent, (compSet c0).card = 11 → om c0 = 4 →
      2 ≤ ∑ c ∈ (Finset.univ : Finset GS.ConnectedComponent).erase c0, om c → False := by
    intro c0 h11 hom4 hrest2
    have hnoK5 : ¬ HasClique (compSet c0) 5 := fun h5 => by
      dsimp only [om] at hom4; split_ifs at hom4 <;> omega
    obtain ⟨K, hKsub, hKcard, hKint⟩ := hcombine ((Finset.univ : Finset GS.ConnectedComponent).erase c0)
    obtain ⟨K2, hK2sub, hK2card⟩ := exists_subset_card_eq (by omega : 2 ≤ K.card)
    obtain ⟨a, b, hab, hK2eq⟩ := card_eq_two.mp hK2card
    have haK : a ∈ K := hK2sub (hK2eq ▸ mem_insert_self a {b})
    have hbK : b ∈ K := hK2sub (hK2eq ▸ mem_insert_of_mem (mem_singleton_self b))
    obtain ⟨ca, hca, ha'⟩ := mem_biUnion.mp (hKsub haK)
    obtain ⟨cb, hcb, hb'⟩ := mem_biUnion.mp (hKsub hbK)
    exact no_11comp_K2_of_n4_le_2 L hlin hb4 hn4 (compSet c0) ((hcomp_sub c0).trans hHL) h11
      (ind3Free_mono (hcomp_sub c0) hHfree) hnoK5 a b (hHL (hcomp_sub ca ha')) (hHL (hcomp_sub cb hb')) hab
      (fun h => disjoint_left.mp (hcomp_disj (mem_univ ca) (mem_univ c0) (ne_of_mem_erase hca)) ha' h)
      (fun h => disjoint_left.mp (hcomp_disj (mem_univ cb) (mem_univ c0) (ne_of_mem_erase hcb)) hb' h)
      (hKint a haK b hbK hab)
      (fun B hB => hcomp_inter ca c0 (ne_of_mem_erase hca) a ha' B hB)
      (fun B hB => hcomp_inter cb c0 (ne_of_mem_erase hcb) b hb' B hB)
  -- Per-component parity bound! Define score(c) = (compSet c).card + (if Odd (compSet c).card then 1 else 0)!
  let sc (c : GS.ConnectedComponent) : ℕ := (compSet c).card + if Odd (compSet c).card then 1 else 0
  have hsum_sc : ∑ c : GS.ConnectedComponent, sc c ≥ 2 * k + 2 := by
    dsimp only [sc]; rw [sum_add_distrib, hsum_card, hsum_odd]; exact hmt_add_q
  -- Basic bound on sc c vs 2 * om c:
  have hsc_le_basic : ∀ c : GS.ConnectedComponent, (compSet c).card ≤ 6 →
      ¬ ((compSet c).card = 5 ∧ om c = 2) → sc c ≤ 2 * om c := fun c hle6 hnot5 => by
    dsimp only [sc]
    have hge1 := hcomp_nonempty c
    have h2 : 3 ≤ (compSet c).card → 2 ≤ om c := hom_ge2 c
    have h3 : 6 ≤ (compSet c).card → 3 ≤ om c := hom_ge3 c
    have hom1 : 1 ≤ om c := by dsimp only [om]; split_ifs <;> omega
    by_cases ho : Odd (compSet c).card
    · rw [if_pos ho]; rcases ho with ⟨m, hm⟩
      by_cases h5 : (compSet c).card = 5
      · have : om c ≠ 2 := fun h => hnot5 ⟨h5, h⟩
        have := h2 (by omega); omega
      · omega
    · rw [if_neg ho]; omega
  have hsc_le_8 : ∀ c : GS.ConnectedComponent, (compSet c).card ≤ 8 → sc c ≤ 2 * om c + 2 := fun c hle8 => by
    dsimp only [sc]
    have h2 : 3 ≤ (compSet c).card → 2 ≤ om c := hom_ge2 c
    have h3 : 6 ≤ (compSet c).card → 3 ≤ om c := hom_ge3 c
    have hom1 : 1 ≤ om c := by dsimp only [om]; split_ifs <;> omega
    split_ifs with ho
    · rcases ho with ⟨m, hm⟩; omega
    · omega
  have hsc_le_10 : ∀ c : GS.ConnectedComponent, (compSet c).card ≤ 10 → sc c ≤ 2 * om c + 2 := fun c hle10 => by
    dsimp only [sc]
    have h2 : 3 ≤ (compSet c).card → 2 ≤ om c := hom_ge2 c
    have h3 : 6 ≤ (compSet c).card → 3 ≤ om c := hom_ge3 c
    have h4 : 9 ≤ (compSet c).card → 4 ≤ om c := hom_ge4 c
    have hom1 : 1 ≤ om c := by dsimp only [om]; split_ifs <;> omega
    split_ifs with ho
    · rcases ho with ⟨m, hm⟩; omega
    · omega
  -- NOW THE 35-LINE MASTER ARITHMETIC CONTRADICTION FOR BOTH k = 6 AND k = 7!
  rcases hk with ⟨rfl, hH13⟩ | ⟨rfl, hH10⟩
  · -- k = 7, H.card ≤ 13, ∑ sc ≥ 16, ∑ om ≤ 6!
    by_cases hex5 : ∃ c0 : GS.ConnectedComponent, (compSet c0).card = 5 ∧ om c0 = 2
    · obtain ⟨c0, h5, hom2⟩ := hex5
      have hrest_om_le3 : ∑ c ∈ Finset.univ.erase c0, om c ≤ 3 := by
        by_contra h4; exact hno_C5 c0 h5 hom2 (by omega)
      have hrest_card_le8 : ∑ c ∈ Finset.univ.erase c0, (compSet c).card ≤ 8 := by
        have h1 := add_sum_erase Finset.univ (fun c => (compSet c).card) (mem_univ c0)
        omega
      -- Among Finset.univ.erase c0 (total card <= 8), AT MOST ONE component c1 can have card >= 5!
      by_cases hex_big : ∃ c1 ∈ Finset.univ.erase c0, 5 ≤ (compSet c1).card
      · obtain ⟨c1, hc1, h1ge5⟩ := hex_big
        have hc1_le8 : (compSet c1).card ≤ 8 :=
          (single_le_sum (f := fun c => (compSet c).card) (fun _ _ => Nat.zero_le _) hc1).trans hrest_card_le8
        have hother_le3 : ∀ c ∈ (Finset.univ.erase c0).erase c1, (compSet c).card ≤ 3 := fun c hc => by
          have h1 := add_sum_erase (Finset.univ.erase c0) (fun x => (compSet x).card) hc1
          have h2 := single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) hc
          omega
        have hother_sc : ∑ c ∈ (Finset.univ.erase c0).erase c1, sc c ≤
            2 * ∑ c ∈ (Finset.univ.erase c0).erase c1, om c := by
          rw [mul_sum]; refine sum_le_sum fun c hc => hsc_le_basic c (by have := hother_le3 c hc; omega) (by have := hother_le3 c hc; omega)
        have hc1_sc := hsc_le_8 c1 hc1_le8
        have hc0_sc : sc c0 = 6 := by dsimp only [sc]; rw [h5, if_pos ⟨2, rfl⟩]
        have hs1 := add_sum_erase Finset.univ sc (mem_univ c0)
        have hs2 := add_sum_erase (Finset.univ.erase c0) sc hc1
        have ho2 := add_sum_erase (Finset.univ.erase c0) om hc1
        omega
      · push Not at hex_big
        have hrest_sc : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, om c := by
          rw [mul_sum]; refine sum_le_sum fun c hc => hsc_le_basic c (by have := hex_big c hc; omega) (by have := hex_big c hc; omega)
        have hc0_sc : sc c0 = 6 := by dsimp only [sc]; rw [h5, if_pos ⟨2, rfl⟩]
        have hs1 := add_sum_erase Finset.univ sc (mem_univ c0)
        omega
    · -- NO component has card = 5 ∧ om = 2! So every comp of card <= 6 has sc c <= 2 * om c!
      push Not at hex5
      have hex7 : ∃ c0 : GS.ConnectedComponent, 7 ≤ (compSet c0).card := by
        by_contra hall; push Not at hall
        have hle12 : ∑ c : GS.ConnectedComponent, sc c ≤ 2 * ∑ c : GS.ConnectedComponent, om c := by
          rw [mul_sum]; refine sum_le_sum fun c _ => hsc_le_basic c (by have := hall c; omega) (fun ⟨h5, h2⟩ => hex5 c h5 h2)
        omega
      obtain ⟨c0, hge7⟩ := hex7
      have hrest_card : ∑ c ∈ Finset.univ.erase c0, (compSet c).card ≤ 13 - (compSet c0).card := by
        have h1 := add_sum_erase Finset.univ (fun c => (compSet c).card) (mem_univ c0); omega
      have hrest_sc : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, om c := by
        rw [mul_sum]; refine sum_le_sum fun c hc => by
          have hc_le6 : (compSet c).card ≤ 6 :=
            (single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) hc).trans (by omega)
          exact hsc_le_basic c hc_le6 (fun ⟨h5, h2⟩ => hex5 c h5 h2)
      have hs1 := add_sum_erase Finset.univ sc (mem_univ c0)
      have ho1 := add_sum_erase Finset.univ om (mem_univ c0)
      by_cases hle10 : (compSet c0).card ≤ 10
      · have := hsc_le_10 c0 hle10; omega
      · by_cases h11 : (compSet c0).card = 11
        · have hc0_sc : sc c0 = 12 := by dsimp only [sc]; rw [h11, if_pos ⟨5, rfl⟩]
          have hom_ge4_0 := hom_ge4 c0 (by omega)
          by_cases hom4 : om c0 = 4
          · have hrest_om_le1 : ∑ c ∈ Finset.univ.erase c0, om c ≤ 1 := by
              by_contra h2; exact hno_11 c0 h11 hom4 (by omega)
            omega
          · omega
        · -- (compSet c0).card ∈ {12, 13}: remaining sum of cards <= 13 - |c0| <= 1, so sum of sc <= 2 * (13 - |c0|)!
          have hrest_sc2 : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, (compSet c).card := by
            rw [mul_sum]; refine sum_le_sum fun c _ => by dsimp only [sc]; have := hcomp_nonempty c; split_ifs <;> omega
          have hc0_le13 : (compSet c0).card ≤ 13 :=
            (single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) (mem_univ c0)).trans (by omega)
          have hc0_sc : sc c0 ≤ 14 ∧ ((compSet c0).card = 12 → sc c0 = 12) := by
            dsimp only [sc]; constructor
            · split_ifs <;> omega
            · intro h12; rw [h12, if_neg (by decide)]
          omega
  · -- k = 6, H.card ≤ 10, ∑ sc ≥ 14, ∑ om ≤ 6!
    -- Since ∑ sc ≥ 14 > 12 ≥ 2 * ∑ om, SOME c0 has sc c0 > 2 * om c0, hence card ∈ {5, 7, 8, 9, 10}!
    have hex_bad : ∃ c0 : GS.ConnectedComponent, (compSet c0).card = 5 ∧ om c0 = 2 ∨ 7 ≤ (compSet c0).card := by
      by_contra hall; push Not at hall
      have hle12 : ∑ c : GS.ConnectedComponent, sc c ≤ 2 * ∑ c : GS.ConnectedComponent, om c := by
        rw [mul_sum]; refine sum_le_sum fun c _ => by
          have hc := hall c
          exact hsc_le_basic c (by omega) (fun ⟨h5, h2⟩ => hc.1 h5 h2)
      omega
    rcases hex_bad with ⟨c0, ⟨h5, hom2⟩ | hge7⟩
    · have hrest_om_le3 : ∑ c ∈ Finset.univ.erase c0, om c ≤ 3 := by
        by_contra h4; exact hno_C5 c0 h5 hom2 (by omega)
      have hrest_card_le5 : ∑ c ∈ Finset.univ.erase c0, (compSet c).card ≤ 5 := by
        have h1 := add_sum_erase Finset.univ (fun c => (compSet c).card) (mem_univ c0); omega
      have hc0_sc : sc c0 = 6 := by dsimp only [sc]; rw [h5, if_pos ⟨2, rfl⟩]
      have hs1 := add_sum_erase Finset.univ sc (mem_univ c0)
      by_cases hex5' : ∃ c1 ∈ Finset.univ.erase c0, (compSet c1).card = 5
      · obtain ⟨c1, hc1, h1_5⟩ := hex5'
        have hemp : (Finset.univ.erase c0).erase c1 = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro c hc
          have h1 := add_sum_erase (Finset.univ.erase c0) (fun x => (compSet x).card) hc1
          have h2 := single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) hc
          have h3 := hcomp_nonempty c; omega
        have hs2 := add_sum_erase (Finset.univ.erase c0) sc hc1
        rw [hemp, sum_empty, add_zero] at hs2
        have hc1_sc : sc c1 = 6 := by dsimp only [sc]; rw [h1_5, if_pos ⟨2, rfl⟩]
        omega
      · push Not at hex5'
        have hrest_sc : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, om c := by
          rw [mul_sum]; refine sum_le_sum fun c hc => by
            have hc_le5 := (single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) hc).trans hrest_card_le5
            exact hsc_le_basic c (by omega) (fun ⟨h5', _⟩ => hex5' c hc h5')
        omega
    · have hrest_card : ∑ c ∈ Finset.univ.erase c0, (compSet c).card ≤ 10 - (compSet c0).card := by
        have h1 := add_sum_erase Finset.univ (fun c => (compSet c).card) (mem_univ c0); omega
      have hrest_sc : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, om c := by
        rw [mul_sum]; refine sum_le_sum fun c hc => by
          have hc_le3 : (compSet c).card ≤ 3 :=
            (single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) hc).trans (by omega)
          exact hsc_le_basic c (by omega) (by omega)
      have hs1 := add_sum_erase Finset.univ sc (mem_univ c0)
      have ho1 := add_sum_erase Finset.univ om (mem_univ c0)
      by_cases h7 : (compSet c0).card = 7
      · have hc0_sc : sc c0 = 8 := by dsimp only [sc]; rw [h7, if_pos ⟨3, rfl⟩]
        have hom_ge3_0 := hom_ge3 c0 (by omega)
        by_cases hom3 : om c0 = 3
        · have hrest_om_le2 : ∑ c ∈ Finset.univ.erase c0, om c ≤ 2 := by
            by_contra h3; exact hno_7 c0 h7 hom3 (by omega)
          omega
        · omega
      · -- (compSet c0).card ∈ {8, 9, 10}: remaining sum of cards <= 10 - |c0| <= 2, so ∑_{c ≠ c0} sc c <= 2 * (10 - |c0|)!
        have hrest_sc2 : ∑ c ∈ Finset.univ.erase c0, sc c ≤ 2 * ∑ c ∈ Finset.univ.erase c0, (compSet c).card := by
          rw [mul_sum]; refine sum_le_sum fun c _ => by dsimp only [sc]; have := hcomp_nonempty c; split_ifs <;> omega
        have hc0_le10 : (compSet c0).card ≤ 10 :=
          (single_le_sum (f := fun x => (compSet x).card) (fun _ _ => Nat.zero_le _) (mem_univ c0)).trans (by omega)
        have hc0_sc : ((compSet c0).card = 8 → sc c0 = 8) ∧ ((compSet c0).card = 9 → sc c0 = 10) ∧
            ((compSet c0).card = 10 → sc c0 = 10) := by
          dsimp only [sc]; refine ⟨fun h => by rw [h, if_neg (by decide)],
            fun h => by rw [h, if_pos ⟨4, rfl⟩], fun h => by rw [h, if_neg (by decide)]⟩
        omega



private def wsqSupp (L3 : Finset Block13) (f : ↑L3 → Fin 7) (c : Fin 7) : Block13 :=
  (L3.filter fun b => ∃ hb : b ∈ L3, f ⟨b, hb⟩ = c).biUnion id

private lemma wsqSupp_card_eq (L3 : Finset Block13) (f : ↑L3 → Fin 7)
    (hf : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) (c : Fin 7) :
    (wsqSupp L3 f c).card = ∑ B ∈ Finset.univ.filter (fun B : ↑L3 => f B = c), B.1.card := by
  let S := L3.filter fun b => ∃ hb : b ∈ L3, f ⟨b, hb⟩ = c
  have hpw : (S : Set Block13).PairwiseDisjoint id := fun a ha b hb hne => by
    obtain ⟨haL, _, hac⟩ := mem_filter.mp ha
    obtain ⟨hbL, _, hbc⟩ := mem_filter.mp hb
    refine disjoint_left.mpr fun x hxa hxb => ?_
    exact hf ⟨a, haL⟩ ⟨b, hbL⟩ (fun h => hne (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ (hac.trans hbc.symm)
  dsimp only [wsqSupp]
  rw [card_biUnion hpw]
  refine sum_bij (fun b hb => ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_ ?_
  · intro b hb; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.choose_spec⟩
  · intro a _ b _ h; exact congrArg Subtype.val h
  · intro B hB; exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, (mem_filter.mp hB).2⟩, Subtype.ext rfl⟩
  · intro _ _; rfl

private lemma exists_7col_max_ge3_of_ind3_no_K7 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno7 : ¬ HasClique (L.filter fun b => 3 ≤ b.card) 7)
    (hInd3 : ∃ A ∈ L.filter (fun b => 3 ≤ b.card), ∃ B ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ C ∈ L.filter (fun b => 3 ≤ b.card), Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∃ c : Fin 7, 3 ≤ (Finset.univ.filter fun B => c3 B = c).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := hInd3
  have hneAB : A ≠ B := fun h => by
    subst h; have h3 := (mem_filter.mp hA).2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
    exact disjoint_left.mp hAB hx hx
  have hneAC : A ≠ C := fun h => by
    subst h; have h3 := (mem_filter.mp hA).2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
    exact disjoint_left.mp hAC hx hx
  have hneBC : B ≠ C := fun h => by
    subst h; have h3 := (mem_filter.mp hB).2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
    exact disjoint_left.mp hBC hx hx
  let I1 : Finset Block13 := {A, B, C}
  have hI1sub : I1 ⊆ L3 := insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC))
  have hI1_3 : I1.card = 3 := by
    rw [card_insert_of_notMem (by simp [hneAB, hneAC]), card_pair hneBC]
  have hI1_disj : ∀ x ∈ I1, ∀ y ∈ I1, x ≠ y → Disjoint x y := fun x hx y hy hne => by
    simp only [I1, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact absurd rfl hne
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl hne
  let H1 := L3 \ I1
  have hH1_le10 : H1.card ≤ 10 := by
    have := card_sdiff_of_subset hI1sub; dsimp only [H1, L3] at *; omega
  have hno7_H1 : ¬ HasClique H1 7 := fun h => hno7 (hasClique_mono sdiff_subset h)
  rcases tutte_ind3_or_col L hlin hb4 hn4 H1 sdiff_subset hno7_H1 6 (Or.inr ⟨rfl, hH1_le10⟩) with
    ⟨f6, hf6⟩ | ⟨I2, hI2sub, hI2_3, hI2_disj⟩
  · have hI1_sub_f : (Finset.univ.filter fun X : ↑L3 => X.1 ∈ I1).card = 3 := by
      rw [← hI1_3]
      refine card_bij (fun X _ => X.1) (fun X hX => (mem_filter.mp hX).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, hI1sub hb⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
    refine ⟨fun X => if h1 : X.1 ∈ I1 then ⟨6, by omega⟩
      else ⟨(f6 ⟨X.1, mem_sdiff.mpr ⟨X.2, h1⟩⟩).1, lt_trans (f6 _).2 (by omega)⟩, ?_, ⟨⟨6, by omega⟩, by
        refine hI1_sub_f.ge.trans (card_le_card fun X hX => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        dsimp only; rw [dif_pos (mem_filter.mp hX).2]⟩⟩
    intro X Y hne hinter heq
    dsimp only at heq
    split_ifs at heq with hX hY hY'
    · obtain ⟨x, hx⟩ := hinter
      exact disjoint_left.mp (hI1_disj X.1 hX Y.1 hY (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · exact hf6 ⟨X.1, mem_sdiff.mpr ⟨X.2, hX⟩⟩ ⟨Y.1, mem_sdiff.mpr ⟨Y.2, hY'⟩⟩
        (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑H1 → Block13) h))) hinter
        (Fin.ext (by simpa using congrArg Fin.val heq))
  · exact exists_7col_of_two_ind3_no_K7 L hlin hb4 hn4 hL3_le13 hno7 I1 I2
      hI1sub hI1_3 hI1_disj (hI2sub.trans sdiff_subset) hI2_3 hI2_disj
      (disjoint_left.mpr fun X h1 h2 => (mem_sdiff.mp (hI2sub h2)).2 h1)

set_option maxHeartbeats 600000 in
private lemma exists_wsq_7col_max_ge3 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4_eq2 : (L.filter fun b => b.card = 4).card = 2)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (hno7 : ¬ HasClique (L.filter fun b => 3 ≤ b.card) 7)
    (hInd3 : ∃ A ∈ L.filter (fun b => 3 ≤ b.card), ∃ B ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ C ∈ L.filter (fun b => 3 ≤ b.card), Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A, c3 A = c₁ →
        (wsqSupp (L.filter fun b => 3 ≤ b.card) c3 c₁).card ≤
          (wsqSupp (L.filter fun b => 3 ≤ b.card) c3 c₂).card + A.1.card - 1 →
        ∃ B, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
      (∀ c : Fin 7, (Finset.univ.filter fun B => c3 B = c).card ≤ 4) ∧
      (∃ c : Fin 7, 3 ≤ (Finset.univ.filter fun B => c3 B = c).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨c0, hc0, c0big, hc0big⟩ := exists_7col_max_ge3_of_ind3_no_K7 L hlin hb4 (by omega) hL3_le13 hno7 hInd3
  let Valid : Finset (↑L3 → Fin 7) :=
    Finset.univ.filter fun f => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B
  have hVne : Valid.Nonempty := ⟨c0, mem_filter.mpr ⟨mem_univ _, hc0⟩⟩
  let score (f : ↑L3 → Fin 7) : ℕ := ∑ c : Fin 7, (wsqSupp L3 f c).card ^ 2
  obtain ⟨f, hfV, hfmax⟩ := Finset.exists_max_image Valid score hVne
  have hfprop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := (mem_filter.mp hfV).2
  have hnonempty_col : ∀ (g : ↑L3 → Fin 7),
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) →
      ∀ c : Fin 7, 1 ≤ (Finset.univ.filter fun B : ↑L3 => g B = c).card := fun g hg c => by
    by_contra h0
    have hem : (Finset.univ.filter fun B : ↑L3 => g B = c) = ∅ := card_eq_zero.mp (by omega)
    have hne : ∀ B : ↑L3, g B ≠ c := fun B hBc => by
      have : B ∈ (Finset.univ.filter fun X : ↑L3 => g X = c) := mem_filter.mpr ⟨mem_univ _, hBc⟩
      rw [hem] at this; exact notMem_empty B this
    let to6 (x : Fin 7) (hx : x ≠ c) : Fin 6 :=
      if hlt : x.1 < c.1 then ⟨x.1, by have := c.2; omega⟩
      else ⟨x.1 - 1, by have := x.2; have : x.1 ≠ c.1 := fun h => hx (Fin.ext h); omega⟩
    have hto6_inj : ∀ x hx y hy, to6 x hx = to6 y hy → x = y := fun x hx y hy h => by
      dsimp only [to6] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · have hv := congrArg Fin.val h; simp at hv
        have : y.1 ≠ c.1 := fun he => hy (Fin.ext he); omega
      · have hv := congrArg Fin.val h; simp at hv
        have : x.1 ≠ c.1 := fun he => hx (Fin.ext he); omega
      · have hv := congrArg Fin.val h; simp at hv
        have : x.1 ≠ c.1 := fun he => hx (Fin.ext he); have : y.1 ≠ c.1 := fun he => hy (Fin.ext he)
        exact Fin.ext (by omega)
    exact hno6 ⟨fun B => to6 (g B) (hne B), fun A B hAB hint h => hg A B hAB hint (hto6_inj (g A) (hne A) (g B) (hne B) h)⟩
  -- For any proper 7-coloring g, express w(c) = 3*s(c) + n4(c)
  have hw_decomp : ∀ (g : ↑L3 → Fin 7),
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → g A ≠ g B) →
      ∀ c : Fin 7, (wsqSupp L3 g c).card =
        3 * (Finset.univ.filter fun B : ↑L3 => g B = c).card +
        (Finset.univ.filter fun B : ↑L3 => g B = c ∧ B.1.card = 4).card := fun g hg c => by
    rw [wsqSupp_card_eq L3 g hg c]
    have hstep : ∑ B ∈ Finset.univ.filter (fun B : ↑L3 => g B = c), B.1.card =
        ∑ B ∈ Finset.univ.filter (fun B : ↑L3 => g B = c), (3 + if B.1.card = 4 then 1 else 0) :=
      sum_congr rfl fun B _ => by
        have h3 := (mem_filter.mp B.2).2
        have h4 := hb4 B.1 (mem_filter.mp B.2).1
        split_ifs <;> omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
    congr 2; ext B; simp [and_comm]
  have hsum_s : ∀ (g : ↑L3 → Fin 7),
      ∑ c : Fin 7, (Finset.univ.filter fun B : ↑L3 => g B = c).card = L3.card := fun g => by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_coe] at h1; exact h1.symm
  have hsum_n4 : ∀ (g : ↑L3 → Fin 7),
      ∑ c : Fin 7, (Finset.univ.filter fun B : ↑L3 => g B = c ∧ B.1.card = 4).card = 2 := fun g => by
    let F4 : Finset ↑L3 := Finset.univ.filter fun B : ↑L3 => B.1.card = 4
    have hF4 : F4.card = 2 := by
      rw [← hn4_eq2]
      refine card_bij (fun B _ => B.1)
        (fun B hB => mem_filter.mpr ⟨(mem_filter.mp B.2).1, (mem_filter.mp hB).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
    have h1 := Finset.card_eq_sum_card_fiberwise (f := g) (s := F4) (t := Finset.univ) (fun _ _ => mem_univ _)
    rw [hF4] at h1
    calc ∑ c : Fin 7, (Finset.univ.filter fun B : ↑L3 => g B = c ∧ B.1.card = 4).card
        = ∑ c : Fin 7, (F4.filter fun B : ↑L3 => g B = c).card :=
          sum_congr rfl fun c _ => by congr 1; ext B; simp [F4, and_comm]
      _ = 2 := h1.symm
  -- Lower bound on score c0: ≥ 27 * L3.card - 94
  have hscore_c0 : 27 * L3.card ≤ score c0 + 94 := by
    have hs_ge1 : ∀ c : Fin 7, 1 ≤ (Finset.univ.filter fun B : ↑L3 => c0 B = c).card := hnonempty_col c0 hc0
    have hper : ∀ c : Fin 7,
        27 * (Finset.univ.filter fun B : ↑L3 => c0 B = c).card +
        7 * (Finset.univ.filter fun B : ↑L3 => c0 B = c ∧ B.1.card = 4).card ≤
        (wsqSupp L3 c0 c).card ^ 2 + (if c = c0big then 0 else 18) := fun c => by
      rw [hw_decomp c0 hc0 c]
      set s := (Finset.univ.filter fun B : ↑L3 => c0 B = c).card
      set a := (Finset.univ.filter fun B : ↑L3 => c0 B = c ∧ B.1.card = 4).card
      have hs1 : 1 ≤ s := hs_ge1 c
      split_ifs with hc
      · subst hc; have hs3 : 3 ≤ s := hc0big; nlinarith
      · rcases s with _ | _ | s'
        · omega
        · rcases a with _ | a' <;> nlinarith
        · rcases a with _ | a' <;> nlinarith
    have hsum_le := sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [sum_add_distrib, ← mul_sum, hsum_s c0, ← mul_sum, hsum_n4 c0, sum_add_distrib] at hsum_le
    have h108 : ∑ c : Fin 7, (if c = c0big then (0 : ℕ) else 18) = 108 := by
      rw [← add_sum_erase _ _ (mem_univ c0big), if_pos rfl, zero_add]
      have h1 : ∑ c ∈ Finset.univ.erase c0big, (if c = c0big then (0 : ℕ) else 18) =
          ∑ _c ∈ Finset.univ.erase c0big, 18 :=
        sum_congr rfl fun c hc => if_neg (mem_erase.mp hc).1
      rw [h1, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; decide
    dsimp only [score]; omega
  -- Prove f has max |C_c| ≥ 3!
  have hf_ge3 : ∃ c : Fin 7, 3 ≤ (Finset.univ.filter fun B : ↑L3 => f B = c).card := by
    by_contra hall; push Not at hall
    have hscore_f : score f + 98 ≤ 27 * L3.card := by
      have hs_ge1 : ∀ c : Fin 7, 1 ≤ (Finset.univ.filter fun B : ↑L3 => f B = c).card := hnonempty_col f hfprop
      have hper : ∀ c : Fin 7,
          (wsqSupp L3 f c).card ^ 2 + 18 ≤
          27 * (Finset.univ.filter fun B : ↑L3 => f B = c).card +
          14 * (Finset.univ.filter fun B : ↑L3 => f B = c ∧ B.1.card = 4).card := fun c => by
        rw [hw_decomp f hfprop c]
        set s := (Finset.univ.filter fun B : ↑L3 => f B = c).card
        set a := (Finset.univ.filter fun B : ↑L3 => f B = c ∧ B.1.card = 4).card
        have hs1 : 1 ≤ s := hs_ge1 c
        have hs2 : s ≤ 2 := Nat.le_of_lt_succ (hall c)
        have ha2 : a ≤ 2 := by
          have := single_le_sum (f := fun x : Fin 7 => (Finset.univ.filter fun B : ↑L3 => f B = x ∧ B.1.card = 4).card)
            (fun _ _ => Nat.zero_le _) (mem_univ c)
          rw [hsum_n4 f] at this; exact this
        have ha_s : a ≤ s := card_le_card fun B hB => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2.1⟩
        interval_cases s <;> interval_cases a <;> omega
      have htot := sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
          ← mul_sum, hsum_s f, ← mul_sum, hsum_n4 f] at htot
      dsimp only [score]; omega
    have hmax := hfmax c0 (mem_filter.mpr ⟨mem_univ _, hc0⟩)
    omega
  -- Prove f has max |C_c| ≤ 4!
  have hf_le4 : ∀ c : Fin 7, (Finset.univ.filter fun B : ↑L3 => f B = c).card ≤ 4 := fun c => by
    have hle13 : (wsqSupp L3 f c).card ≤ 13 := (card_le_univ _).trans (by rw [Fintype.card_fin])
    rw [hw_decomp f hfprop c] at hle13; omega
  -- Prove WSQ local optimality of f!
  have hf_wsq : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, f A = c₁ →
      (wsqSupp L3 f c₁).card ≤ (wsqSupp L3 f c₂).card + A.1.card - 1 →
      ∃ B : ↑L3, f B = c₂ ∧ (A.1 ∩ B.1).Nonempty := by
    intro c₁ c₂ hne A hAc1 hle
    by_contra hno; push Not at hno
    let f' : ↑L3 → Fin 7 := fun X => if X = A then c₂ else f X
    have hf'V : f' ∈ Valid := by
      refine mem_filter.mpr ⟨mem_univ _, fun X Y hXY hneXY => ?_⟩
      dsimp only [f']
      by_cases hXA : X = A <;> by_cases hYA : Y = A
      · exact absurd (hXA.trans hYA.symm) hXY
      · rw [if_pos hXA, if_neg hYA]; subst hXA
        intro hYc2; exact hneXY.ne_empty (hno Y hYc2.symm)
      · rw [if_neg hXA, if_pos hYA]; subst hYA
        intro hXc2; exact hneXY.ne_empty (by rw [inter_comm]; exact hno X hXc2)
      · rw [if_neg hXA, if_neg hYA]; exact hfprop X Y hXY hneXY
    have hf'prop : ∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → f' X ≠ f' Y := (mem_filter.mp hf'V).2
    have hw1 : (wsqSupp L3 f' c₁).card + A.1.card = (wsqSupp L3 f c₁).card := by
      rw [wsqSupp_card_eq L3 f' hf'prop c₁, wsqSupp_card_eq L3 f hfprop c₁]
      have hEq : (Finset.univ.filter fun B : ↑L3 => f B = c₁) =
          insert A (Finset.univ.filter fun B : ↑L3 => f' B = c₁) := by
        ext X; simp only [f', mem_filter, mem_univ, true_and, mem_insert]
        by_cases hXA : X = A
        · subst hXA; simp [hAc1, hne.symm]
        · simp [hXA]
      have hnot : A ∉ (Finset.univ.filter fun B : ↑L3 => f' B = c₁) := by simp [f', hne.symm]
      rw [hEq, sum_insert hnot]; omega
    have hw2 : (wsqSupp L3 f' c₂).card = (wsqSupp L3 f c₂).card + A.1.card := by
      rw [wsqSupp_card_eq L3 f' hf'prop c₂, wsqSupp_card_eq L3 f hfprop c₂]
      have hEq : (Finset.univ.filter fun B : ↑L3 => f' B = c₂) =
          insert A (Finset.univ.filter fun B : ↑L3 => f B = c₂) := by
        ext X; simp only [f', mem_filter, mem_univ, true_and, mem_insert]
        by_cases hXA : X = A
        · subst hXA; simp
        · simp [hXA]
      have hnot : A ∉ (Finset.univ.filter fun B : ↑L3 => f B = c₂) := by simp [hAc1, hne]
      rw [hEq, sum_insert hnot]; omega
    have hw_other : ∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → (wsqSupp L3 f' c).card = (wsqSupp L3 f c).card := fun c h1 h2 => by
      rw [wsqSupp_card_eq L3 f' hf'prop c, wsqSupp_card_eq L3 f hfprop c]
      congr 1; ext X; simp only [f', mem_filter, mem_univ, true_and]
      by_cases hXA : X = A
      · subst hXA; simp [h2.symm, hAc1, h1.symm]
      · simp [hXA]
    have hsum_split : ∀ g : ↑L3 → Fin 7,
        score g = (wsqSupp L3 g c₁).card ^ 2 + (wsqSupp L3 g c₂).card ^ 2 +
          ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (wsqSupp L3 g c).card ^ 2 := fun g => by
      dsimp only [score]
      rw [← Finset.add_sum_erase _ _ (mem_univ c₁),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩)]
      ring
    have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (wsqSupp L3 f' c).card ^ 2 =
        ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (wsqSupp L3 f c).card ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hw_other c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    have hApos : 3 ≤ A.1.card := (mem_filter.mp A.2).2
    have hgt : score f < score f' := by
      rw [hsum_split f, hsum_split f', hrest, hw2]
      set w1 := (wsqSupp L3 f c₁).card
      set w1' := (wsqSupp L3 f' c₁).card
      set w2 := (wsqSupp L3 f c₂).card
      set d := A.1.card
      have hle' : w1 + 1 ≤ w2 + d := by omega
      have hsq : w1 ^ 2 + w2 ^ 2 < w1' ^ 2 + (w2 + d) ^ 2 := by nlinarith
      omega
    have := hfmax f' hf'V
    omega
  exact ⟨f, hfprop, hf_wsq, hf_le4, hf_ge3⟩


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
9 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
    #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤
      #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
    ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∃ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) = 4)) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
9 ≤ #L3 → #L3 ≤ 13 → 12 ≤ #(L3.biUnion id) →
(∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ #b₁ = 4 ∧ #b₂ = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
(∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
(∃ c3 : ↑L3 → Fin 7,
  (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
  (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
    #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤
      #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
    ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) ∧
  (∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) ≤ 3) ∧ (∃ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c) = 3)) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge9 hle13 _hLlo _hLhi hW12 hex4 _hexD hleD hno6 _hc7 hnoK7 hInd3
  exfalso
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hne12, hb₁4, hb₂4, hrest3⟩ := hex4
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁
    · subst h1; omega
    · by_cases h2 : b = b₂
      · subst h2; omega
      · have := hrest3 b hb h1 h2; omega
  have hn4_eq2 : (L.filter fun b => b.card = 4).card = 2 := by
    have heq : (L.filter fun b => b.card = 4) = {b₁, b₂} := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hbL, hb4'⟩
        by_contra hnot; push Not at hnot
        have := hrest3 b hbL hnot.1 hnot.2; omega
      · rintro (rfl | rfl)
        · exact ⟨hb₁L, hb₁4⟩
        · exact ⟨hb₂L, hb₂4⟩
    rw [heq, card_pair hne12]
  have hno7 : ¬ HasClique (L.filter fun b => 3 ≤ b.card) 7 := fun ⟨K, hKL, hK7, hKint⟩ =>
    hnoK7 ⟨K, hKL, hK7, hKint⟩
  obtain ⟨c3, hc3, hwsq, hle4, ⟨cbig, hcbig⟩⟩ :=
    exists_wsq_7col_max_ge3 L hlin hb4 hn4_eq2 hle13 hno6 hno7 hInd3
  by_cases hex4c : ∃ c : Fin 7, (Finset.univ.filter fun B => c3 B = c).card = 4
  · exact h1 L hsize hlin hcov hMcore hge9 hle13 hW12 ⟨b₁, hb₁L, b₂, hb₂L, hne12, hb₁4, hb₂4, hrest3⟩ (fun v => (hleD v).trans (by decide)) hno6 ⟨c3, hc3, hwsq, hex4c⟩
  · push Not at hex4c
    have hle3 : ∀ c : Fin 7, (Finset.univ.filter fun B => c3 B = c).card ≤ 3 := fun c => by
      have h4 := hle4 c; have hne4 := hex4c c; omega
    have h3big : (Finset.univ.filter fun B => c3 B = cbig).card = 3 := by
      have := hle3 cbig; omega
    exact h2 L hsize hlin hcov hMcore hge9 hle13 hW12 ⟨b₁, hb₁L, b₂, hb₂L, hne12, hb₁4, hb₂4, hrest3⟩ (fun v => (hleD v).trans (by decide)) hno6 ⟨c3, hc3, hwsq, hle3, ⟨cbig, h3big⟩⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

end
