import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic


namespace E19Col7C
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




private def HasC5K4 (L3 : Finset Block13) : Prop :=
  ∃ (c : Fin 5 → Block13) (K : Finset Block13),
    (∀ i, c i ∈ L3) ∧ Function.Injective c ∧ (∀ i, Disjoint (c i) (c (i + 1))) ∧
    (∀ i, (c i ∩ c (i + 2)).Nonempty) ∧ K ⊆ L3 ∧ K.card = 4 ∧
    (∀ k ∈ K, ∀ i, k ≠ c i) ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧
    (∀ k ∈ K, ∀ i, (k ∩ c i).Nonempty)

private def Has7cK3 (L3 : Finset Block13) : Prop :=
  ∃ (C K : Finset Block13), C ⊆ L3 ∧ C.card = 7 ∧ Ind3Free C ∧ ¬ HasClique C 4 ∧
    K ⊆ L3 ∧ K.card = 3 ∧ Disjoint K C ∧
    (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧ (∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty)

private def Has11cK2 (L3 : Finset Block13) : Prop :=
  ∃ (C : Finset Block13) (a b : Block13), C ⊆ L3 ∧ C.card = 11 ∧ Ind3Free C ∧ ¬ HasClique C 5 ∧
    a ∈ L3 ∧ b ∈ L3 ∧ a ≠ b ∧ a ∉ C ∧ b ∉ C ∧ (a ∩ b).Nonempty ∧
    (∀ B ∈ C, (a ∩ B).Nonempty) ∧ (∀ B ∈ C, (b ∩ B).Nonempty)

private def HasK6DI2 (L3 : Finset Block13) : Prop :=
  ∃ (b a : Fin 3 → Block13) (D : Block13) (K : Finset Block13),
    (∀ i, b i ∈ L3) ∧ (∀ i, a i ∈ L3) ∧ D ∈ L3 ∧
    (∀ i j, i ≠ j → (b i ∩ b j).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧
    (∀ i, Disjoint D (b i)) ∧ (∀ i, (D ∩ a i).Nonempty) ∧
    (∀ i, Disjoint (a i) (b i)) ∧ (∀ i j, i ≠ j → (a i ∩ b j).Nonempty) ∧
    K ⊆ L3 ∧ K.card = 3 ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty) ∧
    (∀ k ∈ K, ∀ i, (k ∩ b i).Nonempty) ∧ (∀ k ∈ K, ∀ i, (k ∩ a i).Nonempty) ∧
    (∀ k ∈ K, (k ∩ D).Nonempty) ∧ (∀ k ∈ K, ∀ i, k ≠ b i) ∧
    (∀ k ∈ K, ∀ i, k ≠ a i) ∧ (∀ k ∈ K, k ≠ D)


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
    (hno_C5K4 : ¬ HasC5K4 (L.filter fun b => 3 ≤ b.card))
    (hno_K6DI2 : ¬ HasK6DI2 (L.filter fun b => 3 ≤ b.card))
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno7 : ¬ HasClique (L.filter fun b => 3 ≤ b.card) 7)
    (I1 I2 : Finset Block13)
    (hI1sub : I1 ⊆ L.filter fun b => 3 ≤ b.card) (hI1_3 : I1.card = 3)
    (hI1_disj : ∀ a ∈ I1, ∀ b ∈ I1, a ≠ b → Disjoint a b)
    (hI2sub : I2 ⊆ L.filter fun b => 3 ≤ b.card) (hI2_3 : I2.card = 3)
    (hI2_disj : ∀ a ∈ I2, ∀ b ∈ I2, a ≠ b → Disjoint a b)
    (hI12 : Disjoint I1 I2) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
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
    refine ⟨fun X => if h1 : X.1 ∈ I1 then ⟨5, by omega⟩
      else if h2 : X.1 ∈ I2 then ⟨6, by omega⟩
      else ⟨(f ⟨X.1, mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩⟩).1,
        lt_trans (f _).2 (by omega)⟩, ?_⟩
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
      refine ⟨fun X => if hC : X.1 ∈ C6 then ⟨(e6 ⟨X.1, hC⟩).1, lt_trans (e6 _).2 (by omega)⟩
        else if h1 : X.1 ∈ I1 then ⟨6, by omega⟩
        else ⟨((hI2_col X.1 (by
          by_contra h2; exact hC (hH6 ▸ mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩))).choose).1,
          lt_trans (Fin.is_lt _) (by omega)⟩, ?_⟩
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
        refine ⟨fun X => if hC : X.1 ∈ C6 then ⟨(e6 ⟨X.1, hC⟩).1, lt_trans (e6 _).2 (by omega)⟩
          else if hD : X.1 = D then ⟨cD.1, lt_trans cD.2 (by omega)⟩
          else if h1 : X.1 ∈ I1 then ⟨6, by omega⟩
          else ⟨((hI2ok X.1 (by
            by_contra h2
            have hXH : X.1 ∈ H := mem_sdiff.mpr ⟨X.2, fun hu => by rcases mem_union.mp hu with h | h; exact h1 h; exact h2 h⟩
            rw [hH_eq] at hXH; rcases mem_insert.mp hXH with rfl | h'; exact hD rfl; exact hC h')).choose).1,
            lt_trans (Fin.is_lt _) (by omega)⟩, ?_⟩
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
            refine hno_C5K4 ⟨cyc, K4, ?_, ?_, ?_, ?_,
              (fun k hk => hC6L (mem_of_mem_erase (mem_of_mem_erase hk))), hK4_card, ?_,
              (fun x hx y hy hxy => hC6int x (mem_of_mem_erase (mem_of_mem_erase hx)) y (mem_of_mem_erase (mem_of_mem_erase hy)) hxy), ?_⟩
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
            exact hno_K6DI2 ⟨b3, a3, D, K3,
              (fun i => hC6L (hB6_mem _)), (fun i => hI2sub (hfB_spec _).1), hDL3,
              (fun i j hij => hC6int (b3 i) (hB6_mem _) (b3 j) (hB6_mem _) (fun h => hij (hb3_inj h))),
              (fun i j hij => hI2_disj (a3 i) (hfB_spec _).1 (a3 j) (hfB_spec _).1 (fun h => hij (eav.symm.injective (hfB_inj h)))),
              (fun i => (mem_filter.mp (eav.symm i).2).2),
              (fun i => let ⟨x, hx⟩ := (hfB_spec (eav.symm i)).2.2.1; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
              (fun i => (hfB_spec (eav.symm i)).2.1),
              (fun i j hij => (hfB_spec (eav.symm i)).2.2.2 (eav.symm j).1 (fun h => hij (eav.symm.injective (Subtype.ext h)).symm)),
              (fun k hk => hC6L (mem_sdiff.mp hk).1), hK3_card,
              (fun x hx y hy hxy => hC6int x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy),
              (fun k hk i => hC6int k (mem_sdiff.mp hk).1 (b3 i) (hB6_mem _)
                (fun h => (mem_sdiff.mp hk).2 (h ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩))),
              (fun k hk i => by
                have hkC := (mem_sdiff.mp hk).1
                have hne : e6 ⟨k, hkC⟩ ≠ (eav.symm i).1 := fun h => hK3_not_av k hk (h ▸ (eav.symm i).2)
                obtain ⟨x, hx⟩ := (hfB_spec (eav.symm i)).2.2.2 (e6 ⟨k, hkC⟩) hne
                exact ⟨x, mem_inter.mpr ⟨by simpa [B6] using (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
              (fun k hk => by
                by_contra hnd
                have hkC := (mem_sdiff.mp hk).1
                refine hK3_not_av k hk (mem_filter.mpr ⟨mem_univ _, ?_⟩)
                have hBk : B6 (e6 ⟨k, hkC⟩) = k := by simp [B6]
                rw [hBk]; exact disjoint_left.mpr fun x h1 h2 => hnd ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩),
              (fun k hk i h => (mem_sdiff.mp hk).2 (h ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)),
              (fun k hk i h => disjoint_left.mp hC6_disj_I2 (mem_sdiff.mp hk).1 (h ▸ (hfB_spec (eav.symm i)).1)),
              (fun k hk h => hDnC6 (h ▸ (mem_sdiff.mp hk).1))⟩

/-! ## Section 2: Unified Tutte + Ramsey (`k = 7` for `|H| ≤ 13` and `k = 6` for `|H| ≤ 10`) -/

set_option maxHeartbeats 1200000 in
/-- Unified Tutte step: for `H ⊆ L_3` with `¬ HasClique L_3 7` and either `(k = 7, |H| ≤ 13)`
or `(k = 6, |H| ≤ 10)`, either `H` is `k`-colorable or `H` contains an independent triple. -/
private lemma tutte_ind3_or_col (L : Finset Block13)
    (hno_C5K4 : ¬ HasC5K4 (L.filter fun b => 3 ≤ b.card))
    (hno_7cK3 : ¬ Has7cK3 (L.filter fun b => 3 ≤ b.card))
    (hno_11cK2 : ¬ Has11cK2 (L.filter fun b => 3 ≤ b.card))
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
    refine hno_C5K4 ⟨cyc, K4, (fun i => hHL (hcomp_sub c0 (hcycmem i))),
      hcycinj, hcycdisj, hcycint,
      (fun x hx => by obtain ⟨c, _, hx'⟩ := mem_biUnion.mp (hKsub (hK4sub hx)); exact hHL (hcomp_sub c hx')),
      hK4card, ?_, (fun x hx y hy hxy => hKint x (hK4sub hx) y (hK4sub hy) hxy), ?_⟩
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
    refine hno_7cK3 ⟨compSet c0, K3, ((hcomp_sub c0).trans hHL), h7,
      (ind3Free_mono (hcomp_sub c0) hHfree), hnoK4,
      (fun x hx => by obtain ⟨c, _, hx'⟩ := mem_biUnion.mp (hKsub (hK3sub hx)); exact hHL (hcomp_sub c hx')),
      hK3card, ?_, (fun x hx y hy hxy => hKint x (hK3sub hx) y (hK3sub hy) hxy), ?_⟩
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
    exact hno_11cK2 ⟨compSet c0, a, b, ((hcomp_sub c0).trans hHL), h11,
      (ind3Free_mono (hcomp_sub c0) hHfree), hnoK5, (hHL (hcomp_sub ca ha')), (hHL (hcomp_sub cb hb')), hab,
      (fun h => disjoint_left.mp (hcomp_disj (mem_univ ca) (mem_univ c0) (ne_of_mem_erase hca)) ha' h),
      (fun h => disjoint_left.mp (hcomp_disj (mem_univ cb) (mem_univ c0) (ne_of_mem_erase hcb)) hb' h),
      (hKint a haK b hbK hab),
      (fun B hB => hcomp_inter ca c0 (ne_of_mem_erase hca) a ha' B hB),
      (fun B hB => hcomp_inter cb c0 (ne_of_mem_erase hcb) b hb' B hB)⟩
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

end E19Col7C


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
open Finset E19Col7C
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 33 ≤ #L → #L ≤ 54 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) →
#(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
(∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
8 ≤ #L3 → #L3 ≤ 13 → 33 ≤ #L → #L ≤ 54 → 12 ≤ #(L3.biUnion id) → (∀ b ∈ L, #b ≤ 4) →
#(L.filter fun b => #b = 4) = 3 →
(¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, #b₁ = 4 ∧ #b₂ = 4 ∧ #b₃ = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
(¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
(∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
#L3 ≤ 13 → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) ≤ 4 →
((∃ C ⊆ L3, #C = 7 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) ∨ (∃ (c : Fin 5 → Finset (Fin 13)) (K : Finset (Finset (Fin 13))), (∀ i, c i ∈ L3) ∧ Function.Injective c ∧ (∀ i, Disjoint (c i) (c (i + 1))) ∧ (∀ i, (c i ∩ c (i + 2)).Nonempty) ∧ K ⊆ L3 ∧ #K = 4 ∧ (∀ k ∈ K, ∀ i, k ≠ c i) ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧ (∀ k ∈ K, ∀ i, (k ∩ c i).Nonempty)) ∨ (∃ C K : Finset (Finset (Fin 13)), C ⊆ L3 ∧ #C = 7 ∧ (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c → Disjoint a b → Disjoint a c → Disjoint b c → False) ∧ (¬ ∃ Q ⊆ C, #Q = 4 ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).Nonempty) ∧ K ⊆ L3 ∧ #K = 3 ∧ Disjoint K C ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) ∧ (∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty))) →
∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ b ∈ L, #b ≤ 4) → #(L.filter fun b => #b = 4) ≤ 4 →
((∃ (b a : Fin 3 → Finset (Fin 13)) (D : Finset (Fin 13)) (K : Finset (Finset (Fin 13))), (∀ i, b i ∈ L3) ∧ (∀ i, a i ∈ L3) ∧ D ∈ L3 ∧ (∀ i j, i ≠ j → (b i ∩ b j).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧ (∀ i, Disjoint D (b i)) ∧ (∀ i, (D ∩ a i).Nonempty) ∧ (∀ i, Disjoint (a i) (b i)) ∧ (∀ i j, i ≠ j → (a i ∩ b j).Nonempty) ∧ K ⊆ L3 ∧ #K = 3 ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty) ∧ (∀ k ∈ K, ∀ i, (k ∩ b i).Nonempty) ∧ (∀ k ∈ K, ∀ i, (k ∩ a i).Nonempty) ∧ (∀ k ∈ K, (k ∩ D).Nonempty) ∧ (∀ k ∈ K, ∀ i, k ≠ b i) ∧ (∀ k ∈ K, ∀ i, k ≠ a i) ∧ (∀ k ∈ K, k ≠ D)) ∨ (∃ (C : Finset (Finset (Fin 13))) (a b : Finset (Fin 13)), C ⊆ L3 ∧ #C = 11 ∧ (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z → Disjoint x y → Disjoint x z → Disjoint y z → False) ∧ (¬ ∃ Q ⊆ C, #Q = 5 ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (x ∩ y).Nonempty) ∧ a ∈ L3 ∧ b ∈ L3 ∧ a ≠ b ∧ a ∉ C ∧ b ∉ C ∧ (a ∩ b).Nonempty ∧ (∀ B ∈ C, (a ∩ B).Nonempty) ∧ (∀ B ∈ C, (b ∩ B).Nonempty))) → False

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hgeLo hle13 hLlo hLhi hW12 hb4 hn4 hno34
  have hn4_le4 : (L.filter fun b => b.card = 4).card ≤ 4 := by omega
  have hcol7 : ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    by_cases hK7 : HasClique L3 7
    · exact h3 L hsize hlin hcov hle13 hb4 hn4_le4 (Or.inl hK7)
    · by_cases hC5 : HasC5K4 L3
      · exact h3 L hsize hlin hcov hle13 hb4 hn4_le4 (Or.inr (Or.inl hC5))
      · by_cases h7c : Has7cK3 L3
        · exact h3 L hsize hlin hcov hle13 hb4 hn4_le4 (Or.inr (Or.inr h7c))
        · have hno_K6 : ¬ HasK6DI2 L3 := fun h => h4 L hlin hb4 hn4_le4 (Or.inl h)
          have hno_11 : ¬ Has11cK2 L3 := fun h => h4 L hlin hb4 hn4_le4 (Or.inr h)
          rcases tutte_ind3_or_col L hC5 h7c hno_11 L3 subset_rfl hK7 7 (Or.inl ⟨rfl, hle13⟩) with
            hcol | ⟨I1, hI1sub, hI1_3, hI1_disj⟩
          · exact hcol
          · let H1s := L3 \ I1
            have hH1_le10 : H1s.card ≤ 10 := by
              have := card_sdiff_of_subset hI1sub; dsimp only [H1s, L3] at *; omega
            have hno7_H1 : ¬ HasClique H1s 7 := fun h => hK7 (hasClique_mono sdiff_subset h)
            rcases tutte_ind3_or_col L hC5 h7c hno_11 H1s sdiff_subset hno7_H1 6 (Or.inr ⟨rfl, hH1_le10⟩) with
              ⟨f6, hf6⟩ | ⟨I2, hI2sub, hI2_3, hI2_disj⟩
            · refine ⟨fun X => if h1x : X.1 ∈ I1 then ⟨6, by omega⟩
                else ⟨(f6 ⟨X.1, mem_sdiff.mpr ⟨X.2, h1x⟩⟩).1, lt_trans (f6 _).2 (by omega)⟩, ?_⟩
              intro A B hne hinter heq
              dsimp only at heq
              split_ifs at heq with hA hB hB'
              · obtain ⟨x, hx⟩ := hinter
                exact disjoint_left.mp (hI1_disj A.1 hA B.1 hB (fun h => hne (Subtype.ext h))) (mem_inter.mp hx).1 (mem_inter.mp hx).2
              · have hv := congrArg Fin.val heq; dsimp only at hv; omega
              · have hv := congrArg Fin.val heq; dsimp only at hv; omega
              · exact hf6 ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, mem_sdiff.mpr ⟨B.2, hB'⟩⟩
                  (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑H1s → Block13) h))) hinter (Fin.ext (by simpa using congrArg Fin.val heq))
            · exact exists_7col_of_two_ind3_no_K7 L hC5 hno_K6 hle13 hK7 I1 I2
                hI1sub hI1_3 hI1_disj (hI2sub.trans sdiff_subset) hI2_3 hI2_disj
                (disjoint_left.mpr fun B h1x h2x => (mem_sdiff.mp (hI2sub h2x)).2 h1x)
  exfalso
  by_cases h6 : ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · exact h1 L hsize hlin hcov hMcore hgeLo hle13 hLlo hLhi hW12 hb4 hn4 hno34 h6
  · exact h2 L hsize hlin hcov hMcore hgeLo hle13 hLlo hLhi hW12 hb4 hn4 hno34 h6 hcol7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
