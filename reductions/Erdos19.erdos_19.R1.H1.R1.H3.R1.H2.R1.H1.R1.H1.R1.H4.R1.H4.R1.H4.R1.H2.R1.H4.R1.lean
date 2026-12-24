import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1` (`n = 13`, `n_4 ≥ 3`)

Analytically closes two extremal boundary regimes of `P.H4.R1.H2.R1.H4` (`n = 13`, `3 ≤ n_4`,
`max|b| ≤ 4`, no three pairwise disjoint 4-blocks, `12 ≤ |W|`, `hMcore`):
1. `|L_3| = 5` (which forces `n_4 = 5`, `n_3 = 0`, `|L| = 53`): closed via a `k = 5` sequential
   matching extraction using Tutte's `d`-deficiency covering theorem, the small-target covering
   lemma (`|U_c| ≤ 4 < 5 ≤ deg`), Mendelsohn-Dulmage combination, and star acyclicity on
   `b_4 ∪ {w*}`, contradicting `hMcore`.
2. `n_4 = 9` (which forces `|L_3| = 9`, `n_3 = 0`, `|L| = 33`): closed via `k = 9` matching
   absorption (direct 8-edge extraction when `∃ v_0, d_4(v_0) = 0`; otherwise proving `|K_4| ≤ 3`,
   pre-covering `W_1` of size `≤ 2`, and taking an extremal family minimizing total excess over 4
   and maximizing total absorbed edges, where a 1-edge swap kills excess and `d_4(u) + d_4(w) ≤ 3`
   renders the tight set `T` acyclic), contradicting `hMcore`.

Splits the remaining `n_4 ≥ 3` cases into four disjoint sub-leaves (all preserving `hMcore`,
`12 ≤ |W|`, and no `3x4` disjoint):
- `H1`: `n_4 = 3` (`8 ≤ |L_3| ≤ 13`);
- `H2`: `n_4 = 4` (`6 ≤ |L_3| ≤ 13`);
- `H3`: `n_4 ∈ {5, 6}` (`6 ≤ |L_3| ≤ 13`);
- `H4`: `n_4 ∈ {7, 8}` (`7 ≤ |L_3| ≤ 12`).
-/

section

open Finset
open scoped Classical

namespace E19H42H4Tutte

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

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

/-- **Tutte's `d`-deficiency `T`-covering theorem**:
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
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

/-- Sharp concave-quadratic Tutte degree bound:
If every `v ∈ T` has `G.degree v ≥ |V| - D`, then:
- for `d = 1`: `2 * D ≤ |V| + 1` implies `q_T(G - S) ≤ |S| + 1` for ALL `S : Finset V`;
- for `d = 0`: `2 * D ≤ |V|` implies `q_T(G - S) ≤ |S|` for ALL nonempty `S : Finset V`. -/
private lemma tutte_quad_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (D : ℕ) (S : Finset V)
    (hdeg : ∀ v ∈ T, Fintype.card V ≤ G.degree v + D) :
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let r := ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard
    (2 * D ≤ Fintype.card V + 1 → r ≤ S.card + 1) ∧
    (S.Nonempty → 2 * D ≤ Fintype.card V → r ≤ S.card) := by
  intro GS r
  let bad : Finset GS.ConnectedComponent :=
    (Finset.univ : Finset GS.ConnectedComponent).filter (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ T)
  have hr_eq : r = bad.card := by
    change ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = bad.card
    rw [← Set.ncard_coe_finset bad]
    congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
  -- Lower bound on each component c ∈ bad: |c.supp| + |S| ≥ |V| - D + 1
  have hcomp_lb : ∀ c ∈ bad, Fintype.card V + 1 ≤ c.supp.ncard + S.card + D := by
    intro c hc
    obtain ⟨_, hodd, hcT⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxT : x.1 ∈ T := hcT x hx
    have hd := hdeg x.1 hxT
    -- Every neighbor y of x.1 in G either lies in S or lies in c.supp!
    let cVerts : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ (S : Set V), (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp)
    have hcVerts_le : cVerts.card ≤ c.supp.ncard := by
      let f : {v : V // v ∈ cVerts} → ↑c.supp := fun v =>
        let h := (Finset.mem_filter.mp v.2).2
        ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
      have hinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)
      have h1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact h1
    have hsub : insert x.1 (G.neighborFinset x.1) ⊆ cVerts ∪ S := by
      intro v hv
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hvS, ?_⟩
        rcases hv with rfl | hadj
        · exact hx
        · have hadjGS : GS.Adj x ⟨v, ⟨trivial, hvS⟩⟩ :=
            SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, hvS, hadj⟩)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGS).symm).trans hx
    have hcard_ins : (insert x.1 (G.neighborFinset x.1)).card = G.degree x.1 + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x.1), SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [hcard_ins] at hle
    have hun := Finset.card_union_le cVerts S
    omega
  -- Sum of |c.supp| over c ∈ bad plus |S| is at most |V|!
  have hsum_le : (∑ c ∈ bad, c.supp.ncard) + S.card ≤ Fintype.card V := by
    let allC : Finset ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
      bad.biUnion (fun c => c.supp.toFinset)
    have hdisj : (bad : Set GS.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) := by
      intro c1 _ c2 _ hne
      exact Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent GS hne)
    have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Set.ncard_eq_toFinset_card']
    have hle_verts : allC.card ≤ Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ allC
    have hverts_eq : Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts + S.card = Fintype.card V := by
      rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
      have h1 := Set.ncard_union_eq (disjoint_sdiff_self_left : Disjoint (Set.univ \ (S : Set V)) (S : Set V))
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_of_subset (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at h1
      exact h1.symm
    omega
  have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := by
    intro c hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  have hr_sum1 : bad.card ≤ ∑ c ∈ bad, c.supp.ncard := by
    calc bad.card = ∑ _c ∈ bad, 1 := by simp
      _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum hge1
  set h := Fintype.card V
  set s := S.card
  rw [hr_eq]
  constructor
  · intro h2D
    by_contra hgt
    have hr2 : s + 2 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 2) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr2
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 2) * (a + 1) := by
        have hmul2 : (s + 2) * (a + 1) = s * a + s + 2 * a + 2 := by ring
        have hsa : 0 ≤ s * a := Nat.zero_le _
        omega
      rw [ha_eq] at hmul hsum_lb
      omega
  · intro hSne h2D
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hSne
    by_contra hgt
    have hr1 : s + 1 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 1) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr1
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 1) * (a + 1) := by
        have hmul2 : (s + 1) * (a + 1) = s * a + s + a + 1 := by ring
        have hsa : a ≤ s * a := Nat.le_mul_of_pos_left a (by omega)
        omega
      rw [ha_eq] at hmul hsum_lb
      omega

/-- **Mendelsohn-Dulmage combination (deficiency ≤ 1)**:
Given `T ⊆ A` and matchings `M1` covering all of `T` and `M2` leaving at most 1 vertex of `A`
uncovered, there exists a matching `M` covering all of `T` and leaving at most 1 vertex of `A` uncovered. -/
private theorem mendelsohn_dulmage_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T A : Finset V) (hTA : T ⊆ A)
    (M1 M2 : G.Subgraph) (hM1 : M1.IsMatching) (hM2 : M2.IsMatching)
    (hcov1 : ∀ v ∈ T, v ∈ M1.verts)
    (hcov2 : (A.filter (fun v => v ∉ M2.verts)).card ≤ 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ v ∈ T, v ∈ M.verts) ∧ (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
  by_cases hall2 : ∀ v ∈ T, v ∈ M2.verts
  · exact ⟨M2, hM2, hall2, hcov2⟩
  push Not at hall2
  obtain ⟨x, hxT, hx2⟩ := hall2
  have hxA : x ∈ A := hTA hxT
  -- Every v ∈ A \ {x} is in M2.verts!
  have hA_other : ∀ v ∈ A, v ≠ x → v ∈ M2.verts := by
    intro v hvA hvx
    by_contra hv2
    have hsub : ({x, v} : Finset V) ⊆ A.filter (fun w => w ∉ M2.verts) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxA, hx2⟩
      · exact Finset.mem_filter.mpr ⟨hvA, hv2⟩
    have h2 : 2 ≤ (A.filter (fun w => w ∉ M2.verts)).card :=
      (Finset.card_pair hvx.symm).symm ▸ Finset.card_le_card hsub
    omega
  let Hstep : V → V → Prop := fun u v => M1.Adj u v ∨ M2.Adj u v
  let Reach : V → Prop := Relation.ReflTransGen Hstep x
  have hreach_adj : ∀ u v, Hstep u v → (Reach u ↔ Reach v) := by
    intro u v huv
    refine ⟨fun h => h.tail huv, fun h => h.tail ?_⟩
    rcases huv with h1 | h2
    · exact Or.inl (M1.adj_symm h1)
    · exact Or.inr (M2.adj_symm h2)
  -- Define swapped matching M: M1 on Reach, M2 outside Reach
  let M : G.Subgraph := {
    verts := {u : V | (Reach u ∧ u ∈ M1.verts) ∨ (¬ Reach u ∧ u ∈ M2.verts)}
    Adj := fun u v => (Reach u ∧ M1.Adj u v) ∨ (¬ Reach u ∧ M2.Adj u v)
    adj_sub := by
      rintro u v (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact h1.adj_sub
      · exact h2.adj_sub
    edge_vert := by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨hr, M1.edge_vert h1⟩
      · exact Or.inr ⟨hnr, M2.edge_vert h2⟩
    symm := ⟨by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨(hreach_adj u v (Or.inl h1)).mp hr, M1.adj_symm h1⟩
      · exact Or.inr ⟨fun h => hnr ((hreach_adj u v (Or.inr h2)).mpr h), M2.adj_symm h2⟩⟩
  }
  have hMmatch : M.IsMatching := by
    rintro u (⟨hr, hu1⟩ | ⟨hnr, hu2⟩)
    · obtain ⟨w, huw, huniq⟩ := hM1 hu1
      refine ⟨w, Or.inl ⟨hr, huw⟩, ?_⟩
      rintro w' (⟨_, h1⟩ | ⟨hnr', _⟩)
      · exact huniq w' h1
      · exact (hnr' hr).elim
    · obtain ⟨w, huw, huniq⟩ := hM2 hu2
      refine ⟨w, Or.inr ⟨hnr, huw⟩, ?_⟩
      rintro w' (⟨hr', _⟩ | ⟨_, h2⟩)
      · exact (hnr hr').elim
      · exact huniq w' h2
  have hcovT : ∀ v ∈ T, v ∈ M.verts := by
    intro v hvT
    by_cases hrv : Reach v
    · exact Or.inl ⟨hrv, hcov1 v hvT⟩
    · have hvx : v ≠ x := fun h => hrv (h ▸ Relation.ReflTransGen.refl)
      exact Or.inr ⟨hrv, hA_other v (hTA hvT) hvx⟩
  -- At most one vertex in Reach can be outside M1.verts (unique alternating path from x!)
  have huniq_miss : ∀ y₁ y₂ : V, Reach y₁ → y₁ ∉ M1.verts → Reach y₂ → y₂ ∉ M1.verts → y₁ = y₂ := by
    have hmin_walk : ∀ y, Reach y → y ∉ M1.verts →
        ∃ L : ℕ, ∃ p : ℕ → V, p 0 = x ∧ p L = y ∧ L % 2 = 0 ∧ 0 < L ∧
          ∀ i < L, (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
                   (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
      intro y hry hy1
      have hyx : y ≠ x := fun h => hy1 (h ▸ hcov1 x hxT)
      have hex := exists_walk_of_rtg hry
      set L := Nat.find hex
      obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
        intro i hi heq
        apply Nat.find_min hex (show L - 2 < L by omega)
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
        · dsimp only
          split_ifs with hji
          · have h1 : L - 2 = i := by omega
            have h2 : i + 2 = L := by omega
            rw [h1, ← heq, h2, hpL]
          · have : L - 2 + 2 = L := by omega
            rw [this, hpL]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]
              exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]
              exact hp (j + 2) (by omega)
      have hstep_m : ∀ i < L,
          (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
          (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
        intro i
        induction i with
        | zero =>
          intro h0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rcases hp 0 h0 with h1 | h2
          · exact h1
          · exact (hx2 (hp0 ▸ M2.edge_vert h2)).elim
        | succ i ih =>
          intro hi
          obtain ⟨heven, hodd⟩ := ih (by omega)
          constructor
          · intro hmod
            have hprev := hodd (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exact h1
            · exfalso
              have heq := hM2.eq_of_adj_left h2 (M2.adj_symm hprev)
              exact hnoback i (by omega) heq
          · intro hmod
            have hprev := heven (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exfalso
              have heq := hM1.eq_of_adj_left h1 (M1.adj_symm hprev)
              exact hnoback i (by omega) heq
            · exact h2
      have hLpos : 0 < L := by
        by_contra h0
        have hL0 : Nat.find hex = 0 := by change L = 0; omega
        rw [hL0] at hpL; exact hyx (hpL.symm.trans hp0)
      have hLeven : L % 2 = 0 := by
        by_contra hodd
        have hlast := (hstep_m (L - 1) (by omega)).1 (by omega)
        have hL1 : L - 1 + 1 = L := by omega
        rw [hL1, hpL] at hlast
        exact hy1 (M1.edge_vert (M1.adj_symm hlast))
      exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_m⟩
    intro y₁ y₂ hr1 hy1 hr2 hy2
    obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk y₁ hr1 hy1
    obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk y₂ hr2 hy2
    have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
      intro t
      induction t with
      | zero => intro _ _; exact hp₁0.trans hp₂0.symm
      | succ t ih =>
        intro ht1 ht2
        have heq := ih (by omega) (by omega)
        rcases Nat.mod_two_eq_zero_or_one t with hm | hm
        · have h1 := (hp₁ t (by omega)).1 hm
          have h2 := (hp₂ t (by omega)).1 hm
          rw [heq] at h1
          exact hM1.eq_of_adj_left h1 h2
        · have h1 := (hp₁ t (by omega)).2 hm
          have h2 := (hp₂ t (by omega)).2 hm
          rw [heq] at h1
          exact hM2.eq_of_adj_left h1 h2
    by_cases hlt1 : L₁ < L₂
    · exfalso
      have h1 := hagree L₁ le_rfl (by omega)
      have hstep := (hp₂ L₁ hlt1).1 hL₁ev
      rw [← h1, hp₁L] at hstep
      exact hy1 (M1.edge_vert hstep)
    · by_cases hlt2 : L₂ < L₁
      · exfalso
        have h2 := hagree L₂ (by omega) le_rfl
        have hstep := (hp₁ L₂ hlt2).1 hL₂ev
        rw [h2, hp₂L] at hstep
        exact hy2 (M1.edge_vert hstep)
      · have hLeq : L₁ = L₂ := by omega
        have h3 := hagree L₁ le_rfl (by omega)
        rw [hp₁L, hLeq, hp₂L] at h3
        exact h3
  have hcovA : (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hy₁A, hy₁M⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₂A, hy₂M⟩ := Finset.mem_filter.mp hy₂
    have hr1 : Reach y₁ := by
      by_contra hnr
      have hne : y₁ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₁M (Or.inr ⟨hnr, hA_other y₁ hy₁A hne⟩)
    have hr2 : Reach y₂ := by
      by_contra hnr
      have hne : y₂ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₂M (Or.inr ⟨hnr, hA_other y₂ hy₂A hne⟩)
    exact huniq_miss y₁ y₂ hr1 (fun h => hy₁M (Or.inl ⟨hr1, h⟩)) hr2 (fun h => hy₂M (Or.inl ⟨hr2, h⟩))
  refine ⟨M, hMmatch, hcovT, ?_⟩
  convert hcovA


/-- **Small-target Tutte covering (`d = 0`)**:
If every vertex `v ∈ T` has degree at least `|T|` in `G`, then `G` has a matching covering all of `T`. -/
private theorem small_T_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hdeg : ∀ v ∈ T, T.card ≤ G.degree v) :
    ∃ M : G.Subgraph, M.IsMatching ∧ ∀ v ∈ T, v ∈ M.verts := by
  have hcov : ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ 0 := by
    refine tutte_cover_with_deficiency G T 0 fun S => ?_
    intro GS
    rw [add_zero]
    let bad : Finset GS.ConnectedComponent :=
      (Finset.univ : Finset GS.ConnectedComponent).filter
        (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ T)
    have hr_eq : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = bad.card := by
      rw [← Set.ncard_coe_finset bad]
      congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
    rw [hr_eq]
    by_contra hgt
    have hr1 : S.card + 1 ≤ bad.card := by omega
    have hbad_ne : bad.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hbad_ne
    obtain ⟨_, _, hc₀T⟩ := Finset.mem_filter.mp hc₀
    obtain ⟨x₀, hx₀⟩ := c₀.nonempty_supp
    have hx₀T : x₀.1 ∈ T := hc₀T x₀ hx₀
    have hdx₀ : T.card ≤ G.degree x₀.1 := hdeg x₀.1 hx₀T
    -- Upper bound: G.degree x₀.1 + 1 ≤ c₀.supp.ncard + S.card
    let cVerts : Finset V := Finset.univ.filter (fun v =>
      ∃ hv : v ∉ (S : Set V),
        (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c₀.supp)
    have hcVerts_le : cVerts.card ≤ c₀.supp.ncard := by
      let f : {v : V // v ∈ cVerts} → ↑c₀.supp := fun v =>
        let h := (Finset.mem_filter.mp v.2).2
        ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
      have hinj : Function.Injective f := fun a b hab =>
        Subtype.ext (congrArg (fun z => z.1.1) hab)
      have h1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact h1
    have hsub : insert x₀.1 (G.neighborFinset x₀.1) ⊆ cVerts ∪ S := by
      intro v hv
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hvS, ?_⟩
        rcases hv with rfl | hadj
        · exact hx₀
        · have hadjGS : GS.Adj x₀ ⟨v, ⟨trivial, hvS⟩⟩ :=
            SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x₀.2.2, by simp, hvS, hadj⟩)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable hadjGS).symm).trans hx₀
    have hdeg_ub : G.degree x₀.1 + 1 ≤ c₀.supp.ncard + S.card := by
      have hcard_ins : (insert x₀.1 (G.neighborFinset x₀.1)).card = G.degree x₀.1 + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x₀.1),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [hcard_ins] at hle
      have hun := Finset.card_union_le cVerts S
      omega
    -- Sum of |c.supp| over c ∈ bad is at most T.card
    have hsum_le_T : ∑ c ∈ bad, c.supp.ncard ≤ T.card := by
      let allC : Finset ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
        bad.biUnion (fun c => c.supp.toFinset)
      have hdisj : (bad : Set GS.ConnectedComponent).PairwiseDisjoint
          (fun c => c.supp.toFinset) := by
        intro c₁ _ c₂ _ hne
        exact Set.disjoint_toFinset.mpr
          (SimpleGraph.pairwise_disjoint_supp_connectedComponent GS hne)
      have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Set.ncard_eq_toFinset_card']
      have hle : allC.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
        · intro x hx
          obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp hc).2.2 x (Set.mem_toFinset.mp hxc)
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
      omega
    -- Every c ∈ bad has c.supp.ncard ≥ 1
    have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := by
      intro c _
      obtain ⟨x, hx⟩ := c.nonempty_supp
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    have hsplit : ∑ c ∈ bad, c.supp.ncard =
        c₀.supp.ncard + ∑ c ∈ bad.erase c₀, c.supp.ncard := by
      rw [← Finset.add_sum_erase _ _ hc₀]
    have hrest : bad.card - 1 ≤ ∑ c ∈ bad.erase c₀, c.supp.ncard := by
      calc bad.card - 1 = (bad.erase c₀).card := (Finset.card_erase_of_mem hc₀).symm
        _ = ∑ _c ∈ bad.erase c₀, 1 := by simp
        _ ≤ ∑ c ∈ bad.erase c₀, c.supp.ncard :=
            Finset.sum_le_sum fun c hc => hge1 c (Finset.mem_of_mem_erase hc)
    omega
  obtain ⟨M, hM, h0⟩ := hcov
  refine ⟨M, hM, fun v hv => ?_⟩
  by_contra hnot
  have hpos : 0 < (T.filter (fun u => u ∉ M.verts)).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hnot⟩⟩
  omega

end E19H42H4Tutte

namespace E19H42H4

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Pair-counting identity on `Fin 13` when every block has size `2`, `3`, or `4`:
`3 * |L_4| + 2 * |L_3| + |L| = 78`. -/
private lemma count_4_3_eq_78 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) :
    3 * (L.filter fun b => b.card = 4).card +
      2 * (L.filter fun b => 3 ≤ b.card).card + L.card = 78 := by
  let P := (Finset.univ : Finset (Fin 13)).powersetCard 2
  have hPcard : P.card = 78 := by decide
  have hPeq : P = L.biUnion (fun b => b.powersetCard 2) := by
    ext p
    simp only [P, mem_powersetCard, subset_univ, true_and, mem_biUnion]
    constructor
    · intro hp2
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hp2
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      exact ⟨e, heL, by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption, card_pair hij⟩
    · rintro ⟨_, _, _, hp2⟩; exact hp2
  have hdisj : (L : Set Block13).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
    rw [mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := subset_inter hpa.1 hpb.1
    have hle := (card_le_card hsub).trans (hlin a ha b hb hab)
    omega
  have hsum : ∑ b ∈ L, (b.powersetCard 2).card = 78 := by
    rw [← card_biUnion hdisj, ← hPeq, hPcard]
  have hterm : ∀ b ∈ L, (b.powersetCard 2).card =
      1 + (if 3 ≤ b.card then 2 else 0) + (if b.card = 4 then 3 else 0) := by
    intro b hbL
    rw [card_powersetCard]
    have h2 := hsize b hbL
    have h4 := hb4 b hbL
    interval_cases h : b.card <;> decide
  have hsum2 : ∑ b ∈ L, (b.powersetCard 2).card =
      L.card + 2 * (L.filter fun b => 3 ≤ b.card).card +
        3 * (L.filter fun b => b.card = 4).card := by
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
    simp only [sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero, add_zero]
    ring
  omega

/-- Exact vertex-degree partition when all blocks in `L3` have size `4`:
`d_2(v) + 3 * d_4(v) = 12`. -/
private lemma deg2_add_three_deg4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (honly24 : ∀ b ∈ L, b.card = 2 ∨ b.card = 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hunion : Finset.univ.erase v = Bv.biUnion (fun b => b.erase v) := by
    ext u
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, Bv, mem_filter]
    constructor
    · intro huv
      obtain ⟨e, heL, hve, hue⟩ := hcov v u huv.symm
      exact ⟨e, ⟨heL, hve⟩, huv, hue⟩
    · rintro ⟨_, _, huv, _⟩; exact huv
  have hdisj : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun u hua hub => ?_
    have hva : v ∈ a := (mem_filter.mp ha).2
    have hvb : v ∈ b := (mem_filter.mp hb).2
    have huv : u ≠ v := (mem_erase.mp hua).1
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩
      · exact mem_inter.mpr ⟨hva, hvb⟩
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
    rw [card_pair huv] at hle
    omega
  have h12 : (Finset.univ.erase v).card = 12 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hsum : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    rw [← card_biUnion hdisj, ← hunion, h12]
  have hterm : ∀ b ∈ Bv, (b.erase v).card =
      (if b.card = 2 then 1 else 0) + (if b.card = 4 then 3 else 0) := by
    intro b hb
    obtain ⟨hbL, hvb⟩ := mem_filter.mp hb
    rw [card_erase_of_mem hvb]
    rcases honly24 b hbL with h | h <;> simp [h]
  have hsum2 : ∑ b ∈ Bv, (b.erase v).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
    rw [sum_congr rfl hterm, sum_add_distrib]
    simp only [sum_ite, sum_const, smul_eq_mul, mul_one, sum_const_zero, add_zero]
    have hf2 : Bv.filter (fun b => b.card = 2) = L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      ext b; simp only [Bv, mem_filter]; tauto
    have hf4 : Bv.filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
      ext b; simp only [Bv, mem_filter]; tauto
    rw [hf2, hf4]; ring
  omega

/-- Transferring an `L2`-level `hMcore` witness to any `M ⊆ L` containing `L3`. -/
private lemma contradict_hMcore_of_L2 {L : Finset Block13}
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNdisj : ∀ A e, e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v, k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13)
    (hacyc : ∀ B, B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  apply hno
  refine ⟨k, c3, N, hc3, hNmatch, hNdisj, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
    have hle := card_le_card hsub
    have := hdeg v
    omega
  · intro B hB hBne
    have hBsub : B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) := by
      intro v hvB
      have hvM := (mem_filter.mp (hB hvB)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
      have hle := card_le_card hsub
      have hdv := hdeg v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨x, hxB, hdegx⟩ := hacyc B hBsub hBne
    refine ⟨x, hxB, ?_⟩
    have hsub : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) ⊆
        (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) :=
      filter_subset_filter _ (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    exact (card_le_card hsub).trans hdegx

/-- Star acyclicity: if every edge of `E` has size `2`, no edge of `E` is contained in `S`,
and `T ⊆ S ∪ {w*}` (or `T ⊆ S`), then `E` is acyclic on `T`. -/
private lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (S : Finset (Fin 13)) (hno_in_S : ∀ e ∈ E, ¬ e ⊆ S)
    (w : Fin 13) (T : Finset (Fin 13)) (hT : T ⊆ insert w S) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hother : ∃ x ∈ B, x ≠ w
  · obtain ⟨x, hxB, hxw⟩ := hother
    have hxS : x ∈ S := by
      have hxT := hT (hBT hxB)
      rw [mem_insert] at hxT
      exact hxT.resolve_left hxw
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, w}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e heE)
      have haB : a ∈ B := heB (by simp)
      have hbB : b ∈ B := heB (by simp)
      have hneS : ¬ ({a, b} : Block13) ⊆ S := hno_in_S _ heE
      have hxab : x = a ∨ x = b := by simpa using hxe
      rw [mem_singleton]
      rcases hxab with rfl | rfl
      · have hbw : b = w := by
          by_contra hne
          have hbS : b ∈ S := (mem_insert.mp (hT (hBT hbB))).resolve_left hne
          apply hneS; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [hbw]
      · have haw : a = w := by
          by_contra hne
          have haS : a ∈ S := (mem_insert.mp (hT (hBT haB))).resolve_left hne
          apply hneS; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [haw, Finset.pair_comm]
    exact (card_le_card hsub).trans (by simp)
  · push Not at hother
    obtain ⟨x, hxB⟩ := hBne
    have hxw : x = w := hother x hxB
    refine ⟨x, hxB, ?_⟩
    have hempty : (E.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heE, _, heB⟩ := mem_filter.mp he
      have h2 := hE2 e heE
      have hB1 : B.card ≤ 1 := by
        have hsub : B ⊆ {w} := fun z hz => mem_singleton.mpr (hother z hz)
        exact (card_le_card hsub).trans (by simp)
      have := card_le_card heB
      omega
    rw [hempty, card_empty]; omega

/-- Graph degree relation on induced subgraph `V = {v // v ∉ S}` of `E ⊆ L2` on `Fin 13`:
`|V| + deg_E(u) ≤ G.degree u + 13`. -/
private lemma induced_deg_rel {S : Finset (Fin 13)} {E : Finset Block13}
    (hE2 : ∀ e ∈ E, e.card = 2)
    (G : SimpleGraph {v : Fin 13 // v ∉ S}) [DecidableRel G.Adj]
    (hGadj : ∀ u w : {v : Fin 13 // v ∉ S}, G.Adj u w ↔ ({u.1, w.1} : Block13) ∈ E)
    (u : {v : Fin 13 // v ∉ S}) :
    Fintype.card {v : Fin 13 // v ∉ S} + (E.filter fun e => u.1 ∈ e).card ≤
      G.degree u + 13 := by
  let V := {v : Fin 13 // v ∉ S}
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  let nonU : Finset V := (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w)
  let nbrU : Finset V := G.neighborFinset u
  have hdisjU : Disjoint nbrU nonU := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset] at h1
    exact (mem_filter.mp h2).2 h1
  have hunionU : nbrU ∪ nonU = Finset.univ.erase u := by
    ext w
    simp only [nbrU, nonU, mem_union, SimpleGraph.mem_neighborFinset, mem_filter, mem_erase,
      mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (G.ne_of_adj h).symm
      · exact hne
    · intro hne; by_cases ha : G.Adj u w <;> tauto
  have hcardU : G.degree u + nonU.card = Fintype.card V - 1 := by
    have h1 := congrArg Finset.card hunionU
    rw [card_union_of_disjoint hdisjU, SimpleGraph.card_neighborFinset_eq_degree,
      card_erase_of_mem (mem_univ u), card_univ] at h1
    exact h1
  let nonV : Finset (Fin 13) :=
    (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Block13) ∉ E)
  let nbrV : Finset (Fin 13) :=
    (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Block13) ∈ E)
  have hnonU_le : nonU.card ≤ nonV.card := by
    refine card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      obtain ⟨hwne, hna⟩ := mem_filter.mp hw
      have hne1 : w.1 ≠ u.1 := fun heq => (mem_erase.mp hwne).1 (Subtype.ext heq)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne1, mem_univ _⟩, fun hm => hna ((hGadj u w).mpr hm)⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
  have hcardV : nbrV.card + nonV.card = 12 := by
    have hd : Disjoint nbrV nonV := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu : nbrV ∪ nonV = Finset.univ.erase u.1 := by
      ext w; simp only [nbrV, nonV, mem_union, mem_filter]; tauto
    have h1 := congrArg Finset.card hu
    rw [card_union_of_disjoint hd, card_erase_of_mem (mem_univ u.1), card_univ,
      Fintype.card_fin] at h1
    exact h1
  have hnbrV_eq : nbrV.card = (E.filter fun e => u.1 ∈ e).card := by
    refine card_bij (fun w _ => ({u.1, w} : Block13)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hne1 : w₁ ≠ u.1 := (mem_erase.mp (mem_filter.mp hw₁).1).1
      have hmem : w₁ ∈ ({u.1, w₂} : Block13) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exact (hne1 h).elim
      · exact h
    · intro e he
      obtain ⟨heE, hue⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e heE)
      have hx : u.1 = x ∨ u.1 = y := by simpa [hexy] using hue
      rcases hx with rfl | rfl
      · exact ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.symm, mem_univ _⟩, hexy ▸ heE⟩, hexy.symm⟩
      · exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxy, mem_univ _⟩,
          by rw [Finset.pair_comm]; exact hexy ▸ heE⟩, by rw [Finset.pair_comm]; exact hexy.symm⟩
  dsimp only [V] at hcardU
  have hposV : 0 < Fintype.card {v : Fin 13 // v ∉ S} := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

/-- Extract a matching `Nk ⊆ E` from a `SimpleGraph.Subgraph` matching `M` on `V = {v // v ∉ S}`. -/
private lemma extract_matching_from_subgraph {S : Finset (Fin 13)} {E : Finset Block13}
    (hE2 : ∀ e ∈ E, e.card = 2)
    (G : SimpleGraph {v : Fin 13 // v ∉ S})
    (hGadj : ∀ u w : {v : Fin 13 // v ∉ S}, G.Adj u w ↔ ({u.1, w.1} : Block13) ∈ E)
    (M : G.Subgraph) (hM : M.IsMatching) :
    let Nk := E.filter fun e => ∃ u w : {v : Fin 13 // v ∉ S}, M.Adj u w ∧ e = {u.1, w.1}
    Nk ⊆ E ∧
    (∀ e ∈ Nk, Disjoint e S) ∧
    (∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ u : {v : Fin 13 // v ∉ S},
      ((E \ Nk).filter fun e => u.1 ∈ e).card =
        if u ∈ M.verts then (E.filter fun e => u.1 ∈ e).card - 1
        else (E.filter fun e => u.1 ∈ e).card) ∧
    (∀ v ∈ S, ((E \ Nk).filter fun e => v ∈ e).card = (E.filter fun e => v ∈ e).card) := by
  intro Nk
  have hsub : Nk ⊆ E := filter_subset _ _
  have hdisjS : ∀ e ∈ Nk, Disjoint e S := by
    intro e he
    obtain ⟨_, u, w, _, rfl⟩ := mem_filter.mp he
    rw [Finset.disjoint_left]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact u.2
    · exact w.2
  have hmatch : ∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, u₁, w₁, hadj₁, rfl⟩ := mem_filter.mp he₁
    obtain ⟨_, u₂, w₂, hadj₂, rfl⟩ := mem_filter.mp he₂
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · have hu : u₁ = u₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left hadj₁ hadj₂
      exact hne (by rw [hw])
    · have hu : u₁ = w₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left hadj₁ (M.adj_symm hadj₂)
      exact hne (by rw [hw, Finset.pair_comm])
    · have hu : w₁ = u₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) hadj₂
      exact hne (by rw [hw, Finset.pair_comm])
    · have hu : w₁ = w₂ := Subtype.ext h; subst hu
      have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) (M.adj_symm hadj₂)
      exact hne (by rw [hw])
  have hdeg_eq : ∀ v : Fin 13,
      ((E \ Nk).filter fun e => v ∈ e).card + (Nk.filter fun e => v ∈ e).card =
        (E.filter fun e => v ∈ e).card := by
    intro v
    have hd : Disjoint ((E \ Nk).filter fun e => v ∈ e) (Nk.filter fun e => v ∈ e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hu : ((E \ Nk).filter fun e => v ∈ e) ∪ (Nk.filter fun e => v ∈ e) =
        E.filter fun e => v ∈ e := by
      ext e; simp only [mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨⟨heE, _⟩, hv⟩ | ⟨heN, hv⟩)
        · exact ⟨heE, hv⟩
        · exact ⟨hsub heN, hv⟩
      · rintro ⟨heE, hv⟩; by_cases heN : e ∈ Nk <;> tauto
    rw [← card_union_of_disjoint hd, hu]
  refine ⟨hsub, hdisjS, hmatch, ?_, ?_⟩
  · intro u
    have hsplit := hdeg_eq u.1
    by_cases huM : u ∈ M.verts
    · rw [if_pos huM]
      obtain ⟨w, hadj, _⟩ := hM huM
      have he_mem : ({u.1, w.1} : Block13) ∈ Nk.filter (fun e => u.1 ∈ e) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(hGadj u w).mp (M.adj_sub hadj), u, w, hadj, rfl⟩,
          by simp⟩
      have hcard1 : (Nk.filter fun e => u.1 ∈ e).card = 1 := by
        refine card_eq_one.mpr ⟨{u.1, w.1}, ?_⟩
        ext e; simp only [mem_singleton]
        constructor
        · intro he
          by_contra hne
          have hd := hmatch e (mem_filter.mp he).1 {u.1, w.1} (mem_filter.mp he_mem).1 hne
          exact Finset.disjoint_left.mp hd (mem_filter.mp he).2 (by simp)
        · rintro rfl; exact he_mem
      omega
    · rw [if_neg huM]
      have hcard0 : (Nk.filter fun e => u.1 ∈ e).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heN, hue⟩ := mem_filter.mp he
        obtain ⟨_, a, b, hadj, rfl⟩ := mem_filter.mp heN
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with h | h
        · exact huM ((Subtype.ext h) ▸ M.edge_vert hadj)
        · exact huM ((Subtype.ext h) ▸ M.edge_vert (M.adj_symm hadj))
      omega
  · intro v hvS
    have hsplit := hdeg_eq v
    have hcard0 : (Nk.filter fun e => v ∈ e).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      exact Finset.disjoint_left.mp (hdisjS e (mem_filter.mp he).1) (mem_filter.mp he).2 hvS
    omega

/- ## Part 1: Closing `|L_3| = 5` (forces `n_4 = 5`, `n_3 = 0`, `|L| = 53`) -/

set_option maxHeartbeats 2400000 in
private lemma close_L3_eq_5 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_5 : (L.filter fun b => 3 ≤ b.card).card = 5)
    (hLhi : L.card ≤ 54)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) : False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L4 := L.filter fun b => b.card = 4
  set L2 := L.filter fun b => b.card = 2
  have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
  change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
  have hL4_sub : L4 ⊆ L3 := fun b hb => by
    obtain ⟨hbL, h4⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨hbL, by omega⟩
  have hL4_le : L4.card ≤ 5 := hL3_5 ▸ card_le_card hL4_sub
  have hL4_eq5 : L4.card = 5 := by omega
  have hL4_eq : L4 = L3 := eq_of_subset_of_card_le hL4_sub (by omega)
  have hL3_4 : ∀ b ∈ L3, b.card = 4 := fun b hb => by
    have hb4' : b ∈ L4 := hL4_eq.symm ▸ hb
    exact (mem_filter.mp hb4').2
  have honly24 : ∀ b ∈ L, b.card = 2 ∨ b.card = 4 := by
    intro b hbL
    have h2 := hsize b hbL
    have h4 := hb4 b hbL
    by_cases h3 : 3 ≤ b.card
    · exact Or.inr (hL3_4 b (mem_filter.mpr ⟨hbL, h3⟩))
    · exact Or.inl (by omega)
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (mem_filter.mp he).2
  -- Enumerate L3 as b_enum : Fin 5 ≃ ↑L3
  have hcard_coe : Fintype.card ↑L3 = 5 := by rw [Fintype.card_coe, hL3_5]
  obtain ⟨e5⟩ : Nonempty (↑L3 ≃ Fin 5) := ⟨Fintype.equivFinOfCardEq hcard_coe⟩
  let B : Fin 5 → Block13 := fun c => (e5.symm c).1
  have hB_mem : ∀ c, B c ∈ L3 := fun c => (e5.symm c).2
  have hB_card : ∀ c, (B c).card = 4 := fun c => hL3_4 _ (hB_mem c)
  have hB_inj : Function.Injective B := fun c₁ c₂ h => by
    have : e5.symm c₁ = e5.symm c₂ := Subtype.ext h
    exact e5.symm.injective this
  -- Targets: targ v = 8 if v ∈ B 4 else 7
  let targ : Fin 13 → ℕ := fun v => if v ∈ B ⟨4, by omega⟩ then 8 else 7
  let leftAt : ℕ → Fin 13 → ℕ := fun t v =>
    (Finset.univ.filter fun c : Fin 5 => t ≤ c.1 ∧ v ∉ B c).card
  -- Relationship between leftAt 0 v and d_4(v)
  have hleft0_add : ∀ v : Fin 13,
      leftAt 0 v + (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 5 := by
    intro v
    have hd4 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
        (Finset.univ.filter fun c : Fin 5 => v ∈ B c).card := by
      refine card_bij (fun b hb => e5 ⟨b, hL4_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩) ?_ ?_ ?_
      · intro b hb
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [B] using (mem_filter.mp hb).2.2
      · intro b₁ _ b₂ _ h
        have := e5.injective h
        exact congrArg Subtype.val this
      · intro c hc
        have hvc : v ∈ B c := (mem_filter.mp hc).2
        have hBcL : B c ∈ L := (mem_filter.mp (hB_mem c)).1
        refine ⟨B c, mem_filter.mpr ⟨hBcL, hB_card c, hvc⟩, ?_⟩
        simp [B]
    rw [hd4]
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin 5 => 0 ≤ c.1 ∧ v ∉ B c)
        (Finset.univ.filter fun c : Fin 5 => v ∈ B c) := by
      rw [Finset.disjoint_left]; intro c h1 h2
      exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
    have hunion : (Finset.univ.filter fun c : Fin 5 => 0 ≤ c.1 ∧ v ∉ B c) ∪
        (Finset.univ.filter fun c : Fin 5 => v ∈ B c) = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, Nat.zero_le, true_and]; tauto
    have h1 := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at h1
    exact h1
  have hleft_step : ∀ (t : ℕ) (ht : t < 5) (v : Fin 13),
      leftAt t v = leftAt (t + 1) v + (if v ∉ B ⟨t, ht⟩ then 1 else 0) := by
    intro t ht v
    let c₀ : Fin 5 := ⟨t, ht⟩
    let S1 := Finset.univ.filter fun c : Fin 5 => t ≤ c.1 ∧ v ∉ B c
    let S2 := Finset.univ.filter fun c : Fin 5 => t + 1 ≤ c.1 ∧ v ∉ B c
    change S1.card = S2.card + (if v ∉ B c₀ then 1 else 0)
    have hnot : c₀ ∉ S2 := by simp [S2, c₀]
    by_cases hv : v ∉ B c₀
    · rw [if_pos hv]
      have heq : S1 = insert c₀ S2 := by
        ext c; simp only [S1, S2, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨hle, hvc⟩
          by_cases hct : c.1 = t
          · left; exact Fin.ext hct
          · right; exact ⟨by omega, hvc⟩
        · rintro (rfl | ⟨hle, hvc⟩)
          · exact ⟨le_rfl, hv⟩
          · exact ⟨by omega, hvc⟩
      rw [heq, card_insert_of_notMem hnot]
    · rw [if_neg hv, add_zero]
      congr 1; ext c; simp only [S1, S2, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hle, hvc⟩
        have hne : c ≠ c₀ := fun heq => hv (heq ▸ hvc)
        have hne' : c.1 ≠ t := fun h => hne (Fin.ext h)
        exact ⟨by omega, hvc⟩
      · rintro ⟨hle, hvc⟩; exact ⟨by omega, hvc⟩
  -- Inductive construction of E_t (remaining edges) and matchings for t = 0..4
  have hstep_ind : ∀ t ≤ 4,
      ∃ (E : Finset Block13) (N : Fin 5 → Finset Block13),
        E ⊆ L2 ∧
        (∀ c : Fin 5, t ≤ c.1 → N c = ∅) ∧
        (∀ c : Fin 5, N c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c, ∀ e ∈ N c, Disjoint (B c) e) ∧
        E = L2 \ Finset.univ.biUnion N ∧
        (∀ v : Fin 13, (E.filter fun e => v ∈ e).card ≤ targ v + leftAt t v) ∧
        (Finset.univ.filter fun v : Fin 13 =>
          (E.filter fun e => v ∈ e).card = targ v + leftAt t v ∧
            targ v < (E.filter fun e => v ∈ e).card).card ≤ t + 1 := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨L2, fun _ => ∅, Subset.rfl, fun _ _ => rfl, fun _ => empty_subset _,
        fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim,
        by ext e; simp, ?_, ?_⟩
      · intro v
        have hd := deg2_add_three_deg4 L hsize hlin hcov honly24 v
        have hl := hleft0_add v
        have hf : (L2.filter fun e => v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e) := by
          ext e; simp only [L2, mem_filter]; tauto
        rw [hf]
        dsimp only [targ]
        split_ifs <;> omega
      · -- Only vertices outside W = L3.biUnion id can have d2 = targ + left0 > targ
        have hsub : (Finset.univ.filter fun v : Fin 13 =>
            (L2.filter fun e => v ∈ e).card = targ v + leftAt 0 v ∧
              targ v < (L2.filter fun e => v ∈ e).card) ⊆
            Finset.univ \ L3.biUnion id := by
          intro v hv
          obtain ⟨_, heq, hgt⟩ := mem_filter.mp hv
          refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
          intro hvW
          obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hvW
          dsimp only [id] at hvb
          have hbL : b ∈ L := (mem_filter.mp hbL3).1
          have hb4' : b.card = 4 := hL3_4 b hbL3
          have hd4_pos : 1 ≤ (L.filter fun a => a.card = 4 ∧ v ∈ a).card :=
            card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, hb4', hvb⟩⟩
          have hd := deg2_add_three_deg4 L hsize hlin hcov honly24 v
          have hl := hleft0_add v
          have hf : (L2.filter fun e => v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e) := by
            ext e; simp only [L2, mem_filter]; tauto
          rw [hf] at heq hgt
          dsimp only [targ] at heq hgt
          split_ifs at heq hgt <;> omega
        have hle := card_le_card hsub
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at hle
        omega
    | succ t ih =>
      obtain ⟨E, N, hEL2, hNempty, hNL2, hNmatch, hNdisj, hEeq, hinv, hcrit⟩ := ih (by omega)
      let ct : Fin 5 := ⟨t, by omega⟩
      let V := {v : Fin 13 // v ∉ B ct}
      have hV_card : Fintype.card V = 9 := by
        have h1 : Fintype.card V = (Finset.univ \ B ct).card := by
          rw [Fintype.card_subtype]; congr 1; ext v; simp
        rw [h1, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB_card ct]
      have hV_card' : Fintype.card {v : Fin 13 // v ∉ B ct} = 9 := hV_card
      let G : SimpleGraph V := {
        Adj := fun u w => ({u.1, w.1} : Block13) ∈ E
        symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun u h => by
          have h2 := hL2_2 _ (hEL2 h); simp at h2⟩
      }
      let U : Finset V := Finset.univ.filter fun u =>
        (E.filter fun e => u.1 ∈ e).card = targ u.1 + leftAt t u.1 ∧
          targ u.1 < (E.filter fun e => u.1 ∈ e).card
      let A : Finset V := Finset.univ.filter fun u =>
        targ u.1 + leftAt t u.1 ≤ (E.filter fun e => u.1 ∈ e).card + 1 ∧
          targ u.1 < (E.filter fun e => u.1 ∈ e).card
      have hUA : U ⊆ A := fun u hu => by
        obtain ⟨_, h1, h2⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_univ _, by omega, h2⟩
      -- Lower bound on leftAt t u.1 for u : V
      have hleft_lb : ∀ u : V, (u.1 ∈ B ⟨4, by omega⟩ → 1 ≤ leftAt t u.1) ∧
          (u.1 ∉ B ⟨4, by omega⟩ → 2 ≤ leftAt t u.1) := by
        intro u
        constructor
        · intro _
          exact card_pos.mpr ⟨ct, mem_filter.mpr ⟨mem_univ _, le_rfl, u.2⟩⟩
        · intro hu4
          have hne : ct ≠ ⟨4, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [ct] at this; omega
          have hsub : ({ct, ⟨4, by omega⟩} : Finset (Fin 5)) ⊆
              Finset.univ.filter fun c : Fin 5 => t ≤ c.1 ∧ u.1 ∉ B c := by
            intro c hc; simp only [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, le_rfl, u.2⟩
            · exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega, hu4⟩
          have hc := card_le_card hsub
          rw [card_pair hne] at hc
          exact hc
      -- Every u ∈ U has rem ≥ 9, hence G.degree u ≥ 5 > 4 ≥ U.card
      have hU_card : U.card ≤ t + 1 := by
        have hle : U.card ≤ (Finset.univ.filter fun v : Fin 13 =>
            (E.filter fun e => v ∈ e).card = targ v + leftAt t v ∧
              targ v < (E.filter fun e => v ∈ e).card).card := by
          refine card_le_card_of_injOn Subtype.val ?_ ?_
          · intro u hu
            obtain ⟨_, h1, h2⟩ := mem_filter.mp hu
            exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
        omega
      have hdeg_U : ∀ u ∈ U, U.card ≤ G.degree u := by
        intro u hu
        obtain ⟨_, heq, _⟩ := mem_filter.mp hu
        have hrel := induced_deg_rel (fun e he => hL2_2 e (hEL2 he)) G (fun _ _ => Iff.rfl) u
        have hlb := hleft_lb u
        have hrem9 : 9 ≤ (E.filter fun e => u.1 ∈ e).card := by
          dsimp only [targ] at heq
          by_cases h4 : u.1 ∈ B ⟨4, by omega⟩
          · rw [if_pos h4] at heq; have := hlb.1 h4; omega
          · rw [if_neg h4] at heq; have := hlb.2 h4; omega
        omega
      obtain ⟨M1, hM1, hcov1⟩ := E19H42H4Tutte.small_T_matching G U hdeg_U
      -- Every u ∈ A has rem ≥ 8, hence Fintype.card V ≤ G.degree u + 5, and 2 * 5 ≤ 9 + 1
      have hdeg_A : ∀ u ∈ A, Fintype.card V ≤ G.degree u + 5 := by
        intro u hu
        obtain ⟨_, hge, _⟩ := mem_filter.mp hu
        have hrel := induced_deg_rel (fun e he => hL2_2 e (hEL2 he)) G (fun _ _ => Iff.rfl) u
        have hlb := hleft_lb u
        have hrem8 : 8 ≤ (E.filter fun e => u.1 ∈ e).card := by
          dsimp only [targ] at hge
          by_cases h4 : u.1 ∈ B ⟨4, by omega⟩
          · rw [if_pos h4] at hge; have := hlb.1 h4; omega
          · rw [if_neg h4] at hge; have := hlb.2 h4; omega
        omega
      obtain ⟨M2, hM2, hcov2⟩ := E19H42H4Tutte.tutte_cover_with_deficiency G A 1 fun S =>
        (E19H42H4Tutte.tutte_quad_bound G A 5 S hdeg_A).1 (by omega)
      -- Combine via Mendelsohn-Dulmage
      obtain ⟨M, hM, hM_U, hM_A⟩ :=
        E19H42H4Tutte.mendelsohn_dulmage_one G U A hUA M1 M2 hM1 hM2 hcov1 hcov2
      obtain ⟨hNk_E, hNk_disj, hNk_match, hdeg_V, hdeg_S⟩ :=
        extract_matching_from_subgraph (fun e he => hL2_2 e (hEL2 he)) G (fun _ _ => Iff.rfl) M hM
      let Nk := E.filter fun e => ∃ u w : V, M.Adj u w ∧ e = {u.1, w.1}
      let N' : Fin 5 → Finset Block13 := fun c => if c = ct then Nk else N c
      have hbi_eq : Finset.univ.biUnion N' = Finset.univ.biUnion N ∪ Nk := by
        ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, N']
        constructor
        · rintro ⟨c, hc⟩
          by_cases hcc : c = ct
          · rw [if_pos hcc] at hc; exact Or.inr hc
          · rw [if_neg hcc] at hc; exact Or.inl ⟨c, hc⟩
        · rintro (⟨c, hc⟩ | heN)
          · have hcc : c ≠ ct := by
              intro h; subst h; rw [hNempty ct le_rfl] at hc; exact notMem_empty _ hc
            exact ⟨c, by rw [if_neg hcc]; exact hc⟩
          · exact ⟨ct, by rw [if_pos rfl]; exact heN⟩
      have hE'_eq : E \ Nk = L2 \ Finset.univ.biUnion N' := by
        rw [hbi_eq, hEeq]; ext e; simp only [mem_sdiff, mem_union]; tauto
      refine ⟨E \ Nk, N', (sdiff_subset).trans hEL2, ?_, ?_, ?_, ?_, hE'_eq, ?_, ?_⟩
      · intro c hc
        have hne : c ≠ ct := fun h => by subst h; dsimp [ct] at hc; omega
        simp only [N', if_neg hne]
        exact hNempty c (by omega)
      · intro c
        dsimp only [N']; split_ifs
        · exact hNk_E.trans hEL2
        · exact hNL2 c
      · intro c e₁ he₁ e₂ he₂ hne
        dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
        · exact hNk_match e₁ he₁ e₂ he₂ hne
        · exact hNmatch c e₁ he₁ e₂ he₂ hne
      · intro c e he
        dsimp only [N'] at he; split_ifs at he with hcc
        · subst hcc; exact (hNk_disj e he).symm
        · exact hNdisj c e he
      · intro v
        have hls := hleft_step t (by omega) v
        by_cases hv : v ∈ B ct
        · rw [hdeg_S v hv, if_neg (not_not.mpr hv), add_zero] at *
          rw [← hls]; exact hinv v
        · let u : V := ⟨v, hv⟩
          have hd : ((E \ Nk).filter fun e => v ∈ e).card =
              if u ∈ M.verts then (E.filter fun e => v ∈ e).card - 1
              else (E.filter fun e => v ∈ e).card := hdeg_V u
          rw [if_pos hv] at hls
          have hinv_v := hinv v
          by_cases huU : u ∈ U
          · have huM : u ∈ M.verts := hM_U u huU
            rw [if_pos huM] at hd
            omega
          · by_cases hgt : targ v < (E.filter fun e => v ∈ e).card
            · have hlt : (E.filter fun e => v ∈ e).card < targ v + leftAt t v := by
                by_contra hge
                exact huU (mem_filter.mpr ⟨mem_univ _, by dsimp only [u]; omega, hgt⟩)
              split_ifs at hd <;> omega
            · split_ifs at hd <;> omega
      · -- Count of critical vertices at step t + 1 is ≤ (t + 1) + 1
        let Cprev := Finset.univ.filter fun v : Fin 13 =>
          (E.filter fun e => v ∈ e).card = targ v + leftAt t v ∧
            targ v < (E.filter fun e => v ∈ e).card
        let Cnew := Finset.univ.filter fun v : Fin 13 =>
          ((E \ Nk).filter fun e => v ∈ e).card = targ v + leftAt (t + 1) v ∧
            targ v < ((E \ Nk).filter fun e => v ∈ e).card
        let MissA : Finset (Fin 13) := (A.filter fun u => u ∉ M.verts).image Subtype.val
        have hMissA_card : MissA.card ≤ 1 := (card_image_le).trans hM_A
        have hsub : Cnew ⊆ Cprev ∪ MissA := by
          intro v hv
          obtain ⟨_, heq', hgt'⟩ := mem_filter.mp hv
          have hls := hleft_step t (by omega) v
          rw [mem_union]
          by_cases hvB : v ∈ B ct
          · left
            rw [hdeg_S v hvB] at heq' hgt'
            rw [if_neg (not_not.mpr hvB), add_zero] at hls
            exact mem_filter.mpr ⟨mem_univ _, by omega, hgt'⟩
          · let u : V := ⟨v, hvB⟩
            have hd : ((E \ Nk).filter fun e => v ∈ e).card =
                if u ∈ M.verts then (E.filter fun e => v ∈ e).card - 1
                else (E.filter fun e => v ∈ e).card := hdeg_V u
            rw [if_pos hvB] at hls
            by_cases huM : u ∈ M.verts
            · left
              rw [if_pos huM] at hd
              exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
            · right
              rw [if_neg huM] at hd
              have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, by dsimp only [u]; omega, by dsimp only [u]; omega⟩
              exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huA, huM⟩, rfl⟩
        have hle := (card_le_card hsub).trans (card_union_le Cprev MissA)
        dsimp only [Cnew, Cprev] at hle; omega
  -- Now run step t = 4!
  obtain ⟨E4, N4, hE4L2, hN4empty, hN4L2, hN4match, hN4disj, hE4eq, hinv4, _⟩ := hstep_ind 4 le_rfl
  let c4 : Fin 5 := ⟨4, by omega⟩
  let V4 := {v : Fin 13 // v ∉ B c4}
  have hV4_card : Fintype.card V4 = 9 := by
    have h1 : Fintype.card V4 = (Finset.univ \ B c4).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [h1, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB_card c4]
  have hV4_card' : Fintype.card {v : Fin 13 // v ∉ B c4} = 9 := hV4_card
  have hleft4 : ∀ v : Fin 13, leftAt 4 v = if v ∈ B c4 then 0 else 1 := by
    intro v
    by_cases hv : v ∈ B c4
    · rw [if_pos hv]
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨_, h4c, hvc⟩ := mem_filter.mp hc
      have : c = c4 := Fin.ext (by dsimp only [c4]; omega)
      exact hvc (this ▸ hv)
    · rw [if_neg hv]
      refine card_eq_one.mpr ⟨c4, ?_⟩
      ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h4c, _⟩; exact Fin.ext (by dsimp only [c4]; omega)
      · rintro rfl; exact ⟨le_rfl, hv⟩
  let G4 : SimpleGraph V4 := {
    Adj := fun u w => ({u.1, w.1} : Block13) ∈ E4
    symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
    loopless := ⟨fun u h => by have h2 := hL2_2 _ (hE4L2 h); simp at h2⟩
  }
  let A4 : Finset V4 := Finset.univ.filter fun u => (E4.filter fun e => u.1 ∈ e).card = 8
  have hdeg_A4 : ∀ u ∈ A4, Fintype.card V4 ≤ G4.degree u + 5 := by
    intro u hu
    have h8 : (E4.filter fun e => u.1 ∈ e).card = 8 := (mem_filter.mp hu).2
    have hrel := induced_deg_rel (fun e he => hL2_2 e (hE4L2 he)) G4 (fun _ _ => Iff.rfl) u
    omega
  obtain ⟨M4, hM4, hcov4⟩ := E19H42H4Tutte.tutte_cover_with_deficiency G4 A4 1 fun S =>
    (E19H42H4Tutte.tutte_quad_bound G4 A4 5 S hdeg_A4).1 (by omega)
  obtain ⟨hNk4_E, hNk4_disj, hNk4_match, hdeg_V4, hdeg_S4⟩ :=
    extract_matching_from_subgraph (fun e he => hL2_2 e (hE4L2 he)) G4 (fun _ _ => Iff.rfl) M4 hM4
  let Nk4 := E4.filter fun e => ∃ u w : V4, M4.Adj u w ∧ e = {u.1, w.1}
  let Nfin : Fin 5 → Finset Block13 := fun c => if c = c4 then Nk4 else N4 c
  have hbi_fin : Finset.univ.biUnion Nfin = Finset.univ.biUnion N4 ∪ Nk4 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, Nfin]
    constructor
    · rintro ⟨c, hc⟩
      by_cases hcc : c = c4
      · rw [if_pos hcc] at hc; exact Or.inr hc
      · rw [if_neg hcc] at hc; exact Or.inl ⟨c, hc⟩
    · rintro (⟨c, hc⟩ | heN)
      · have hcc : c ≠ c4 := by
          intro h; subst h; rw [hN4empty c4 le_rfl] at hc; exact notMem_empty _ hc
        exact ⟨c, by rw [if_neg hcc]; exact hc⟩
      · exact ⟨c4, by rw [if_pos rfl]; exact heN⟩
  have hEfin : E4 \ Nk4 = L2 \ Finset.univ.biUnion Nfin := by
    rw [hbi_fin, hE4eq]; ext e; simp only [mem_sdiff, mem_union]; tauto
  -- Check vertex degrees after step 4
  have hrem_fin_le : ∀ v : Fin 13, ((E4 \ Nk4).filter fun e => v ∈ e).card ≤ 8 := by
    intro v
    have hi := hinv4 v
    have hl := hleft4 v
    by_cases hv : v ∈ B c4
    · rw [hdeg_S4 v hv]
      rw [if_pos hv] at hl; dsimp only [targ] at hi; rw [if_pos hv] at hi; omega
    · let u : V4 := ⟨v, hv⟩
      have hd : ((E4 \ Nk4).filter fun e => v ∈ e).card =
          if u ∈ M4.verts then (E4.filter fun e => v ∈ e).card - 1
          else (E4.filter fun e => v ∈ e).card := hdeg_V4 u
      rw [if_neg hv] at hl; dsimp only [targ] at hi; rw [if_neg hv] at hi
      split_ifs at hd <;> omega
  -- Find the unique (if any) uncovered vertex w* in A4
  let miss4 := A4.filter fun u => u ∉ M4.verts
  have hw_ex : ∃ w : Fin 13, ∀ v : Fin 13,
      ((E4 \ Nk4).filter fun e => v ∈ e).card = 8 → v ∈ insert w (B c4) := by
    by_cases hm : miss4.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hm
      refine ⟨u₀.1, fun v hv8 => ?_⟩
      rw [mem_insert]
      by_cases hvB : v ∈ B c4
      · exact Or.inr hvB
      · left
        let u : V4 := ⟨v, hvB⟩
        have hd : ((E4 \ Nk4).filter fun e => v ∈ e).card =
            if u ∈ M4.verts then (E4.filter fun e => v ∈ e).card - 1
            else (E4.filter fun e => v ∈ e).card := hdeg_V4 u
        have hi := hinv4 v
        have hl := hleft4 v
        rw [if_neg hvB] at hl; dsimp only [targ] at hi; rw [if_neg hvB] at hi
        have hu8 : (E4.filter fun e => v ∈ e).card = 8 := by
          split_ifs at hd <;> omega
        have hu_notM : u ∉ M4.verts := by
          intro hM; rw [if_pos hM] at hd; omega
        have hu_mem : u ∈ miss4 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu8⟩, hu_notM⟩
        have heq : u = u₀ := by
          by_contra hne
          have h2 : 2 ≤ miss4.card :=
            (card_pair hne).symm ▸ card_le_card (by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
          dsimp only [miss4] at h2; omega
        exact congrArg Subtype.val heq
    · refine ⟨⟨0, by omega⟩, fun v hv8 => ?_⟩
      rw [mem_insert]
      by_cases hvB : v ∈ B c4
      · exact Or.inr hvB
      · exfalso
        let u : V4 := ⟨v, hvB⟩
        have hd : ((E4 \ Nk4).filter fun e => v ∈ e).card =
            if u ∈ M4.verts then (E4.filter fun e => v ∈ e).card - 1
            else (E4.filter fun e => v ∈ e).card := hdeg_V4 u
        have hi := hinv4 v
        have hl := hleft4 v
        rw [if_neg hvB] at hl; dsimp only [targ] at hi; rw [if_neg hvB] at hi
        have hu8 : (E4.filter fun e => v ∈ e).card = 8 := by
          split_ifs at hd <;> omega
        have hu_notM : u ∉ M4.verts := by
          intro hM; rw [if_pos hM] at hd; omega
        exact hm ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu8⟩, hu_notM⟩⟩
  obtain ⟨w, hw_sub⟩ := hw_ex
  -- Contradict hMcore with k = 5, c3 = e5, N = Nfin
  have hfilt_eq : ∀ v : Fin 13,
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion Nfin =
        (E4 \ Nk4).filter fun e => v ∈ e := by
    intro v; rw [hEfin]; ext e; simp only [L2, mem_sdiff, mem_filter]; tauto
  refine contradict_hMcore_of_L2 hMcore 5 e5 Nfin ?_ ?_ ?_ ?_ ?_
  · intro A₁ A₂ hne _ heq
    exact hne (e5.injective heq)
  · intro c e₁ he₁ e₂ he₂ hne
    dsimp only [Nfin] at he₁ he₂; split_ifs at he₁ he₂
    · exact hNk4_match e₁ he₁ e₂ he₂ hne
    · exact hN4match c e₁ he₁ e₂ he₂ hne
  · intro A e he
    have hBeq : B (e5 A) = A.1 := by simp [B]
    rw [← hBeq]
    dsimp only [Nfin] at he; split_ifs at he with hcc
    · rw [hcc]; exact (hNk4_disj e he).symm
    · exact hN4disj (e5 A) e he
  · intro v; rw [hfilt_eq v]; have := hrem_fin_le v; omega
  · intro Bsub hBsub hBne
    have hno_in_Bc4 : ∀ e ∈ E4 \ Nk4, ¬ e ⊆ B c4 := by
      intro e he hsub
      have heL2 : e ∈ L2 := hE4L2 (mem_sdiff.mp he).1
      have heL : e ∈ L := (mem_filter.mp heL2).1
      have he2 : e.card = 2 := (mem_filter.mp heL2).2
      have hBcL : B c4 ∈ L := (mem_filter.mp (hB_mem c4)).1
      have hne : e ≠ B c4 := fun h => by have := hB_card c4; rw [← h] at this; omega
      have hinter : e ∩ B c4 = e := inter_eq_left.mpr hsub
      have hle := hlin e heL (B c4) hBcL hne
      rw [hinter] at hle; omega
    have hTsub : (Finset.univ.filter fun v : Fin 13 =>
        5 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion Nfin).card = 13) ⊆
        insert w (B c4) := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      rw [hfilt_eq v] at h13
      exact hw_sub v (by omega)
    obtain ⟨x, hxB, hdegx⟩ := star_acyclic (E4 \ Nk4) (fun e he => hL2_2 e (hE4L2 (mem_sdiff.mp he).1))
      (B c4) hno_in_Bc4 w _ hTsub Bsub hBsub hBne
    refine ⟨x, hxB, ?_⟩
    have hEq2 : (L.filter fun e => e.card = 2) \ Finset.univ.biUnion Nfin = E4 \ Nk4 := hEfin.symm
    rw [hEq2]
    exact hdegx

/- ## Part 2: Closing `n_4 = 9` (forces `|L_3| = 9`, `n_3 = 0`, `|L| = 33`) -/

/-- Two-vertex matching lemma: if `u₁ ≠ u₂` in `V` have `deg ≥ 1` and `deg ≥ 2` in `G`,
there is a matching of size 1 or 2 covering both `u₁` and `u₂`. -/
private lemma match_two_verts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ : V) (hne : u₁ ≠ u₂)
    (hd1 : 1 ≤ G.degree u₁) (hd2 : 2 ≤ G.degree u₂) :
    ∃ E' : Finset (Finset V),
      (∀ e ∈ E', ∃ a b : V, G.Adj a b ∧ e = {a, b}) ∧
      (∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∃ e ∈ E', u₁ ∈ e) ∧ (∃ e ∈ E', u₂ ∈ e) := by
  by_cases hadj : G.Adj u₁ u₂
  · refine ⟨{{u₁, u₂}}, ?_, ?_, ⟨{u₁, u₂}, by simp, by simp⟩, ⟨{u₁, u₂}, by simp, by simp⟩⟩
    · intro e he; rw [mem_singleton] at he; exact ⟨u₁, u₂, hadj, he⟩
    · intro e₁ he₁ e₂ he₂ h; rw [mem_singleton] at he₁ he₂; exact (h (he₁.trans he₂.symm)).elim
  · have hne1 : (G.neighborFinset u₁).Nonempty := by
      rw [← card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w₁, hw₁⟩ := hne1
    have hadj1 : G.Adj u₁ w₁ := (SimpleGraph.mem_neighborFinset G u₁ w₁).mp hw₁
    have hw₁_ne_u₁ : w₁ ≠ u₁ := (G.ne_of_adj hadj1).symm
    have hw₁_ne_u₂ : w₁ ≠ u₂ := fun h => hadj (h ▸ hadj1)
    have hne2 : ((G.neighborFinset u₂).erase w₁).Nonempty := by
      rw [← card_pos]
      have hc := card_erase_le (s := G.neighborFinset u₂) (a := w₁)
      have hc2 : (G.neighborFinset u₂).card - 1 ≤ ((G.neighborFinset u₂).erase w₁).card := by
        by_cases h : w₁ ∈ G.neighborFinset u₂
        · rw [card_erase_of_mem h]
        · rw [erase_eq_of_notMem h]; omega
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc2
      omega
    obtain ⟨w₂, hw₂⟩ := hne2
    have hw₂_ne_w₁ : w₂ ≠ w₁ := (mem_erase.mp hw₂).1
    have hadj2 : G.Adj u₂ w₂ := (SimpleGraph.mem_neighborFinset G u₂ w₂).mp (mem_erase.mp hw₂).2
    have hw₂_ne_u₂ : w₂ ≠ u₂ := (G.ne_of_adj hadj2).symm
    have hw₂_ne_u₁ : w₂ ≠ u₁ := fun h => hadj (G.adj_symm (h ▸ hadj2))
    refine ⟨{{u₁, w₁}, {u₂, w₂}}, ?_, ?_,
      ⟨{u₁, w₁}, by simp, by simp⟩, ⟨{u₂, w₂}, by simp, by simp⟩⟩
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨u₁, w₁, hadj1, rfl⟩
      · exact ⟨u₂, w₂, hadj2, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne_e
      simp only [mem_insert, mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne_e rfl).elim
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hne h
        · exact hw₂_ne_u₁ h.symm
        · exact hw₁_ne_u₂ h
        · exact hw₂_ne_w₁ h.symm
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact hne h.symm
        · exact hw₁_ne_u₂ h.symm
        · exact hw₂_ne_u₁ h
        · exact hw₂_ne_w₁ h
      · exact (hne_e rfl).elim

set_option maxHeartbeats 6000000 in
private lemma close_n4_eq_9 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hLlo : 33 ≤ L.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4_9 : (L.filter fun b => b.card = 4).card = 9) : False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  set L4 := L.filter fun b => b.card = 4
  set L2 := L.filter fun b => b.card = 2
  have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
  change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
  have hL4_sub : L4 ⊆ L3 := fun b hb => by
    obtain ⟨hbL, h4⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨hbL, by omega⟩
  have hL4_le : 9 ≤ L3.card := hn4_9 ▸ card_le_card hL4_sub
  have hL3_9 : L3.card = 9 := by omega
  have hL4_eq : L4 = L3 := eq_of_subset_of_card_le hL4_sub (by omega)
  have hL3_4 : ∀ b ∈ L3, b.card = 4 := fun b hb => by
    have hb4' : b ∈ L4 := hL4_eq.symm ▸ hb
    exact (mem_filter.mp hb4').2
  have honly24 : ∀ b ∈ L, b.card = 2 ∨ b.card = 4 := by
    intro b hbL
    have h2 := hsize b hbL
    have h4 := hb4 b hbL
    by_cases h3 : 3 ≤ b.card
    · exact Or.inr (hL3_4 b (mem_filter.mpr ⟨hbL, h3⟩))
    · exact Or.inl (by omega)
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (mem_filter.mp he).2
  let d4 : Fin 13 → ℕ := fun v => (L4.filter fun b => v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => (L2.filter fun e => v ∈ e).card
  have hd2_d4 : ∀ v : Fin 13, d2 v + 3 * d4 v = 12 := by
    intro v
    have h := deg2_add_three_deg4 L hsize hlin hcov honly24 v
    have hf2 : L2.filter (fun e => v ∈ e) = L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      ext e; simp only [L2, mem_filter]; tauto
    have hf4 : L4.filter (fun b => v ∈ b) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
      ext b; simp only [L4, mem_filter]; tauto
    simpa only [d2, d4, hf2, hf4] using h
  have hd4_le4 : ∀ v : Fin 13, d4 v ≤ 4 := fun v => by have := hd2_d4 v; omega
  have hsum_d4 : ∑ v : Fin 13, d4 v = 36 := by
    have h1 : ∑ v : Fin 13, d4 v = ∑ b ∈ L4, b.card := by
      simp only [d4, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp [card_filter]
    rw [h1, sum_congr rfl (fun b hb => (mem_filter.mp hb).2), sum_const, smul_eq_mul, hn4_9]
  -- Enumerate L3 as Fin 9
  have hcard_coe : Fintype.card ↑L3 = 9 := by rw [Fintype.card_coe, hL3_9]
  obtain ⟨e9⟩ : Nonempty (↑L3 ≃ Fin 9) := ⟨Fintype.equivFinOfCardEq hcard_coe⟩
  let B : Fin 9 → Block13 := fun c => (e9.symm c).1
  have hB_mem : ∀ c, B c ∈ L3 := fun c => (e9.symm c).2
  have hB_mem4 : ∀ c, B c ∈ L4 := fun c => hL4_eq.symm ▸ hB_mem c
  have hB_card : ∀ c, (B c).card = 4 := fun c => hL3_4 _ (hB_mem c)
  have hB_inj : Function.Injective B := fun c₁ c₂ h =>
    e9.symm.injective (Subtype.ext h)
  have hd4_fin9 : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 9 => v ∈ B c).card = d4 v := by
    intro v
    refine card_bij (fun c _ => B c) ?_ ?_ ?_
    · intro c hc; exact mem_filter.mpr ⟨hB_mem4 c, (mem_filter.mp hc).2⟩
    · intro c₁ _ c₂ _ h; exact hB_inj h
    · intro b hb
      obtain ⟨hb4', hvb⟩ := mem_filter.mp hb
      refine ⟨e9 ⟨b, hL4_eq ▸ hb4'⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> simp [B, hvb]
  -- Helper: any vertex with d4 = 4 shares a 4-block with every other vertex
  have hd4_4_covers : ∀ u v : Fin 13, d4 u = 4 → u ≠ v → ∃ b ∈ L4, u ∈ b ∧ v ∈ b := by
    intro u v hu4 huv
    obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
    rcases honly24 e heL with h2 | h4
    · exfalso
      have hpos : 1 ≤ d2 u := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, h2⟩, hue⟩⟩
      have := hd2_d4 u; omega
    · exact ⟨e, mem_filter.mpr ⟨heL, h4⟩, hue, hve⟩
  -- Helper: no 4-block contains 3 vertices of d4 = 4
  have hno_3_collinear_K4 : ∀ b ∈ L4, (b.filter fun u => d4 u = 4).card ≤ 2 := by
    intro b hbL4
    by_contra hgt
    have hge3 : 3 ≤ (b.filter fun u => d4 u = 4).card := by omega
    obtain ⟨T, hTsub, hT3⟩ := exists_subset_card_eq hge3
    let F : Fin 13 → Finset Block13 := fun u => (L4.filter fun a => u ∈ a).erase b
    have hFcard : ∀ u ∈ T, (F u).card = 3 := by
      intro u huT
      obtain ⟨hub, hu4⟩ := mem_filter.mp (hTsub huT)
      rw [card_erase_of_mem (mem_filter.mpr ⟨hbL4, hub⟩)]
      change d4 u - 1 = 3; omega
    have hFdisj : (T : Set (Fin 13)).PairwiseDisjoint F := by
      intro u₁ hu₁ u₂ hu₂ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
      have hab : a ≠ b := (mem_erase.mp ha₁).1
      have haL4 : a ∈ L4 := (mem_filter.mp (mem_erase.mp ha₁).2).1
      have hu₁a : u₁ ∈ a := (mem_filter.mp (mem_erase.mp ha₁).2).2
      have hu₂a : u₂ ∈ a := (mem_filter.mp (mem_erase.mp ha₂).2).2
      have hu₁b : u₁ ∈ b := (mem_filter.mp (hTsub hu₁)).1
      have hu₂b : u₂ ∈ b := (mem_filter.mp (hTsub hu₂)).1
      have hsub : ({u₁, u₂} : Block13) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
      have hle := (card_le_card hsub).trans
        (hlin a (mem_filter.mp haL4).1 b (mem_filter.mp hbL4).1 hab)
      rw [card_pair hne] at hle; omega
    have hbi_sub : T.biUnion F ⊆ L4.erase b := by
      intro a ha
      obtain ⟨u, _, hua⟩ := mem_biUnion.mp ha
      exact mem_erase.mpr ⟨(mem_erase.mp hua).1, (mem_filter.mp (mem_erase.mp hua).2).1⟩
    have hc := card_le_card hbi_sub
    rw [card_biUnion hFdisj, sum_congr rfl hFcard, sum_const, smul_eq_mul, hT3,
      card_erase_of_mem hbL4, hn4_9] at hc
    omega
  -- Helper: any vertex with d4 = 0 forces d4(v) = 3 for all v ≠ v0, closing Case 1 immediately!
  by_cases hex0 : ∃ v₀ : Fin 13, d4 v₀ = 0
  · obtain ⟨v₀, hv₀⟩ := hex0
    have hno4 : ∀ u : Fin 13, d4 u ≤ 3 := by
      intro u
      have hle := hd4_le4 u
      by_contra hgt
      have hu4 : d4 u = 4 := by omega
      have hne : u ≠ v₀ := fun h => by subst h; omega
      obtain ⟨b, hb4', _, hv₀b⟩ := hd4_4_covers u v₀ hu4 hne
      have hpos : 1 ≤ d4 v₀ := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb4', hv₀b⟩⟩
      omega
    have hall3 : ∀ u : Fin 13, u ≠ v₀ → d4 u = 3 := by
      intro u huv
      have hsum_er : ∑ v ∈ Finset.univ.erase v₀, d4 v = 36 := by
        have := Finset.add_sum_erase Finset.univ d4 (mem_univ v₀)
        omega
      by_contra hne3
      have hlt : d4 u ≤ 2 := by have := hno4 u; omega
      have hsum_ub : ∑ v ∈ Finset.univ.erase v₀, d4 v ≤ 35 := by
        have hu_mem : u ∈ Finset.univ.erase v₀ := mem_erase.mpr ⟨huv, mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hrest : ∑ v ∈ (Finset.univ.erase v₀).erase u, d4 v ≤ 33 := by
          calc ∑ v ∈ (Finset.univ.erase v₀).erase u, d4 v
              ≤ ∑ _v ∈ (Finset.univ.erase v₀).erase u, 3 := sum_le_sum fun v _ => hno4 v
            _ = ((Finset.univ.erase v₀).erase u).card * 3 := by simp
            _ = 33 := by
              rw [card_erase_of_mem hu_mem, card_erase_of_mem (mem_univ v₀),
                card_univ, Fintype.card_fin]
        omega
      omega
    -- Build 8 single-edge matchings incident to v₀ for c = 0..7, and N 8 = ∅
    have hex8 : ∀ t ≤ 8, ∃ N : Fin 9 → Finset Block13,
        (∀ c : Fin 9, t ≤ c.1 → N c = ∅) ∧
        (∀ c, N c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c, ∀ e ∈ N c, Disjoint (B c) e) ∧
        (∀ c : Fin 9, c.1 < t → (N c).card = 1 ∧ ∀ e ∈ N c, v₀ ∈ e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨fun _ => ∅, fun _ _ => rfl, fun _ => empty_subset _,
          fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim,
          fun _ h => by omega, fun _ _ _ => disjoint_empty_left _⟩
      | succ t ih =>
        obtain ⟨N, hNemp, hNL2, hNmatch, hNdisj, hN1, hNpdisj⟩ := ih (by omega)
        let ct : Fin 9 := ⟨t, by omega⟩
        have hv₀_notB : v₀ ∉ B ct := by
          intro h
          have hpos : 1 ≤ d4 v₀ := card_pos.mpr ⟨B ct, mem_filter.mpr ⟨hB_mem4 ct, h⟩⟩
          omega
        -- Remaining edges incident to v₀ in L2 \ univ.biUnion N has card 12 - t ≥ 5 > 4 = |B ct|
        let U := Finset.univ.biUnion N
        have hUcard : U.card ≤ t := by
          have hsub : U ⊆ (Finset.univ.filter fun c : Fin 9 => c.1 < t).biUnion N := by
            intro e he
            obtain ⟨c, _, hec⟩ := mem_biUnion.mp he
            by_cases hlt : c.1 < t
            · exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hlt⟩, hec⟩
            · rw [hNemp c (by omega)] at hec; exact (notMem_empty _ hec).elim
          calc U.card ≤ ((Finset.univ.filter fun c : Fin 9 => c.1 < t).biUnion N).card :=
                card_le_card hsub
            _ ≤ ∑ c ∈ Finset.univ.filter fun c : Fin 9 => c.1 < t, (N c).card := card_biUnion_le
            _ = ∑ _c ∈ Finset.univ.filter fun c : Fin 9 => c.1 < t, 1 :=
                sum_congr rfl fun c hc => (hN1 c (mem_filter.mp hc).2).1
            _ = (Finset.univ.filter fun c : Fin 9 => c.1 < t).card := by simp
            _ ≤ t := by
              have hle : (Finset.univ.filter fun c : Fin 9 => c.1 < t).card ≤
                  (Finset.range t).card :=
                card_le_card_of_injOn Fin.val
                  (fun c hc => mem_range.mpr (mem_filter.mp hc).2)
                  (fun _ _ _ _ h => Fin.ext h)
              simpa using hle
        -- Pick w ∉ insert v₀ (B ct) such that {v₀, w} ∉ U
        let usedW := U.biUnion (fun e => e.erase v₀)
        have husedW_card : usedW.card ≤ t := by
          calc usedW.card ≤ ∑ e ∈ U, (e.erase v₀).card := card_biUnion_le
            _ ≤ ∑ _e ∈ U, 1 := sum_le_sum fun e he => by
                obtain ⟨c, _, hec⟩ := mem_biUnion.mp he
                have hlt : c.1 < t := by
                  by_contra hge; rw [hNemp c (by omega)] at hec; exact notMem_empty _ hec
                have hv0e := (hN1 c hlt).2 e hec
                have h2 := hL2_2 e (hNL2 c hec)
                rw [card_erase_of_mem hv0e]; omega
            _ = U.card := by simp
            _ ≤ t := hUcard
        have hpool_ne : ((Finset.univ.erase v₀) \ (B ct ∪ usedW)).Nonempty := by
          rw [← card_pos]
          have h1 : (Finset.univ.erase v₀).card = 12 := by
            rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
          have h2 : (B ct ∪ usedW).card ≤ 4 + t :=
            (card_union_le _ _).trans (by rw [hB_card ct]; omega)
          have h3 := card_sdiff_add_card_inter (Finset.univ.erase v₀) (B ct ∪ usedW)
          have h4 := card_le_card (inter_subset_right (s₁ := Finset.univ.erase v₀) (s₂ := B ct ∪ usedW))
          omega
        obtain ⟨w, hw⟩ := hpool_ne
        have hwv₀ : w ≠ v₀ := (mem_erase.mp (mem_sdiff.mp hw).1).1
        have hw_notB : w ∉ B ct := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
        have hw_notU : w ∉ usedW := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ h)
        have he_L2 : ({v₀, w} : Block13) ∈ L2 := by
          obtain ⟨e, heL, hv₀e, hwe⟩ := hcov v₀ w hwv₀.symm
          rcases honly24 e heL with h2 | h4
          · have heq : e = {v₀, w} := by
              obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
              simp only [mem_insert, mem_singleton] at hv₀e hwe
              rcases hv₀e with rfl | rfl <;> rcases hwe with rfl | rfl
              · exact (hwv₀ rfl).elim
              · rfl
              · rw [Finset.pair_comm]
              · exact (hwv₀ rfl).elim
            exact heq ▸ mem_filter.mpr ⟨heL, h2⟩
          · exfalso
            have hpos : 1 ≤ d4 v₀ := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, h4⟩, hv₀e⟩⟩
            omega
        have he_notU : ({v₀, w} : Block13) ∉ U := by
          intro hmem
          exact hw_notU (mem_biUnion.mpr ⟨{v₀, w}, hmem, mem_erase.mpr ⟨hwv₀, by simp⟩⟩)
        let N' : Fin 9 → Finset Block13 := fun c => if c = ct then {{v₀, w}} else N c
        refine ⟨N', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc
          have hne : c ≠ ct := fun h => by subst h; dsimp [ct] at hc; omega
          rw [show N' c = N c by simp [N', hne]]; exact hNemp c (by omega)
        · intro c; dsimp only [N']; split_ifs
          · exact singleton_subset_iff.mpr he_L2
          · exact hNL2 c
        · intro c e₁ he₁ e₂ he₂ hne
          dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
          · rw [mem_singleton] at he₁ he₂; exact (hne (he₁.trans he₂.symm)).elim
          · exact hNmatch c e₁ he₁ e₂ he₂ hne
        · intro c e he
          dsimp only [N'] at he; split_ifs at he with hcc
          · subst hcc; rw [mem_singleton] at he; subst he
            rw [Finset.disjoint_right]; intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · exact hNdisj c e he
        · intro c hc
          by_cases hcc : c = ct
          · subst hcc; simp [N']
          · simp only [N', if_neg hcc]
            have : c.1 < t := by
              have hne' : c.1 ≠ t := fun h => hcc (Fin.ext h)
              omega
            exact hN1 c this
        · intro c₁ c₂ hne
          dsimp only [N']; split_ifs with h1 h2
          · exact (hne (h1.trans h2.symm)).elim
          · rw [Finset.disjoint_singleton_left]; intro hmem
            exact he_notU (mem_biUnion.mpr ⟨c₂, mem_univ _, hmem⟩)
          · rw [Finset.disjoint_singleton_right]; intro hmem
            exact he_notU (mem_biUnion.mpr ⟨c₁, mem_univ _, hmem⟩)
          · exact hNpdisj c₁ c₂ hne
    obtain ⟨N, hNemp, hNL2, hNmatch, hNdisj, hN1, hNpdisj⟩ := hex8 8 le_rfl
    have hU8 : (Finset.univ.biUnion N).card = 8 := by
      rw [card_biUnion (fun c₁ _ c₂ _ h => hNpdisj c₁ c₂ h)]
      have hterm : ∀ c : Fin 9, (N c).card = if c.1 < 8 then 1 else 0 := by
        intro c; by_cases h : c.1 < 8
        · rw [if_pos h]; exact (hN1 c h).1
        · rw [if_neg h, hNemp c (by omega), card_empty]
      rw [sum_congr rfl (fun c _ => hterm c)]
      decide
    have hUsub_v₀ : Finset.univ.biUnion N ⊆ L2.filter (fun e => v₀ ∈ e) := by
      intro e he
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp he
      have hlt : c.1 < 8 := by
        by_contra hge; rw [hNemp c (by omega)] at hec; exact notMem_empty _ hec
      exact mem_filter.mpr ⟨hNL2 c hec, (hN1 c hlt).2 e hec⟩
    have hfilt_eq : ∀ v : Fin 13,
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N =
          (L2.filter fun e => v ∈ e) \ Finset.univ.biUnion N := by
      intro v; ext e; simp only [L2, mem_sdiff, mem_filter]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
    have hdeg_v : ∀ v : Fin 13,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          if v = v₀ then 4 else 3 := by
      intro v
      rw [hfilt_eq v]
      by_cases hv : v = v₀
      · rw [hv, if_pos rfl]
        have h1 := card_sdiff_of_subset hUsub_v₀
        have hd2_v₀ : d2 v₀ = 12 := by have := hd2_d4 v₀; omega
        change ((L2.filter fun e => v₀ ∈ e) \ Finset.univ.biUnion N).card ≤ 4
        rw [h1, hU8]; change d2 v₀ - 8 ≤ 4; omega
      · rw [if_neg hv]
        have hd2_v : d2 v = 3 := by have := hd2_d4 v; have := hall3 v hv; omega
        exact (card_le_card sdiff_subset).trans (by change d2 v ≤ 3; omega)
    refine contradict_hMcore_of_L2 hMcore 9 e9 N ?_ hNmatch ?_ ?_ ?_
    · intro A₁ A₂ hne _ heq; exact hne (e9.injective heq)
    · intro A e he
      have hBeq : B (e9 A) = A.1 := by simp [B]
      rw [← hBeq]; exact hNdisj (e9 A) e he
    · intro v; have := hdeg_v v; split_ifs at this <;> omega
    · intro Bsub hBsub hBne
      have hBsub' : Bsub ⊆ {v₀} := by
        intro v hv
        have h13 := (mem_filter.mp (hBsub hv)).2
        have hd := hdeg_v v
        rw [mem_singleton]
        by_contra hne
        rw [if_neg hne] at hd; omega
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      have hempty : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ Bsub) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        have heL2 := (mem_sdiff.mp (mem_filter.mp he).1).1
        have h2 : e.card = 2 := (mem_filter.mp heL2).2
        have hle : e.card ≤ 1 :=
          (card_le_card (mem_filter.mp he).2.2).trans ((card_le_card hBsub').trans (by simp))
        omega
      rw [hempty, card_empty]; omega
  -- Case 2: ∀ v : Fin 13, 1 ≤ d4 v
  push Not at hex0
  have hd4_pos : ∀ v : Fin 13, 1 ≤ d4 v := fun v => Nat.pos_of_ne_zero (hex0 v)
  let K4 := Finset.univ.filter fun v : Fin 13 => d4 v = 4
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let W2 := Finset.univ.filter fun v : Fin 13 => d4 v = 2
  -- Prove K4.card ≤ 3
  have hK4_le3 : K4.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ K4.card := by omega
    obtain ⟨S, hSK4, hS4⟩ := exists_subset_card_eq hge4
    -- Every block b ∈ L4 contains ≤ 2 vertices of S
    have hb_le2 : ∀ b ∈ L4, (b ∩ S).card ≤ 2 := fun b hb => by
      have hsub : b ∩ S ⊆ b.filter fun u => d4 u = 4 := fun u hu =>
        mem_filter.mpr ⟨(mem_inter.mp hu).1, (mem_filter.mp (hSK4 (mem_inter.mp hu).2)).2⟩
      exact (card_le_card hsub).trans (hno_3_collinear_K4 b hb)
    -- Every pair p ∈ S.powersetCard 2 lies in a unique block b(p) ∈ L4, giving 6 distinct blocks
    let Bpair := L4.filter fun b => 2 ≤ (b ∩ S).card
    have hBpair_card : 6 ≤ Bpair.card := by
      have hP6 : (S.powersetCard 2).card = 6 := by rw [card_powersetCard, hS4]; decide
      have hex_b : ∀ p ∈ S.powersetCard 2, ∃ b ∈ Bpair, p ⊆ b := by
        intro p hp
        obtain ⟨hpS, hp2⟩ := mem_powersetCard.mp hp
        obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp hp2
        have hu4 : d4 u = 4 := (mem_filter.mp (hSK4 (hpS (by simp)))).2
        obtain ⟨b, hb4', hub, hwb⟩ := hd4_4_covers u w hu4 huw
        have hsub : ({u, w} : Block13) ⊆ b ∩ S := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hub, hpS (by simp)⟩
          · exact mem_inter.mpr ⟨hwb, hpS (by simp)⟩
        refine ⟨b, mem_filter.mpr ⟨hb4', (card_pair huw).symm ▸ card_le_card hsub⟩, ?_⟩
        exact hsub.trans inter_subset_left
      -- Inject S.powersetCard 2 into Bpair
      have hle : (S.powersetCard 2).card ≤ Bpair.card := by
        refine card_le_card_of_injOn (fun p => if h : p ∈ S.powersetCard 2 then (hex_b p h).choose else ∅) ?_ ?_
        · intro p hp
          have hp' : p ∈ S.powersetCard 2 := hp
          change (if h : p ∈ S.powersetCard 2 then (hex_b p h).choose else ∅) ∈ Bpair
          rw [dif_pos hp']; exact (hex_b p hp').choose_spec.1
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : p₁ ∈ S.powersetCard 2 := hp₁
          have hp₂' : p₂ ∈ S.powersetCard 2 := hp₂
          dsimp only at heq; rw [dif_pos hp₁', dif_pos hp₂'] at heq
          set b := (hex_b p₁ hp₁').choose
          have hbL4 : b ∈ L4 := (mem_filter.mp (hex_b p₁ hp₁').choose_spec.1).1
          have hp₁_sub : p₁ ⊆ b ∩ S :=
            subset_inter (hex_b p₁ hp₁').choose_spec.2 (mem_powersetCard.mp hp₁').1
          have hp₂_sub : p₂ ⊆ b ∩ S :=
            subset_inter (by rw [heq]; exact (hex_b p₂ hp₂').choose_spec.2) (mem_powersetCard.mp hp₂').1
          have h2le := hb_le2 b hbL4
          have heq1 : p₁ = b ∩ S := eq_of_subset_of_card_le hp₁_sub (by rw [(mem_powersetCard.mp hp₁').2]; exact h2le)
          have heq2 : p₂ = b ∩ S := eq_of_subset_of_card_le hp₂_sub (by rw [(mem_powersetCard.mp hp₂').2]; exact h2le)
          exact heq1.trans heq2.symm
      omega
    -- Each u ∈ S lies in ≤ 3 blocks of Bpair, hence lies in at least 1 block of L4 \ Bpair; these 4 blocks are distinct!
    have hex_extra : ∀ u ∈ S, ∃ b ∈ L4 \ Bpair, u ∈ b := by
      intro u huS
      have hcnt : (Bpair.filter fun b => u ∈ b).card ≤ 3 := by
        -- Each b ∈ Bpair containing u has a unique other vertex w ∈ (b ∩ S).erase u ⊆ S.erase u
        have hle : (Bpair.filter fun b => u ∈ b).card ≤ (S.erase u).card := by
          have hex_w : ∀ b ∈ Bpair.filter (fun b => u ∈ b), ∃ w ∈ S.erase u, w ∈ b := by
            intro b hb
            obtain ⟨hbBp, hub⟩ := mem_filter.mp hb
            have hge2 := (mem_filter.mp hbBp).2
            have hpos : 0 < ((b ∩ S).erase u).card := by
              rw [card_erase_of_mem (mem_inter.mpr ⟨hub, huS⟩)]; omega
            obtain ⟨w, hw⟩ := card_pos.mp hpos
            exact ⟨w, mem_erase.mpr ⟨(mem_erase.mp hw).1, (mem_inter.mp (mem_erase.mp hw).2).2⟩,
              (mem_inter.mp (mem_erase.mp hw).2).1⟩
          refine card_le_card_of_injOn (fun b => if h : b ∈ Bpair.filter (fun b => u ∈ b) then (hex_w b h).choose else u) ?_ ?_
          · intro b hb
            have hb' : b ∈ Bpair.filter (fun b => u ∈ b) := hb
            change (if h : b ∈ Bpair.filter (fun b => u ∈ b) then (hex_w b h).choose else u) ∈ S.erase u
            rw [dif_pos hb']; exact (hex_w b hb').choose_spec.1
          · intro b₁ hb₁ b₂ hb₂ heq
            have hb₁' : b₁ ∈ Bpair.filter (fun b => u ∈ b) := hb₁
            have hb₂' : b₂ ∈ Bpair.filter (fun b => u ∈ b) := hb₂
            dsimp only at heq; rw [dif_pos hb₁', dif_pos hb₂'] at heq
            set w := (hex_w b₁ hb₁').choose
            have hwu : w ≠ u := (mem_erase.mp (hex_w b₁ hb₁').choose_spec.1).1
            have hwb₁ : w ∈ b₁ := (hex_w b₁ hb₁').choose_spec.2
            have hwb₂ : w ∈ b₂ := by rw [heq]; exact (hex_w b₂ hb₂').choose_spec.2
            have hub₁ : u ∈ b₁ := (mem_filter.mp hb₁').2
            have hub₂ : u ∈ b₂ := (mem_filter.mp hb₂').2
            by_contra hne
            have hsub : ({w, u} : Block13) ⊆ b₁ ∩ b₂ := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
            have hle := (card_le_card hsub).trans
              (hlin b₁ (mem_filter.mp (mem_filter.mp (mem_filter.mp hb₁').1).1).1
                b₂ (mem_filter.mp (mem_filter.mp (mem_filter.mp hb₂').1).1).1 hne)
            rw [card_pair hwu] at hle; omega
        rw [card_erase_of_mem huS, hS4] at hle; omega
      have hu4 : d4 u = 4 := (mem_filter.mp (hSK4 huS)).2
      have hsub : Bpair.filter (fun b => u ∈ b) ⊆ L4.filter (fun b => u ∈ b) :=
        filter_subset_filter _ (filter_subset _ _)
      have hpos : 0 < ((L4.filter fun b => u ∈ b) \ (Bpair.filter fun b => u ∈ b)).card := by
        rw [card_sdiff_of_subset hsub]; change d4 u - (Bpair.filter fun b => u ∈ b).card > 0; omega
      obtain ⟨b, hb⟩ := card_pos.mp hpos
      obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
      obtain ⟨hbL4, hub⟩ := mem_filter.mp hb1
      exact ⟨b, mem_sdiff.mpr ⟨hbL4, fun hBp => hb2 (mem_filter.mpr ⟨hBp, hub⟩)⟩, hub⟩
    have h4extra : 4 ≤ (L4 \ Bpair).card := by
      have hle : S.card ≤ (L4 \ Bpair).card := by
        refine card_le_card_of_injOn (fun u => if h : u ∈ S then (hex_extra u h).choose else ∅) ?_ ?_
        · intro u hu
          have hu' : u ∈ S := hu
          change (if h : u ∈ S then (hex_extra u h).choose else ∅) ∈ L4 \ Bpair
          rw [dif_pos hu']; exact (hex_extra u hu').choose_spec.1
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ S := hu₁
          have hu₂' : u₂ ∈ S := hu₂
          dsimp only at heq; rw [dif_pos hu₁', dif_pos hu₂'] at heq
          by_contra hne
          set b := (hex_extra u₁ hu₁').choose
          have hb_mem := (hex_extra u₁ hu₁').choose_spec.1
          have hbL4 : b ∈ L4 := (mem_sdiff.mp hb_mem).1
          have hb_notBp : b ∉ Bpair := (mem_sdiff.mp hb_mem).2
          have hu₁b : u₁ ∈ b := (hex_extra u₁ hu₁').choose_spec.2
          have hu₂b : u₂ ∈ b := by rw [heq]; exact (hex_extra u₂ hu₂').choose_spec.2
          have hsub : ({u₁, u₂} : Block13) ⊆ b ∩ S := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
          exact hb_notBp (mem_filter.mpr ⟨hbL4, (card_pair hne).symm ▸ card_le_card hsub⟩)
      omega
    have htot := card_sdiff_of_subset (filter_subset (fun b => 2 ≤ (b ∩ S).card) L4)
    change (L4 \ Bpair).card = L4.card - Bpair.card at htot
    omega
  -- Counting identity: 2 * |W1| + |W2| = 3 + |K4|
  have hcount_W : 2 * W1.card + W2.card = 3 + K4.card := by
    have hsum3 : ∑ v : Fin 13, (d4 v + (if d4 v = 1 then 2 else if d4 v = 2 then 1 else 0)) =
        ∑ v : Fin 13, (3 + if d4 v = 4 then 1 else 0) := by
      refine sum_congr rfl fun v _ => ?_
      have hlo := hd4_pos v
      have hhi := hd4_le4 v
      interval_cases h : d4 v <;> simp
    rw [sum_add_distrib, hsum_d4, sum_add_distrib] at hsum3
    have hlhs : ∑ v : Fin 13, (if d4 v = 1 then 2 else if d4 v = 2 then 1 else 0) =
        2 * W1.card + W2.card := by
      have hpt : ∀ v : Fin 13, (if d4 v = 1 then 2 else if d4 v = 2 then 1 else 0) =
          (if d4 v = 1 then 2 else 0) + (if d4 v = 2 then 1 else 0) := by
        intro v; by_cases h1 : d4 v = 1
        · simp [h1]
        · by_cases h2 : d4 v = 2 <;> simp [h1, h2]
      rw [sum_congr rfl (fun v _ => hpt v), sum_add_distrib]
      simp only [sum_ite, sum_const, smul_eq_mul, mul_one, sum_const_zero, add_zero, W1, W2]
      ring
    have hrhs : ∑ v : Fin 13, (3 : ℕ) = 39 := by simp
    have hrhs2 : ∑ v : Fin 13, (if d4 v = 4 then 1 else 0) = K4.card := by
      simp [sum_ite, K4]
    rw [hlhs, hrhs, hrhs2] at hsum3
    omega
  -- If |K4| = 3 then W1 = ∅
  have hK4_3_W1 : K4.card = 3 → W1 = ∅ := by
    intro hK3
    rw [eq_empty_iff_forall_notMem]
    intro x hxW1
    have hx1 : d4 x = 1 := (mem_filter.mp hxW1).2
    obtain ⟨bx, hbx_eq⟩ := card_eq_one.mp hx1
    have hbx_mem : bx ∈ L4.filter (fun b => x ∈ b) := hbx_eq ▸ mem_singleton_self bx
    have hbxL4 : bx ∈ L4 := (mem_filter.mp hbx_mem).1
    have hK4_sub : K4 ⊆ bx.filter (fun u => d4 u = 4) := by
      intro u huK4
      have hu4 : d4 u = 4 := (mem_filter.mp huK4).2
      have hne : u ≠ x := fun h => by subst h; omega
      obtain ⟨b, hbL4, hub, hxb⟩ := hd4_4_covers u x hu4 hne
      have hbeq : b = bx := by
        have hm : b ∈ ({bx} : Finset Block13) := hbx_eq ▸ mem_filter.mpr ⟨hbL4, hxb⟩
        exact mem_singleton.mp hm
      exact mem_filter.mpr ⟨hbeq ▸ hub, hu4⟩
    have hle := (card_le_card hK4_sub).trans (hno_3_collinear_K4 bx hbxL4)
    omega
  have hW1_le2 : W1.card ≤ 2 := by
    by_cases h3 : K4.card = 3
    · rw [hK4_3_W1 h3, card_empty]; omega
    · omega
  -- If |W1| = 2 and |K4| = 2, both vertices of W1 lie in a common 4-block (hence non-adjacent in L2)
  have hW1_2_nonadj : W1.card = 2 → K4.card = 2 →
      ∀ x₁ ∈ W1, ∀ x₂ ∈ W1, ({x₁, x₂} : Block13) ∉ L2 := by
    intro _ hK2 x₁ hx₁ x₂ hx₂ heL2
    obtain ⟨u₁, u₂, hu12, hKeq⟩ := card_eq_two.mp hK2
    have hu₁K4 : u₁ ∈ K4 := hKeq.symm ▸ mem_insert_self u₁ {u₂}
    have hu₂K4 : u₂ ∈ K4 := hKeq.symm ▸ mem_insert_of_mem (mem_singleton_self u₂)
    have hu₁4 : d4 u₁ = 4 := (mem_filter.mp hu₁K4).2
    have hu₂4 : d4 u₂ = 4 := (mem_filter.mp hu₂K4).2
    obtain ⟨b₀, hb₀L4, hu₁b₀, hu₂b₀⟩ := hd4_4_covers u₁ u₂ hu₁4 hu12
    have hin_b₀ : ∀ x ∈ W1, x ∈ b₀ := by
      intro x hx
      have hx1 : d4 x = 1 := (mem_filter.mp hx).2
      obtain ⟨bx, hbx_eq⟩ := card_eq_one.mp hx1
      have hmem1 : u₁ ∈ bx := by
        obtain ⟨b, hbL4, hub, hxb⟩ := hd4_4_covers u₁ x hu₁4 (fun h => by subst h; omega)
        have hbeq : b = bx := mem_singleton.mp (hbx_eq ▸ mem_filter.mpr ⟨hbL4, hxb⟩)
        exact hbeq ▸ hub
      have hmem2 : u₂ ∈ bx := by
        obtain ⟨b, hbL4, hub, hxb⟩ := hd4_4_covers u₂ x hu₂4 (fun h => by subst h; omega)
        have hbeq : b = bx := mem_singleton.mp (hbx_eq ▸ mem_filter.mpr ⟨hbL4, hxb⟩)
        exact hbeq ▸ hub
      have hbx_mem : bx ∈ L4.filter (fun b => x ∈ b) := hbx_eq ▸ mem_singleton_self bx
      have hbx_eq_b₀ : bx = b₀ := by
        by_contra hne
        have hsub : ({u₁, u₂} : Block13) ⊆ bx ∩ b₀ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
        have hle := (card_le_card hsub).trans
          (hlin bx (mem_filter.mp (mem_filter.mp hbx_mem).1).1 b₀ (mem_filter.mp hb₀L4).1 hne)
        rw [card_pair hu12] at hle; omega
      exact hbx_eq_b₀ ▸ (mem_filter.mp hbx_mem).2
    have hx₁b₀ := hin_b₀ x₁ hx₁
    have hx₂b₀ := hin_b₀ x₂ hx₂
    have hne_x : x₁ ≠ x₂ := by
      intro h; subst h; have h2 := hL2_2 _ heL2; simp at h2
    have hsub : ({x₁, x₂} : Block13) ⊆ ({x₁, x₂} : Block13) ∩ b₀ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨by simp, hx₁b₀⟩
      · exact mem_inter.mpr ⟨by simp, hx₂b₀⟩
    have hne_eb : ({x₁, x₂} : Block13) ≠ b₀ := fun h => by
      have h4 := (mem_filter.mp hb₀L4).2; have h2 := hL2_2 _ heL2; rw [h] at h2; omega
    have hle := (card_le_card hsub).trans
      (hlin _ (mem_filter.mp heL2).1 b₀ (mem_filter.mp hb₀L4).1 hne_eb)
    rw [card_pair hne_x] at hle; omega
  -- Define valid matching family N : Fin 9 → Finset Block13 with ∀ v ∈ W1, rem N v ≤ 4
  let rem (N : Fin 9 → Finset Block13) (v : Fin 13) : ℕ :=
    ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e).card
  let Valid (N : Fin 9 → Finset Block13) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ c, ∀ e ∈ N c, Disjoint (B c) e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v ∈ W1, rem N v ≤ 4)
  -- Step 1: Build an initial Valid N₀ (handles |W1| = 0, 1, 2)
  have hex_N₀ : ∃ N₀, Valid N₀ := by
    by_cases hW0 : W1.card = 0
    · refine ⟨fun _ => ∅, fun _ => empty_subset _,
        fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim,
        fun _ _ _ => disjoint_empty_left _, fun v hv => by
          have : W1 = ∅ := card_eq_zero.mp hW0
          exact (notMem_empty v (this ▸ hv)).elim⟩
    · by_cases hW1 : W1.card = 1
      · obtain ⟨x, hx_eq⟩ := card_eq_one.mp hW1
        have hxW1 : x ∈ W1 := hx_eq ▸ mem_singleton_self x
        have hx_d4 : d4 x = 1 := (mem_filter.mp hxW1).2
        have hx_d2 : d2 x = 9 := by have := hd2_d4 x; omega
        -- Pick 5 colors avoiding x (there are 8 of them)
        let Cx := Finset.univ.filter fun c : Fin 9 => x ∉ B c
        have hCx_card : Cx.card = 8 := by
          have hd : Disjoint Cx (Finset.univ.filter fun c : Fin 9 => x ∈ B c) := by
            rw [Finset.disjoint_left]; intro c h1 h2
            exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
          have hu : Cx ∪ (Finset.univ.filter fun c : Fin 9 => x ∈ B c) = Finset.univ := by
            ext c; by_cases h : x ∈ B c <;> simp [Cx, h]
          have h1 := congrArg Finset.card hu
          rw [card_union_of_disjoint hd, hd4_fin9 x, card_univ, Fintype.card_fin] at h1
          omega
        obtain ⟨C5, hC5sub, hC5card⟩ := exists_subset_card_eq (show 5 ≤ Cx.card by omega)
        -- By induction on S ⊆ C5, build N matching x on each c ∈ S
        have hind : ∀ S : Finset (Fin 9), S ⊆ C5 →
            ∃ N : Fin 9 → Finset Block13,
              (∀ c, c ∉ S → N c = ∅) ∧
              (∀ c, N c ⊆ L2) ∧
              (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
              (∀ c, ∀ e ∈ N c, Disjoint (B c) e) ∧
              (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
              rem N x = 9 - S.card := by
          intro S hSC5
          induction S using Finset.induction_on with
          | empty =>
            refine ⟨fun _ => ∅, fun _ _ => rfl, fun _ => empty_subset _,
              fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim,
              fun _ _ _ => disjoint_empty_left _, by
                change ((L2 \ Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13))).filter fun e => x ∈ e).card = 9
                have hbi0 : Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13)) = ∅ := by ext e; simp
                rw [hbi0, sdiff_empty]; exact hx_d2⟩
          | @insert c₀ S hc₀ ih =>
            have hSC5' : S ⊆ C5 := (subset_insert c₀ S).trans hSC5
            obtain ⟨N, hNemp, hNL2, hNmatch, hNdisj, hNpdisj, hremx⟩ := ih hSC5'
            have hScard_lt : S.card < 5 := by
              have hle : (insert c₀ S).card ≤ 5 := hC5card ▸ card_le_card hSC5
              rw [card_insert_of_notMem hc₀] at hle; omega
            have hrem_ge5 : 5 ≤ rem N x := by omega
            have hx_notB : x ∉ B c₀ := (mem_filter.mp (hC5sub (hSC5 (mem_insert_self c₀ S)))).2
            -- Remaining edges at x outside B c₀: at least 5 - 4 = 1!
            let Erem := L2 \ Finset.univ.biUnion N
            have hErem_sub : Erem ⊆ L2 := sdiff_subset
            let V := {v : Fin 13 // v ∉ B c₀}
            let G : SimpleGraph V := {
              Adj := fun u w => ({u.1, w.1} : Block13) ∈ Erem
              symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
              loopless := ⟨fun u h => by have h2 := hL2_2 _ (hErem_sub h); simp at h2⟩
            }
            have hV9 : Fintype.card V = 9 := by
              have h1 : Fintype.card V = (Finset.univ \ B c₀).card := by
                rw [Fintype.card_subtype]; congr 1; ext v; simp
              rw [h1, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB_card c₀]
            have hrel := induced_deg_rel (fun e he => hL2_2 e (hErem_sub he)) G
              (fun _ _ => Iff.rfl) ⟨x, hx_notB⟩
            have hdeg_pos : 1 ≤ G.degree ⟨x, hx_notB⟩ := by
              dsimp only at hrel
              have hV9' : Fintype.card {v : Fin 13 // v ∉ B c₀} = 9 := hV9
              have hrem_eq : (Erem.filter fun e => x ∈ e).card = rem N x := rfl
              omega
            obtain ⟨w, hw⟩ := card_pos.mp
              (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset ⟨x, hx_notB⟩).card)
            have hadj : ({x, w.1} : Block13) ∈ Erem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
            let N' : Fin 9 → Finset Block13 := fun c => if c = c₀ then {{x, w.1}} else N c
            have hbi' : Finset.univ.biUnion N' = insert {x, w.1} (Finset.univ.biUnion N) := by
              ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
              constructor
              · rintro ⟨c, hc⟩; by_cases hcc : c = c₀
                · rw [if_pos hcc, mem_singleton] at hc; exact Or.inl hc
                · rw [if_neg hcc] at hc; exact Or.inr ⟨c, hc⟩
              · rintro (rfl | ⟨c, hc⟩)
                · exact ⟨c₀, by simp⟩
                · have hcc : c ≠ c₀ := fun h => by
                    subst h; rw [hNemp c hc₀] at hc; exact notMem_empty _ hc
                  exact ⟨c, by rw [if_neg hcc]; exact hc⟩
            refine ⟨N', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro c hc
              have hne : c ≠ c₀ := fun h => hc (h ▸ mem_insert_self c₀ S)
              rw [show N' c = N c by simp [N', hne]]
              exact hNemp c (fun h => hc (mem_insert_of_mem h))
            · intro c; dsimp only [N']; split_ifs
              · exact singleton_subset_iff.mpr (hErem_sub hadj)
              · exact hNL2 c
            · intro c e₁ he₁ e₂ he₂ hne
              dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
              · rw [mem_singleton] at he₁ he₂; exact (hne (he₁.trans he₂.symm)).elim
              · exact hNmatch c e₁ he₁ e₂ he₂ hne
            · intro c e he
              dsimp only [N'] at he; split_ifs at he with hcc
              · subst hcc; rw [mem_singleton] at he; subst he
                rw [Finset.disjoint_right]; intro z hz
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hx_notB
                · exact w.2
              · exact hNdisj c e he
            · intro c₁ c₂ hne
              dsimp only [N']; split_ifs with h1 h2
              · exact (hne (h1.trans h2.symm)).elim
              · rw [Finset.disjoint_singleton_left]; intro hm
                exact (mem_sdiff.mp hadj).2 (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩)
              · rw [Finset.disjoint_singleton_right]; intro hm
                exact (mem_sdiff.mp hadj).2 (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩)
              · exact hNpdisj c₁ c₂ hne
            · change ((L2 \ Finset.univ.biUnion N').filter fun e => x ∈ e).card =
                9 - (insert c₀ S).card
              rw [hbi', sdiff_insert, filter_erase, card_erase_of_mem
                (mem_filter.mpr ⟨hadj, by simp⟩), card_insert_of_notMem hc₀]
              change rem N x - 1 = 9 - (S.card + 1)
              omega
        obtain ⟨N₀, _, hNL2, hNmatch, hNdisj, hNpdisj, hremx⟩ := hind C5 Subset.rfl
        refine ⟨N₀, hNL2, hNmatch, hNdisj, hNpdisj, fun v hv => ?_⟩
        have hvx : v = x := mem_singleton.mp (hx_eq ▸ hv)
        subst hvx; rw [hremx, hC5card]
      · -- |W1| = 2: W1 = {x₁, x₂}, ≥ 7 common colors avoid both x₁ and x₂!
        have hW2eq : W1.card = 2 := by omega
        obtain ⟨x₁, x₂, hx12, hW1eq⟩ := card_eq_two.mp hW2eq
        have hx₁W : x₁ ∈ W1 := hW1eq.symm ▸ mem_insert_self x₁ {x₂}
        have hx₂W : x₂ ∈ W1 := hW1eq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂)
        have hx₁_d4 : d4 x₁ = 1 := (mem_filter.mp hx₁W).2
        have hx₂_d4 : d4 x₂ = 1 := (mem_filter.mp hx₂W).2
        have hx₁_d2 : d2 x₁ = 9 := by have := hd2_d4 x₁; omega
        have hx₂_d2 : d2 x₂ = 9 := by have := hd2_d4 x₂; omega
        let Cboth := Finset.univ.filter fun c : Fin 9 => x₁ ∉ B c ∧ x₂ ∉ B c
        have hCboth_ge7 : 7 ≤ Cboth.card := by
          let Cbad := (Finset.univ.filter fun c : Fin 9 => x₁ ∈ B c) ∪
            (Finset.univ.filter fun c : Fin 9 => x₂ ∈ B c)
          have hbad_le2 : Cbad.card ≤ 2 :=
            (card_union_le _ _).trans (by rw [hd4_fin9 x₁, hd4_fin9 x₂]; omega)
          have hd : Disjoint Cboth Cbad := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [Cboth, Cbad, mem_filter, mem_univ, true_and, mem_union] at h1 h2
            rcases h2 with h2 | h2; exact h1.1 h2; exact h1.2 h2
          have hu : Cboth ∪ Cbad = Finset.univ := by
            ext c; by_cases h1 : x₁ ∈ B c <;> by_cases h2 : x₂ ∈ B c <;> simp [Cboth, Cbad, h1, h2]
          have h1 := congrArg Finset.card hu
          rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at h1
          omega
        obtain ⟨C6, hC6sub, hC6card⟩ := exists_subset_card_eq (show 6 ≤ Cboth.card by omega)
        obtain ⟨C4, hC4sub, hC4card⟩ := exists_subset_card_eq (show 4 ≤ C6.card by omega)
        -- Phase A: on C4 (4 colors), match BOTH x₁ and x₂ at each step (rem drops 9 -> 5)
        have hind4 : ∀ S : Finset (Fin 9), S ⊆ C4 →
            ∃ N : Fin 9 → Finset Block13,
              (∀ c, c ∉ S → N c = ∅) ∧
              (∀ c, N c ⊆ L2) ∧
              (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
              (∀ c, ∀ e ∈ N c, Disjoint (B c) e) ∧
              (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
              rem N x₁ = 9 - S.card ∧ rem N x₂ = 9 - S.card := by
          intro S hSC4
          induction S using Finset.induction_on with
          | empty =>
            refine ⟨fun _ => ∅, fun _ _ => rfl, fun _ => empty_subset _,
              fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim,
              fun _ _ _ => disjoint_empty_left _, by
                change ((L2 \ Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13))).filter fun e => x₁ ∈ e).card = 9
                have hbi0 : Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13)) = ∅ := by ext e; simp
                rw [hbi0, sdiff_empty]; exact hx₁_d2, by
                change ((L2 \ Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13))).filter fun e => x₂ ∈ e).card = 9
                have hbi0 : Finset.univ.biUnion (fun _ : Fin 9 => (∅ : Finset Block13)) = ∅ := by ext e; simp
                rw [hbi0, sdiff_empty]; exact hx₂_d2⟩
          | @insert c₀ S hc₀ ih =>
            obtain ⟨N, hNemp, hNL2, hNmatch, hNdisj, hNpdisj, hrem1, hrem2⟩ :=
              ih ((subset_insert c₀ S).trans hSC4)
            have hScard_lt : S.card < 4 := by
              have hle : (insert c₀ S).card ≤ 4 := hC4card ▸ card_le_card hSC4
              rw [card_insert_of_notMem hc₀] at hle; omega
            have hc₀_both := (mem_filter.mp (hC6sub (hC4sub (hSC4 (mem_insert_self c₀ S))))).2
            let Erem := L2 \ Finset.univ.biUnion N
            have hErem_sub : Erem ⊆ L2 := sdiff_subset
            let V := {v : Fin 13 // v ∉ B c₀}
            let G : SimpleGraph V := {
              Adj := fun u w => ({u.1, w.1} : Block13) ∈ Erem
              symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
              loopless := ⟨fun u h => by have h2 := hL2_2 _ (hErem_sub h); simp at h2⟩
            }
            have hV9 : Fintype.card V = 9 := by
              have h1 : Fintype.card V = (Finset.univ \ B c₀).card := by
                rw [Fintype.card_subtype]; congr 1; ext v; simp
              rw [h1, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB_card c₀]
            let u₁ : V := ⟨x₁, hc₀_both.1⟩
            let u₂ : V := ⟨x₂, hc₀_both.2⟩
            have hrel1 := induced_deg_rel (fun e he => hL2_2 e (hErem_sub he)) G (fun _ _ => Iff.rfl) u₁
            have hrel2 := induced_deg_rel (fun e he => hL2_2 e (hErem_sub he)) G (fun _ _ => Iff.rfl) u₂
            have hd1 : 1 ≤ G.degree u₁ := by
              dsimp only [u₁] at hrel1 ⊢
              have hV9' : Fintype.card {v : Fin 13 // v ∉ B c₀} = 9 := hV9
              have hrem_eq : (Erem.filter fun e => x₁ ∈ e).card = rem N x₁ := rfl
              omega
            have hd2 : 2 ≤ G.degree u₂ := by
              dsimp only [u₂] at hrel2 ⊢
              have hV9' : Fintype.card {v : Fin 13 // v ∉ B c₀} = 9 := hV9
              have hrem_eq : (Erem.filter fun e => x₂ ∈ e).card = rem N x₂ := rfl
              omega
            obtain ⟨E', hE'adj, hE'disj, ⟨e₁, he₁E', hx₁e₁⟩, ⟨e₂, he₂E', hx₂e₂⟩⟩ :=
              match_two_verts G u₁ u₂ (fun h => hx12 (congrArg Subtype.val h)) hd1 hd2
            let Nk : Finset Block13 := E'.image (fun e => e.image Subtype.val)
            have hNk_sub_Erem : Nk ⊆ Erem := by
              intro e he
              obtain ⟨f, hfE', rfl⟩ := mem_image.mp he
              obtain ⟨a, b, hab, rfl⟩ := hE'adj f hfE'
              simpa [image_insert, image_singleton] using hab
            have hNk_disjB : ∀ e ∈ Nk, Disjoint (B c₀) e := by
              intro e he
              obtain ⟨f, hfE', rfl⟩ := mem_image.mp he
              rw [Finset.disjoint_right]; intro z hz
              obtain ⟨u, _, rfl⟩ := mem_image.mp hz
              exact u.2
            have hNk_match : ∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
              intro a ha b hb hne
              obtain ⟨f₁, hf₁, rfl⟩ := mem_image.mp ha
              obtain ⟨f₂, hf₂, rfl⟩ := mem_image.mp hb
              have hne_f : f₁ ≠ f₂ := fun h => hne (by rw [h])
              have hd := hE'disj f₁ hf₁ f₂ hf₂ hne_f
              rw [Finset.disjoint_left]; intro z hz1 hz2
              obtain ⟨u, hu1, rfl⟩ := mem_image.mp hz1
              obtain ⟨w, hw2, huw⟩ := mem_image.mp hz2
              exact Finset.disjoint_left.mp hd hu1 ((Subtype.ext huw) ▸ hw2)
            have hNk_deg_x : ∀ u : V, (∃ f ∈ E', u ∈ f) →
                (Nk.filter fun e => u.1 ∈ e).card = 1 := by
              intro u ⟨f, hfE', huf⟩
              have hf_mem : f.image Subtype.val ∈ Nk.filter (fun e => u.1 ∈ e) :=
                mem_filter.mpr ⟨mem_image.mpr ⟨f, hfE', rfl⟩, mem_image.mpr ⟨u, huf, rfl⟩⟩
              refine card_eq_one.mpr ⟨f.image Subtype.val, ?_⟩
              ext e; simp only [mem_singleton]
              constructor
              · intro he
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hNk_match e (mem_filter.mp he).1 _ (mem_filter.mp hf_mem).1 hne)
                  (mem_filter.mp he).2 (mem_filter.mp hf_mem).2
              · rintro rfl; exact hf_mem
            let N' : Fin 9 → Finset Block13 := fun c => if c = c₀ then Nk else N c
            have hbi' : Finset.univ.biUnion N' = Finset.univ.biUnion N ∪ Nk := by
              ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, N']
              constructor
              · rintro ⟨c, hc⟩; by_cases hcc : c = c₀
                · rw [if_pos hcc] at hc; exact Or.inr hc
                · rw [if_neg hcc] at hc; exact Or.inl ⟨c, hc⟩
              · rintro (⟨c, hc⟩ | heN)
                · have hcc : c ≠ c₀ := fun h => by
                    subst h; rw [hNemp c hc₀] at hc; exact notMem_empty _ hc
                  exact ⟨c, by rw [if_neg hcc]; exact hc⟩
                · exact ⟨c₀, by rw [if_pos rfl]; exact heN⟩
            have hrem_drop : ∀ u : V, (∃ f ∈ E', u ∈ f) → rem N' u.1 = rem N u.1 - 1 := by
              intro u hu
              have h1 : (Erem.filter fun e => u.1 ∈ e) \ (Nk.filter fun e => u.1 ∈ e) =
                  ((L2 \ Finset.univ.biUnion N').filter fun e => u.1 ∈ e) := by
                rw [hbi']; ext e; simp only [Erem, mem_sdiff, mem_filter, mem_union]
                exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, fun h => h.elim h2 (fun hk => h4 ⟨hk, h3⟩)⟩, h3⟩,
                  fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨h1, fun h => h2 (Or.inl h)⟩, h3⟩, fun h => h2 (Or.inr h.1)⟩⟩
              have hsub : Nk.filter (fun e => u.1 ∈ e) ⊆ Erem.filter (fun e => u.1 ∈ e) :=
                filter_subset_filter _ hNk_sub_Erem
              have hc := card_sdiff_of_subset hsub
              rw [h1, hNk_deg_x u hu] at hc
              exact hc
            refine ⟨N', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro c hc
              have hne : c ≠ c₀ := fun h => hc (h ▸ mem_insert_self c₀ S)
              rw [show N' c = N c by simp [N', hne]]
              exact hNemp c (fun h => hc (mem_insert_of_mem h))
            · intro c; dsimp only [N']; split_ifs
              · exact hNk_sub_Erem.trans hErem_sub
              · exact hNL2 c
            · intro c a ha b hb hne
              dsimp only [N'] at ha hb; split_ifs at ha hb
              · exact hNk_match a ha b hb hne
              · exact hNmatch c a ha b hb hne
            · intro c e he
              dsimp only [N'] at he; split_ifs at he with hcc
              · subst hcc; exact hNk_disjB e he
              · exact hNdisj c e he
            · intro c₁ c₂ hne
              dsimp only [N']; split_ifs with h1 h2
              · exact (hne (h1.trans h2.symm)).elim
              · rw [Finset.disjoint_left]; intro e he1 he2
                exact (mem_sdiff.mp (hNk_sub_Erem he1)).2 (mem_biUnion.mpr ⟨c₂, mem_univ _, he2⟩)
              · rw [Finset.disjoint_right]; intro e he2 he1
                exact (mem_sdiff.mp (hNk_sub_Erem he2)).2 (mem_biUnion.mpr ⟨c₁, mem_univ _, he1⟩)
              · exact hNpdisj c₁ c₂ hne
            · rw [hrem_drop u₁ ⟨e₁, he₁E', hx₁e₁⟩, hrem1, card_insert_of_notMem hc₀]; omega
            · rw [hrem_drop u₂ ⟨e₂, he₂E', hx₂e₂⟩, hrem2, card_insert_of_notMem hc₀]; omega
        obtain ⟨N4, hN4emp, hN4L2, hN4match, hN4disj, hN4pdisj, hrem1_4, hrem2_4⟩ :=
          hind4 C4 Subset.rfl
        rw [hC4card] at hrem1_4 hrem2_4
        -- Phase B: use the remaining 2 colors c₅, c₆ ∈ C6 \ C4 to drop x₁ and x₂ from 5 to 4
        have hrem2_card : (C6 \ C4).card = 2 := by rw [card_sdiff_of_subset hC4sub, hC6card, hC4card]
        obtain ⟨c₅, c₆, hc56, hCdiff⟩ := card_eq_two.mp hrem2_card
        have hc₅_mem : c₅ ∈ C6 \ C4 := hCdiff.symm ▸ mem_insert_self c₅ {c₆}
        have hc₆_mem : c₆ ∈ C6 \ C4 := hCdiff.symm ▸ mem_insert_of_mem (mem_singleton_self c₆)
        have add_one_edge : ∀ (N : Fin 9 → Finset Block13) (c₀ : Fin 9) (x : Fin 13),
            N c₀ = ∅ → (∀ c, N c ⊆ L2) →
            (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
            (∀ c, ∀ e ∈ N c, Disjoint (B c) e) →
            (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) →
            x ∉ B c₀ → 5 ≤ rem N x →
            ∃ N' : Fin 9 → Finset Block13,
              (∀ c, c ≠ c₀ → N' c = N c) ∧
              (∀ c, N' c ⊆ L2) ∧
              (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
              (∀ c, ∀ e ∈ N' c, Disjoint (B c) e) ∧
              (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
              rem N' x = rem N x - 1 ∧
              (∀ v : Fin 13, rem N' v ≤ rem N v) := by
          intro N c₀ x hNc₀ hNL2 hNmatch hNdisj hNpdisj hxnotB hrem5
          let Erem := L2 \ Finset.univ.biUnion N
          have hErem_sub : Erem ⊆ L2 := sdiff_subset
          let V := {v : Fin 13 // v ∉ B c₀}
          let G : SimpleGraph V := {
            Adj := fun u w => ({u.1, w.1} : Block13) ∈ Erem
            symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
            loopless := ⟨fun u h => by have h2 := hL2_2 _ (hErem_sub h); simp at h2⟩
          }
          have hV9 : Fintype.card V = 9 := by
            have h1 : Fintype.card V = (Finset.univ \ B c₀).card := by
              rw [Fintype.card_subtype]; congr 1; ext v; simp
            rw [h1, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB_card c₀]
          have hrel := induced_deg_rel (fun e he => hL2_2 e (hErem_sub he)) G
            (fun _ _ => Iff.rfl) ⟨x, hxnotB⟩
          have hdpos : 1 ≤ G.degree ⟨x, hxnotB⟩ := by
            dsimp only at hrel
            have hV9' : Fintype.card {v : Fin 13 // v ∉ B c₀} = 9 := hV9
            have hrem_eq : (Erem.filter fun e => x ∈ e).card = rem N x := rfl
            omega
          obtain ⟨w, hw⟩ := card_pos.mp
            (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset ⟨x, hxnotB⟩).card)
          have hadj : ({x, w.1} : Block13) ∈ Erem := (SimpleGraph.mem_neighborFinset G _ _).mp hw
          let N' : Fin 9 → Finset Block13 := fun c => if c = c₀ then {{x, w.1}} else N c
          have hbi' : Finset.univ.biUnion N' = insert {x, w.1} (Finset.univ.biUnion N) := by
            ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
            constructor
            · rintro ⟨c, hc⟩; by_cases hcc : c = c₀
              · rw [if_pos hcc, mem_singleton] at hc; exact Or.inl hc
              · rw [if_neg hcc] at hc; exact Or.inr ⟨c, hc⟩
            · rintro (rfl | ⟨c, hc⟩)
              · exact ⟨c₀, by simp⟩
              · have hcc : c ≠ c₀ := fun h => by
                  subst h; rw [hNc₀] at hc; exact notMem_empty _ hc
                exact ⟨c, by rw [if_neg hcc]; exact hc⟩
          refine ⟨N', fun c hne => by simp [N', hne], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c; dsimp only [N']; split_ifs
            · exact singleton_subset_iff.mpr (hErem_sub hadj)
            · exact hNL2 c
          · intro c e₁ he₁ e₂ he₂ hne
            dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
            · rw [mem_singleton] at he₁ he₂; exact (hne (he₁.trans he₂.symm)).elim
            · exact hNmatch c e₁ he₁ e₂ he₂ hne
          · intro c e he
            dsimp only [N'] at he; split_ifs at he with hcc
            · subst hcc; rw [mem_singleton] at he; subst he
              rw [Finset.disjoint_right]; intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hxnotB
              · exact w.2
            · exact hNdisj c e he
          · intro c₁ c₂ hne
            dsimp only [N']; split_ifs with h1 h2
            · exact (hne (h1.trans h2.symm)).elim
            · rw [Finset.disjoint_singleton_left]; intro hm
              exact (mem_sdiff.mp hadj).2 (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩)
            · rw [Finset.disjoint_singleton_right]; intro hm
              exact (mem_sdiff.mp hadj).2 (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩)
            · exact hNpdisj c₁ c₂ hne
          · change ((L2 \ Finset.univ.biUnion N').filter fun e => x ∈ e).card = rem N x - 1
            rw [hbi', sdiff_insert, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hadj, by simp⟩)]
          · intro v
            change ((L2 \ Finset.univ.biUnion N').filter fun e => v ∈ e).card ≤
              ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e).card
            rw [hbi', sdiff_insert, filter_erase]; exact card_erase_le
        obtain ⟨N5, hN5eq, hN5L2, hN5match, hN5disj, hN5pdisj, hrem1_5, hN5le⟩ :=
          add_one_edge N4 c₅ x₁ (hN4emp c₅ (mem_sdiff.mp hc₅_mem).2) hN4L2 hN4match hN4disj hN4pdisj
            (mem_filter.mp (hC6sub (mem_sdiff.mp hc₅_mem).1)).2.1 (by omega)
        by_cases hrem2_le4 : rem N5 x₂ ≤ 4
        · refine ⟨N5, hN5L2, hN5match, hN5disj, hN5pdisj, fun v hv => ?_⟩
          rw [hW1eq] at hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> omega
        · obtain ⟨N6, _, hN6L2, hN6match, hN6disj, hN6pdisj, hrem2_6, hN6le⟩ :=
            add_one_edge N5 c₆ x₂
              (by rw [hN5eq c₆ hc56.symm]; exact hN4emp c₆ (mem_sdiff.mp hc₆_mem).2)
              hN5L2 hN5match hN5disj hN5pdisj
              (mem_filter.mp (hC6sub (mem_sdiff.mp hc₆_mem).1)).2.2 (by omega)
          refine ⟨N6, hN6L2, hN6match, hN6disj, hN6pdisj, fun v hv => ?_⟩
          rw [hW1eq] at hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with h1 | h2
          · rw [h1]; exact (hN6le x₁).trans (by omega)
          · rw [h2]; have := hN5le x₂; omega
  -- Step 2: Take extremal Valid N minimizing key(N) = 100 * Φ(N) + (78 - |⋃ N|)
  let Φ (N : Fin 9 → Finset Block13) : ℕ := ∑ v : Fin 13, (rem N v - 4)
  let key (N : Fin 9 → Finset Block13) : ℕ :=
    100 * Φ N + (78 - (Finset.univ.biUnion N).card)
  have hbi_le78 : ∀ N, Valid N → (Finset.univ.biUnion N).card ≤ 78 := by
    intro N hN
    have hsub : Finset.univ.biUnion N ⊆ L2 :=
      biUnion_subset.mpr fun c _ => hN.1 c
    have hL2_le78 : L2.card ≤ 78 := by
      have hsub2 : L2 ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 2 :=
        fun e he => mem_powersetCard.mpr ⟨subset_univ e, hL2_2 e he⟩
      exact (card_le_card hsub2).trans (by decide)
    exact (card_le_card hsub).trans hL2_le78
  have hex_k : ∃ m, ∃ N, Valid N ∧ key N = m := by
    obtain ⟨N₀, hN₀⟩ := hex_N₀; exact ⟨key N₀, N₀, hN₀, rfl⟩
  obtain ⟨N, hN, hkey⟩ := Nat.find_spec hex_k
  have hmin : ∀ N', Valid N' → key N ≤ key N' :=
    fun N' hN' => hkey ▸ Nat.find_min' hex_k ⟨N', hN', rfl⟩
  -- Key helper: matched degree of v in N
  let mdeg (v : Fin 13) : ℕ := (Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, v ∈ e).card
  have hmdeg_eq : ∀ v : Fin 13, rem N v + mdeg v = d2 v := by
    intro v
    have hsub : Finset.univ.biUnion N ⊆ L2 := biUnion_subset.mpr fun c _ => hN.1 c
    have hsplit : rem N v + ((Finset.univ.biUnion N).filter fun e => v ∈ e).card = d2 v := by
      have hd : Disjoint ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e)
          ((Finset.univ.biUnion N).filter fun e => v ∈ e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hu : ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e) ∪
          ((Finset.univ.biUnion N).filter fun e => v ∈ e) = L2.filter (fun e => v ∈ e) := by
        ext e; simp only [mem_union, mem_filter, mem_sdiff]
        constructor
        · rintro (⟨⟨heL2, _⟩, hv⟩ | ⟨heU, hv⟩)
          · exact ⟨heL2, hv⟩
          · exact ⟨hsub heU, hv⟩
        · rintro ⟨heL2, hv⟩
          by_cases heU : e ∈ Finset.univ.biUnion N
          · exact Or.inr ⟨heU, hv⟩
          · exact Or.inl ⟨⟨heL2, heU⟩, hv⟩
      rw [← card_union_of_disjoint hd, hu]
    suffices h : mdeg v = ((Finset.univ.biUnion N).filter fun e => v ∈ e).card by omega
    refine card_bij (fun c hc => ((mem_filter.mp hc).2).choose) ?_ ?_ ?_
    · intro c hc
      have hs := (mem_filter.mp hc).2.choose_spec
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ _, hs.1⟩, hs.2⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      have hs1 := (mem_filter.mp hc₁).2.choose_spec.1
      have hs2 := (mem_filter.mp hc₂).2.choose_spec.1
      exact Finset.disjoint_left.mp (hN.2.2.2.1 c₁ c₂ hne) hs1 (heq ▸ hs2)
    · intro e he
      obtain ⟨heU, hve⟩ := mem_filter.mp he
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
      have hc_mem : c ∈ Finset.univ.filter (fun c : Fin 9 => ∃ e ∈ N c, v ∈ e) :=
        mem_filter.mpr ⟨mem_univ _, e, hec, hve⟩
      refine ⟨c, hc_mem, ?_⟩
      set e' := (mem_filter.mp hc_mem).2.choose
      have hs := (mem_filter.mp hc_mem).2.choose_spec
      by_contra hne
      exact Finset.disjoint_left.mp (hN.2.1 c e' hs.1 e hec hne) hs.2 hve
  -- Helper: adding a leftover edge {u, w} to N c is impossible if it preserves Valid
  have hno_add : ∀ (u w : Fin 13), u ≠ w → ({u, w} : Block13) ∈ L2 \ Finset.univ.biUnion N →
      ∀ c : Fin 9, u ∈ B c ∨ w ∈ B c ∨ (∃ e ∈ N c, u ∈ e) ∨ (∃ e ∈ N c, w ∈ e) := by
    intro u w huw he_rem c
    by_contra hfree
    push Not at hfree
    obtain ⟨huB, hwB, huN, hwN⟩ := hfree
    let N' : Fin 9 → Finset Block13 := fun c' => if c' = c then insert {u, w} (N c) else N c'
    have hbi' : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c', hc'⟩; by_cases hcc : c' = c
        · rw [if_pos hcc, mem_insert] at hc'
          rcases hc' with rfl | hN'
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hN'⟩
        · rw [if_neg hcc] at hc'; exact Or.inr ⟨c', hc'⟩
      · rintro (rfl | ⟨c', hc'⟩)
        · exact ⟨c, by simp⟩
        · by_cases hcc : c' = c
          · subst hcc; exact ⟨c', by simp [hc']⟩
          · exact ⟨c', by rw [if_neg hcc]; exact hc'⟩
    have hrem'_le : ∀ v : Fin 13, rem N' v ≤ rem N v := by
      intro v
      change ((L2 \ Finset.univ.biUnion N').filter fun e => v ∈ e).card ≤
        ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e).card
      rw [hbi', sdiff_insert, filter_erase]; exact card_erase_le
    have hValid' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, fun v hv => (hrem'_le v).trans (hN.2.2.2.2 v hv)⟩
      · intro c'; dsimp only [N']; split_ifs
        · exact insert_subset_iff.mpr ⟨(mem_sdiff.mp he_rem).1, hN.1 c⟩
        · exact hN.1 c'
      · intro c' e₁ he₁ e₂ he₂ hne
        dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
        · rw [mem_insert] at he₁ he₂
          rcases he₁ with rfl | h1 <;> rcases he₂ with rfl | h2
          · exact (hne rfl).elim
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [mem_insert, mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact huN e₂ h2 hz2
            · exact hwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            simp only [mem_insert, mem_singleton] at hz2
            rcases hz2 with rfl | rfl
            · exact huN e₁ h1 hz1
            · exact hwN e₁ h1 hz1
          · exact hN.2.1 c e₁ h1 e₂ h2 hne
        · exact hN.2.1 c' e₁ he₁ e₂ he₂ hne
      · intro c' e he
        dsimp only [N'] at he; split_ifs at he with hcc
        · subst hcc; rw [mem_insert] at he
          rcases he with rfl | h1
          · rw [Finset.disjoint_right]; intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · exact hN.2.2.1 c' e h1
        · exact hN.2.2.1 c' e he
      · intro c₁ c₂ hne
        dsimp only [N']
        by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hm => (mem_sdiff.mp he_rem).2 (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩),
            hN.2.2.2.1 c c₂ (h1 ▸ hne)⟩
        · rw [if_neg h1, if_pos h2, Finset.disjoint_insert_right]
          exact ⟨fun hm => (mem_sdiff.mp he_rem).2 (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩),
            hN.2.2.2.1 c₁ c (h2 ▸ hne)⟩
        · rw [if_neg h1, if_neg h2]; exact hN.2.2.2.1 c₁ c₂ hne
    have hΦ_le : Φ N' ≤ Φ N := sum_le_sum fun v _ => Nat.sub_le_sub_right (hrem'_le v) 4
    have hbi_gt : (Finset.univ.biUnion N).card + 1 = (Finset.univ.biUnion N').card := by
      rw [hbi', card_insert_of_notMem (mem_sdiff.mp he_rem).2]
    have hle78 := hbi_le78 N' hValid'
    have hkm := hmin N' hValid'
    dsimp only [key] at hkm
    omega
  -- Maximality inequality for every leftover edge {u, w} ∈ L2 \ ⋃ N
  have hmax_ineq : ∀ (u w : Fin 13), u ≠ w → ({u, w} : Block13) ∈ L2 \ Finset.univ.biUnion N →
      rem N u + rem N w + 2 * (d4 u + d4 w) ≤ 15 := by
    intro u w huw he
    let S1 := Finset.univ.filter fun c : Fin 9 => u ∈ B c
    let S2 := Finset.univ.filter fun c : Fin 9 => w ∈ B c
    let S3 := Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, u ∈ e
    let S4 := Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, w ∈ e
    have hunion : Finset.univ ⊆ (S1 ∪ S2) ∪ (S3 ∪ S4) := by
      intro c _
      have h := hno_add u w huw he c
      simp only [S1, S2, S3, S4, mem_union, mem_filter, mem_univ, true_and]
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h9 : 9 ≤ S1.card + S2.card + S3.card + S4.card := by
      have hc := card_le_card hunion
      rw [card_univ, Fintype.card_fin] at hc
      have h1 := card_union_le (S1 ∪ S2) (S3 ∪ S4)
      have h2 := card_union_le S1 S2
      have h3 := card_union_le S3 S4
      omega
    have hS1 : S1.card = d4 u := hd4_fin9 u
    have hS2 : S2.card = d4 w := hd4_fin9 w
    have hmu := hmdeg_eq u
    have hmw := hmdeg_eq w
    have hd2u := hd2_d4 u
    have hd2w := hd2_d4 w
    have hS3 : S3.card = mdeg u := rfl
    have hS4 : S4.card = mdeg w := rfl
    omega
  -- Claim 1: Φ N = 0, i.e., ∀ v, rem N v ≤ 4
  have hrem_le4 : ∀ v : Fin 13, rem N v ≤ 4 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu5⟩ := hnot
    have hu_notW1 : u ∉ W1 := fun h => by have := hN.2.2.2.2 u h; omega
    have hu_d4_le2 : d4 u ≤ 2 := by
      have := hd2_d4 u
      have hle : rem N u ≤ d2 u := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    have hu_d4 : d4 u = 2 := by
      have h1 := hd4_pos u
      have hne1 : d4 u ≠ 1 := fun h => hu_notW1 (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
    have hu_d2 : d2 u = 6 := by have := hd2_d4 u; omega
    -- Every leftover neighbor w of u satisfies rem N w + 2 * d4 w ≤ 6, hence d4 w ≤ 2
    let nbrU := (Finset.univ.erase u).filter fun w => ({u, w} : Block13) ∈ L2 \ Finset.univ.biUnion N
    have hnbrU_card : nbrU.card = rem N u := by
      refine card_bij (fun w _ => ({u, w} : Block13)) ?_ ?_ ?_
      · intro w hw; exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hne1 : w₁ ≠ u := (mem_erase.mp (mem_filter.mp hw₁).1).1
        have hm : w₁ ∈ ({u, w₂} : Block13) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h | h
        · exact (hne1 h).elim
        · exact h
      · intro e he
        obtain ⟨heR, hue⟩ := mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL2_2 e (mem_sdiff.mp heR).1)
        simp only [mem_insert, mem_singleton] at hue
        rcases hue with rfl | rfl
        · exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, mem_univ _⟩, heR⟩, rfl⟩
        · exact ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hab, mem_univ _⟩,
            by rw [Finset.pair_comm]; exact heR⟩, by rw [Finset.pair_comm]⟩
    have hnbrU_sub : nbrU ⊆ (W1 ∪ W2).erase u := by
      intro w hw
      have hwu : w ≠ u := (mem_erase.mp (mem_filter.mp hw).1).1
      have he := (mem_filter.mp hw).2
      have hineq := hmax_ineq u w hwu.symm he
      have hremw_pos : 1 ≤ rem N w :=
        card_pos.mpr ⟨{u, w}, mem_filter.mpr ⟨he, by simp⟩⟩
      have hd4w_le2 : d4 w ≤ 2 := by omega
      have hd4w_pos := hd4_pos w
      refine mem_erase.mpr ⟨hwu, mem_union.mpr ?_⟩
      by_cases h1 : d4 w = 1
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hW12_ge6 : 6 ≤ (W1 ∪ W2).card := by
      have huW2 : u ∈ W1 ∪ W2 := mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hu_d4⟩)
      have hle := card_le_card hnbrU_sub
      rw [card_erase_of_mem huW2, hnbrU_card] at hle
      omega
    have hW1W2_disj : Disjoint W1 W2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
    have hW1_eq0 : W1.card = 0 := by
      rw [card_union_of_disjoint hW1W2_disj] at hW12_ge6; omega
    have hW2_eq6 : W2.card = 6 := by
      rw [card_union_of_disjoint hW1W2_disj] at hW12_ge6; omega
    have hW1_empty : W1 = ∅ := card_eq_zero.mp hW1_eq0
    have hnbrU_eq : nbrU = W2.erase u := by
      have hsub : nbrU ⊆ W2.erase u := by simpa [hW1_empty] using hnbrU_sub
      refine eq_of_subset_of_card_le hsub ?_
      have huW2 : u ∈ W2 := mem_filter.mpr ⟨mem_univ u, hu_d4⟩
      rw [card_erase_of_mem huW2, hW2_eq6, hnbrU_card]
      omega
    -- Every vertex z ≠ u has rem N z ≤ 3!
    have hrem_other_le3 : ∀ z : Fin 13, z ≠ u → rem N z ≤ 3 := by
      intro z hzu
      by_cases hzW2 : z ∈ W2
      · have hzn : z ∈ nbrU := hnbrU_eq ▸ mem_erase.mpr ⟨hzu, hzW2⟩
        have hineq := hmax_ineq u z hzu.symm (mem_filter.mp hzn).2
        have hz2 : d4 z = 2 := (mem_filter.mp hzW2).2
        omega
      · have hz_ge3 : 3 ≤ d4 z := by
          have h1 := hd4_pos z
          have hne1 : d4 z ≠ 1 := fun h => notMem_empty z (hW1_empty ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
          have hne2 : d4 z ≠ 2 := fun h => hzW2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          omega
        have hd2z : d2 z ≤ 3 := by have := hd2_d4 z; omega
        exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans hd2z
    -- Pick a leftover neighbor w₁ of u and find a color c free at u where w₁ is matched to some z
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by rw [hnbrU_card]; omega : 0 < nbrU.card)
    have hw₁u : w₁ ≠ u := (mem_erase.mp (mem_filter.mp hw₁).1).1
    have he_uw₁ : ({u, w₁} : Block13) ∈ L2 \ Finset.univ.biUnion N := (mem_filter.mp hw₁).2
    have hw₁_W2 : w₁ ∈ W2 := mem_of_mem_erase (hnbrU_eq ▸ hw₁)
    have hw₁_d4 : d4 w₁ = 2 := (mem_filter.mp hw₁_W2).2
    -- Count colors blocked by u or w₁ ∈ B c: at most d4 u + mdeg u + d4 w₁ ≤ 2 + 1 + 2 = 5 < 9
    let BadC := (Finset.univ.filter fun c : Fin 9 => u ∈ B c) ∪
      (Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, u ∈ e) ∪
      (Finset.univ.filter fun c : Fin 9 => w₁ ∈ B c)
    have hBadC_le5 : BadC.card ≤ 5 := by
      have h1 := card_union_le
        ((Finset.univ.filter fun c : Fin 9 => u ∈ B c) ∪
          (Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, u ∈ e))
        (Finset.univ.filter fun c : Fin 9 => w₁ ∈ B c)
      have h2 := card_union_le
        (Finset.univ.filter fun c : Fin 9 => u ∈ B c)
        (Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, u ∈ e)
      have hmu := hmdeg_eq u
      rw [hd4_fin9 w₁] at h1
      rw [hd4_fin9 u] at h2
      have hS3_eq : (Finset.univ.filter fun c : Fin 9 => ∃ e ∈ N c, u ∈ e).card = mdeg u := rfl
      rw [hS3_eq] at h2
      have hmu_le1 : mdeg u ≤ 1 := by omega
      dsimp only [BadC]; omega
    have hfree_ne : (Finset.univ \ BadC).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨c₀, hc₀⟩ := hfree_ne
    have hc₀_notBad : c₀ ∉ BadC := (mem_sdiff.mp hc₀).2
    have hu_notB : u ∉ B c₀ := fun h =>
      hc₀_notBad (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have hu_notN : ¬ ∃ e ∈ N c₀, u ∈ e := fun h =>
      hc₀_notBad (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
    have hw₁_notB : w₁ ∉ B c₀ := fun h =>
      hc₀_notBad (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hw₁_N : ∃ e ∈ N c₀, w₁ ∈ e := by
      have h := hno_add u w₁ hw₁u.symm he_uw₁ c₀
      rcases h with h | h | h | h
      · exact (hu_notB h).elim
      · exact (hw₁_notB h).elim
      · exact (hu_notN h).elim
      · exact h
    obtain ⟨e₀, he₀N, hw₁e₀⟩ := hw₁_N
    obtain ⟨a, b, hab, he₀_eq⟩ := card_eq_two.mp (hL2_2 e₀ (hN.1 c₀ he₀N))
    -- Extract the other endpoint z of e₀
    have hz_ex : ∃ z : Fin 13, z ≠ w₁ ∧ e₀ = {w₁, z} := by
      have hmem : w₁ ∈ ({a, b} : Block13) := he₀_eq ▸ hw₁e₀
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨b, hab.symm, he₀_eq⟩
      · exact ⟨a, hab, by rw [he₀_eq, Finset.pair_comm]⟩
    obtain ⟨z, hzw₁, he₀_w₁z⟩ := hz_ex
    have hzu : z ≠ u := fun h => hu_notN ⟨e₀, he₀N, by rw [he₀_w₁z, h]; simp⟩
    -- Swap e₀ -> {u, w₁} in N c₀!
    let N' : Fin 9 → Finset Block13 := fun c =>
      if c = c₀ then insert {u, w₁} ((N c₀).erase e₀) else N c
    have he₀_not_other : ∀ c, c ≠ c₀ → e₀ ∉ N c := fun c hne hm =>
      Finset.disjoint_left.mp (hN.2.2.2.1 c₀ c hne.symm) he₀N hm
    have hbi' : Finset.univ.biUnion N' =
        insert {u, w₁} ((Finset.univ.biUnion N).erase e₀) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase, N']
      constructor
      · rintro ⟨c, hc⟩
        by_cases hcc : c = c₀
        · rw [if_pos hcc, mem_insert, mem_erase] at hc
          rcases hc with rfl | ⟨hne, hN'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, c₀, hN'⟩
        · rw [if_neg hcc] at hc
          exact Or.inr ⟨fun heq => he₀_not_other c hcc (heq ▸ hc), c, hc⟩
      · rintro (rfl | ⟨hne, c, hc⟩)
        · exact ⟨c₀, by simp⟩
        · by_cases hcc : c = c₀
          · subst hcc; exact ⟨c, by simp [hne, hc]⟩
          · exact ⟨c, by rw [if_neg hcc]; exact hc⟩
    have hL2_sdiff' : L2 \ Finset.univ.biUnion N' =
        insert e₀ ((L2 \ Finset.univ.biUnion N).erase {u, w₁}) := by
      rw [hbi']
      ext e; simp only [mem_sdiff, mem_insert, mem_erase]
      have he₀L2 : e₀ ∈ L2 := hN.1 c₀ he₀N
      have he₀U : e₀ ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c₀, mem_univ _, he₀N⟩
      have he_neq : e₀ ≠ {u, w₁} := fun h => (mem_sdiff.mp he_uw₁).2 (h ▸ he₀U)
      constructor
      · rintro ⟨heL2, hnot⟩
        by_cases h1 : e = e₀
        · exact Or.inl h1
        · right; refine ⟨fun h => hnot (Or.inl h), heL2, fun hU => hnot (Or.inr ⟨h1, hU⟩)⟩
      · rintro (rfl | ⟨hne, heL2, hnotU⟩)
        · exact ⟨he₀L2, fun h => by rcases h with h1 | ⟨h2, _⟩; exact he_neq h1; exact h2 rfl⟩
        · exact ⟨heL2, fun h => by rcases h with h1 | ⟨_, hU⟩; exact hne h1; exact hnotU hU⟩
    -- Compute rem N' v for every v!
    have hrem'_u : rem N' u = rem N u - 1 := by
      change ((L2 \ Finset.univ.biUnion N').filter fun e => u ∈ e).card = rem N u - 1
      rw [hL2_sdiff', filter_insert]
      have hu_not_e₀ : u ∉ e₀ := fun hm => hu_notN ⟨e₀, he₀N, hm⟩
      rw [if_neg hu_not_e₀, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨he_uw₁, by simp⟩)]
    have hrem'_w₁ : rem N' w₁ = rem N w₁ := by
      change ((L2 \ Finset.univ.biUnion N').filter fun e => w₁ ∈ e).card = rem N w₁
      rw [hL2_sdiff', filter_insert, if_pos hw₁e₀, filter_erase]
      have hnot_in : e₀ ∉ ((L2 \ Finset.univ.biUnion N).filter fun e => w₁ ∈ e).erase {u, w₁} := by
        intro hm
        exact (mem_sdiff.mp (mem_filter.mp (mem_erase.mp hm).2).1).2
          (mem_biUnion.mpr ⟨c₀, mem_univ _, he₀N⟩)
      rw [card_insert_of_notMem hnot_in,
        card_erase_of_mem (mem_filter.mpr ⟨he_uw₁, by simp⟩)]
      have hpos : 1 ≤ rem N w₁ := card_pos.mpr ⟨{u, w₁}, mem_filter.mpr ⟨he_uw₁, by simp⟩⟩
      dsimp only [rem] at *; omega
    have hrem'_z : rem N' z = rem N z + 1 := by
      change ((L2 \ Finset.univ.biUnion N').filter fun e => z ∈ e).card = rem N z + 1
      rw [hL2_sdiff', filter_insert]
      have hze₀ : z ∈ e₀ := by rw [he₀_w₁z]; simp
      have hz_not_uw₁ : z ∉ ({u, w₁} : Block13) := by
        simp only [mem_insert, mem_singleton]; push Not; exact ⟨hzu, hzw₁⟩
      have hnm : ({u, w₁} : Block13) ∉ (L2 \ Finset.univ.biUnion N).filter (fun e => z ∈ e) :=
        fun hm => hz_not_uw₁ (mem_filter.mp hm).2
      rw [if_pos hze₀, filter_erase, erase_eq_of_notMem hnm]
      have hnot_in : e₀ ∉ (L2 \ Finset.univ.biUnion N).filter (fun e => z ∈ e) := by
        intro hm
        exact (mem_sdiff.mp (mem_filter.mp hm).1).2 (mem_biUnion.mpr ⟨c₀, mem_univ _, he₀N⟩)
      rw [card_insert_of_notMem hnot_in]
    have hrem'_other : ∀ v : Fin 13, v ≠ u → v ≠ w₁ → v ≠ z → rem N' v = rem N v := by
      intro v hvu hvw₁ hvz
      change ((L2 \ Finset.univ.biUnion N').filter fun e => v ∈ e).card = rem N v
      rw [hL2_sdiff', filter_insert]
      have hv_not_e₀ : v ∉ e₀ := by
        rw [he₀_w₁z]; simp only [mem_insert, mem_singleton]; push Not; exact ⟨hvw₁, hvz⟩
      have hv_not_uw₁ : v ∉ ({u, w₁} : Block13) := by
        simp only [mem_insert, mem_singleton]; push Not; exact ⟨hvu, hvw₁⟩
      have hnm : ({u, w₁} : Block13) ∉ (L2 \ Finset.univ.biUnion N).filter (fun e => v ∈ e) :=
        fun hm => hv_not_uw₁ (mem_filter.mp hm).2
      rw [if_neg hv_not_e₀, filter_erase, erase_eq_of_notMem hnm]
    have hValid' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, fun v hv => (notMem_empty v (hW1_empty ▸ hv)).elim⟩
      · intro c; dsimp only [N']; split_ifs
        · exact insert_subset_iff.mpr ⟨(mem_sdiff.mp he_uw₁).1, (erase_subset _ _).trans (hN.1 c₀)⟩
        · exact hN.1 c
      · intro c e₁ he₁ e₂ he₂ hne
        dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
        · rw [mem_insert] at he₁ he₂
          rcases he₁ with rfl | h1 <;> rcases he₂ with rfl | h2
          · exact (hne rfl).elim
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl
            · exact hu_notN ⟨e₂, (mem_erase.mp h2).2, hx2⟩
            · exact Finset.disjoint_left.mp
                (hN.2.1 c₀ e₀ he₀N e₂ (mem_erase.mp h2).2 (mem_erase.mp h2).1.symm) hw₁e₀ hx2
          · rw [Finset.disjoint_right]; intro x hx2 hx1
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hu_notN ⟨e₁, (mem_erase.mp h1).2, hx1⟩
            · exact Finset.disjoint_left.mp
                (hN.2.1 c₀ e₀ he₀N e₁ (mem_erase.mp h1).2 (mem_erase.mp h1).1.symm) hw₁e₀ hx1
          · exact hN.2.1 c₀ e₁ (mem_erase.mp h1).2 e₂ (mem_erase.mp h2).2 hne
        · exact hN.2.1 c e₁ he₁ e₂ he₂ hne
      · intro c e he
        dsimp only [N'] at he; split_ifs at he with hcc
        · subst hcc; rw [mem_insert] at he
          rcases he with rfl | h1
          · rw [Finset.disjoint_right]; intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · exact hN.2.2.1 c e (mem_erase.mp h1).2
        · exact hN.2.2.1 c e he
      · intro c₁ c₂ hne
        dsimp only [N']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hm => (mem_sdiff.mp he_uw₁).2 (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩),
            Disjoint.mono_left (erase_subset _ _) (hN.2.2.2.1 c₀ c₂ (h1 ▸ hne))⟩
        · rw [if_neg h1, if_pos h2, Finset.disjoint_insert_right]
          exact ⟨fun hm => (mem_sdiff.mp he_uw₁).2 (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩),
            Disjoint.mono_right (erase_subset _ _) (hN.2.2.2.1 c₁ c₀ (h2 ▸ hne))⟩
        · rw [if_neg h1, if_neg h2]; exact hN.2.2.2.1 c₁ c₂ hne
    -- Φ(N') < Φ(N)!
    have hΦ_lt : Φ N' < Φ N := by
      have hterm_le : ∀ v : Fin 13, rem N' v - 4 ≤ rem N v - 4 := by
        intro v
        by_cases h1 : v = u
        · subst h1; rw [hrem'_u]; omega
        · by_cases h2 : v = w₁
          · subst h2; rw [hrem'_w₁]
          · by_cases h3 : v = z
            · rw [h3, hrem'_z]; have := hrem_other_le3 z hzu; omega
            · rw [hrem'_other v h1 h2 h3]
      have hstrict : rem N' u - 4 < rem N u - 4 := by rw [hrem'_u]; omega
      change (∑ v : Fin 13, (rem N' v - 4)) < ∑ v : Fin 13, (rem N v - 4)
      rw [← Finset.add_sum_erase _ _ (mem_univ u), ← Finset.add_sum_erase _ _ (mem_univ u)]
      have hrest := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase u) => hterm_le v
      omega
    have hkm := hmin N' hValid'
    have hle78 := hbi_le78 N hN
    have hle78' := hbi_le78 N' hValid'
    dsimp only [key] at hkm
    omega
  -- Claim 2: Tight set T = {v | rem N v = 4} is acyclic!
  have hfilt_eq : ∀ v : Fin 13,
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N =
        (L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e := by
    intro v; ext e; simp only [L2, mem_sdiff, mem_filter]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩,
      fun ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
  refine contradict_hMcore_of_L2 hMcore 9 e9 N ?_ hN.2.1 ?_ ?_ ?_
  · intro A₁ A₂ hne _ heq; exact hne (e9.injective heq)
  · intro A e he
    have hBeq : B (e9 A) = A.1 := by simp [B]
    rw [← hBeq]; exact hN.2.2.1 (e9 A) e he
  · intro v; rw [hfilt_eq v]; have := hrem_le4 v; dsimp only [rem] at this; omega
  · intro Bsub hBsub hBne
    -- Every v ∈ Bsub has rem N v = 4, hence d4 v ≤ 2 (so Bsub ⊆ W1 ∪ W2)
    have hB_rem4 : ∀ v ∈ Bsub, rem N v = 4 := by
      intro v hv
      have h13 := (mem_filter.mp (hBsub hv)).2
      rw [hfilt_eq v] at h13
      dsimp only [rem]; omega
    have hB_sub_W12 : Bsub ⊆ W1 ∪ W2 := by
      intro v hv
      have h4 := hB_rem4 v hv
      have hd2v : 4 ≤ d2 v := h4 ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      have hd4v : d4 v ≤ 2 := by have := hd2_d4 v; omega
      have hpos := hd4_pos v
      rw [mem_union]
      by_cases h1 : d4 v = 1
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    -- Every leftover edge inside Bsub hits W1!
    have hedge_hits_W1 : ∀ e ∈ L2 \ Finset.univ.biUnion N, e ⊆ Bsub →
        ∃ w ∈ W1, w ∈ e := by
      intro e he heB
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL2_2 e (mem_sdiff.mp he).1)
      have ha4 := hB_rem4 a (heB (by simp))
      have hb4 := hB_rem4 b (heB (by simp))
      have hineq := hmax_ineq a b hab he
      have hsum3 : d4 a + d4 b ≤ 3 := by omega
      have hpa := hd4_pos a; have hpb := hd4_pos b
      by_cases ha1 : d4 a = 1
      · exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha1⟩, by simp⟩
      · exact ⟨b, mem_filter.mpr ⟨mem_univ _, by omega⟩, by simp⟩
    have hEq_E : (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N = L2 \ Finset.univ.biUnion N := rfl
    rw [hEq_E]
    by_cases hW0 : W1.card = 0
    · -- No edges inside Bsub at all!
      have hW1e : W1 = ∅ := card_eq_zero.mp hW0
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, ?_⟩
      have hempty : ((L2 \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ Bsub) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨heR, _, heB⟩ := mem_filter.mp he
        obtain ⟨w, hwW1, _⟩ := hedge_hits_W1 e heR heB
        exact notMem_empty w (hW1e ▸ hwW1)
      rw [hempty, card_empty]; omega
    · by_cases hW1 : W1.card = 1
      · -- Every edge inside Bsub hits the unique vertex w₀ ∈ W1 (star!)
        obtain ⟨w₀, hw₀_eq⟩ := card_eq_one.mp hW1
        have hno_in : ∀ e ∈ L2 \ Finset.univ.biUnion N, ¬ e ⊆ Bsub.erase w₀ := by
          intro e he hsub
          obtain ⟨w, hwW1, hwe⟩ := hedge_hits_W1 e he (hsub.trans (erase_subset _ _))
          have hww₀ : w = w₀ := mem_singleton.mp (hw₀_eq ▸ hwW1)
          exact (mem_erase.mp (hsub (hww₀ ▸ hwe))).1 rfl
        have hBsub_ins : Bsub ⊆ insert w₀ (Bsub.erase w₀) := fun z hz => by
          by_cases h : z = w₀
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h, hz⟩))
        exact star_acyclic (L2 \ Finset.univ.biUnion N) (fun e he => hL2_2 e (mem_sdiff.mp he).1)
          (Bsub.erase w₀) hno_in w₀ Bsub hBsub_ins Bsub Subset.rfl hBne
      · -- |W1| = 2: either |K4| = 1 (so |W2| = 0 and |Bsub| ≤ 2), or |K4| = 2 (|W2| = 1, star!)
        have hW1_2 : W1.card = 2 := by omega
        have hK4_12 : K4.card = 1 ∨ K4.card = 2 := by
          by_cases h3 : K4.card = 3
          · have := hK4_3_W1 h3; rw [this, card_empty] at hW1_2; omega
          · omega
        rcases hK4_12 with hK1 | hK2
        · -- |W2| = 0, so Bsub ⊆ W1, |Bsub| ≤ 2: every vertex has ≤ 1 edge inside Bsub!
          have hW2_0 : W2 = ∅ := card_eq_zero.mp (by omega)
          have hBsub_W1 : Bsub ⊆ W1 := by simpa [hW2_0] using hB_sub_W12
          have hBcard_le2 : Bsub.card ≤ 2 := (card_le_card hBsub_W1).trans (by omega)
          obtain ⟨x, hxB⟩ := hBne
          refine ⟨x, hxB, ?_⟩
          have hsub : ((L2 \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ Bsub) ⊆ {Bsub} := by
            intro e he
            obtain ⟨heR, _, heB⟩ := mem_filter.mp he
            have h2 := hL2_2 e (mem_sdiff.mp heR).1
            exact mem_singleton.mpr (eq_of_subset_of_card_le heB (by omega))
          exact (card_le_card hsub).trans (by simp)
        · -- |K4| = 2, |W2| = 1 (say W2 = {y}), and W1 has no L2-edge inside it: star centered at y!
          have hW2_1 : W2.card = 1 := by omega
          obtain ⟨y, hy_eq⟩ := card_eq_one.mp hW2_1
          have hno_in_W1 : ∀ e ∈ L2 \ Finset.univ.biUnion N, ¬ e ⊆ W1 := by
            intro e he hsub
            obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (hL2_2 e (mem_sdiff.mp he).1)
            exact hW1_2_nonadj hW1_2 hK2 a (hsub (by simp)) b (hsub (by simp)) (mem_sdiff.mp he).1
          have hB_star : Bsub ⊆ insert y W1 := by
            intro z hz
            have hm := hB_sub_W12 hz
            rw [mem_union, hy_eq, mem_singleton] at hm
            rw [mem_insert]; exact hm.symm
          exact star_acyclic (L2 \ Finset.univ.biUnion N) (fun e he => hL2_2 e (mem_sdiff.mp he).1)
            W1 hno_in_W1 y (insert y W1) Subset.rfl Bsub hB_star hBne

end E19H42H4

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 3`, `8 ≤ |L_3| ≤ 13`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 3 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 4`, `6 ≤ |L_3| ≤ 13`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 4 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `n_4 ∈ {5, 6}`, `6 ≤ |L_3| ≤ 13`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  5 ≤ (L.filter fun b => b.card = 4).card →
  (L.filter fun b => b.card = 4).card ≤ 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `n_4 ∈ {7, 8}`, `7 ≤ |L_3| ≤ 12`, no `3x4` disjoint, `12 ≤ |W|`, `hMcore`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  7 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  7 ≤ (L.filter fun b => b.card = 4).card →
  (L.filter fun b => b.card = 4).card ≤ 8 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge5 hle13 hLlo hLhi hW12 hb4 hn4_ge3 hno34
  have h78 := E19H42H4.count_4_3_eq_78 L hsize hlin hcov hb4
  set L4 := L.filter fun b => b.card = 4
  change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
  have hL4_sub : L4 ⊆ L3 := fun b hb => by
    obtain ⟨hbL, h4⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨hbL, by omega⟩
  have hL4_le_L3 : L4.card ≤ L3.card := card_le_card hL4_sub
  have hn4_le9 : L4.card ≤ 9 := by omega
  by_cases hL3_5 : L3.card = 5
  · exact (E19H42H4.close_L3_eq_5 L hsize hlin hcov hMcore hL3_5 hLhi hW12 hb4).elim
  · by_cases hn4_9 : L4.card = 9
    · exact (E19H42H4.close_n4_eq_9 L hsize hlin hcov hMcore hLlo hb4 hn4_9).elim
    · by_cases hn4_3 : L4.card = 3
      · exact h1 L hsize hlin hcov hMcore (by change 8 ≤ L3.card; omega) hle13
          hLlo hLhi hW12 hb4 hn4_3 hno34
      · by_cases hn4_4 : L4.card = 4
        · exact h2 L hsize hlin hcov hMcore (by change 6 ≤ L3.card; omega) hle13
            hLlo hLhi hW12 hb4 hn4_4 hno34
        · by_cases hn4_56 : L4.card ≤ 6
          · exact h3 L hsize hlin hcov hMcore (by change 6 ≤ L3.card; omega) hle13
              hLlo hLhi hW12 hb4 (by change 5 ≤ L4.card; omega) hn4_56 hno34
          · exact h4 L hsize hlin hcov hMcore (by change 7 ≤ L3.card; omega)
              (by change L3.card ≤ 12; omega) hLlo hLhi hW12 hb4
              (by change 7 ≤ L4.card; omega) (by change L4.card ≤ 8; omega) hno34

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1

end
