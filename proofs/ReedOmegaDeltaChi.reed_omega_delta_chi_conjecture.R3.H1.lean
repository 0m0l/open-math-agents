import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3
import Mathlib

/-!
# ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R3.H1: Near-Brooks range `Δ ≤ ω + 2`

Proves `2 * G.chromaticNumber ≤ ω + Δ + 2` for every finite graph `G` with `Δ ≤ ω + 2`:

1. **Greedy range (`Δ ≤ ω`):** Every finite graph is `(Δ + 1)`-colorable, giving
   `2 * χ(G) ≤ 2 * (Δ + 1) = 2 * Δ + 2 ≤ ω + Δ + 2`.
2. **Strict Brooks range (`ω < Δ ≤ ω + 2`):**
   - `ω < Δ` implies `Δ ≥ 3` (if `Δ ∈ {1, 2}` then `G` has an edge, so `ω ≥ 2 ≥ Δ`), and `G`
     contains no `(Δ + 1)`-clique (so no connected component is `K_{Δ+1}`).
   - By **Brooks' theorem** (via Lovász's 1975 cherry-deletion + reverse-BFS greedy coloring proof),
     every connected component is `Δ`-colorable, hence `G.Colorable Δ`, giving
     `2 * χ(G) ≤ 2 * Δ ≤ ω + Δ + 2`.
-/

namespace OMA.Proof_ReedOmegaDeltaChi_R3_H1

open SimpleGraph

/-- Greedy coloring: every finite graph with all degrees `≤ k` is `(k + 1)`-colorable. -/
private lemma colorable_succ_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hdeg : ∀ v : V, G.degree v ≤ k) :
    G.Colorable (k + 1) := by
  classical
  suffices h : ∀ (S : Finset V),
      ∃ col : {v : V // v ∈ S} → Fin (k + 1),
        ∀ u v : {v : V // v ∈ S}, G.Adj u.1 v.1 → col u ≠ col v by
    obtain ⟨col, hcol⟩ := h Finset.univ
    exact ⟨SimpleGraph.Coloring.mk (fun v => col ⟨v, Finset.mem_univ v⟩)
      (fun {u v} huv => hcol ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv)⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨fun u => absurd u.2 (Finset.notMem_empty _), fun u => absurd u.2 (Finset.notMem_empty _)⟩
  | @insert v S hv ih =>
    obtain ⟨col, hcol⟩ := ih
    let used : Finset (Fin (k + 1)) :=
      (S.attach.filter (fun u => G.Adj v u.1)).image col
    have hused_le : used.card ≤ k := by
      calc used.card
          ≤ (S.attach.filter (fun u => G.Adj v u.1)).card := Finset.card_image_le
        _ ≤ (G.neighborFinset v).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
            · intro u hu
              simp only [Finset.mem_coe, Finset.mem_filter] at hu
              exact Finset.mem_coe.mpr ((G.mem_neighborFinset v u.1).mpr hu.2)
            · intro u₁ _ u₂ _ h; exact Subtype.ext h
        _ = G.degree v := rfl
        _ ≤ k := hdeg v
    have hlt : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun u => if hu : u.1 = v then c else col ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩, ?_⟩
    intro u w huw
    by_cases huv : u.1 = v <;> by_cases hwv : w.1 = v
    · exfalso; rw [huv, hwv] at huw; exact huw.ne rfl
    · dsimp only; rw [dif_pos huv, dif_neg hwv]
      intro heq
      apply hcnot
      refine Finset.mem_image.mpr ⟨⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hwv⟩, ?_, heq.symm⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      rw [huv] at huw; exact huw
    · dsimp only; rw [dif_neg huv, dif_pos hwv]
      intro heq
      apply hcnot
      refine Finset.mem_image.mpr ⟨⟨u.1, (Finset.mem_insert.mp u.2).resolve_left huv⟩, ?_, heq⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      rw [hwv] at huw; exact huw.symm
    · dsimp only; rw [dif_neg huv, dif_neg hwv]
      exact hcol _ _ huw

/-- If every connected component of `G` is `k`-colorable, then `G` is `k`-colorable. -/
private lemma colorable_of_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable k) :
    G.Colorable k := by
  classical
  let f : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin k) := fun C => (h C).some
  refine ⟨SimpleGraph.Coloring.mk (fun v => f (G.connectedComponentMk v) ⟨v, rfl⟩) (fun {u v} huv => ?_)⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  have hadj : (G.induce (G.connectedComponentMk v).supp).Adj
      ⟨u, hcomp⟩ ⟨v, rfl⟩ := huv
  have hne := (f (G.connectedComponentMk v)).valid hadj
  have hEq : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
      (hu₁ : G.connectedComponentMk u = C₁) (hu₂ : G.connectedComponentMk u = C₂),
      f C₁ ⟨u, hu₁⟩ = f C₂ ⟨u, hu₂⟩ := by
    rintro _ _ rfl _ _; rfl
  rw [hEq hcomp rfl hcomp]
  exact hne

/-- Deleting a vertex maximizing distance from `z` in a connected induced subgraph preserves connectedness. -/
private lemma connected_erase_max_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (z : V) (hz : z ∈ U)
    (hconn : (G.induce (U : Set V)).Connected) (hcard : 2 ≤ U.card) :
    ∃ v ∈ U, v ≠ z ∧ (∃ w ∈ U, G.Adj v w) ∧
      (G.induce ((U.erase v : Finset V) : Set V)).Connected := by
  classical
  let H := G.induce (U : Set V)
  let z' : ↥(U : Set V) := ⟨z, hz⟩
  have hne : (U.erase z).Nonempty := by
    have : 0 < (U.erase z).card := by rw [Finset.card_erase_of_mem hz]; omega
    exact Finset.card_pos.mp this
  obtain ⟨v, hv_er, hv_max⟩ :=
    Finset.exists_max_image (U.erase z) (fun x => if hx : x ∈ U then H.dist ⟨x, hx⟩ z' else 0) hne
  have hvU : v ∈ U := Finset.mem_of_mem_erase hv_er
  have hvz : v ≠ z := Finset.ne_of_mem_erase hv_er
  have hv_dist_ge : ∀ x (hx : x ∈ U), H.dist ⟨x, hx⟩ z' ≤ H.dist ⟨v, hvU⟩ z' := by
    intro x hx
    by_cases hxz : x = z
    · subst hxz; simp [z']
    · have hx_er : x ∈ U.erase z := Finset.mem_erase.mpr ⟨hxz, hx⟩
      have h1 := hv_max x hx_er
      simpa [dif_pos hx, dif_pos hvU] using h1
  -- v has a neighbor in U (on a shortest walk to z)
  have hreach_vz : H.Reachable ⟨v, hvU⟩ z' := hconn ⟨v, hvU⟩ z'
  obtain ⟨p, hp⟩ := hreach_vz.exists_walk_length_eq_dist
  have hv_nbr : ∃ w ∈ U, G.Adj v w := by
    have haux : ∀ {a b : ↥(U : Set V)} (p' : H.Walk a b), a.1 = v → b.1 = z → ∃ w ∈ U, G.Adj v w := by
      intro a b p' ha hb
      cases p' with
      | nil => exact absurd (ha.symm.trans hb) hvz
      | @cons _ w _ hadj _ => exact ⟨w.1, w.2, ha ▸ hadj⟩
    exact haux p rfl rfl
  -- Every x ∈ U \ {v} reaches z inside U.erase v via a shortest walk in H
  have hconn' : (G.induce ((U.erase v : Finset V) : Set V)).Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨z, Finset.mem_erase.mpr ⟨hvz.symm, hz⟩⟩⟩
    suffices htoz : ∀ x : ↥((U.erase v : Finset V) : Set V),
        (G.induce ((U.erase v : Finset V) : Set V)).Reachable x ⟨z, Finset.mem_erase.mpr ⟨hvz.symm, hz⟩⟩ by
      exact (htoz a).trans (htoz b).symm
    intro x
    have hxU : x.1 ∈ U := Finset.mem_of_mem_erase x.2
    have hxv : x.1 ≠ v := Finset.ne_of_mem_erase x.2
    obtain ⟨q, hq⟩ := (hconn ⟨x.1, hxU⟩ z').exists_walk_length_eq_dist
    -- No vertex of q equals v!
    have hq_avoid : ∀ y ∈ q.support, y.1 ≠ v := by
      intro y hy heqv
      let hsub := q.takeUntil y hy
      let hdrop := q.dropUntil y hy
      have hlen : hsub.length + hdrop.length = H.dist ⟨x.1, hxU⟩ z' := by
        have hspec := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hy)
        rw [SimpleGraph.Walk.length_append] at hspec
        exact hspec.trans hq
      have hdist_y : H.dist y z' ≤ hdrop.length := SimpleGraph.dist_le hdrop
      have hy_eq : y = ⟨v, hvU⟩ := Subtype.ext heqv
      have hdist_v : H.dist ⟨v, hvU⟩ z' ≤ hdrop.length := by rw [← hy_eq]; exact hdist_y
      have hdist_le : H.dist ⟨x.1, hxU⟩ z' ≤ H.dist ⟨v, hvU⟩ z' := hv_dist_ge x.1 hxU
      have hsub_pos : 0 < hsub.length := by
        have haux : ∀ {a b : ↥(U : Set V)} (w : H.Walk a b), a.1 ≠ b.1 → 0 < w.length := by
          intro a b w hne
          cases w with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        exact haux hsub (by rw [heqv]; exact hxv)
      omega
    -- Lift q to G.induce (U.erase v)
    have hlift : ∀ {u₁ u₂ : ↥(U : Set V)} (w : H.Walk u₁ u₂) (hw : ∀ y ∈ w.support, y.1 ≠ v),
        (G.induce ((U.erase v : Finset V) : Set V)).Reachable
          ⟨u₁.1, Finset.mem_erase.mpr ⟨hw u₁ (SimpleGraph.Walk.start_mem_support w), u₁.2⟩⟩
          ⟨u₂.1, Finset.mem_erase.mpr ⟨hw u₂ (SimpleGraph.Walk.end_mem_support w), u₂.2⟩⟩ := by
      intro u₁ u₂ w hw
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ c₁ hadj w' ih =>
        have ha₁ : a₁.1 ≠ v := hw a₁ (by simp)
        have hb₁ : b₁.1 ≠ v := hw b₁ (by simp)
        have hw' : ∀ y ∈ w'.support, y.1 ≠ v := fun y hy => hw y (by simp [hy])
        have hstep : (G.induce ((U.erase v : Finset V) : Set V)).Adj
            ⟨a₁.1, Finset.mem_erase.mpr ⟨ha₁, a₁.2⟩⟩ ⟨b₁.1, Finset.mem_erase.mpr ⟨hb₁, b₁.2⟩⟩ := hadj
        exact hstep.reachable.trans (ih hw')
    exact hlift q hq_avoid
  exact ⟨v, hvU, hvz, hv_nbr, hconn'⟩

/-- Unified greedy extension lemma: if `G[U]` is connected, `z ∈ U`, every vertex has degree `≤ Δ`,
and we have a proper `Δ`-coloring on `Uᶜ` such that
`#(colors used on N(z) ∩ Uᶜ) + #(N(z) ∩ U) < Δ`, then the coloring extends to all of `G`. -/
private lemma extend_coloring_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) :
    ∀ (n : ℕ) (U : Finset V) (z : V), U.card = n → z ∈ U →
      (G.induce (U : Set V)).Connected →
      ∀ (col : {v : V // v ∉ U} → Fin Δ),
        (∀ u v : {v : V // v ∉ U}, G.Adj u.1 v.1 → col u ≠ col v) →
        (((Finset.univ.filter (fun u : {v : V // v ∉ U} => G.Adj z u.1)).image col).card +
          (U.filter (fun w => G.Adj z w)).card < Δ) →
        G.Colorable Δ := by
  classical
  intro n
  induction n with
  | zero =>
    intro U z hcard hz
    have : 0 < U.card := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  | succ m ih =>
    intro U z hcard hz hconn col hcol hbudget
    by_cases hm0 : m = 0
    · -- U = {z}: color z with an unused color in Fin Δ
      subst hm0
      have hUz : U = {z} := Finset.card_eq_one.mp hcard |>.elim fun a ha => by
        have hza : z = a := Finset.mem_singleton.mp (ha ▸ hz)
        rw [ha, hza]
      let used : Finset (Fin Δ) :=
        (Finset.univ.filter (fun u : {v : V // v ∉ U} => G.Adj z u.1)).image col
      have hused_lt : used.card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [used]; omega
      obtain ⟨cz, _, hcz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨SimpleGraph.Coloring.mk
        (fun v => if hv : v ∈ U then cz else col ⟨v, hv⟩) (fun {u w} huw => ?_)⟩
      by_cases huU : u ∈ U <;> by_cases hwU : w ∈ U
      · exfalso
        rw [hUz, Finset.mem_singleton] at huU hwU
        rw [huU, hwU] at huw
        exact huw.ne rfl
      · rw [dif_pos huU, dif_neg hwU]
        intro heq
        apply hcz_not
        refine Finset.mem_image.mpr ⟨⟨w, hwU⟩, ?_, heq.symm⟩
        have huz : u = z := Finset.mem_singleton.mp (hUz ▸ huU)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, huz ▸ huw⟩
      · rw [dif_neg huU, dif_pos hwU]
        intro heq
        apply hcz_not
        refine Finset.mem_image.mpr ⟨⟨u, huU⟩, ?_, heq⟩
        have hwz : w = z := Finset.mem_singleton.mp (hUz ▸ hwU)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hwz ▸ huw).symm⟩
      · rw [dif_neg huU, dif_neg hwU]
        exact hcol ⟨u, huU⟩ ⟨w, hwU⟩ huw
    · -- U.card ≥ 2: pick max-distance v ∈ U \ {z}, color v greedily, recurse on U.erase v
      have hcard2 : 2 ≤ U.card := by omega
      obtain ⟨v, hvU, hvz, ⟨w, hwU, hvw⟩, hconn'⟩ := connected_erase_max_dist G U z hz hconn hcard2
      let used_v : Finset (Fin Δ) :=
        (Finset.univ.filter (fun u : {x : V // x ∉ U} => G.Adj v u.1)).image col
      have hused_v_lt : used_v.card < Δ := by
        have hsub : (Finset.univ.filter (fun u : {x : V // x ∉ U} => G.Adj v u.1)).card < G.degree v := by
          have hinj : (Finset.univ.filter (fun u : {x : V // x ∉ U} => G.Adj v u.1)).card ≤
              ((G.neighborFinset v).erase w).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
            · intro u hu
              simp only [Finset.mem_coe, Finset.mem_filter] at hu
              refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset v u.1).mpr hu.2⟩)
              intro heq; exact u.2 (heq ▸ hwU)
            · intro u₁ _ u₂ _ h; exact Subtype.ext h
          have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
          have hcard_er : ((G.neighborFinset v).erase w).card + 1 = G.degree v := by
            rw [Finset.card_erase_add_one hw_mem]; rfl
          omega
        have h1 : used_v.card ≤ (Finset.univ.filter (fun u : {x : V // x ∉ U} => G.Adj v u.1)).card :=
          Finset.card_image_le
        have h2 := hdeg v
        omega
      have hlt_univ : used_v.card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hused_v_lt
      obtain ⟨cv, _, hcv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      let U' := U.erase v
      have hzU' : z ∈ U' := Finset.mem_erase.mpr ⟨hvz.symm, hz⟩
      have hU'card : U'.card = m := by rw [Finset.card_erase_of_mem hvU, hcard]; omega
      let col' : {x : V // x ∉ U'} → Fin Δ := fun x =>
        if hx : x.1 = v then cv else col ⟨x.1, fun hxU => x.2 (Finset.mem_erase.mpr ⟨hx, hxU⟩)⟩
      have hcol' : ∀ u₁ u₂ : {x : V // x ∉ U'}, G.Adj u₁.1 u₂.1 → col' u₁ ≠ col' u₂ := by
        intro u₁ u₂ hadj
        by_cases h1 : u₁.1 = v <;> by_cases h2 : u₂.1 = v
        · exfalso; rw [h1, h2] at hadj; exact hadj.ne rfl
        · dsimp [col']; rw [dif_pos h1, dif_neg h2]
          intro heq; apply hcv_not
          refine Finset.mem_image.mpr ⟨⟨u₂.1, fun hxU => u₂.2 (Finset.mem_erase.mpr ⟨h2, hxU⟩)⟩, ?_, heq.symm⟩
          rw [Finset.mem_filter]; rw [h1] at hadj; exact ⟨Finset.mem_univ _, hadj⟩
        · dsimp [col']; rw [dif_neg h1, dif_pos h2]
          intro heq; apply hcv_not
          refine Finset.mem_image.mpr ⟨⟨u₁.1, fun hxU => u₁.2 (Finset.mem_erase.mpr ⟨h1, hxU⟩)⟩, ?_, heq⟩
          rw [Finset.mem_filter]; rw [h2] at hadj; exact ⟨Finset.mem_univ _, hadj.symm⟩
        · dsimp [col']; rw [dif_neg h1, dif_neg h2]
          exact hcol _ _ hadj
      -- Show budget does not increase
      let C_old := (Finset.univ.filter (fun u : {x : V // x ∉ U} => G.Adj z u.1)).image col
      let C_new := (Finset.univ.filter (fun u : {x : V // x ∉ U'} => G.Adj z u.1)).image col'
      have hbudget_old : C_old.card + (U.filter (fun x => G.Adj z x)).card < Δ := hbudget
      have hbudget' : C_new.card + (U'.filter (fun x => G.Adj z x)).card < Δ := by
        by_cases hzv : G.Adj z v
        · have hC_sub : C_new ⊆ insert cv C_old := by
            intro c hc
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            by_cases huv : u.1 = v
            · dsimp [col']; rw [dif_pos huv]; exact Finset.mem_insert_self _ _
            · dsimp [col']; rw [dif_neg huv]
              refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨⟨u.1, fun hxU => u.2 (Finset.mem_erase.mpr ⟨huv, hxU⟩)⟩, ?_, rfl⟩)
              simp [hu]
          have hC_le : C_new.card ≤ C_old.card + 1 :=
            (Finset.card_le_card hC_sub).trans (Finset.card_insert_le _ _)
          have hU_drop : (U'.filter (fun x => G.Adj z x)).card + 1 = (U.filter (fun x => G.Adj z x)).card := by
            have heq : U'.filter (fun x => G.Adj z x) = (U.filter (fun x => G.Adj z x)).erase v := by
              ext x; simp only [U', Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq]
            exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hvU, hzv⟩)
          omega
        · have hC_sub : C_new ⊆ C_old := by
            intro c hc
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have huv : u.1 ≠ v := fun heq => hzv (heq ▸ hu)
            dsimp [col']; rw [dif_neg huv]
            refine Finset.mem_image.mpr
              ⟨⟨u.1, fun hxU => u.2 (Finset.mem_erase.mpr ⟨huv, hxU⟩)⟩, ?_, rfl⟩
            simp [hu]
          have hC_le : C_new.card ≤ C_old.card := Finset.card_le_card hC_sub
          have hU_le : (U'.filter (fun x => G.Adj z x)).card ≤ (U.filter (fun x => G.Adj z x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v U))
          omega
      exact ih U' z hU'card hzU' hconn' col' hcol' hbudget'

/-- Corollary 1: Connected graph with all degrees `≤ Δ` and some vertex of degree `< Δ` is `Δ`-colorable. -/
private lemma colorable_of_connected_exists_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ)
    (r : V) (hr : G.degree r < Δ) : G.Colorable Δ := by
  classical
  have hconnU : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨r, Finset.mem_univ r⟩⟩
    obtain ⟨w⟩ := hconn a.1 b.1
    have hlift : ∀ {x y : V}, G.Walk x y →
        (G.induce ((Finset.univ : Finset V) : Set V)).Reachable ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hx₁₂ _ ih =>
        exact (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj
          ⟨x₁, Finset.mem_univ x₁⟩ ⟨x₂, Finset.mem_univ x₂⟩ from hx₁₂).reachable.trans ih
    exact hlift w
  refine extend_coloring_connected G Δ hdeg (Finset.univ : Finset V).card Finset.univ r rfl
    (Finset.mem_univ r) hconnU (fun u => absurd (Finset.mem_univ u.1) u.2)
    (fun u => absurd (Finset.mem_univ u.1) u.2) ?_
  have h0 : ((Finset.univ.filter (fun u : {v : V // v ∉ (Finset.univ : Finset V)} => G.Adj r u.1)).image
      (fun u => absurd (Finset.mem_univ u.1) u.2 : _ → Fin Δ)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro u _; exact absurd (Finset.mem_univ u.1) u.2
  have h1 : ((Finset.univ : Finset V).filter (fun w => G.Adj r w)).card = G.degree r := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  omega

/-- Corollary 2 (Cherry lemma): If `¬ G.Adj x y`, `G.Adj x z`, `G.Adj y z`, `x ≠ y`,
and `G \ {x, y}` is connected, then `G` is `Δ`-colorable (for `Δ ≥ 1`, all degrees `≤ Δ`). -/
private lemma colorable_of_cherry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 0 < Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (x y z : V) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hconn : (G.induce (((Finset.univ.erase x).erase y : Finset V) : Set V)).Connected) :
    G.Colorable Δ := by
  classical
  let U : Finset V := (Finset.univ.erase x).erase y
  have hzx : z ≠ x := hxz.ne.symm
  have hzy : z ≠ y := hyz.ne.symm
  have hzU : z ∈ U := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
  let c0 : Fin Δ := ⟨0, hΔ⟩
  let col : {v : V // v ∉ U} → Fin Δ := fun _ => c0
  have hcol : ∀ u v : {v : V // v ∉ U}, G.Adj u.1 v.1 → col u ≠ col v := by
    intro u v huv
    exfalso
    have hu : u.1 = x ∨ u.1 = y := by
      have := u.2; simp [U] at this; tauto
    have hv : v.1 = x ∨ v.1 = y := by
      have := v.2; simp [U] at this; tauto
    rcases hu with hux | huy <;> rcases hv with hvx | hvy
    · rw [hux, hvx] at huv; exact huv.ne rfl
    · rw [hux, hvy] at huv; exact hnadj huv
    · rw [huy, hvx] at huv; exact hnadj huv.symm
    · rw [huy, hvy] at huv; exact huv.ne rfl
  refine extend_coloring_connected G Δ hdeg U.card U z rfl hzU hconn col hcol ?_
  have hC_le : ((Finset.univ.filter (fun u : {v : V // v ∉ U} => G.Adj z u.1)).image col).card ≤ 1 := by
    have hsub : (Finset.univ.filter (fun u : {v : V // v ∉ U} => G.Adj z u.1)).image col ⊆ {c0} := by
      intro c hc; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hc; exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  have hU_le : (U.filter (fun w => G.Adj z w)).card + 2 ≤ G.degree z := by
    have hsub : insert x (insert y (U.filter (fun w => G.Adj z w))) ⊆ G.neighborFinset z := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter] at hw
      rw [G.mem_neighborFinset]
      rcases hw with rfl | rfl | ⟨_, hadj⟩
      · exact hxz.symm
      · exact hyz.symm
      · exact hadj
    have hxnot : x ∉ insert y (U.filter (fun w => G.Adj z w)) := by
      simp [U, hxy]
    have hynot : y ∉ U.filter (fun w => G.Adj z w) := by
      simp [U]
    have hcard_ins : (insert x (insert y (U.filter (fun w => G.Adj z w)))).card =
        (U.filter (fun w => G.Adj z w)).card + 2 := by
      rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot]
    have hle := Finset.card_le_card hsub
    rw [hcard_ins, G.card_neighborFinset_eq_degree] at hle
    exact hle
  have hdegz := hdeg z
  omega

/-- Helper: if `A` is a clopen subset of `G[S \ {c}]` inside a connected induced subgraph `G[S]`,
then every vertex of `S \ A` reaches `c` inside `G[S \ A]`. -/
private lemma reachable_avoiding_cut_side {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A : Finset V) (c : V) (hc : c ∈ S)
    (hconn : (G.induce (S : Set V)).Connected)
    (hA_sub : A ⊆ S.erase c)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ S.erase c, b ∉ A → ¬ G.Adj a b) :
    ∀ u (hu : u ∈ S \ A), (G.induce ((S \ A : Finset V) : Set V)).Reachable
      ⟨u, hu⟩ ⟨c, Finset.mem_sdiff.mpr ⟨hc, fun h => (Finset.ne_of_mem_erase (hA_sub h)) rfl⟩⟩ := by
  classical
  have hcnotA : c ∉ A := fun h => (Finset.ne_of_mem_erase (hA_sub h)) rfl
  intro u hu
  have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
  have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
  obtain ⟨w⟩ := hconn ⟨u, huS⟩ ⟨c, hc⟩
  suffices hwalk : ∀ {a b : ↥(S : Set V)} (p : (G.induce (S : Set V)).Walk a b)
      (_ : b = ⟨c, hc⟩) (haA : a.1 ∉ A),
      (G.induce ((S \ A : Finset V) : Set V)).Reachable
        ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haA⟩⟩ ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcnotA⟩⟩ from
    hwalk w rfl huA
  intro a b p hb haA
  induction p with
  | nil =>
    subst hb; exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p' ih =>
    by_cases hxc : x.1 = c
    · have : (⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, haA⟩⟩ : ↥((S \ A : Finset V) : Set V)) =
          ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcnotA⟩⟩ := Subtype.ext hxc
      rw [this]
    · have hyA : y.1 ∉ A := by
        intro hyA'
        have hx_er : x.1 ∈ S.erase c := Finset.mem_erase.mpr ⟨hxc, x.2⟩
        exact hno_edge y.1 hyA' x.1 hx_er haA hxy.symm
      have hstep : (G.induce ((S \ A : Finset V) : Set V)).Adj
          ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, haA⟩⟩
          ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyA⟩⟩ := hxy
      exact hstep.reachable.trans (ih hb hyA)

/-- Helper: in a connected graph `G[S]`, if `A ⊆ S \ {c}` is nonempty with no edges to `(S \ {c}) \ A`,
then `c` has at least one neighbor in `A`. -/
private lemma exists_adj_in_cut_side {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S A : Finset V) (c : V) (hc : c ∈ S)
    (hconn : (G.induce (S : Set V)).Connected)
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ S.erase c)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ S.erase c, b ∉ A → ¬ G.Adj a b) :
    ∃ a ∈ A, G.Adj c a := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨w⟩ := hconn ⟨a₀, Finset.mem_of_mem_erase (hA_sub ha₀)⟩ ⟨c, hc⟩
  suffices hwalk : ∀ {x b : ↥(S : Set V)} (p : (G.induce (S : Set V)).Walk x b),
      b = ⟨c, hc⟩ → x.1 ∈ A → ∃ a ∈ A, G.Adj c a from hwalk w rfl ha₀
  intro x b p hb hxA
  induction p with
  | nil =>
    subst hb
    exact absurd hxA (fun h => (Finset.ne_of_mem_erase (hA_sub h)) rfl)
  | @cons x y z hxy p' ih =>
    by_cases hyA : y.1 ∈ A
    · exact ih hb hyA
    · by_cases hyc : y.1 = c
      · exact ⟨x.1, hxA, hyc ▸ hxy.symm⟩
      · exfalso
        exact hno_edge x.1 hxA y.1 (Finset.mem_erase.mpr ⟨hyc, y.2⟩) hyA hxy

/-- Brooks' theorem (connected, `Δ ≥ 3`, all degrees `≤ Δ`, no `(Δ + 1)`-clique ⇒ `Δ`-colorable). -/
private lemma brooks_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hno_clique : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ Δ) :
    G.Colorable Δ := by
  classical
  -- Case 1: Some vertex has degree < Δ
  by_cases hlt : ∃ r : V, G.degree r < Δ
  · obtain ⟨r, hr⟩ := hlt
    exact colorable_of_connected_exists_lt G Δ hconn hdeg r hr
  push Not at hlt
  have hreg : ∀ v : V, G.degree v = Δ := fun v => le_antisymm (hdeg v) (hlt v)
  -- Case 2: G has a cut-vertex c (i.e. G \ {c} is disconnected)
  by_cases hcut : ∃ c : V, ¬ (G.induce ((Finset.univ.erase c : Finset V) : Set V)).Connected
  · obtain ⟨c, hc_disc⟩ := hcut
    -- Color each component C of G \ {c} together with c: inside C ∪ {c}, c has degree < Δ!
    let H := G.induce ((Finset.univ.erase c : Finset V) : Set V)
    have hcomp_col : ∀ C : H.ConnectedComponent,
        ∃ f : {v : V // v = c ∨ ∃ hv : v ∈ Finset.univ.erase c, H.connectedComponentMk ⟨v, hv⟩ = C} → Fin Δ,
          f ⟨c, Or.inl rfl⟩ = ⟨0, by omega⟩ ∧
          ∀ u v, G.Adj u.1 v.1 → f u ≠ f v := by
      intro C
      let S_C : Finset V := Finset.univ.filter fun v =>
        v = c ∨ ∃ hv : v ∈ Finset.univ.erase c, H.connectedComponentMk ⟨v, hv⟩ = C
      let G_C := G.induce (S_C : Set V)
      have hcSC : c ∈ S_C := by simp [S_C]
      -- Find a vertex in another component C' ≠ C (since H is disconnected and nonempty!)
      have hH_ne : Nonempty ↥((Finset.univ.erase c : Finset V) : Set V) := by
        have hdegc : 0 < G.degree c := by rw [hreg c]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree c ▸ hdegc)
        have hcw := (G.mem_neighborFinset c w).mp hw
        exact ⟨⟨w, Finset.mem_erase.mpr ⟨hcw.ne.symm, Finset.mem_univ w⟩⟩⟩
      have hother_comp : ∃ C' : H.ConnectedComponent, C' ≠ C := by
        by_contra hall
        push Not at hall
        apply hc_disc
        refine SimpleGraph.Connected.mk fun a b => ?_
        have ha : H.connectedComponentMk a = C := hall _
        have hb : H.connectedComponentMk b = C := hall _
        exact SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
      obtain ⟨C', hC'ne⟩ := hother_comp
      -- c has a neighbor in C' (hence outside S_C), so G_C.degree ⟨c, hcSC⟩ < Δ!
      let A' : Finset V := Finset.univ.filter fun v =>
        ∃ hv : v ∈ Finset.univ.erase c, H.connectedComponentMk ⟨v, hv⟩ = C'
      have hA'_ne : A'.Nonempty := by
        obtain ⟨⟨v, hv⟩, hvC'⟩ := C'.exists_rep
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hvC'⟩⟩
      have hA'_sub : A' ⊆ Finset.univ.erase c := by
        intro v hv; obtain ⟨hv', _⟩ := (Finset.mem_filter.mp hv).2; exact hv'
      have hA'_no_edge : ∀ a ∈ A', ∀ b ∈ Finset.univ.erase c, b ∉ A' → ¬ G.Adj a b := by
        intro a ha b hb hbnot hadj
        obtain ⟨ha', haC'⟩ := (Finset.mem_filter.mp ha).2
        have hsame : H.connectedComponentMk ⟨b, hb⟩ = C' := by
          rw [← haC']
          exact SimpleGraph.ConnectedComponent.sound (show H.Adj ⟨b, hb⟩ ⟨a, ha'⟩ from hadj.symm).reachable
        exact hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, hsame⟩)
      have hconn_univ : (G.induce ((Finset.univ : Finset V) : Set V)).Connected := by
        refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨c, Finset.mem_univ c⟩⟩
        obtain ⟨w⟩ := hconn a.1 b.1
        have hlift : ∀ {x y : V}, G.Walk x y →
            (G.induce ((Finset.univ : Finset V) : Set V)).Reachable ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ := by
          intro x y p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hx₁₂ _ ih =>
            exact (show (G.induce ((Finset.univ : Finset V) : Set V)).Adj
              ⟨x₁, Finset.mem_univ x₁⟩ ⟨x₂, Finset.mem_univ x₂⟩ from hx₁₂).reachable.trans ih
        exact hlift w
      obtain ⟨w', hw'A', hcw'⟩ :=
        exists_adj_in_cut_side G Finset.univ A' c (Finset.mem_univ c) hconn_univ hA'_ne hA'_sub hA'_no_edge
      have hw'_not_SC : w' ∉ S_C := by
        intro hmem
        obtain ⟨hw'er, hw'C'⟩ := (Finset.mem_filter.mp hw'A').2
        rcases (Finset.mem_filter.mp hmem).2 with rfl | ⟨_, hw'C⟩
        · exact (Finset.ne_of_mem_erase hw'er) rfl
        · exact hC'ne (hw'C'.symm.trans hw'C)
      -- G_C is connected
      have hGC_conn : G_C.Connected := by
        let A_C : Finset V := Finset.univ.filter fun v =>
          ∃ hv : v ∈ Finset.univ.erase c, H.connectedComponentMk ⟨v, hv⟩ = C
        have hAC_ne : A_C.Nonempty := by
          obtain ⟨⟨v, hv⟩, hvC⟩ := C.exists_rep
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hvC⟩⟩
        have hAC_sub : A_C ⊆ Finset.univ.erase c := by
          intro v hv; obtain ⟨hv', _⟩ := (Finset.mem_filter.mp hv).2; exact hv'
        have hAC_no_edge : ∀ a ∈ A_C, ∀ b ∈ Finset.univ.erase c, b ∉ A_C → ¬ G.Adj a b := by
          intro a ha b hb hbnot hadj
          obtain ⟨ha', haC⟩ := (Finset.mem_filter.mp ha).2
          have hsame : H.connectedComponentMk ⟨b, hb⟩ = C := by
            rw [← haC]
            exact SimpleGraph.ConnectedComponent.sound (show H.Adj ⟨b, hb⟩ ⟨a, ha'⟩ from hadj.symm).reachable
          exact hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, hsame⟩)
        obtain ⟨a₀, ha₀AC, hca₀⟩ :=
          exists_adj_in_cut_side G Finset.univ A_C c (Finset.mem_univ c) hconn_univ hAC_ne hAC_sub hAC_no_edge
        obtain ⟨ha₀er, ha₀C⟩ := (Finset.mem_filter.mp ha₀AC).2
        have ha₀SC : a₀ ∈ S_C := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, Or.inr ⟨ha₀er, ha₀C⟩⟩
        refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨c, hcSC⟩⟩
        suffices hto : ∀ x : ↥(S_C : Set V), G_C.Reachable x ⟨c, hcSC⟩ by
          exact (hto u).trans (hto v).symm
        intro x
        rcases (Finset.mem_filter.mp x.2).2 with hxc | ⟨hxer, hxC⟩
        · have : x = ⟨c, hcSC⟩ := Subtype.ext hxc; rw [this]
        · have hreachH : H.Reachable ⟨x.1, hxer⟩ ⟨a₀, ha₀er⟩ :=
            SimpleGraph.ConnectedComponent.exact (hxC.trans ha₀C.symm)
          obtain ⟨p⟩ := hreachH
          have hlift : ∀ {p₁ p₂ : ↥((Finset.univ.erase c : Finset V) : Set V)} (q : H.Walk p₁ p₂)
              (hp₁C : H.connectedComponentMk p₁ = C),
              G_C.Reachable
                ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p₁.1, Or.inr ⟨p₁.2, hp₁C⟩⟩⟩
                ⟨p₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p₂.1, Or.inr ⟨p₂.2,
                  (SimpleGraph.ConnectedComponent.sound q.reachable).symm.trans hp₁C⟩⟩⟩ := by
            intro p₁ p₂ q hp₁C
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons r₁ r₂ r₃ hr₁₂ q' ih =>
              have hr₂C : H.connectedComponentMk r₂ = C :=
                (SimpleGraph.ConnectedComponent.sound hr₁₂.reachable).symm.trans hp₁C
              have hstep : G_C.Adj
                  ⟨r₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ r₁.1, Or.inr ⟨r₁.2, hp₁C⟩⟩⟩
                  ⟨r₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂.1, Or.inr ⟨r₂.2, hr₂C⟩⟩⟩ := hr₁₂
              exact hstep.reachable.trans (ih hr₂C)
          exact (hlift p hxC).trans (show G_C.Adj ⟨a₀, ha₀SC⟩ ⟨c, hcSC⟩ from hca₀.symm).reachable
      have hGC_deg : ∀ x : ↥(S_C : Set V), G_C.degree x ≤ Δ := by
        intro x
        have hle : G_C.degree x ≤ G.degree x.1 := by
          rw [← G_C.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro y hy
            exact Finset.mem_coe.mpr ((G.mem_neighborFinset x.1 y.1).mpr
              ((G_C.mem_neighborFinset x y).mp (Finset.mem_coe.mp hy)))
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
        exact hle.trans (hdeg x.1)
      have hGC_deg_c : G_C.degree ⟨c, hcSC⟩ < Δ := by
        have hle : G_C.degree ⟨c, hcSC⟩ ≤ ((G.neighborFinset c).erase w').card := by
          rw [← G_C.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro y hy
            have hcy : G.Adj c y.1 := (G_C.mem_neighborFinset ⟨c, hcSC⟩ y).mp (Finset.mem_coe.mp hy)
            refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset c y.1).mpr hcy⟩)
            intro heq; exact hw'_not_SC (heq ▸ y.2)
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
        have hw'_mem : w' ∈ G.neighborFinset c := (G.mem_neighborFinset c w').mpr hcw'
        have h1 : ((G.neighborFinset c).erase w').card + 1 = G.degree c := by
          rw [Finset.card_erase_add_one hw'_mem]; rfl
        have h2 := hreg c
        omega
      obtain ⟨colC⟩ := colorable_of_connected_exists_lt G_C Δ hGC_conn hGC_deg ⟨c, hcSC⟩ hGC_deg_c
      -- Permute colors by swapping colC ⟨c, hcSC⟩ with 0
      let c0 : Fin Δ := ⟨0, by omega⟩
      let perm := Equiv.swap (colC ⟨c, hcSC⟩) c0
      refine ⟨fun u => perm (colC ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩⟩), ?_, ?_⟩
      · simp [perm, c0]
      · intro u v huv
        exact perm.injective.ne (colC.valid (show G_C.Adj _ _ from huv))
    choose fC hfC0 hfCvalid using hcomp_col
    refine ⟨SimpleGraph.Coloring.mk (fun v =>
      if hv : v = c then ⟨0, by omega⟩
      else fC (H.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
        ⟨v, Or.inr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, rfl⟩⟩) (fun {u v} huv => ?_)⟩
    by_cases huc : u = c <;> by_cases hvc : v = c
    · exfalso; rw [huc, hvc] at huv; exact huv.ne rfl
    · rw [dif_pos huc, dif_neg hvc]
      let Cv := H.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩⟩
      rw [← hfC0 Cv]
      exact hfCvalid Cv ⟨c, Or.inl rfl⟩ ⟨v, Or.inr ⟨Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩, rfl⟩⟩ (huc ▸ huv)
    · rw [dif_neg huc, dif_pos hvc]
      let Cu := H.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩⟩
      rw [← hfC0 Cu]
      exact hfCvalid Cu ⟨u, Or.inr ⟨Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩, rfl⟩⟩ ⟨c, Or.inl rfl⟩ (hvc ▸ huv)
    · rw [dif_neg huc, dif_neg hvc]
      let u' : ↥((Finset.univ.erase c : Finset V) : Set V) := ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩⟩
      let v' : ↥((Finset.univ.erase c : Finset V) : Set V) := ⟨v, Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩⟩
      have hsame : H.connectedComponentMk u' = H.connectedComponentMk v' :=
        SimpleGraph.ConnectedComponent.sound (show H.Adj u' v' from huv).reachable
      have hne := hfCvalid (H.connectedComponentMk v') ⟨u, Or.inr ⟨u'.2, hsame⟩⟩ ⟨v, Or.inr ⟨v'.2, rfl⟩⟩ huv
      have hEq : ∀ {C₁ C₂ : H.ConnectedComponent} (hC : C₁ = C₂)
          (hu₁ : H.connectedComponentMk u' = C₁) (hu₂ : H.connectedComponentMk u' = C₂),
          fC C₁ ⟨u, Or.inr ⟨u'.2, hu₁⟩⟩ = fC C₂ ⟨u, Or.inr ⟨u'.2, hu₂⟩⟩ := by
        rintro _ _ rfl _ _; rfl
      rw [hEq hsame rfl hsame]
      exact hne
  -- Case 3: G is 2-connected (for every c, G \ {c} is connected), Δ-regular (Δ ≥ 3), no (Δ+1)-clique
  push Not at hcut
  -- Pick any vertex z₀
  obtain ⟨z₀⟩ := hconn.nonempty
  -- Subcase 3a: G \ {z₀} is STILL 2-connected!
  by_cases h2conn : ∀ w : V, w ≠ z₀ →
      (G.induce (((Finset.univ.erase z₀).erase w : Finset V) : Set V)).Connected
  · -- Since G has no (Δ + 1)-clique and is Δ-regular, z₀ has a non-neighbor!
    have hex_nonadj : ∃ u : V, u ≠ z₀ ∧ ¬ G.Adj z₀ u := by
      by_contra hall
      push Not at hall
      -- Every vertex ≠ z₀ is adjacent to z₀, so |V| = Δ + 1!
      have huniv_card : (Finset.univ : Finset V).card = Δ + 1 := by
        have heq : (Finset.univ : Finset V).erase z₀ = G.neighborFinset z₀ := by
          ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, G.mem_neighborFinset]
          exact ⟨fun h => hall v h, fun h => h.ne.symm⟩
        have h1 : ((Finset.univ : Finset V).erase z₀).card + 1 = (Finset.univ : Finset V).card :=
          Finset.card_erase_add_one (Finset.mem_univ z₀)
        rw [heq, G.card_neighborFinset_eq_degree, hreg z₀] at h1
        omega
      -- And since every vertex has degree Δ in a (Δ+1)-vertex graph, univ is a (Δ+1)-clique!
      have hcl : G.IsClique ((Finset.univ : Finset V) : Set V) := by
        intro u _ v _ huv
        by_contra hnadj
        have hsub : G.neighborFinset u ⊆ ((Finset.univ : Finset V).erase u).erase v := by
          intro w hw
          have huw := (G.mem_neighborFinset u w).mp hw
          exact Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ huw),
            Finset.mem_erase.mpr ⟨huw.ne.symm, Finset.mem_univ w⟩⟩
        have hle := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree, hreg u,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), huniv_card] at hle
        omega
      have := hno_clique Finset.univ hcl
      omega
    -- Pick a non-neighbor y of z₀ at minimal distance from z₀ (must have dist = 2!)
    let nonNbrs : Finset V := Finset.univ.filter fun u => u ≠ z₀ ∧ ¬ G.Adj z₀ u
    have hnn_ne : nonNbrs.Nonempty := by
      obtain ⟨u, hu1, hu2⟩ := hex_nonadj
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu2⟩⟩
    obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image nonNbrs (fun u => G.dist z₀ u) hnn_ne
    obtain ⟨hyz, hynadj⟩ := (Finset.mem_filter.mp hy_mem).2
    obtain ⟨p, hp⟩ := (hconn z₀ y).exists_walk_length_eq_dist
    -- Take the first two steps of p: z₀ - v - w; actually walk backwards 1 step from y:
    -- the predecessor v of y on p is closer to z₀, so v IS adjacent to z₀!
    have hex_mid : ∃ v : V, G.Adj z₀ v ∧ G.Adj y v := by
      cases hq : p.reverse with
      | nil => exact absurd rfl hyz.symm
      | @cons _ v _ hyv q' =>
        have hdist_v : G.dist z₀ v < G.dist z₀ y := by
          have h1 : G.dist z₀ v ≤ q'.length := by
            rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
          have h2 : q'.length + 1 = p.length := by
            have := SimpleGraph.Walk.length_reverse p
            rw [hq] at this
            simpa using this
          omega
        have hvz : v ≠ z₀ := fun h => hynadj (h ▸ hyv.symm)
        have hzv : G.Adj z₀ v := by
          by_contra hno
          have hv_nn : v ∈ nonNbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvz, hno⟩
          have := hy_min v hv_nn
          omega
        exact ⟨v, hzv, hyv⟩
    obtain ⟨v, hzv, hyv⟩ := hex_mid
    exact colorable_of_cherry G Δ (by omega) hdeg z₀ y v hyz.symm hynadj hzv hyv (h2conn y hyz)
  -- Subcase 3b: G \ {z₀} has a cut-vertex!
  push Not at h2conn
  let S : Finset V := Finset.univ.erase z₀
  have hS_conn : (G.induce (S : Set V)).Connected := hcut z₀
  -- Define cut-pair (c, A) of H = G[S]
  let IsCutPair (c : V) (A : Finset V) : Prop :=
    c ∈ S ∧ A.Nonempty ∧ A ⊆ S.erase c ∧ A ≠ S.erase c ∧
    ∀ a ∈ A, ∀ b ∈ S.erase c, b ∉ A → ¬ G.Adj a b
  have hex_cut : ∃ p : V × Finset V, IsCutPair p.1 p.2 := by
    obtain ⟨w, hwz, hw_disc⟩ := h2conn
    have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩
    let Hw := G.induce ((S.erase w : Finset V) : Set V)
    have hHw_ne : Nonempty ↥((S.erase w : Finset V) : Set V) := by
      -- Since G is Δ-regular with Δ ≥ 3, |V| ≥ 4, so |S.erase w| ≥ 2
      have hScard : 3 ≤ S.card := by
        have h1 : G.degree z₀ ≤ S.card := by
          rw [← G.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun u hu => ?_
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset z₀ u).mp hu).ne.symm, Finset.mem_univ u⟩
        have := hreg z₀; omega
      have hpos : 0 < (S.erase w).card := by rw [Finset.card_erase_of_mem hwS]; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨u, hu⟩⟩
    obtain ⟨u₀⟩ := hHw_ne
    let A₀ : Finset V := (S.erase w).filter fun v =>
      ∃ hv : v ∈ S.erase w, Hw.Reachable u₀ ⟨v, hv⟩
    have hA₀_ne : A₀.Nonempty := ⟨u₀.1, Finset.mem_filter.mpr ⟨u₀.2, u₀.2, SimpleGraph.Reachable.refl _⟩⟩
    have hA₀_sub : A₀ ⊆ S.erase w := Finset.filter_subset _ _
    have hA₀_proper : A₀ ≠ S.erase w := by
      intro heq
      apply hw_disc
      refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨u₀⟩
      have ha : Hw.Reachable u₀ a := by
        have hmem : a.1 ∈ A₀ := heq.symm ▸ a.2
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hmem).2
        exact hr
      have hb : Hw.Reachable u₀ b := by
        have hmem : b.1 ∈ A₀ := heq.symm ▸ b.2
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hmem).2
        exact hr
      exact ha.symm.trans hb
    have hA₀_no : ∀ a ∈ A₀, ∀ b ∈ S.erase w, b ∉ A₀ → ¬ G.Adj a b := by
      intro a ha b hb hbnot hadj
      obtain ⟨ha', hra⟩ := (Finset.mem_filter.mp ha).2
      exact hbnot (Finset.mem_filter.mpr ⟨hb, hb, hra.trans (show Hw.Adj ⟨a, ha'⟩ ⟨b, hb⟩ from hadj).reachable⟩)
    exact ⟨(w, A₀), hwS, hA₀_ne, hA₀_sub, hA₀_proper, hA₀_no⟩
  -- Pick minimal-cardinality cut-pair (c₁, A₁)
  let cutPairs : Finset (V × Finset V) := Finset.univ.filter fun p => IsCutPair p.1 p.2
  have hcp_ne : cutPairs.Nonempty := by
    obtain ⟨p, hp⟩ := hex_cut
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨⟨c₁, A₁⟩, h1_mem, h1_min⟩ := Finset.exists_min_image cutPairs (fun p => p.2.card) hcp_ne
  obtain ⟨hc₁S, hA₁_ne, hA₁_sub, hA₁_proper, hA₁_no⟩ := (Finset.mem_filter.mp h1_mem).2
  -- Pick minimal-cardinality cut-pair (c₂, A₂) with A₂ ⊆ R := (S.erase c₁) \ A₁
  let R : Finset V := (S.erase c₁) \ A₁
  have hR_cut : IsCutPair c₁ R := by
    refine ⟨hc₁S, ?_, Finset.sdiff_subset, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hA₁_proper (Finset.Subset.antisymm hA₁_sub hemp)
    · intro heq
      obtain ⟨a, ha⟩ := hA₁_ne
      have haR : a ∈ R := heq.symm ▸ (hA₁_sub ha)
      exact (Finset.mem_sdiff.mp haR).2 ha
    · intro a ha b hb hbnot hadj
      have ha_er : a ∈ S.erase c₁ := (Finset.mem_sdiff.mp ha).1
      have ha_notA1 : a ∉ A₁ := (Finset.mem_sdiff.mp ha).2
      have hb_A1 : b ∈ A₁ := by
        by_contra hbnotA1
        exact hbnot (Finset.mem_sdiff.mpr ⟨hb, hbnotA1⟩)
      exact hA₁_no b hb_A1 a ha_er ha_notA1 hadj.symm
  let cutPairsR : Finset (V × Finset V) := cutPairs.filter fun p => p.2 ⊆ R
  have hcpR_ne : cutPairsR.Nonempty :=
    ⟨(c₁, R), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_cut⟩, Finset.Subset.refl R⟩⟩
  obtain ⟨⟨c₂, A₂⟩, h2_mem, h2_min⟩ := Finset.exists_min_image cutPairsR (fun p => p.2.card) hcpR_ne
  have h2_cp := (Finset.mem_filter.mp (Finset.mem_filter.mp h2_mem).1).2
  have hA₂_subR : A₂ ⊆ R := (Finset.mem_filter.mp h2_mem).2
  obtain ⟨hc₂S, hA₂_ne, hA₂_sub, hA₂_proper, hA₂_no⟩ := h2_cp
  -- Key property: c₂ ∉ A₁! (Because A₂ has a neighbor c₂ in S, and A₂ ⊆ R has no edges to A₁!)
  have hc₂_notA₁ : c₂ ∉ A₁ := by
    intro hc₂A₁
    obtain ⟨a, haA₂, hac₂⟩ := exists_adj_in_cut_side G S A₂ c₂ hc₂S hS_conn hA₂_ne hA₂_sub hA₂_no
    have haR := hA₂_subR haA₂
    exact hA₁_no c₂ hc₂A₁ a (Finset.mem_sdiff.mp haR).1 (Finset.mem_sdiff.mp haR).2 hac₂
  -- Key property: z₀ has a neighbor x ∈ A₁ and a neighbor y ∈ A₂ (since G is 2-connected!)
  have hex_x : ∃ x ∈ A₁, G.Adj z₀ x := by
    have hconn1 := hcut c₁
    have hz₀_mem : z₀ ∈ Finset.univ.erase c₁ :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hc₁S).symm, Finset.mem_univ z₀⟩
    have hA₁_sub1 : A₁ ⊆ (Finset.univ.erase c₁).erase z₀ := by
      intro a ha
      have haS := hA₁_sub ha
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haS),
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase haS, Finset.mem_univ a⟩⟩
    have hA₁_no1 : ∀ a ∈ A₁, ∀ b ∈ (Finset.univ.erase c₁).erase z₀, b ∉ A₁ → ¬ G.Adj a b := by
      intro a ha b hb hbnot
      have hbS : b ∈ S.erase c₁ := by
        simp [S] at hb ⊢; tauto
      exact hA₁_no a ha b hbS hbnot
    exact exists_adj_in_cut_side G (Finset.univ.erase c₁) A₁ z₀ hz₀_mem hconn1 hA₁_ne hA₁_sub1 hA₁_no1
  have hex_y : ∃ y ∈ A₂, G.Adj z₀ y := by
    have hconn2 := hcut c₂
    have hz₀_mem : z₀ ∈ Finset.univ.erase c₂ :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hc₂S).symm, Finset.mem_univ z₀⟩
    have hA₂_sub2 : A₂ ⊆ (Finset.univ.erase c₂).erase z₀ := by
      intro a ha
      have haS := hA₂_sub ha
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haS),
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase haS, Finset.mem_univ a⟩⟩
    have hA₂_no2 : ∀ a ∈ A₂, ∀ b ∈ (Finset.univ.erase c₂).erase z₀, b ∉ A₂ → ¬ G.Adj a b := by
      intro a ha b hb hbnot
      have hbS : b ∈ S.erase c₂ := by
        simp [S] at hb ⊢; tauto
      exact hA₂_no a ha b hbS hbnot
    exact exists_adj_in_cut_side G (Finset.univ.erase c₂) A₂ z₀ hz₀_mem hconn2 hA₂_ne hA₂_sub2 hA₂_no2
  obtain ⟨x, hxA₁, hz₀x⟩ := hex_x
  obtain ⟨y, hyA₂, hz₀y⟩ := hex_y
  have hyR : y ∈ R := hA₂_subR hyA₂
  have hy_notA₁ : y ∉ A₁ := (Finset.mem_sdiff.mp hyR).2
  have hxy : x ≠ y := fun h => hy_notA₁ (h ▸ hxA₁)
  have hxy_nadj : ¬ G.Adj x y := hA₁_no x hxA₁ y (Finset.mem_sdiff.mp hyR).1 hy_notA₁
  -- By minimality, neither x nor y is a cut-vertex of G[S]:
  -- every u ∈ A₁ \ {x} reaches c₁ inside (A₁ \ {x}) ∪ {c₁}, and every u ∈ A₂ \ {y} reaches c₂ inside (A₂ \ {y}) ∪ {c₂}
  have hx_not_cut : (G.induce ((S.erase x : Finset V) : Set V)).Connected := by
    by_contra hdisc
    have hxS : x ∈ S := Finset.mem_of_mem_erase (hA₁_sub hxA₁)
    let Hx := G.induce ((S.erase x : Finset V) : Set V)
    have hc₁_mem : c₁ ∈ S.erase x :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (hA₁_sub hxA₁)).symm, hc₁S⟩
    let B : Finset V := (S.erase x).filter fun v =>
      ∃ hv : v ∈ S.erase x, Hx.Reachable ⟨c₁, hc₁_mem⟩ ⟨v, hv⟩
    let B' : Finset V := (S.erase x) \ B
    have hB'_ne : B'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      apply hdisc
      refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨c₁, hc₁_mem⟩⟩
      have ha := (Finset.mem_filter.mp (hemp a.2)).2.2
      have hb := (Finset.mem_filter.mp (hemp b.2)).2.2
      exact ha.symm.trans hb
    -- Every u ∈ S \ A₁ reaches c₁ in S \ A₁ ⊆ S.erase x, so S \ A₁ ⊆ B, hence B' ⊆ A₁.erase x!
    have hB'_sub_A1 : B' ⊆ A₁.erase x := by
      intro u hu
      have hu_er : u ∈ S.erase x := (Finset.mem_sdiff.mp hu).1
      have hu_notB : u ∉ B := (Finset.mem_sdiff.mp hu).2
      have huA₁ : u ∈ A₁ := by
        by_contra hu_notA₁
        have hru := reachable_avoiding_cut_side G S A₁ c₁ hc₁S hS_conn hA₁_sub hA₁_no u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hu_er, hu_notA₁⟩)
        obtain ⟨p⟩ := hru
        have hlift : ∀ {a b : ↥((S \ A₁ : Finset V) : Set V)}
            (q : (G.induce ((S \ A₁ : Finset V) : Set V)).Walk a b),
            Hx.Reachable
              ⟨a.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp a.2).2 (h ▸ hxA₁), (Finset.mem_sdiff.mp a.2).1⟩⟩
              ⟨b.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp b.2).2 (h ▸ hxA₁), (Finset.mem_sdiff.mp b.2).1⟩⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons r₁ r₂ r₃ hr₁₂ _ ih =>
            have hstep : Hx.Adj
                ⟨r₁.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp r₁.2).2 (h ▸ hxA₁), (Finset.mem_sdiff.mp r₁.2).1⟩⟩
                ⟨r₂.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp r₂.2).2 (h ▸ hxA₁), (Finset.mem_sdiff.mp r₂.2).1⟩⟩ := hr₁₂
            exact hstep.reachable.trans ih
        exact hu_notB (Finset.mem_filter.mpr ⟨hu_er, hu_er, (hlift p).symm⟩)
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu_er, huA₁⟩
    have hB'_cp : IsCutPair x B' := by
      refine ⟨hxS, hB'_ne, Finset.sdiff_subset, ?_, ?_⟩
      · intro heq
        have hc₁B : c₁ ∈ B := Finset.mem_filter.mpr ⟨hc₁_mem, hc₁_mem, SimpleGraph.Reachable.refl _⟩
        exact (Finset.mem_sdiff.mp (heq.symm ▸ hc₁_mem)).2 hc₁B
      · intro a ha b hb hbnot hadj
        have hbB : b ∈ B := by
          by_contra hnot; exact hbnot (Finset.mem_sdiff.mpr ⟨hb, hnot⟩)
        obtain ⟨hb', hrb⟩ := (Finset.mem_filter.mp hbB).2
        have ha_er := (Finset.mem_sdiff.mp ha).1
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr
          ⟨ha_er, ha_er, hrb.trans (show Hx.Adj ⟨b, hb'⟩ ⟨a, ha_er⟩ from hadj.symm).reachable⟩)
    have hlt_card : B'.card < A₁.card :=
      (Finset.card_le_card hB'_sub_A1).trans_lt (Finset.card_erase_lt_of_mem hxA₁)
    have hmin := h1_min (x, B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_cp⟩)
    dsimp only at hmin
    omega
  have hy_not_cut : (G.induce ((S.erase y : Finset V) : Set V)).Connected := by
    by_contra hdisc
    have hyS : y ∈ S := Finset.mem_of_mem_erase (hA₂_sub hyA₂)
    let Hy := G.induce ((S.erase y : Finset V) : Set V)
    have hc₂_mem : c₂ ∈ S.erase y :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (hA₂_sub hyA₂)).symm, hc₂S⟩
    let B : Finset V := (S.erase y).filter fun v =>
      ∃ hv : v ∈ S.erase y, Hy.Reachable ⟨c₂, hc₂_mem⟩ ⟨v, hv⟩
    let B' : Finset V := (S.erase y) \ B
    have hB'_ne : B'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      apply hdisc
      refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨c₂, hc₂_mem⟩⟩
      have ha := (Finset.mem_filter.mp (hemp a.2)).2.2
      have hb := (Finset.mem_filter.mp (hemp b.2)).2.2
      exact ha.symm.trans hb
    have hB'_sub_A2 : B' ⊆ A₂.erase y := by
      intro u hu
      have hu_er : u ∈ S.erase y := (Finset.mem_sdiff.mp hu).1
      have hu_notB : u ∉ B := (Finset.mem_sdiff.mp hu).2
      have huA₂ : u ∈ A₂ := by
        by_contra hu_notA₂
        have hru := reachable_avoiding_cut_side G S A₂ c₂ hc₂S hS_conn hA₂_sub hA₂_no u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hu_er, hu_notA₂⟩)
        obtain ⟨p⟩ := hru
        have hlift : ∀ {a b : ↥((S \ A₂ : Finset V) : Set V)}
            (q : (G.induce ((S \ A₂ : Finset V) : Set V)).Walk a b),
            Hy.Reachable
              ⟨a.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp a.2).2 (h ▸ hyA₂), (Finset.mem_sdiff.mp a.2).1⟩⟩
              ⟨b.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp b.2).2 (h ▸ hyA₂), (Finset.mem_sdiff.mp b.2).1⟩⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons r₁ r₂ r₃ hr₁₂ _ ih =>
            have hstep : Hy.Adj
                ⟨r₁.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp r₁.2).2 (h ▸ hyA₂), (Finset.mem_sdiff.mp r₁.2).1⟩⟩
                ⟨r₂.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp r₂.2).2 (h ▸ hyA₂), (Finset.mem_sdiff.mp r₂.2).1⟩⟩ := hr₁₂
            exact hstep.reachable.trans ih
        exact hu_notB (Finset.mem_filter.mpr ⟨hu_er, hu_er, (hlift p).symm⟩)
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu_er, huA₂⟩
    have hB'_cp : IsCutPair y B' := by
      refine ⟨hyS, hB'_ne, Finset.sdiff_subset, ?_, ?_⟩
      · intro heq
        have hc₂B : c₂ ∈ B := Finset.mem_filter.mpr ⟨hc₂_mem, hc₂_mem, SimpleGraph.Reachable.refl _⟩
        exact (Finset.mem_sdiff.mp (heq.symm ▸ hc₂_mem)).2 hc₂B
      · intro a ha b hb hbnot hadj
        have hbB : b ∈ B := by
          by_contra hnot; exact hbnot (Finset.mem_sdiff.mpr ⟨hb, hnot⟩)
        obtain ⟨hb', hrb⟩ := (Finset.mem_filter.mp hbB).2
        have ha_er := (Finset.mem_sdiff.mp ha).1
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr
          ⟨ha_er, ha_er, hrb.trans (show Hy.Adj ⟨b, hb'⟩ ⟨a, ha_er⟩ from hadj.symm).reachable⟩)
    have hB'_subR : B' ⊆ R := (hB'_sub_A2.trans (Finset.erase_subset y A₂)).trans hA₂_subR
    have hlt_card : B'.card < A₂.card :=
      (Finset.card_le_card hB'_sub_A2).trans_lt (Finset.card_erase_lt_of_mem hyA₂)
    have hmin := h2_min (y, B') (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_cp⟩, hB'_subR⟩)
    dsimp only at hmin
    omega
  -- Now prove G \ {x, y} is connected!
  let U : Finset V := (Finset.univ.erase x).erase y
  let GU := G.induce (U : Set V)
  have hc₁U : c₁ ∈ U := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c₁⟩⟩
    · intro h; exact (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hyR).1) h.symm
    · intro h; exact (Finset.ne_of_mem_erase (hA₁_sub hxA₁)) h.symm
  have hc₂U : c₂ ∈ U := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c₂⟩⟩
    · intro h; exact (Finset.ne_of_mem_erase (hA₂_sub hyA₂)) h.symm
    · intro h; exact hc₂_notA₁ (h ▸ hxA₁)
  -- Helper: any walk in G[S \ {x}] starting in A₁ \ {x} reaching c₁ has a prefix to c₁ inside (A₁ \ {x}) ∪ {c₁} ⊆ U!
  have hreach_A1 : ∀ (u : V) (huA₁ : u ∈ A₁) (hux : u ≠ x),
      GU.Reachable ⟨u, Finset.mem_erase.mpr ⟨fun h => hy_notA₁ (h ▸ huA₁),
        Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩⟩⟩ ⟨c₁, hc₁U⟩ := by
    intro u huA₁ hux
    have huSx : u ∈ S.erase x := Finset.mem_erase.mpr ⟨hux, Finset.mem_of_mem_erase (hA₁_sub huA₁)⟩
    have hc₁Sx : c₁ ∈ S.erase x := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (hA₁_sub hxA₁)).symm, hc₁S⟩
    obtain ⟨p⟩ := hx_not_cut ⟨u, huSx⟩ ⟨c₁, hc₁Sx⟩
    suffices hw : ∀ {a b : ↥((S.erase x : Finset V) : Set V)}
        (q : (G.induce ((S.erase x : Finset V) : Set V)).Walk a b)
        (_ : b = ⟨c₁, hc₁Sx⟩) (haA₁ : a.1 ∈ A₁),
        GU.Reachable ⟨a.1, Finset.mem_erase.mpr ⟨fun h => hy_notA₁ (h ▸ haA₁),
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase a.2, Finset.mem_univ a.1⟩⟩⟩ ⟨c₁, hc₁U⟩ from
      hw p rfl huA₁
    intro a b q hb haA₁
    induction q with
    | nil =>
      subst hb; exact SimpleGraph.Reachable.refl _
    | @cons r₁ r₂ r₃ hr₁₂ q' ih =>
      by_cases hr₂c₁ : r₂.1 = c₁
      · have hadj : G.Adj r₁.1 r₂.1 := hr₁₂
        rw [hr₂c₁] at hadj
        have hstep : GU.Adj
            ⟨r₁.1, Finset.mem_erase.mpr ⟨fun h => hy_notA₁ (h ▸ haA₁),
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₁.2, Finset.mem_univ r₁.1⟩⟩⟩
            ⟨c₁, hc₁U⟩ := hadj
        exact hstep.reachable
      · have hr₂A₁ : r₂.1 ∈ A₁ := by
          by_contra hnot
          exact hA₁_no r₁.1 haA₁ r₂.1 (Finset.mem_erase.mpr ⟨hr₂c₁, Finset.mem_of_mem_erase r₂.2⟩) hnot hr₁₂
        have hstep : GU.Adj
            ⟨r₁.1, Finset.mem_erase.mpr ⟨fun h => hy_notA₁ (h ▸ haA₁),
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₁.2, Finset.mem_univ r₁.1⟩⟩⟩
            ⟨r₂.1, Finset.mem_erase.mpr ⟨fun h => hy_notA₁ (h ▸ hr₂A₁),
              Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₂.2, Finset.mem_univ r₂.1⟩⟩⟩ := hr₁₂
        exact hstep.reachable.trans (ih hb hr₂A₁)
  -- Similarly every u ∈ A₂ \ {y} reaches c₂ inside U!
  have hx_notA₂ : x ∉ A₂ := fun h => (Finset.mem_sdiff.mp (hA₂_subR h)).2 hxA₁
  have hreach_A2 : ∀ (u : V) (huA₂ : u ∈ A₂) (huy : u ≠ y),
      GU.Reachable ⟨u, Finset.mem_erase.mpr ⟨huy,
        Finset.mem_erase.mpr ⟨fun h => hx_notA₂ (h ▸ huA₂), Finset.mem_univ u⟩⟩⟩ ⟨c₂, hc₂U⟩ := by
    intro u huA₂ huy
    have huSy : u ∈ S.erase y := Finset.mem_erase.mpr ⟨huy, Finset.mem_of_mem_erase (hA₂_sub huA₂)⟩
    have hc₂Sy : c₂ ∈ S.erase y := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (hA₂_sub hyA₂)).symm, hc₂S⟩
    obtain ⟨p⟩ := hy_not_cut ⟨u, huSy⟩ ⟨c₂, hc₂Sy⟩
    suffices hw : ∀ {a b : ↥((S.erase y : Finset V) : Set V)}
        (q : (G.induce ((S.erase y : Finset V) : Set V)).Walk a b)
        (_ : b = ⟨c₂, hc₂Sy⟩) (haA₂ : a.1 ∈ A₂),
        GU.Reachable ⟨a.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase a.2,
          Finset.mem_erase.mpr ⟨fun h => hx_notA₂ (h ▸ haA₂), Finset.mem_univ a.1⟩⟩⟩ ⟨c₂, hc₂U⟩ from
      hw p rfl huA₂
    intro a b q hb haA₂
    induction q with
    | nil =>
      subst hb; exact SimpleGraph.Reachable.refl _
    | @cons r₁ r₂ r₃ hr₁₂ q' ih =>
      by_cases hr₂c₂ : r₂.1 = c₂
      · have hadj : G.Adj r₁.1 r₂.1 := hr₁₂
        rw [hr₂c₂] at hadj
        have hstep : GU.Adj
            ⟨r₁.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₁.2,
              Finset.mem_erase.mpr ⟨fun h => hx_notA₂ (h ▸ haA₂), Finset.mem_univ r₁.1⟩⟩⟩
            ⟨c₂, hc₂U⟩ := hadj
        exact hstep.reachable
      · have hr₂A₂ : r₂.1 ∈ A₂ := by
          by_contra hnot
          exact hA₂_no r₁.1 haA₂ r₂.1 (Finset.mem_erase.mpr ⟨hr₂c₂, Finset.mem_of_mem_erase r₂.2⟩) hnot hr₁₂
        have hstep : GU.Adj
            ⟨r₁.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₁.2,
              Finset.mem_erase.mpr ⟨fun h => hx_notA₂ (h ▸ haA₂), Finset.mem_univ r₁.1⟩⟩⟩
            ⟨r₂.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase r₂.2,
              Finset.mem_erase.mpr ⟨fun h => hx_notA₂ (h ▸ hr₂A₂), Finset.mem_univ r₂.1⟩⟩⟩ := hr₁₂
        exact hstep.reachable.trans (ih hb hr₂A₂)
  -- Every u ∈ S \ A₁ reaches c₁ inside G[S \ A₁]; shortcutting any detour into A₂ at c₂ keeps it inside U!
  have hreach_mid : ∀ (u : V) (_ : u ∈ S) (huA₁ : u ∉ A₁) (huA₂ : u ∉ A₂),
      GU.Reachable ⟨u, Finset.mem_erase.mpr ⟨fun h => huA₂ (h ▸ hyA₂),
        Finset.mem_erase.mpr ⟨fun h => huA₁ (h ▸ hxA₁), Finset.mem_univ u⟩⟩⟩ ⟨c₁, hc₁U⟩ := by
    intro u huS huA₁ huA₂
    obtain ⟨p⟩ := reachable_avoiding_cut_side G S A₁ c₁ hc₁S hS_conn hA₁_sub hA₁_no u
      (Finset.mem_sdiff.mpr ⟨huS, huA₁⟩)
    -- Strong induction on walk length p.length: if the next step enters A₂, then a = c₂,
    -- jump directly to the return visit of c₂ on q'!
    let c₁' : ↥((S \ A₁ : Finset V) : Set V) :=
      ⟨c₁, Finset.mem_sdiff.mpr ⟨hc₁S, fun h => (Finset.ne_of_mem_erase (hA₁_sub h)) rfl⟩⟩
    suffices hw : ∀ (k : ℕ) {a : ↥((S \ A₁ : Finset V) : Set V)}
        (q : (G.induce ((S \ A₁ : Finset V) : Set V)).Walk a c₁'),
        q.length ≤ k → (haA₂ : a.1 ∉ A₂) →
        GU.Reachable ⟨a.1, Finset.mem_erase.mpr ⟨fun h => haA₂ (h ▸ hyA₂),
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp a.2).2 (h ▸ hxA₁), Finset.mem_univ a.1⟩⟩⟩ ⟨c₁, hc₁U⟩ from
      hw p.length p le_rfl huA₂
    intro k
    induction k with
    | zero =>
      intro a q hlen haA₂
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a q hlen haA₂
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ r₂ _ hr₁₂ q' =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        by_cases hr₂A₂ : r₂.1 ∉ A₂
        · have hstep : GU.Adj
              ⟨a.1, Finset.mem_erase.mpr ⟨fun h => haA₂ (h ▸ hyA₂),
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp a.2).2 (h ▸ hxA₁), Finset.mem_univ a.1⟩⟩⟩
              ⟨r₂.1, Finset.mem_erase.mpr ⟨fun h => hr₂A₂ (h ▸ hyA₂),
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp r₂.2).2 (h ▸ hxA₁), Finset.mem_univ r₂.1⟩⟩⟩ := hr₁₂
          exact hstep.reachable.trans (ih q' (by omega) hr₂A₂)
        · push Not at hr₂A₂
          -- Since a ∉ A₂ and r₂ ∈ A₂ and G.Adj a r₂, we MUST have a = c₂!
          have ha_c₂ : a.1 = c₂ := by
            by_contra hne
            exact hA₂_no r₂.1 hr₂A₂ a.1 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp a.2).1⟩) haA₂ hr₁₂.symm
          -- And since q' starts at r₂ ∈ A₂ and ends at c₁ ∉ A₂, q' MUST visit c₂ again!
          have hc₁_notA₂ : c₁ ∉ A₂ := fun h => (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (hA₂_subR h)).1) rfl
          have hc₂_mem_q' : ⟨c₂, Finset.mem_sdiff.mpr ⟨hc₂S, hc₂_notA₁⟩⟩ ∈ q'.support := by
            suffices hhit : ∀ {b d : ↥((S \ A₁ : Finset V) : Set V)}
                (w : (G.induce ((S \ A₁ : Finset V) : Set V)).Walk b d),
                d = c₁' → b.1 ∈ A₂ → ⟨c₂, Finset.mem_sdiff.mpr ⟨hc₂S, hc₂_notA₁⟩⟩ ∈ w.support from
              hhit q' rfl hr₂A₂
            intro b d w hd hbA₂
            induction w with
            | nil =>
              subst hd
              exact absurd hbA₂ hc₁_notA₂
            | @cons x₁ x₂ x₃ hx₁₂ w' ihw =>
              by_cases hx₂A₂ : x₂.1 ∈ A₂
              · exact List.mem_cons_of_mem _ (ihw hd hx₂A₂)
              · have hx₂c₂ : x₂.1 = c₂ := by
                  by_contra hne
                  exact hA₂_no x₁.1 hbA₂ x₂.1 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp x₂.2).1⟩) hx₂A₂ hx₁₂
                have hx₂eq : x₂ = ⟨c₂, Finset.mem_sdiff.mpr ⟨hc₂S, hc₂_notA₁⟩⟩ := Subtype.ext hx₂c₂
                rw [← hx₂eq]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')
          let q'' := q'.dropUntil ⟨c₂, Finset.mem_sdiff.mpr ⟨hc₂S, hc₂_notA₁⟩⟩ hc₂_mem_q'
          have hq''_len : q''.length ≤ k := by
            have hspec := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q' hc₂_mem_q')
            rw [SimpleGraph.Walk.length_append] at hspec
            change (q'.takeUntil _ hc₂_mem_q').length + q''.length = q'.length at hspec
            omega
          have hc₂_notA₂ : c₂ ∉ A₂ := fun h => (Finset.ne_of_mem_erase (hA₂_sub h)) rfl
          have hres := ih q'' hq''_len hc₂_notA₂
          convert hres using 1
          exact Subtype.ext ha_c₂
  -- c₂ reaches c₁ in GU!
  have hc₂_notA₂ : c₂ ∉ A₂ := fun h => (Finset.ne_of_mem_erase (hA₂_sub h)) rfl
  have hc₂_to_c₁ : GU.Reachable ⟨c₂, hc₂U⟩ ⟨c₁, hc₁U⟩ := hreach_mid c₂ hc₂S hc₂_notA₁ hc₂_notA₂
  -- z₀ has a third neighbor w ∉ {x, y} (since deg(z₀) = Δ ≥ 3)!
  have hz₀U : z₀ ∈ U := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z₀⟩⟩
    · exact hz₀y.ne
    · exact hz₀x.ne
  have hex_z₀_nbr : ∃ w ∈ U, w ≠ z₀ ∧ G.Adj z₀ w := by
    have hcard_rem : 0 < (((G.neighborFinset z₀).erase x).erase y).card := by
      have hx_mem : x ∈ G.neighborFinset z₀ := (G.mem_neighborFinset z₀ x).mpr hz₀x
      have hy_mem : y ∈ (G.neighborFinset z₀).erase x :=
        Finset.mem_erase.mpr ⟨hxy.symm, (G.mem_neighborFinset z₀ y).mpr hz₀y⟩
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem,
          G.card_neighborFinset_eq_degree, hreg z₀]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_rem
    have hwy : w ≠ y := Finset.ne_of_mem_erase hw
    have hwx : w ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hzw : G.Adj z₀ w := (G.mem_neighborFinset z₀ w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    exact ⟨w, Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩, hzw.ne.symm, hzw⟩
  -- Every vertex of U reaches c₁ in GU!
  have hGU_to_c1 : ∀ u : ↥(U : Set V), u.1 ≠ z₀ → GU.Reachable u ⟨c₁, hc₁U⟩ := by
    intro u huz
    have huS : u.1 ∈ S := Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u.1⟩
    have huy : u.1 ≠ y := Finset.ne_of_mem_erase u.2
    have hux : u.1 ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase u.2)
    by_cases huA₁ : u.1 ∈ A₁
    · exact hreach_A1 u.1 huA₁ hux
    · by_cases huA₂ : u.1 ∈ A₂
      · exact (hreach_A2 u.1 huA₂ huy).trans hc₂_to_c₁
      · exact hreach_mid u.1 huS huA₁ huA₂
  have hGU_conn : GU.Connected := by
    obtain ⟨w, hwU, hwz, hzw⟩ := hex_z₀_nbr
    have hz₀_to_c1 : GU.Reachable ⟨z₀, hz₀U⟩ ⟨c₁, hc₁U⟩ :=
      (show GU.Adj ⟨z₀, hz₀U⟩ ⟨w, hwU⟩ from hzw).reachable.trans (hGU_to_c1 ⟨w, hwU⟩ hwz)
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨c₁, hc₁U⟩⟩
    have ha : GU.Reachable a ⟨c₁, hc₁U⟩ := by
      by_cases haz : a.1 = z₀
      · convert hz₀_to_c1 using 1; exact Subtype.ext haz
      · exact hGU_to_c1 a haz
    have hb : GU.Reachable b ⟨c₁, hc₁U⟩ := by
      by_cases hbz : b.1 = z₀
      · convert hz₀_to_c1 using 1; exact Subtype.ext hbz
      · exact hGU_to_c1 b hbz
    exact ha.trans hb.symm
  exact colorable_of_cherry G Δ (by omega) hdeg x y z₀ hxy hxy_nadj hz₀x.symm hz₀y.symm hGU_conn

/-- Brooks' theorem for arbitrary finite graphs with `3 ≤ Δ`, all degrees `≤ Δ`, and no `(Δ+1)`-clique. -/
private lemma brooks_finite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hno_clique : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ Δ) :
    G.Colorable Δ := by
  classical
  refine colorable_of_components G Δ fun C => ?_
  have hconnC : (G.induce C.supp).Connected := by
    obtain ⟨v₀, hv₀⟩ := C.exists_rep
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨v₀, hv₀⟩⟩
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
    have hlift : ∀ {x y : V} (p : G.Walk x y) (hx : G.connectedComponentMk x = C),
        (G.induce C.supp).Reachable ⟨x, hx⟩
          ⟨y, (SimpleGraph.ConnectedComponent.sound p.reachable).symm.trans hx⟩ := by
      intro x y p hx
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hx₁₂ p' ih =>
        have hx₂ : G.connectedComponentMk x₂ = C :=
          (SimpleGraph.ConnectedComponent.sound hx₁₂.reachable).symm.trans hx
        exact (show (G.induce C.supp).Adj ⟨x₁, hx⟩ ⟨x₂, hx₂⟩ from hx₁₂).reachable.trans (ih hx₂)
    exact hlift w a.2
  have hdegC : ∀ v : ↥C.supp, (G.induce C.supp).degree v ≤ Δ := by
    intro v
    have hle : (G.induce C.supp).degree v ≤ G.degree v.1 := by
      rw [← (G.induce C.supp).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro w hw
        exact Finset.mem_coe.mpr ((G.mem_neighborFinset v.1 w.1).mpr
          (((G.induce C.supp).mem_neighborFinset v w).mp (Finset.mem_coe.mp hw)))
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
    exact hle.trans (hdeg v.1)
  have hclC : ∀ S : Finset ↥C.supp, (G.induce C.supp).IsClique (S : Set ↥C.supp) → S.card ≤ Δ := by
    intro S hS
    let S' : Finset V := S.image Subtype.val
    have hS'cl : G.IsClique (S' : Set V) := by
      intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hS ha hb (fun h => huv (congrArg Subtype.val h))
    have hcard : S'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hcard]
    exact hno_clique S' hS'cl
  exact brooks_connected (G.induce C.supp) Δ hΔ hconnC hdegC hclC

end OMA.Proof_ReedOmegaDeltaChi_R3_H1

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R3.H1 := by
  open SimpleGraph OMA.Proof_ReedOmegaDeltaChi_R3_H1 in
  intro V _ _ G _ ω Δ hle
  by_cases hΔω : Δ ≤ ω
  · have hcol : G.Colorable (Δ + 1) :=
      colorable_succ_of_degree_le G Δ (fun v => G.degree_le_maxDegree v)
    have hchi : G.chromaticNumber ≤ ((Δ + 1 : ℕ) : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    have h1 : (2 : ℕ∞) * G.chromaticNumber ≤ (2 : ℕ∞) * ((Δ + 1 : ℕ) : ℕ∞) := by gcongr
    have h2 : (2 : ℕ∞) * ((Δ + 1 : ℕ) : ℕ∞) = ((2 * (Δ + 1) : ℕ) : ℕ∞) := by
      rw [Nat.cast_mul]; rfl
    have h3 : ((2 * (Δ + 1) : ℕ) : ℕ∞) ≤ ((ω + Δ + 2 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * (Δ + 1) ≤ ω + Δ + 2)
    have h4 : ((ω + Δ + 2 : ℕ) : ℕ∞) = (ω : ℕ∞) + (Δ : ℕ∞) + 2 := by
      rw [Nat.cast_add, Nat.cast_add]; rfl
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  · push Not at hΔω
    -- ω < Δ implies Δ ≥ 3 (otherwise G has an edge so ω ≥ 2 ≥ Δ)
    have hΔ3 : 3 ≤ Δ := by
      by_contra hlt3
      have hΔpos : 0 < Δ := by omega
      have hneV : Nonempty V := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have : Subsingleton V := inferInstance
        have : Δ = 0 := SimpleGraph.maxDegree_of_subsingleton G
        omega
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have hdeg_pos : 0 < G.degree v := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hdeg_pos)
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hcl2 : G.IsClique (({v, w} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hvw
        · exact hvw.symm
        · exact absurd rfl hab
      have hcard2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw.ne
      have h2le : 2 ≤ ω := by
        rw [← hcard2]
        exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hcl2)
      omega
    have hno_cl : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ Δ := by
      intro S hS
      have h1 : S.card ≤ ω := SimpleGraph.IsClique.card_le_cliqueNum (tc := hS)
      omega
    have hcol : G.Colorable Δ :=
      brooks_finite G Δ hΔ3 (fun v => G.degree_le_maxDegree v) hno_cl
    have hchi : G.chromaticNumber ≤ (Δ : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    have h1 : (2 : ℕ∞) * G.chromaticNumber ≤ (2 : ℕ∞) * (Δ : ℕ∞) := by gcongr
    have h2 : (2 : ℕ∞) * (Δ : ℕ∞) = ((2 * Δ : ℕ) : ℕ∞) := by
      rw [Nat.cast_mul]; rfl
    have h3 : ((2 * Δ : ℕ) : ℕ∞) ≤ ((ω + Δ + 2 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * Δ ≤ ω + Δ + 2)
    have h4 : ((ω + Δ + 2 : ℕ) : ℕ∞) = (ω : ℕ∞) + (Δ : ℕ∞) + 2 := by
      rw [Nat.cast_add, Nat.cast_add]; rfl
    exact h1.trans (h2.le.trans (h3.trans h4.le))
