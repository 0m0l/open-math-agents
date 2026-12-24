import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

namespace BK5


private abbrev Ore {V : Type} (G : SimpleGraph V) := Classical.choose oreSpec G
private noncomputable abbrev rho {V : Type} (G : SimpleGraph V) (U : Set V) : ℤ :=
  18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
private abbrev del {V : Type} (G : SimpleGraph V) (x y : V) :=
  G \ SimpleGraph.fromEdgeSet {s(x,y)}

private theorem del_adj {V : Type} (G : SimpleGraph V) {x y a b : V} :
    (del G x y).Adj a b ↔ G.Adj a b ∧ s(a,b) ≠ s(x,y) := by
  simp only [del, sdiff_adj, fromEdgeSet_adj, mem_singleton_iff]
  exact ⟨fun ⟨h, hn⟩ => ⟨h, fun he => hn ⟨he, h.ne⟩⟩,
    fun ⟨h, hn⟩ => ⟨h, fun he => hn he.1⟩⟩

private theorem rho_image {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) (U : Set V)
    (h : ∀ a ∈ U, ∀ b ∈ U, H.Adj (f a) (f b) ↔ G.Adj a b) :
    rho H (f '' U) = rho G U := by
  let e : U ≃ ↥(f '' U) := Equiv.ofBijective
    (fun a => ⟨f a, mem_image_of_mem f a.property⟩)
    ⟨fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)), by
      rintro ⟨b, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩⟩
  let i : G.induce U ≃g H.induce (f '' U) :=
    ⟨e, fun {a b} => h a a.property b b.property⟩
  unfold rho
  rw [ncard_image_of_injective _ hf, ncard_congr' i.mapEdgeSet]

private theorem rho_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    rho G univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  let i : G.induce univ ≃g G :=
    ⟨Equiv.Set.univ V, fun {_ _} => Iff.rfl⟩
  unfold rho
  rw [ncard_univ, Nat.card_eq_fintype_card, ncard_congr' i.mapEdgeSet]

private theorem del_edges {V : Type} (G : SimpleGraph V) (x y : V) :
    (del G x y).edgeSet = G.edgeSet \ {s(x,y)} := by
  ext p
  induction p using Sym2.ind with
  | h a b => exact del_adj G

private theorem rho_del_univ {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V}
    (h : G.Adj x y) : rho (del G x y) univ = rho G univ + 8 := by
  rw [rho_univ, rho_univ, del_edges]
  have hc := ncard_sdiff_singleton_add_one (show s(x,y) ∈ G.edgeSet from h)
  omega

private theorem ore_rho10 {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) : rho G univ = 10 := by
  rw [Classical.choose_spec oreBoundsSpec] at bound
  have ht := (bound V G univ ho).1
  rw [rho_univ]
  omega

private def CliqueConclusion {V : Type} (G : SimpleGraph V) (u : V) : Prop :=
  ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ u ∉ Q ∧
    (∀ v ∈ Q, (G.neighborSet v).ncard = 4) ∧
    G.IsIndepSet {v | v ∉ Q ∧ ∃ w ∈ Q, G.Adj v w}

private theorem clique_base {V : Type} (G : SimpleGraph V)
    (i : G ≃g (⊤ : SimpleGraph (Fin 5))) (u : V) : CliqueConclusion G u := by
  classical
  let Q := (Finset.univ.erase (i u)).map i.symm.toEquiv.toEmbedding
  have hm (v : V) : v ∈ Q ↔ v ≠ u := by
    simp [Q]
  refine ⟨Q, ?_, by simp [Q], (hm u).not.mpr (not_not.mpr rfl), ?_, ?_⟩
  · intro v _ w _ h
    exact i.map_rel_iff.mp (by simpa using fun he => h (i.injective he))
  · intro v _
    rw [ncard_congr' (i.mapNeighborSet v), neighborSet_top, compl_eq_univ_sdiff]
    have c := ncard_sdiff_singleton_add_one (mem_univ (i v))
    simp only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at c
    omega
  · intro v hv w hw hne
    exact False.elim (hne ((not_not.mp ((hm v).not.mp hv.1)).trans
      (not_not.mp ((hm w).not.mp hw.1)).symm))

private theorem clique_step {M N V : Type} [Fintype N] (B : SimpleGraph N) (K : SimpleGraph V)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ V)
    (hxy : ¬ K.Adj (e (.inl x)) (e (.inl y)))
    (hbb : ∀ a b : {n : N // n ≠ z}, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b)
    (hab : ∀ a (b : {n : N // n ≠ z}), K.Adj (e (.inl a)) (e (.inr b)) ↔
      B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S))
    (hc : CliqueConclusion B z) (u : M) : CliqueConclusion K (e (.inl u)) := by
  classical
  obtain ⟨Q, hQ, hcard, hzQ, hdeg, hind⟩ := hc
  let I := {n : N // n ≠ z}
  let j : I ↪ V := Function.Embedding.inr.trans e.toEmbedding
  let Q' := (Q.subtype fun n => n ≠ z).map j
  have hQ' (v : V) : v ∈ Q' ↔ ∃ b : I, (b : N) ∈ Q ∧ j b = v := by
    simp only [Q', Finset.mem_map]
    exact exists_congr (fun b => and_congr_left (fun _ => Finset.mem_subtype))
  have hcard' : Q'.card = 4 := by
    rw [Finset.card_map, Finset.card_subtype]
    rw [Finset.filter_true_of_mem (p := fun n => n ≠ z) (fun n hn hnz => hzQ (hnz ▸ hn))]
    exact hcard
  let p : V → N := fun v => (e.symm v).elim (fun _ => z) Subtype.val
  have pa (a : M) : p (e (.inl a)) = z := by simp [p]
  have pb (b : I) : p (j b) = b := by simp [p, j]
  have cover (v : V) : (∃ a : M, e (.inl a) = v) ∨ ∃ b : I, j b = v := by
    cases h : e.symm v with
    | inl a => exact Or.inl ⟨a, by rw [← h, e.apply_symm_apply]⟩
    | inr b => exact Or.inr ⟨b, by change e (.inr b) = v; rw [← h, e.apply_symm_apply]⟩
  have project (b : I) (v : V) (h : K.Adj (j b) v) : B.Adj b (p v) := by
    rcases cover v with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [pa]
      exact ((hab _ _).mp h.symm).1.symm
    · rw [pb]
      exact (hbb _ _).mp h
  have deg (b : I) : (K.neighborSet (j b)).ncard = (B.neighborSet b).ncard := by
    refine Set.BijOn.ncard_eq ⟨fun v hv => project b v hv, ?_, ?_⟩
    · intro v hv w hw he
      rcases cover v with ⟨a, rfl⟩ | ⟨c, rfl⟩ <;>
        rcases cover w with ⟨a', rfl⟩ | ⟨c', rfl⟩
      · have h1 := ((hab a b).mp (K.adj_symm hv)).2
        have h2 := ((hab a' b).mp (K.adj_symm hw)).2
        rcases h1 with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;>
          rcases h2 with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;> first | rfl | contradiction
      · exact (c'.property ((pb c').symm.trans (he.symm.trans (pa a)))).elim
      · exact (c.property ((pb c).symm.trans (he.trans (pa a')))).elim
      · exact congrArg j (Subtype.ext ((pb c).symm.trans (he.trans (pb c'))))
    · intro t ht
      by_cases htz : t = z
      · subst t
        by_cases hs : (b : N) ∈ S
        · exact ⟨e (.inl x), ((hab _ _).mpr ⟨B.adj_symm ht, Or.inl ⟨rfl, hs⟩⟩).symm, pa x⟩
        · exact ⟨e (.inl y), ((hab _ _).mpr ⟨B.adj_symm ht, Or.inr ⟨rfl, hs⟩⟩).symm, pa y⟩
      · exact ⟨j ⟨t, htz⟩, (hbb _ _).mpr ht, pb ⟨t, htz⟩⟩
  refine ⟨Q', ?_, hcard', ?_, ?_, ?_⟩
  · intro v hv w hw hne
    obtain ⟨b, hb, rfl⟩ := (hQ' _).mp hv
    obtain ⟨c, hc, rfl⟩ := (hQ' _).mp hw
    exact (hbb _ _).mpr (hQ hb hc (fun he => hne (congrArg j (Subtype.ext he))))
  · intro hu
    obtain ⟨b, _, h⟩ := (hQ' _).mp hu
    exact Sum.inr_ne_inl (e.injective h)
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := (hQ' _).mp hv
    exact (deg b).trans (hdeg _ hb)
  · intro v hv w hw hne hadj
    have projOut (t : V) (ht : t ∈ {v | v ∉ Q' ∧ ∃ w ∈ Q', K.Adj v w}) :
        p t ∈ {v | v ∉ Q ∧ ∃ w ∈ Q, B.Adj v w} := by
      obtain ⟨hnt, q, hq, htq⟩ := ht
      obtain ⟨b, hb, rfl⟩ := (hQ' _).mp hq
      refine ⟨?_, b, hb, (project b t htq.symm).symm⟩
      rcases cover t with ⟨a, rfl⟩ | ⟨c, rfl⟩
      · rwa [pa]
      · rw [pb]
        exact fun hc => hnt ((hQ' _).mpr ⟨c, hc, rfl⟩)
    have hi := hind (projOut v hv) (projOut w hw)
    rcases cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases cover w with ⟨a', rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨_, q, hq, h1⟩ := hv
      obtain ⟨_, r, hr, h2⟩ := hw
      obtain ⟨b, _, rfl⟩ := (hQ' _).mp hq
      obtain ⟨c, _, rfl⟩ := (hQ' _).mp hr
      rcases ((hab a b).mp h1).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases ((hab a' c).mp h2).2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · exact hxy hadj
      · exact hxy hadj.symm
      · exact hne rfl
    · rw [pa, pb] at hi
      exact hi (Ne.symm c.property) ((hab _ _).mp hadj).1
    · rw [pb, pa] at hi
      exact hi b.property ((hab _ _).mp hadj.symm).1.symm
    · rw [pb, pb] at hi
      exact hi (fun he => hne (congrArg j (Subtype.ext he))) ((hbb _ _).mp hadj)

private theorem clique_ore (bound : Classical.choose oreBoundsSpec) {V : Type}
    (G : SimpleGraph V) (ho : Ore G) :
    ∀ [Fintype V], ∀ u : V, (∀ W : Set V, u ∉ W → 2 ≤ W.ncard → 18 < rho G W) →
      CliqueConclusion G u := by
  classical
  let P := fun V (G : SimpleGraph V) => Ore G ∧
    (∀ [Fintype V], ∀ u : V, (∀ W : Set V, u ∉ W → 2 ≤ W.ncard → 18 < rho G W) →
      CliqueConclusion G u)
  have base : ∀ W (K : SimpleGraph W), Classical.choose completeSpec K 5 → P W K := by
    intro W K hK
    refine ⟨?_, ?_⟩
    · change Classical.choose oreSpec K
      rw [Classical.choose_spec oreSpec]
      exact fun _ hb _ => hb W K hK
    · rw [Classical.choose_spec completeSpec] at hK
      obtain ⟨i⟩ := hK
      intro _ u _
      exact clique_base K i u
  have step : ∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      P M A → P N B →
      A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
      (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
        B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K := by
    intro M N W A B K x y z S e hA hB hxy hx hy haa hbb hab
    have oa := hA.1
    have ob := hB.1
    change Classical.choose oreSpec A at oa
    change Classical.choose oreSpec B at ob
    rw [Classical.choose_spec oreSpec] at oa ob
    refine ⟨?_, ?_⟩
    · change Classical.choose oreSpec K
      rw [Classical.choose_spec oreSpec]
      intro Q hb hs
      exact hs M N W A B K x y z S e (oa Q hb hs) (ob Q hb hs) hxy hx hy haa hbb hab
    · intro fW u strict
      let a : M ↪ W := Function.Embedding.inl.trans e.toEmbedding
      let b : {n : N // n ≠ z} ↪ W := Function.Embedding.inr.trans e.toEmbedding
      let _ : Fintype M := Fintype.ofInjective a a.injective
      let _ : Fintype {n : N // n ≠ z} := Fintype.ofInjective b b.injective
      let _ : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
      have ra : rho K (a '' univ) = 18 := by
        rw [rho_image (del A x y) K a a.injective univ (fun m _ n _ => (haa m n).trans (del_adj A).symm),
          rho_del_univ A hxy, ore_rho10 A bound hA.1]
        norm_num
      have ca : 2 ≤ (a '' (univ : Set M)).ncard := by
        rw [ncard_image_of_injective _ a.injective]
        have h := ncard_le_ncard (show ({x, y} : Set M) ⊆ univ from subset_univ _)
        simpa [hxy.ne] using h
      have um : u ∈ a '' (univ : Set M) := by
        by_contra hn
        exact (not_lt_of_ge ra.le) (strict _ hn ca)
      obtain ⟨m, -, rfl⟩ := um
      have strictB (U : Set N) (hz : z ∉ U) (hc : 2 ≤ U.ncard) : 18 < rho B U := by
        let P : Set {n : N // n ≠ z} := Subtype.val ⁻¹' U
        have hU : (Subtype.val : {n : N // n ≠ z} → N) '' P = U := by
          ext t
          exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun ht => ⟨⟨t, fun he => hz (he ▸ ht)⟩, ht, rfl⟩⟩
        have hu := rho_image (B.comap (Subtype.val : {n : N // n ≠ z} → N)) B
          Subtype.val Subtype.coe_injective P (fun _ _ _ _ => Iff.rfl)
        rw [hU] at hu
        rw [hu, ← rho_image (B.comap (Subtype.val : {n : N // n ≠ z} → N)) K b b.injective P (fun q _ r _ => hbb q r)]
        apply strict
        · rintro ⟨q, _, hq⟩
          exact Sum.inr_ne_inl (e.injective hq)
        · rwa [ncard_image_of_injective _ b.injective, ← ncard_image_of_injective P Subtype.coe_injective, hU]
      exact clique_step B K x y z S e (fun h => ((haa x y).mp h).2 rfl) hbb hab
        (hB.2 z strictB) m
  change Classical.choose oreSpec G at ho
  rw [Classical.choose_spec oreSpec] at ho
  intro _ u strict
  exact (ho P base step).2 u strict

end BK5

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1.H4 := by
  unfold OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H1_R1.H4
  rw [Classical.choose_spec oreCliqueSpec]
  simp only [Classical.choose_spec rhoSpec, Classical.choose_spec degreeSpec]
  intro bound _ V _ G ho u strict
  exact BK5.clique_ore bound G ho u strict
