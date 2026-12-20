import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1
open Finset renaming mem_filter → 𝒜,mem_erase → 𝒞,disjoint_left → 𝒢,card_erase_of_mem → 𝒥,univ → 𝒦,mem_sdiff → 𝒩,mem_univ → 𝒪,mem_of_mem_erase → 𝒬,card_le_card → 𝒰,mem_union → 𝒱,card_union_of_disjoint → 𝒲,card_pos → 𝒳,mem_insert_of_mem → 𝒴,ssubset_iff_subset_ne → 𝒵,mem_insert → 𝒶,mem_singleton → 𝒸,mem_image → 𝒹,filter_subset → 𝒻,card_image_le → 𝒽,mem_union_left → 𝒿,mem_union_right → 𝓁,card_lt_card → 𝓂,mem_image_of_mem → 𝓃,sum_congr → 𝓆,subset_union_right → 𝓇,subset_union_left → 𝓈,erase_subset → 𝓉,mem_insert_self → 𝓊,card_sdiff_of_subset → 𝓋,card_univ → 𝓌,notMem_erase → 𝓎,mem_inter → 𝓏,filter_eq_empty_iff → 𝓑,mem_singleton_self → 𝓒,erase_eq_of_notMem → 𝓓,card_eq_one → 𝓗,exists_min_image → 𝓘,eq_of_subset_of_card_le → 𝓙,filter_subset_filter → 𝓚,subset_univ → 𝓜,card_sdiff → 𝓠,strongInductionOn → 𝓢,sum_add_distrib → 𝓥,card_filter_le → 𝓦,card → 𝓩,erase_ssubset → 𝓪,union_subset → 𝓫,sdiff_subset → 𝓬,filter_union → 𝓭,card_eq_zero → 𝓮,card_le_two → 𝓰,card_le_one → 𝓱,nonempty_iff_ne_empty → 𝓵,card_insert_of_notMem → 𝓶,card_image_of_injOn → 𝓷,filter_eq_self → 𝓺,sum_erase_add → 𝓼,insert_subset → 𝓽,card_union_le → 𝓾,one_lt_card → 𝔁,card_eq_two → 𝔂,union_comm → 𝔅,sum_le_sum → 𝔇,inter_univ → 𝔈,sum_union → 𝔍,union_singleton → 𝔘,union_sdiff_of_subset → 𝔙,sum_singleton → 𝔚,sum_pair → 𝔛,sum_le_univ_sum_of_nonneg → 𝔜,sum_insert → 𝔞,sum_filter → 𝔟,sum_eq_zero → 𝔡,sum_comm → 𝔢,sum_coe_sort → 𝔣,sdiff_eq_empty_iff_subset → 𝔤,not_disjoint_iff → 𝔥,mem_coe → 𝔦,image_subset_image → 𝔧,ext_iff → 𝔨,exists_mem_notMem_of_card_lt_card → 𝔩,exists_max_image → 𝔪,eq_univ_of_card → 𝔫,disjoint_sdiff → 𝔬,disjoint_of_subset_left → 𝔭,card_union_add_card_inter → 𝔮,card_le_univ → 𝔯,card_le_one_iff → 𝔰,card_image_of_injective → 𝔱,card_image_iff → 𝔲,card_eq_sum_ones → 𝔳,card_empty → 𝔴,card_bij → 𝔵
open Finset.Subset renaming antisymm → 𝓔,refl → 𝓸
open Fintype renaming card → 𝓀,card_fin → 𝓍,card_le_of_injective → 𝓳
open Function renaming update_of_ne → 𝒯,update_self → 𝒷,update → 𝒾,Injective → 𝓻
open Function.Embedding renaming nonempty_of_card_le → 𝓐,coe_subtype → 𝔐
open List renaming mem_append → 𝓅,map_cons → 𝓖,map_nil → 𝓛,sum_cons → 𝓣,sum_append → 𝓧,map_append → 𝓨,sum_nil → 𝓲,length_cons → 𝓴,length_eq_zero_iff → 𝓹,mem_cons_of_mem → 𝓿,map_congr_left → 𝔄,mem_cons_self → 𝔉,length_eq_two → 𝔊,not_mem_nil → 𝔏,mem_cons → 𝔓,mem_map → 𝔔,map_map → 𝔖,length → 𝔗,sum_eq_zero → 𝔶,pairwise_append → 𝔷,mem_flatMap → 𝔸,mem_finRange → 𝔹,mem_append_right → 𝔾,map_eq_singleton_iff → 𝕀,map → 𝕁,length_eq_three → 𝕂,length_eq_one_iff → 𝕃,finRange → 𝕄,eq_map_comp_perm → 𝕆,Perm → 𝕊
open Nat renaming zero_le → 𝔃,sub_add_cancel → 𝔎,lt_of_not_ge → 𝔑,le_antisymm → 𝔒
open Set renaming InjOn → 𝓯


/-!
The edge budget of a union of the two sparse graphs forces a vertex-critical
obstruction in this range to have order eleven and degree excess three.
A partition into a six-vertex side and a five-vertex side then contradicts
the two degeneracy orders by the parent reduction.

Credit for the reused proofs remains with the contributors of
  proofs/opg-coloring-the-union-of-degenerate-graphs.R1.H1.R1.H3.lean
  proofs/opg-coloring-the-union-of-degenerate-graphs.R1.H2.lean
under the repository license. The first argument is adapted to excess at
most two. Its degree-list lemma also replaces the general coloring theorem
in the second proof, by working directly on each induced block.
-/

namespace OMA.LowExcess
open SimpleGraph
variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex with classical decidability. -/
private noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ :=
  (𝒦.filter           (H.Adj z)).card

private lemma dg_eq_card {H : SimpleGraph V} (z : V) [DecidablePred (H.Adj z)] :
    dg H z = (𝒦.filter           (H.Adj z)).card := by
  unfold dg; congr 1; ext; simp

private lemma induce_reachable_of_base_walk {W : Type} {H : SimpleGraph W} {Q : Set W}
    {a b : W} (p : H.Walk a b) (hQ : ∀ v ∈ p.support, v ∈ Q) :
    (H.induce Q).Reachable ⟨a, hQ a (Walk.start_mem_support p)⟩
      ⟨b, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x ∈ Q := hQ x (by simp)
    have hy : y ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma induce_reachable_of_walk {W : Type} {H : SimpleGraph W} {P Q : Set W}
    {a b : P} (p : (H.induce P).Walk a b) (hQ : ∀ v ∈ p.support, v.1 ∈ Q) :
    (H.induce Q).Reachable ⟨a.1, hQ a (Walk.start_mem_support p)⟩
      ⟨b.1, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x.1 ∈ Q := hQ x (by simp)
    have hy : y.1 ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

/-- Reverse-distance greedy list colouring of a connected subset `T` towards root `r ∈ T`,
extending any proper colouring `c₀` on `V \ T` to all of `V \ {r}`. -/
private lemma color_connected_to_root {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset (Fin 5)) (r : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (hr : r ∈ T),
      (∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      (∀ v ∈ T, v ≠ r → dg G v ≤ (L v).card) →
      ∀ c₀ : V → Fin 5, (∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v) →
      ∃ c : V → Fin 5,
        (∀ v ∉ T, c v = c₀ v) ∧
        (∀ v ∈ T, v ≠ r → c v ∈ L v) ∧
        (∀ u v, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hcard hr hreach hdeg c₀ hc₀
  by_cases hall : ∀ w ∈ T, w = r
  · refine ⟨c₀, fun _ _ => rfl, fun v hv hne => absurd (hall v hv) hne, ?_⟩
    intro u v huv hur hvr
    have hu : u ∉ T := fun h => hur (hall u h)
    have hv : v ∉ T := fun h => hvr (hall v h)
    exact hc₀ u hu v hv huv
  push Not at hall
  obtain ⟨w₀, hw₀T, hw₀ne⟩ := hall
  set GT := G.induce (T : Set V) with hGT
  have hexw : ∀ v (hv : v ∈ T), ∃ k, ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = k := by
    intro v hv
    obtain ⟨p⟩ := hreach v hv
    exact ⟨p.length, p, rfl⟩
  let distT : V → ℕ := fun v => if hv : v ∈ T then Nat.find (hexw v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ T), ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = distT v := by
    intro v hv; simp only [distT, dif_pos hv]; exact Nat.find_spec (hexw v hv)
  have hdist_min : ∀ v (hv : v ∈ T) (p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩), distT v ≤ p.length := by
    intro v hv p; simp only [distT, dif_pos hv]; exact Nat.find_min' (hexw v hv) ⟨p, rfl⟩
  have hdist_r : distT r = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min r hr Walk.nil)
  have hdist_pos : ∀ v (hv : v ∈ T), v ≠ r → 1 ≤ distT v := by
    intro v hv hne
    obtain ⟨p, hp⟩ := hdist_spec v hv
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨u, huT, humax⟩ := 𝔪                       T distT ⟨r, hr⟩
  have hdu1 : 1 ≤ distT u := (hdist_pos w₀ hw₀T hw₀ne).trans (humax w₀ hw₀T)
  have hune : u ≠ r := fun h => by rw [h, hdist_r] at hdu1; omega
  set T' := T.erase u with hT'
  have hr' : r ∈ T' := 𝒞.mpr                ⟨hune.symm, hr⟩
  have hcard' : T'.card < n := by
    rw [← hcard, hT', 𝒥                        huT]
    have hpos : 0 < T.card := 𝒳.mpr               ⟨u, huT⟩
    omega
  -- `u` has a neighbour in `T'`, obtained from the last step of a shortest walk `r → u`.
  have hu_nb : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := hdist_spec u huT
    cases pu.reverse with
    | nil => exact absurd rfl hune
    | @cons _ w _ hadj _ =>
      have hwu : w.1 ≠ u := (G.ne_of_adj hadj).symm
      exact ⟨w.1, 𝒞.mpr                ⟨hwu, w.2⟩, hadj⟩
  -- Every `v ∈ T'` remains reachable from `r` inside `G[T']`.
  have hreach' : ∀ v (hv : v ∈ T'), (G.induce (T' : Set V)).Reachable ⟨r, hr'⟩ ⟨v, hv⟩ := by
    intro v hv'
    have hvT : v ∈ T := 𝒬                       hv'
    have hvu : v ≠ u := (𝒞.mp                hv').1
    obtain ⟨pv, hpv⟩ := hdist_spec v hvT
    have hnot_u : ⟨u, huT⟩ ∉ pv.support := by
      intro hmem
      have hspec := Walk.take_spec pv hmem
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      have hdrop_pos : 1 ≤ (pv.dropUntil ⟨u, huT⟩ hmem).length := by
        cases pv.dropUntil ⟨u, huT⟩ hmem with
        | nil => exact absurd rfl hvu
        | cons _ _ => simp
      have hle_take : distT u ≤ (pv.takeUntil ⟨u, huT⟩ hmem).length :=
        hdist_min u huT (pv.takeUntil ⟨u, huT⟩ hmem)
      have hmax_v : distT v ≤ distT u := humax v hvT
      omega
    have hQ : ∀ x ∈ pv.support, x.1 ∈ (T' : Set V) := by
      intro x hx
      refine 𝒞.mpr                ⟨?_, x.2⟩
      intro hxu
      have hxe : x = ⟨u, huT⟩ := Subtype.ext hxu
      exact hnot_u (hxe ▸ hx)
    exact induce_reachable_of_walk pv hQ
  -- Colour `u` avoiding already-coloured neighbours in `V \ T`.
  obtain ⟨w, hwT', huw⟩ := hu_nb
  have hwT : w ∈ T := 𝒬                       hwT'
  set Nout := 𝒦.filter           (fun v => G.Adj u v ∧ v ∉ T) with hNout
  have hNout_card : Nout.card < (L u).card := by
    have hsub : Nout ⊆ (𝒦.filter           (G.Adj u)).erase w := by
      intro v hv
      simp only [hNout, 𝒜                , 𝒪              , true_and] at hv
      simp only [𝒞               , 𝒜                , 𝒪              , true_and]
      exact ⟨fun h => hv.2 (h ▸ hwT), hv.1⟩
    have hmw : w ∈ 𝒦.filter           (G.Adj u) := by simp [huw]
    have h1 := 𝒰                   hsub
    rw [𝒥                        hmw] at h1
    have hd := hdeg u huT hune
    rw [dg_eq_card] at hd
    have hpos : 1 ≤ (𝒦.filter           (G.Adj u)).card := 𝒳.mpr               ⟨w, hmw⟩
    omega
  set Forb := Nout.image c₀ with hForb
  obtain ⟨col, hcol_mem, hcol_not⟩ : ∃ col ∈ L u, col ∉ Forb := by
    by_contra! h
    have := 𝒰                   (show L u ⊆ Forb from h)
    have hbound := 𝒽                    (s := Nout) (f := c₀)
    dsimp only [Forb] at *
    omega
  have hcol_ne : ∀ v, v ∉ T → G.Adj u v → col ≠ c₀ v := by
    intro v hv huv h
    exact hcol_not (𝒹.mpr                ⟨v, by simp [hNout, huv, hv], h.symm⟩)
  let c₁ : V → Fin 5 := 𝒾               c₀ u col
  have hc₁ : ∀ a ∉ T', ∀ b ∉ T', G.Adj a b → c₁ a ≠ c₁ b := by
    intro a ha b hb hab
    have ha' : a = u ∨ a ∉ T := by
      by_cases h : a = u
      · exact Or.inl h
      · exact Or.inr (fun hT => ha (𝒞.mpr                ⟨h, hT⟩))
    have hb' : b = u ∨ b ∉ T := by
      by_cases h : b = u
      · exact Or.inl h
      · exact Or.inr (fun hT => hb (𝒞.mpr                ⟨h, hT⟩))
    rcases ha' with rfl | haT <;> rcases hb' with rfl | hbT
    · exact absurd hab (G.loopless.irrefl _)
    · have hbu : b ≠ a := fun h => hbT (h ▸ huT)
      simp only [c₁, 𝒷                   , 𝒯                     hbu]
      exact hcol_ne b hbT hab
    · have hau : a ≠ b := fun h => haT (h ▸ huT)
      simp only [c₁, 𝒷                   , 𝒯                     hau]
      exact (hcol_ne a haT hab.symm).symm
    · have hau : a ≠ u := fun h => haT (h ▸ huT)
      have hbu : b ≠ u := fun h => hbT (h ▸ huT)
      simp only [c₁, 𝒯                     hau, 𝒯                     hbu]
      exact hc₀ a haT b hbT hab
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := ih T'.card hcard' T' rfl hr' hreach'
    (fun v hv => hdeg v (𝒬                       hv)) c₁ hc₁
  refine ⟨c, ?_, ?_, hc_prop⟩
  · intro v hv
    have hvu : v ≠ u := fun h => hv (h ▸ huT)
    have hv' : v ∉ T' := fun h => hv (𝒬                       h)
    rw [hc_out v hv']
    dsimp only [c₁]
    rw [𝒯                     hvu]
  · intro v hv hvr
    by_cases hvu : v = u
    · subst hvu
      have hu' : v ∉ T' := 𝓎                   v T
      rw [hc_out v hu']
      dsimp only [c₁]
      rw [𝒷                   ]
      exact hcol_mem
    · exact hc_lt v (𝒞.mpr                ⟨hvu, hv⟩) hvr

/-- A proper cut-component pair `(c, C)` of a graph `H`: `c ∉ C`, `C` is a nonempty proper
union of components of `H - c` (in fact connected), with no edges between `C` and `W \ (C ∪ {c})`. -/
private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((𝒦.erase           c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

/-- If `c` is a cut-vertex of `H` and `u₀ ≠ c`, the connected component of `u₀` in `H - c`
forms a cut-component pair `(c, C)` with `u₀ ∈ C`. -/
private lemma cutComp_of_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (c : W) (hcut : ¬ (H.induce {w | w ≠ c}).Connected)
    (u₀ : W) (hu₀ : u₀ ≠ c) :
    ∃ C : Finset W, IsCutComp H c C ∧ u₀ ∈ C ∧
      ∀ v, v ∈ C ↔ ∃ hv : v ≠ c, (H.induce {w | w ≠ c}).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  set Hc := H.induce {w : W | w ≠ c} with hHc
  have hne : Nonempty {w : W | w ≠ c} := ⟨⟨u₀, hu₀⟩⟩
  have hdis : ∃ w₀ : {w : W | w ≠ c}, ¬ Hc.Reachable ⟨u₀, hu₀⟩ w₀ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨⟨w₀, hw₀⟩, hw₀_not⟩ := hdis
  let C : Finset W := 𝒦.filter           (fun v => ∃ hv : v ≠ c, Hc.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [C, 𝒜                , 𝒪              , true_and]; rintro ⟨h, _⟩; exact h rfl
  · exact ⟨u₀, by simp [C, hu₀]⟩
  · refine ⟨w₀, 𝒩.mpr                ⟨𝒞.mpr                ⟨hw₀, 𝒪               _⟩, ?_⟩⟩
    simp only [C, 𝒜                , 𝒪              , true_and]
    rintro ⟨_, hr⟩; exact hw₀_not hr
  · intro u hu v huv
    simp only [C, 𝒜                , 𝒪              , true_and] at hu
    obtain ⟨huc, hreach_u⟩ := hu
    by_cases hvc : v = c
    · exact Or.inr hvc
    · refine Or.inl ?_
      simp only [C, 𝒜                , 𝒪              , true_and]
      exact ⟨hvc, hreach_u.trans (Adj.reachable (show Hc.Adj ⟨u, huc⟩ ⟨v, hvc⟩ from huv))⟩
  · simp [C, hu₀]
  · intro v; simp [C]

/-- Minimal cut-component lemma: if `(c, C)` is a cut-component pair of connected `H`
with no cut-component pair `(c', C')` having `C' ⊂ C`, then no vertex of `C` is a cut-vertex of `H`. -/
private lemma minimal_cutComp_no_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {c : W} {C : Finset W}
    (hCC : IsCutComp H c C)
    (hmin : ∀ c' C', IsCutComp H c' C' → ¬ (C' ⊂ C)) :
    ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected := by
  classical
  intro x hxC
  by_contra hcut
  have hcx : c ≠ x := fun h => hCC.1 (h ▸ hxC)
  set Hx := H.induce {w : W | w ≠ x} with hHx
  -- Every vertex `w ∉ C` reaches `c` in `H - x`.
  have hout_reach : ∀ w (hw : w ∉ C), Hx.Reachable ⟨w, fun h => hw (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
    intro w hw
    have aux : ∀ a d (p : H.Walk a d) (hd : d = c) (ha : a ∉ C),
        Hx.Reachable ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
      intro a d p
      induction p with
      | nil =>
        intro hd ha
        subst hd
        exact Reachable.refl _
      | @cons a b d hab rest ih =>
        intro hd ha
        by_cases hac : a = c
        · subst hac; exact Reachable.refl _
        · have hb : b ∉ C := by
            intro hbC
            rcases hCC.2.2.2 b hbC a hab.symm with haC | rfl
            · exact ha haC
            · exact hac rfl
          have hstep : Hx.Adj ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨b, fun h => hb (h ▸ hxC)⟩ := hab
          exact (Adj.reachable hstep).trans (ih hd hb)
    obtain ⟨p⟩ := hconn w c
    exact aux w c p rfl hw
  -- Since `H - x` is disconnected, some `u₀ ≠ x` cannot reach `c` in `H - x`.
  have hne_x : Nonempty {w : W | w ≠ x} := ⟨⟨c, hcx⟩⟩
  have hdis : ∃ u₀ : {w : W | w ≠ x}, ¬ Hx.Reachable u₀ ⟨c, hcx⟩ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨⟨u₀, hu₀⟩, hu₀_not⟩ := hdis
  obtain ⟨C', hC', _, hC'_iff⟩ := cutComp_of_cutVertex x hcut u₀ hu₀
  have hsub : C' ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨hwx, hreach_u₀w⟩ := (hC'_iff w).mp hw
    exact hu₀_not (hreach_u₀w.trans (hout_reach w hwC))
  have hssub : C' ⊂ C := 𝒵.mpr                            ⟨hsub, fun heq => hC'.1 (heq ▸ hxC)⟩
  exact hmin x C' hC' hssub

/-- Every non-complete 2-connected graph of minimum degree at least three has a cherry `x - y - z` with
`¬ G.Adj x z` and `G - {x, z}` connected. -/
private lemma exists_good_cherry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 3 ≤ 𝓀            V)
    (hmin : ∀ v, 3 ≤ dg G v) (hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) (h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected) :
    ∃ y x z : V, x ≠ z ∧ G.Adj y x ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      (G.induce {v | v ≠ x ∧ v ≠ z}).Connected := by
  classical
  -- First suppose that deleting any two vertices preserves connectivity.
  by_cases h3conn : ∀ a b : V, (G.induce {v | v ≠ a ∧ v ≠ b}).Connected
  · by_contra hno
    push Not at hno
    have hcl : ∀ y x z, x ≠ z → G.Adj y x → G.Adj y z → G.Adj x z := by
      intro y x z hxz hyx hyz
      by_contra hnot
      exact hno y x z hxz hyx hyz hnot (h3conn x z)
    obtain ⟨u, v, huv, hnon⟩ := hnon
    have walk_clique {r t : V} (p : G.Walk r t) : r = t ∨ G.Adj r t := by
      induction p with
      | nil => exact Or.inl rfl
      | @cons r s t hrs _ ih =>
        rcases ih with rfl | hst
        · exact Or.inr hrs
        · by_cases h : r = t
          · exact Or.inl h
          · exact Or.inr (hcl s r t h hrs.symm hst)
    exact (walk_clique (hconn u v).some).elim huv hnon
  -- Now choose a separating pair `{a, b}`.
  push Not at h3conn
  obtain ⟨a, b, hab_cut⟩ := h3conn
  have hab : a ≠ b := by
    rintro rfl
    have heq : {v : V | v ≠ a ∧ v ≠ a} = {v : V | v ≠ a} := by ext v; simp
    rw [heq] at hab_cut
    exact hab_cut (h2conn a)
  let W := {v : V | v ≠ a}
  set H : SimpleGraph W := G.induce W with hH
  have hHconn : H.Connected := h2conn a
  let bW : W := ⟨b, hab.symm⟩
  have hbW_cut : ¬ (H.induce {w : W | w ≠ bW}).Connected := by
    intro hconn_Hb
    apply hab_cut
    have hne : Nonempty {v : V | v ≠ a ∧ v ≠ b} := by
      obtain ⟨⟨⟨v, hva⟩, hvb⟩⟩ := hconn_Hb.nonempty
      exact ⟨⟨v, hva, fun h => hvb (Subtype.ext h)⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : (⟨u.1, u.2.1⟩ : W) ≠ bW := fun h => u.2.2 (congrArg Subtype.val h)
    have hv : (⟨v.1, v.2.1⟩ : W) ≠ bW := fun h => v.2.2 (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_Hb ⟨⟨u.1, u.2.1⟩, hu⟩ ⟨⟨v.1, v.2.1⟩, hv⟩
    have hwalk : ∀ x y : {w : W | w ≠ bW}, (H.induce {w : W | w ≠ bW}).Walk x y →
        (G.induce {v : V | v ≠ a ∧ v ≠ b}).Reachable
          ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x' y' z' hxy _ ih =>
        have hGadj : G.Adj x'.1.1 y'.1.1 := by simpa [hH] using hxy
        exact (Adj.reachable (show (G.induce {v : V | v ≠ a ∧ v ≠ b}).Adj
          ⟨x'.1.1, x'.1.2, fun h => x'.2 (Subtype.ext h)⟩
          ⟨y'.1.1, y'.1.2, fun h => y'.2 (Subtype.ext h)⟩ from hGadj)).trans ih
    exact hwalk _ _ p
  -- Pick a cut-component pair `(c₁, C₁)` of `H` of minimum cardinality.
  have hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2 := by

    have hex_u : ∃ u : W, u ≠ bW := by
      by_contra hall; push Not at hall
      have hsub : (𝒦           : Finset V) ⊆ {a, b} := by
        intro v _
        by_cases hva : v = a
        · simp [hva]
        · have := hall ⟨v, hva⟩
          have hvb : v = b := congrArg Subtype.val this
          simp [hvb]
      have := (𝒰                   hsub).trans (𝓰                 )
      rw [𝓌               ] at this; omega
    obtain ⟨u₀, hu₀⟩ := hex_u
    obtain ⟨C₀, hC₀, _, _⟩ := cutComp_of_cutVertex bW hbW_cut u₀ hu₀
    exact ⟨(bW, C₀), hC₀⟩
  let Pairs1 : Finset (W × Finset W) := 𝒦.filter           (fun p => IsCutComp H p.1 p.2)
  have hP1ne : Pairs1.Nonempty := by
    obtain ⟨p, hp⟩ := hex_pair
    exact ⟨p, by simp [Pairs1, hp]⟩
  obtain ⟨⟨c₁, C₁⟩, hP1mem, hP1min⟩ := 𝓘                       Pairs1 (fun p => p.2.card) hP1ne
  simp only [Pairs1, 𝒜                , 𝒪              , true_and] at hP1mem
  have hC₁_nocut : ∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hP1mem fun c' C' hCC' hss => by
      have hmem : (c', C') ∈ Pairs1 := by simp [Pairs1, hCC']
      have hle := hP1min (c', C') hmem
      have hlt := 𝓂                   hss
      dsimp only at hle; omega
  -- Pick a second cut-component pair `(c₂, C₂)` disjoint from `C₁` of minimum cardinality.
  have hc₁_cut : ¬ (H.induce {w : W | w ≠ c₁}).Connected := by
    intro hconn1
    obtain ⟨u₁, hu₁⟩ := hP1mem.2.1
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [𝒩               , 𝒞               , 𝒪              , and_true] at hw₁
    have hu₁ne : u₁ ≠ c₁ := fun h => hP1mem.1 (h ▸ hu₁)
    obtain ⟨p⟩ := hconn1 ⟨u₁, hu₁ne⟩ ⟨w₁, hw₁.1⟩
    have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
        x.1 ∈ C₁ → y.1 ∈ C₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        intro hxC
        rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
        · exact ih hyC
        · exact absurd hyc y'.2
    exact hw₁.2 (hstay _ _ p hu₁)
  let Pairs2 : Finset (W × Finset W) :=
    𝒦.filter           (fun p => IsCutComp H p.1 p.2 ∧ Disjoint p.2 C₁)
  have hP2ne : Pairs2.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [𝒩               , 𝒞               , 𝒪              , and_true] at hw₁
    obtain ⟨C₀, hC₀, _, hC₀_iff⟩ := cutComp_of_cutVertex c₁ hc₁_cut w₁ hw₁.1
    have hdisj : Disjoint C₀ C₁ := by
      rw [𝒢                   ]
      intro u hu0 hu1
      obtain ⟨huc, hreach⟩ := (hC₀_iff u).mp hu0
      obtain ⟨p⟩ := hreach.symm
      have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
          x.1 ∈ C₁ → y.1 ∈ C₁ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          intro hxC
          rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
          · exact ih hyC
          · exact absurd hyc y'.2
      exact hw₁.2 (hstay _ _ p hu1)
    exact ⟨(c₁, C₀), by simp [Pairs2, hC₀, hdisj]⟩
  obtain ⟨⟨c₂, C₂⟩, hP2mem, hP2min⟩ := 𝓘                       Pairs2 (fun p => p.2.card) hP2ne
  simp only [Pairs2, 𝒜                , 𝒪              , true_and] at hP2mem
  obtain ⟨hC₂_cc, hdisj21⟩ := hP2mem
  have hC₂_nocut : ∀ z ∈ C₂, (H.induce {w | w ≠ z}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hC₂_cc fun c' C' hCC' hss => by
      have hdisj' : Disjoint C' C₁ := 𝔭                              hss.subset hdisj21
      have hmem : (c', C') ∈ Pairs2 := by simp [Pairs2, hCC', hdisj']
      have hle := hP2min (c', C') hmem
      have hlt := 𝓂                   hss
      dsimp only at hle; omega
  have hc₁_not_C₂ : c₁ ∉ C₂ := fun h => hc₁_cut (hC₂_nocut c₁ h)
  -- Each of `C₁, C₂` contains a neighbour of `a` in `G` (by 2-connectivity of `G`).
  have hex_adj_a : ∀ c C, IsCutComp H c C → ∃ u ∈ C, G.Adj a u.1 := by
    intro c C hCC
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀⟩ := hCC.2.1
    have hu₀ne : u₀.1 ≠ c.1 := fun h => hCC.1 (Subtype.ext h ▸ hu₀)
    have hane : a ≠ c.1 := c.2.symm
    obtain ⟨p⟩ := (h2conn c.1) ⟨u₀.1, hu₀ne⟩ ⟨a, hane⟩
    have hstay : ∀ x y : {v : V | v ≠ c.1}, (G.induce {v : V | v ≠ c.1}).Walk x y →
        (∃ hxa : x.1 ≠ a, (⟨x.1, hxa⟩ : W) ∈ C) →
        (∃ hya : y.1 ≠ a, (⟨y.1, hya⟩ : W) ∈ C) := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        rintro ⟨hxa, hxC⟩
        have hya : y'.1 ≠ a := fun h => hno ⟨x'.1, hxa⟩ hxC (h ▸ hxy.symm)
        have hHad : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
        rcases hCC.2.2.2 _ hxC _ hHad with hyC | hyc
        · exact ih ⟨hya, hyC⟩
        · exact absurd (congrArg Subtype.val hyc) y'.2
    obtain ⟨haa, _⟩ := hstay _ _ p ⟨u₀.2, hu₀⟩
    exact haa rfl
  obtain ⟨x, hxC₁, hax⟩ := hex_adj_a c₁ C₁ hP1mem
  obtain ⟨z, hzC₂, haz⟩ := hex_adj_a c₂ C₂ hC₂_cc
  have hxz : x ≠ z := fun h => 𝒢.mp                    hdisj21 (h ▸ hzC₂) hxC₁
  have hxz_val : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
  have hnot_adj : ¬ G.Adj x.1 z.1 := by
    intro hadj
    rcases hP1mem.2.2.2 x hxC₁ z hadj with hz1 | hzc1
    · exact 𝒢.mp                    hdisj21 hzC₂ hz1
    · exact hc₁_not_C₂ (hzc1 ▸ hzC₂)
  -- Show `H - {x, z}` is connected (every `w ∈ W \ {x, z}` reaches `c₁`).
  have hc₁x : c₁ ≠ x := fun h => hP1mem.1 (h ▸ hxC₁)
  have hc₁z : c₁ ≠ z := fun h => hc₁_not_C₂ (h ▸ hzC₂)
  have hH_xz_reach : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
      (H.induce {u : W | u ≠ x ∧ u ≠ z}).Reachable ⟨w, hwx, hwz⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
    intro w hwx hwz
    by_cases hwC₁ : w ∈ C₁
    · -- Walk in `H - x` from `w ∈ C₁` to `c₁` stays in `C₁ ∪ {c₁}`, hence avoids `z`.
      obtain ⟨p⟩ := (hC₁_nocut x hxC₁) ⟨w, hwx⟩ ⟨c₁, hc₁x⟩
      have hne_z_of_in : ∀ t : W, (t ∈ C₁ ∨ t = c₁) → t ≠ z := by
        intro t ht htz
        rcases ht with h1 | h1
        · exact 𝒢.mp                    hdisj21 hzC₂ (htz ▸ h1)
        · exact hc₁z (h1.symm.trans htz)
      have aux : ∀ u v : {t : W | t ≠ x}, (q : (H.induce {t : W | t ≠ x}).Walk u v) →
          v = ⟨c₁, hc₁x⟩ → (hu : u.1 ∈ C₁ ∨ u.1 = c₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, u.2, hne_z_of_in u.1 hu⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, u.2, hne_z_of_in u.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have huC : u'.1 ∈ C₁ := hu.resolve_right huc
            have hv : v'.1 ∈ C₁ ∨ v'.1 = c₁ := hP1mem.2.2.2 u'.1 huC v'.1 huv
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ ⟨v'.1, v'.2, hne_z_of_in v'.1 hv⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwx⟩ ⟨c₁, hc₁x⟩ p rfl (Or.inl hwC₁)
    · -- Walk in `H - z` from `w ∉ C₁` to `c₁` never enters `C₁` before hitting `c₁`, hence avoids `x`.
      obtain ⟨p⟩ := (hC₂_nocut z hzC₂) ⟨w, hwz⟩ ⟨c₁, hc₁z⟩
      have hne_x_of_out : ∀ t : W, t ∉ C₁ → t ≠ x := fun t ht htx => ht (htx ▸ hxC₁)
      have aux : ∀ u v : {t : W | t ≠ z}, (q : (H.induce {t : W | t ≠ z}).Walk u v) →
          v = ⟨c₁, hc₁z⟩ → (hu : u.1 ∉ C₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, hne_x_of_out u.1 hu, u.2⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, hne_x_of_out u.1 hu, u.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have hv : v'.1 ∉ C₁ := by
              intro hvC
              rcases hP1mem.2.2.2 v'.1 hvC u'.1 huv.symm with huC | rfl
              · exact hu huC
              · exact huc rfl
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ ⟨v'.1, hne_x_of_out v'.1 hv, v'.2⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwz⟩ ⟨c₁, hc₁z⟩ p rfl hwC₁
  -- Lift connectedness from `H - {x, z}` to `G - {x.1, z.1}` using `3 ≤ deg(a)`.
  refine ⟨a, x.1, z.1, hxz_val, hax, haz, hnot_adj, ?_⟩
  have hc₁_mem : c₁.1 ≠ x.1 ∧ c₁.1 ≠ z.1 :=
    ⟨fun h => hc₁x (Subtype.ext h), fun h => hc₁z (Subtype.ext h)⟩
  have hne_Gxz : Nonempty {v : V | v ≠ x.1 ∧ v ≠ z.1} := ⟨⟨c₁.1, hc₁_mem⟩⟩
  have hreach_c₁ : ∀ v : {v : V | v ≠ x.1 ∧ v ≠ z.1},
      (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable v ⟨c₁.1, hc₁_mem⟩ := by
    have hlift : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
        (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable
          ⟨w.1, fun h => hwx (Subtype.ext h), fun h => hwz (Subtype.ext h)⟩ ⟨c₁.1, hc₁_mem⟩ := by
      intro w hwx hwz
      obtain ⟨p⟩ := hH_xz_reach w hwx hwz
      have aux : ∀ u v : {t : W | t ≠ x ∧ t ≠ z},
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Walk u v →
          (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Reachable
            ⟨u.1.1, fun h => u.2.1 (Subtype.ext h), fun h => u.2.2 (Subtype.ext h)⟩
            ⟨v.1.1, fun h => v.2.1 (Subtype.ext h), fun h => v.2.2 (Subtype.ext h)⟩ := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u' v' _ huv _ ih =>
          have hGadj : G.Adj u'.1.1 v'.1.1 := by simpa [hH] using huv
          exact (Adj.reachable (show (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
            ⟨u'.1.1, fun h => u'.2.1 (Subtype.ext h), fun h => u'.2.2 (Subtype.ext h)⟩
            ⟨v'.1.1, fun h => v'.2.1 (Subtype.ext h), fun h => v'.2.2 (Subtype.ext h)⟩
            from hGadj)).trans ih
      exact aux _ _ p
    intro ⟨v, hvx, hvz⟩
    by_cases hva : v = a
    · subst hva
      have hex_nb : ∃ u, G.Adj v u ∧ u ≠ x.1 ∧ u ≠ z.1 := by
        by_contra hno
        push Not at hno
        have hsub : 𝒦.filter           (G.Adj v) ⊆ {x.1, z.1} := by
          intro u hu
          simp only [𝒜                , 𝒪              , true_and] at hu
          by_cases h1 : u = x.1
          · simp [h1]
          · simp [hno u hu h1]
        have h1 := (𝒰                   hsub).trans 𝓰                 
        have hlow := hmin v; rw [dg_eq_card] at hlow
        omega
      obtain ⟨u, hvu, hux, huz⟩ := hex_nb
      have hua : u ≠ v := (G.ne_of_adj hvu).symm
      have hstep : (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
          ⟨v, hvx, hvz⟩ ⟨u, hux, huz⟩ := hvu
      exact (Adj.reachable hstep).trans
        (hlift ⟨u, hua⟩ (fun h => hux (congrArg Subtype.val h))
          (fun h => huz (congrArg Subtype.val h)))
    · exact hlift ⟨v, hva⟩ (fun h => hvx (congrArg Subtype.val h))
        (fun h => hvz (congrArg Subtype.val h))
  exact ⟨fun u v => (hreach_c₁ u).trans (hreach_c₁ v).symm⟩


private def ListColorable (G : SimpleGraph V) (L : V → Finset (Fin 5)) : Prop :=
  ∃ c : V → Fin 5, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pick_outside {A B : Finset (Fin 5)} (h : B.card < A.card) :
    ∃ k ∈ A, k ∉ B := by
  by_contra! hsub
  exact (not_le_of_gt h) (𝒰                   hsub)

private lemma complete_greedy (G : SimpleGraph V) (L : V → Finset (Fin 5))
    (hdeg : ∀ v, dg G v ≤ (L v).card) (T : Finset V) (r : V) (hr : r ∈ T)
    (hc : (G.induce (T : Set V)).Connected) (c₀ : V → Fin 5)
    (h₀ : ∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v)
    (hL₀ : ∀ v ∉ T, c₀ v ∈ L v)
    (hfinish : ∀ c : V → Fin 5, (∀ v ∉ T, c v = c₀ v) →
      ∃ k ∈ L r, ∀ u, G.Adj r u → k ≠ c u) : ListColorable G L := by
  classical
  obtain ⟨c, hout, hL, hproper⟩ := color_connected_to_root G L r T.card T rfl hr
    (fun v hv => hc ⟨r, hr⟩ ⟨v, hv⟩) (fun v _ _ => hdeg v) c₀ h₀
  obtain ⟨k, hk, hfree⟩ := hfinish c hout
  refine ⟨𝒾               c r k, ?_, ?_⟩
  · intro v
    by_cases h : v = r
    · subst v; simpa using hk
    · rw [𝒯                     h]
      by_cases hv : v ∈ T
      · exact hL v hv h
      · rw [hout v hv]; exact hL₀ v hv
  · intro u v huv
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact (huv.ne (hu.trans hv.symm)).elim
    · subst u; simpa [hv] using hfree v huv
    · subst v; simpa [hu] using (hfree u huv.symm).symm
    · simpa [hu, hv] using hproper u v huv hu hv

private lemma drop_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin 5)) (c : V → Fin 5) {r x : V}
    (hdeg : dg G r ≤ (L r).card) (hrx : G.Adj r x)
    (hdrop : c x ∉ L r ∨ ∃ z, x ≠ z ∧ G.Adj r z ∧ c x = c z) :
    ∃ k ∈ L r, ∀ u, G.Adj r u → k ≠ c u := by
  let N := G.neighborFinset r
  have hx : x ∈ N := (G.mem_neighborFinset _ _).mpr hrx
  have hcard : ((N.erase x).image c).card < (L r).card := by
    have := 𝒽                    (s := N.erase x) (f := c)
    have hpos := 𝒳.mpr               ⟨x, hx⟩
    rw [𝒥                        hx] at this
    have hN : N.card = dg G r := by
      dsimp only [N]; rw [neighborFinset_eq_filter, dg_eq_card]
    omega
  obtain ⟨k, hk, hnot⟩ := pick_outside hcard
  have hfree u (hu : u ≠ x) (hru : G.Adj r u) : k ≠ c u := by
    rintro rfl
    exact hnot (𝓃                       _ (𝒞.mpr               
      ⟨hu, (G.mem_neighborFinset _ _).mpr hru⟩))
  refine ⟨k, hk, fun u hu => ?_⟩
  by_cases he : u = x
  · subst u
    rcases hdrop with h | ⟨z, hxz, hrz, e⟩
    · exact fun hkc => h (hkc ▸ hk)
    · rw [e]; exact hfree z hxz.symm hrz
  · exact hfree u he hu

/-- A non-colourable degree-list assignment on a 2-connected graph has
equal lists. When those lists have at least three colours the block is complete. -/
private lemma bad_block (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin 5))
    (hdeg : ∀ v, dg G v ≤ (L v).card) (hc : G.Connected)
    (h2 : ∀ x : V, (G.induce {w | w ≠ x}).Connected)
    (h₃ : ∃ v, 3 ≤ (L v).card) (hn : ¬ ListColorable G L) :
    (∀ x y, L x = L y) ∧ (∀ x y : V, x ≠ y → G.Adj x y) := by
  classical
  have mono {x y : V} (hxy : G.Adj x y) : L x ⊆ L y := by
    intro k hk
    by_contra hky
    let T := (𝒦           : Finset V).erase x
    have heq : (T : Set V) = {v | v ≠ x} := by ext v; simp [T]
    have hy : y ∈ T := 𝒞.mpr                ⟨hxy.ne.symm, 𝒪               _⟩
    apply hn
    apply complete_greedy G L hdeg T y hy (heq ▸ h2 x) (fun _ => k)
    · intro u hu v hv huv
      simp only [T, 𝒞               , 𝒪              , and_true, not_not] at hu hv
      exact (huv.ne (hu.trans hv.symm)).elim
    · intro v hv
      simp only [T, 𝒞               , 𝒪              , and_true, not_not] at hv
      simpa only [hv] using hk
    · intro c hout
      have hcx : c x = k := hout x (𝓎                   _ _)
      exact drop_neighbor G L c (hdeg y) hxy.symm (Or.inl (hcx ▸ hky))
  have eqL (x y : V) : L x = L y := by
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => rfl
    | cons h _ ih => exact (𝓔                      (mono h) (mono h.symm)).trans ih
  refine ⟨eqL, ?_⟩
  have full (r : V) : (L r).card ≤ dg G r := by
    by_contra! h
    apply hn
    have hconn : (G.induce ((𝒦           : Finset V) : Set V)).Connected := by
      have : Nonempty ((𝒦           : Finset V) : Set V) :=
        ⟨⟨r, 𝒪               _⟩⟩
      exact ⟨fun u v => induce_reachable_of_base_walk (hc u.1 v.1).some
        (fun _ _ => 𝒪               _)⟩
    apply complete_greedy G L hdeg 𝒦           r (𝒪               _) hconn (fun _ => 0)
    · intro u hu; exact (hu (𝒪               _)).elim
    · intro u hu; exact (hu (𝒪               _)).elim
    · intro c _
      have hcard : ((G.neighborFinset r).image c).card < (L r).card := by
        apply lt_of_le_of_lt 𝒽                   
        rwa [neighborFinset_eq_filter, ← dg_eq_card]
      obtain ⟨k, hk, hnot⟩ := pick_outside hcard
      exact ⟨k, hk, fun u hu e => hnot (e ▸ 𝓃                       c
        ((G.mem_neighborFinset r u).mpr hu))⟩
  by_contra! hnon
  obtain ⟨v, hv⟩ := h₃
  have hmin (x : V) : 3 ≤ dg G x := (eqL v x ▸ hv).trans (full x)
  have hcV : 3 ≤ 𝓀            V := by
    have h := G.degree_lt_card_verts v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← dg_eq_card] at h
    exact (hmin v).trans h.le
  obtain ⟨y, x, z, hxz, hyx, hyz, hxz', hconn⟩ :=
    exists_good_cherry G hc hcV hmin hnon h2
  obtain ⟨k, hk⟩ := 𝒳.mp               (show 0 < (L x).card by rw [← eqL v x]; omega)
  let T := (𝒦.erase           x).erase z
  have heq : (T : Set V) = {w | w ≠ x ∧ w ≠ z} := by ext w; simp [T]
  apply hn
  apply complete_greedy G L hdeg T y (by simp [T, hyx.ne, hyz.ne]) (heq ▸ hconn) (fun _ => k)
  · intro u hu v hv huv
    have hout (w : V) (hw : w ∉ T) : w = x ∨ w = z := by
      by_cases hz : w = z
      · exact Or.inr hz
      · exact Or.inl (by simpa [T,hz] using hw)
    rcases hout u hu with rfl | rfl <;> rcases hout v hv with rfl | rfl
    · exact (huv.ne rfl).elim
    · exact (hxz' huv).elim
    · exact (hxz' huv.symm).elim
    · exact (huv.ne rfl).elim
  · intro w _; exact eqL x w ▸ hk
  · intro c hout
    have hcx : c x = k := hout x (by simp [T])
    have hcz : c z = k := hout z (by simp [T])
    exact drop_neighbor G L c (hdeg y) hyx (Or.inr ⟨z, hxz, hyz, hcx.trans hcz.symm⟩)
end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private def EndSet (G : SimpleGraph V) (L : Finset V) (c : V) (C : Finset V) : Prop :=
  c ∈ L ∧ c ∉ C ∧ C.Nonempty ∧ C ⊆ L ∧
  ∀ x ∈ C, ∀ y ∈ L, G.Adj x y → y ∈ C ∨ y = c

private lemma end_block (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V)
    (hL : 2 ≤ L.card) (hmin : ∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card) :
    ∃ c C, EndSet G L c C ∧
      (∀ x ∈ insert c C, (G.induce (((insert c C).erase x : Finset V) : Set V)).Connected) ∧
      4 ≤ (insert c C).card := by
  classical
  obtain ⟨a, ha⟩ := 𝒳.mp               (by omega : 0 < L.card)
  let pairs := (𝒦           : Finset (V × Finset V)).filter fun p => EndSet G L p.1 p.2
  have hp : (a, L.erase a) ∈ pairs := by
    refine 𝒜.mpr                 ⟨𝒪               _, ha, 𝓎                   _ _,
      𝒳.mp               (by rw [𝒥                        ha]; omega), 𝓉                   _ _, ?_⟩
    intro x hx y hy _
    by_cases h : y = a
    · exact Or.inr h
    · exact Or.inl (𝒞.mpr                ⟨h, hy⟩)
  obtain ⟨⟨c,C⟩, hC, hleast⟩ := 𝓘                       pairs (fun p => p.2.card) ⟨_, hp⟩
  have hE : EndSet G L c C := (𝒜.mp                 hC).2
  let B := insert c C
  have hsize : 4 ≤ B.card := by
    obtain ⟨v,hv⟩ := hE.2.2.1
    have hsub : L.filter (G.Adj v) ⊆ B.erase v := by
      intro w hw
      obtain ⟨hwL, h⟩ := 𝒜.mp                 hw
      refine 𝒞.mpr                ⟨h.ne.symm, ?_⟩
      rcases hE.2.2.2.2 v hv w hwL h with hw | rfl
      · exact 𝒴                        hw
      · exact 𝓊                      _ _
    have := 𝒰                   hsub
    rw [𝒥                        (𝒴                        hv : v ∈ B)] at this
    have := hmin v (hE.2.2.2.1 hv)
    dsimp only [B] at *
    omega
  refine ⟨c, C, hE, ?_, hsize⟩
  intro x hx
  let T := B.erase x
  have hT : 0 < T.card := by
    change 0 < (B.erase x).card
    rw [𝒥                        (show x ∈ B from hx)]
    omega
  have : Nonempty (T : Set V) := by
    obtain ⟨w,hw⟩ := 𝒳.mp               hT
    exact ⟨⟨w,hw⟩⟩
  let J := G.induce (T : Set V)
  change J.Connected
  by_contra hn
  obtain ⟨u,v,huv,hanchor⟩ : ∃ u v : (T : Set V), ¬ J.Reachable u v ∧ (c ∈ T → v.1 = c) := by
    by_cases hcT : c ∈ T
    · by_contra! h
      exact hn ⟨fun u v => by
        have huc : J.Reachable u ⟨c,hcT⟩ := by by_contra hh; exact (h u ⟨c,hcT⟩ hh).2 rfl
        have hvc : J.Reachable v ⟨c,hcT⟩ := by by_contra hh; exact (h v ⟨c,hcT⟩ hh).2 rfl
        exact huc.trans hvc.symm⟩
    · by_contra! h
      exact hn ⟨fun u v => by by_contra hh; exact hcT (h u v hh).1⟩
  let D := T.filter fun w => ∃ hw : w ∈ T, J.Reachable u ⟨w,hw⟩
  have hu : u.1 ∈ D := 𝒜.mpr                 ⟨u.2, u.2, Reachable.refl _⟩
  have hv : v.1 ∉ D := fun h => huv (𝒜.mp                 h).2.choose_spec
  have hcD : c ∉ D := by
    intro h
    exact hv (hanchor (𝒜.mp                 h).1 ▸ h)
  have hDC : D ⊆ C := by
    intro w hw
    have hwB := 𝒬                       (𝒜.mp                 hw).1
    exact (𝒶.mp                 hwB).resolve_left (fun e => hcD (e ▸ hw))
  have hstrict : D ⊂ C := by
    apply 𝒵.mpr                           
    refine ⟨hDC, ?_⟩
    intro heq
    by_cases hxc : x = c
    · have hvc : v.1 ≠ c := fun h => (𝒞.mp                v.2).1 (h.trans hxc.symm)
      have hvC := (𝒶.mp                 (𝒬                       v.2)).resolve_left hvc
      exact hv (heq ▸ hvC)
    · have hxC := (𝒶.mp                 hx).resolve_left hxc
      have hxD : x ∈ D := heq ▸ hxC
      exact 𝓎                   x B (𝒜.mp                 hxD).1
  have hnew : EndSet G L x D := by
    refine ⟨?_, fun h => 𝓎                   x B (𝒜.mp                 h).1,
      ⟨_,hu⟩, hDC.trans hE.2.2.2.1, ?_⟩
    · rcases 𝒶.mp                 hx with rfl | h
      · exact hE.1
      · exact hE.2.2.2.1 h
    · intro w hw y hy hwy
      by_cases hyx : y = x
      · exact Or.inr hyx
      · have hyB : y ∈ B := by
          rcases hE.2.2.2.2 w (hDC hw) y hy hwy with h | rfl
          · exact 𝒴                        h
          · exact 𝓊                      _ _
        have hyT : y ∈ T := 𝒞.mpr                ⟨hyx,hyB⟩
        obtain ⟨hwT,hwreach⟩ := (𝒜.mp                 hw).2
        exact Or.inl (𝒜.mpr                 ⟨hyT, hyT, hwreach.trans
          (Adj.reachable (show J.Adj ⟨w,hwT⟩ ⟨y,hyT⟩ from hwy))⟩)
  exact (not_le_of_gt (𝓂                   hstrict)) (hleast (x,D)
    (𝒜.mpr                 ⟨𝒪               _, hnew⟩))

end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private def ProperOn (G : SimpleGraph V) (f : V → Fin 5) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

private def Feasible (G : SimpleGraph V) (H S : Finset V) : Prop :=
  ∃ f : V → Fin 5, ProperOn G f S ∧ 𝓯         f (H : Set V)

/-- Fix distinct colours on the high vertices. In a minimal non-colourable
set containing them, all neighbours of every low vertex are still present. -/
private lemma critical_frame (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hH : H.card ≤ 2) (hlow : ∀ v ∉ H, G.degree v = 5) (hn : ¬ G.Colorable 5) :
    ∃ U : Finset V, H ⊆ U ∧ ¬ Feasible G H U ∧
      (∀ x ∈ U \ H, Feasible G H (U.erase x)) ∧
      (∀ x ∈ U \ H, ∀ y, G.Adj x y → y ∈ U) ∧
      2 ≤ (U \ H).card ∧ (∀ x ∈ U \ H, 3 ≤ ((U \ H).filter (G.Adj x)).card) := by
  classical
  let P := (𝒦           : Finset (Finset V)).filter fun U => H ⊆ U ∧ ¬ Feasible G H U
  have hp : (𝒦           : Finset V) ∈ P := by
    refine 𝒜.mpr                 ⟨𝒪               _, 𝓜                  _, ?_⟩
    rintro ⟨f,hf,_⟩
    exact hn ⟨Coloring.mk f (fun h => hf _ (𝒪               _) _ (𝒪               _) h)⟩
  obtain ⟨U,hu,hsmall⟩ := 𝓘                       P 𝓩           ⟨_,hp⟩
  obtain ⟨hHU,hbad⟩ := (𝒜.mp                 hu).2
  have hcrit (x : V) (hx : x ∈ U \ H) : Feasible G H (U.erase x) := by
    by_contra hb
    have hh : H ⊆ U.erase x := fun v hv => 𝒞.mpr               
      ⟨fun e => (𝒩.mp                hx).2 (e ▸ hv),hHU hv⟩
    have hle := hsmall (U.erase x) (𝒜.mpr                 ⟨𝒪               _,hh,hb⟩)
    exact (not_le_of_gt (𝓂                   (𝓪                    (𝒩.mp                hx).1))) hle
  have hclosed (x : V) (hx : x ∈ U \ H) : G.neighborFinset x ⊆ U := by
    let N := U.filter (G.Adj x)
    have h5 : 5 ≤ N.card := by
      by_contra! h
      obtain ⟨f,hf,hinj⟩ := hcrit x hx
      obtain ⟨k,hk⟩ : ∃ k : Fin 5, k ∉ N.image f := by
        by_contra! hall
        have hle := 𝒰                   (show (𝒦           : Finset (Fin 5)) ⊆ N.image f from fun k _ => hall k)
        simp only [𝓌               ,𝓍               ] at hle
        have := 𝒽                    (s := N) (f := f)
        omega
      let g := 𝒾               f x k
      have hfree v (hv : v ∈ U) (ha : G.Adj x v) : k ≠ f v :=
        fun e => hk (e ▸ 𝓃                       f (𝒜.mpr                 ⟨hv,ha⟩))
      apply hbad
      refine ⟨g, ?_, ?_⟩
      · intro v hv w hw hvw
        by_cases h₁ : v = x <;> by_cases h₂ : w = x
        · exact (hvw.ne (h₁.trans h₂.symm)).elim
        · subst v; simpa [g,h₂] using hfree w hw hvw
        · subst w; simpa [g,h₁] using (hfree v hv hvw.symm).symm
        · simpa [g,h₁,h₂] using hf v (𝒞.mpr                ⟨h₁,hv⟩) w (𝒞.mpr                ⟨h₂,hw⟩) hvw
      · intro v hv w hw e
        have h₁ : v ≠ x := fun h => (𝒩.mp                hx).2 (h ▸ hv)
        have h₂ : w ≠ x := fun h => (𝒩.mp                hx).2 (h ▸ hw)
        exact hinj hv hw (by simpa [g,h₁,h₂] using e)
    have hsub : N ⊆ G.neighborFinset x := fun v hv => (G.mem_neighborFinset _ _).mpr (𝒜.mp                 hv).2
    have he := 𝓙                              hsub (by
      rw [card_neighborFinset_eq_degree,hlow x (𝒩.mp                hx).2]; exact h5)
    rw [← he]
    exact 𝒻                    _ _
  have hmin (x : V) (hx : x ∈ U \ H) : 3 ≤ ((U \ H).filter (G.Adj x)).card := by
    have hsub : G.neighborFinset x ⊆ (U \ H).filter (G.Adj x) ∪ H := by
      intro v hv
      by_cases h : v ∈ H
      · exact 𝓁                      _ h
      · exact 𝒿                     _ (𝒜.mpr                
          ⟨𝒩.mpr                ⟨hclosed x hx hv,h⟩,(G.mem_neighborFinset _ _).mp hv⟩)
    have hle := (𝒰                   hsub).trans (𝓾                    _ _)
    rw [card_neighborFinset_eq_degree, hlow x (𝒩.mp                hx).2] at hle
    omega
  have hne : (U \ H).Nonempty := by
    by_contra! he
    have heq : U = H := 𝓔                      (𝔤.mp                               
      he) hHU
    have hle : 𝓀            H ≤ 𝓀            (Fin 5) := by simp; omega
    obtain ⟨e⟩ := 𝓐                                      hle
    let f (v : V) := if h : v ∈ H then e ⟨v,h⟩ else 0
    have hf : 𝓯         f (H : Set V) := by
      intro x hx y hy h
      change x ∈ H at hx
      change y ∈ H at hy
      simp only [f,dif_pos hx,dif_pos hy] at h
      exact congrArg Subtype.val (e.injective h)
    exact hbad ⟨f, fun x hx y hy h => fun eq => h.ne (hf (heq ▸ hx) (heq ▸ hy) eq),hf⟩
  obtain ⟨x,hx⟩ := hne
  have := (hmin x hx).trans (𝓦                     _ _)
  exact ⟨U,hHU,hbad,hcrit,fun x hx y hy => hclosed x hx ((G.mem_neighborFinset _ _).mpr hy),
    by omega,hmin⟩
end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]




private lemma palette_room {p i : ℕ} (hi : i < 6 - p) : p ≤ 5 - i := by omega

/-- If two boundary vertices of a six-vertex set can be given suitable colours,
the vertices joined to every other vertex in the set can be coloured injectively. -/
private lemma reduce_six (G : SimpleGraph V) [DecidableRel G.Adj] (K X : Finset V)
    (hX : X ⊆ K) (hp : 3 ≤ X.card) (hK : K.card = 6)
    (hsat : ∀ x ∈ X, ∀ w, G.Adj x w ↔ w ∈ K ∧ w ≠ x)
    {s t : V} (hs : s ∈ K \ X) (ht : t ∈ K \ X) (hst : s ≠ t)
    (hmissing : ¬ G.Adj s t) (hmax : ∀ v, G.degree v ≤ 7)
    (hsum : G.degree s + G.degree t ≤ 8 + X.card)
    (hcrit : (G.induce {w : V | w ≠ s}).Colorable 5) : G.Colorable 5 := by
  classical
  obtain ⟨col⟩ := hcrit
  let f (v : V) := if h : v = s then (0 : Fin 5) else col ⟨v,h⟩
  let U := insert s (insert t X)
  let N := K \ X
  let E (v : V) := (G.neighborFinset v) \ U
  let A (v : V) := 𝒦           \ (E v).image f
  have havail (z : V) (hz : z ∈ K \ X) : 5 + X.card ≤ (A z).card + G.degree z := by
    have hsub : X ⊆ G.neighborFinset z := by
      intro x hx
      exact (G.mem_neighborFinset _ _).mpr (((hsat x hx z).mpr
        ⟨(𝒩.mp                hz).1, fun h => (𝒩.mp                hz).2 (h ▸ hx)⟩).symm)
    have hdis : Disjoint X (E z) := 𝒢.mpr                    fun x hx hxe =>
      (𝒩.mp                hxe).2 (𝒴                        (𝒴                        hx))
    have hbound := 𝒰                   (𝓫                   hsub
      (𝓬                   : E z ⊆ G.neighborFinset z))
    rw [𝒲                             hdis, card_neighborFinset_eq_degree] at hbound
    have hcA : (A z).card = 5 - ((E z).image f).card := by simp [A, 𝓋                          ]
    have := 𝒽                    (s := E z) (f := f)
    omega
  have hAs := havail s hs
  have hAt := havail t ht
  have hspos := hmax s
  have htpos := hmax t
  obtain ⟨ks₀,hks₀⟩ := 𝒳.mp               (by omega : 0 < (A s).card)
  obtain ⟨kt₀,hkt₀⟩ := 𝒳.mp               (by omega : 0 < (A t).card)
  have hN : N.card = 6 - X.card := by simp [N, 𝓋                           hX, hK]
  have choose_colors : ∃ ks ∈ A s, ∃ kt ∈ A t,
      ks = kt ∨ ∃ w ∈ N, w ≠ s ∧ w ≠ t ∧ (ks = f w ∨ kt = f w) := by
    by_cases h : Disjoint (A s) (A t)
    · have hsize := 𝔯                   (A s ∪ A t)
      rw [𝒲                             h, 𝓍               ] at hsize
      have hfull : A s ∪ A t = 𝒦           := by
        apply 𝔫                     
        rw [𝒲                             h, 𝓍               ]
        omega
      have hp3 : X.card = 3 := by omega
      have hn3 : N.card = 3 := by rw [hN,hp3]
      obtain ⟨w, hw⟩ := 𝒳.mp               (show 0 < ((N.erase s).erase t).card by
        rw [𝒥                        (𝒞.mpr                ⟨hst.symm,ht⟩), 𝒥                        (show s ∈ N from hs),hn3]
        decide)
      obtain ⟨hwt,hws,hwN⟩ := (show w ≠ t ∧ w ≠ s ∧ w ∈ N by simpa [and_assoc] using hw)
      have := 𝒱.mp                (show f w ∈ A s ∪ A t by rw [hfull]; exact 𝒪               _)
      rcases this with hk | hk
      · exact ⟨f w,hk,kt₀,hkt₀,Or.inr ⟨w,hwN,hws,hwt,Or.inl rfl⟩⟩
      · exact ⟨ks₀,hks₀,f w,hk,Or.inr ⟨w,hwN,hws,hwt,Or.inr rfl⟩⟩
    · obtain ⟨k, hk, hk'⟩ := 𝔥.mp                       h
      exact ⟨k,hk,k,hk',Or.inl rfl⟩
  obtain ⟨ks,hks,kt,hkt,hcollision⟩ := choose_colors
  let g (v : V) := if v = s then ks else if v = t then kt else f v
  have hfree {z k} (hk : k ∈ A z) {w} (hz : G.Adj z w) (hw : w ∉ U) : k ≠ f w := by
    intro he
    exact (𝒩.mp                hk).2 (he ▸ 𝓃                       f
      (𝒩.mpr                ⟨(G.mem_neighborFinset _ _).mpr hz,hw⟩))
  have hg : ∀ u ∉ X, ∀ v ∉ X, G.Adj u v → g u ≠ g v := by
    intro u hu v hv huv
    by_cases hus : u = s
    · subst u
      have hvs := huv.ne.symm
      have hvt : v ≠ t := fun h => hmissing (h ▸ huv)
      simpa only [g, if_pos, if_neg hvs, if_neg hvt] using hfree hks huv (by simp [U,hvs,hvt,hv])
    by_cases hut : u = t
    · subst u
      have hvt := huv.ne.symm
      have hvs : v ≠ s := fun h => hmissing (h ▸ huv.symm)
      simpa only [g, if_neg hst.symm, if_pos, if_neg hvs, if_neg hvt] using
        hfree hkt huv (by simp [U,hvs,hvt,hv])
    by_cases hvs : v = s
    · subst v
      simpa only [g, if_pos, if_neg hus, if_neg hut] using
        (hfree hks huv.symm (by simp [U,hus,hut,hu])).symm
    by_cases hvt : v = t
    · subst v
      simpa only [g, if_neg hst.symm, if_pos, if_neg hus, if_neg hut] using
        (hfree hkt huv.symm (by simp [U,hus,hut,hu])).symm
    simpa only [g,if_neg hus,if_neg hut,if_neg hvs,if_neg hvt,f,dif_neg hus,dif_neg hvs] using
      col.valid (show (G.induce {w : V | w ≠ s}).Adj ⟨u,hus⟩ ⟨v,hvs⟩ from huv)
  have hdup : ∃ z ∈ N, ∃ w ∈ N, z ≠ w ∧ g z = g w := by
    rcases hcollision with e | ⟨w,hw,hws,hwt,hsw | htw⟩
    · exact ⟨s,hs,t,ht,hst,by simp [g,hst.symm,e]⟩
    · exact ⟨s,hs,w,hw,hws.symm,by simp [g,hws,hwt,hsw]⟩
    · exact ⟨t,ht,w,hw,hwt.symm,by simp [g,hws,hwt,hst.symm,htw]⟩
  let P := 𝒦           \ N.image g
  have hP : X.card ≤ P.card := by
    obtain ⟨z,hz,w,hw,hzw,he⟩ := hdup
    have hfail : ¬ 𝓯         g (N : Set V) := fun h => hzw (h hz hw he)
    have him : (N.image g).card < N.card := lt_of_le_of_ne 𝒽                   
      (fun hh => hfail (𝔲.mp                     hh))
    dsimp only [P]
    rw [𝓋                           (𝓜                  _),𝓌               ,𝓍               ]
    exact palette_room (hN ▸ him)
  obtain ⟨e⟩ : Nonempty (X ↪ P) := 𝓐                                      (by simpa using hP)
  let F (v : V) := if h : v ∈ X then (e ⟨v,h⟩).1 else g v
  have cross {u v} (hu : u ∈ X) (hv : v ∉ X) (huv : G.Adj u v) : F u ≠ F v := by
    simp only [F, dif_pos hu, dif_neg hv]
    intro he
    have hN' : v ∈ N := 𝒩.mpr                ⟨((hsat u hu v).mp huv).1,hv⟩
    exact (𝒩.mp                (e ⟨u,hu⟩).2).2 (he ▸ 𝓃                       g hN')
  refine ⟨Coloring.mk F (fun {u v} huv => ?_)⟩
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · intro h
    simp only [F,dif_pos hu,dif_pos hv] at h
    exact huv.ne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · exact cross hu hv huv
  · exact (cross hv hu huv.symm).symm
  · simpa only [F,dif_neg hu,dif_neg hv] using hg u hu v hv huv

end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dg_induce_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : (S : Set V)) [DecidablePred (G.Adj v.1)] :
    dg (G.induce (S : Set V)) v = (S.filter (G.Adj v.1)).card := by
  classical
  rw [dg_eq_card]
  have hbij : (𝒦.filter           ((G.induce (S : Set V)).Adj v)).image Subtype.val =
      S.filter (G.Adj v.1) := by
    ext x
    simp only [𝒹               , 𝒜                , 𝒪              , true_and,
      comap_adj, 𝔐                             ]
    constructor
    · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact ⟨hy, hadj⟩
    · rintro ⟨hx, hadj⟩; exact ⟨⟨x, hx⟩, hadj, rfl⟩
  rw [← hbij, 𝔱                              _ Subtype.val_injective]

/-- A non-colourable low end block is complete. Its non-cut vertices have
equal lists, hence identical neighbours in the distinctly coloured high set. -/
private lemma extract_six (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (hH : H.card ≤ 2) (hlow : ∀ v ∉ H, G.degree v = 5) (hn : ¬ G.Colorable 5) :
    ∃ (K C : Finset V) (c : V), K.card = 6 ∧ 3 ≤ C.card ∧ C ⊆ K ∧
      K \ C ⊆ insert c H ∧ (∀ x ∈ C, ∀ w, G.Adj x w ↔ w ∈ K ∧ w ≠ x) := by
  classical
  obtain ⟨U,hHU,hbad,hcrit,hclosed,hsize,hmin⟩ := critical_frame G H hH hlow hn
  obtain ⟨c,C,hC,hconn,hfour⟩ := end_block G (U \ H) hsize hmin
  let B := insert c C
  have hB : B ⊆ U \ H := 𝓽                    hC.1 hC.2.2.2.1
  obtain ⟨r, hr⟩ := hC.2.2.1
  have hrB : r ∈ B := 𝒴                        hr
  obtain ⟨f,hf,hinj⟩ := hcrit r (hB hrB)
  let W := (B : Set V)
  let J := G.induce W
  let E (v : V) := (U \ B).filter (G.Adj v)
  let A (x : W) := 𝒦           \ (E x.1).image f
  have haway {v : V} (hv : v ∈ C) : E v ⊆ H := by
    intro w hw
    obtain ⟨hwU,hvw⟩ := 𝒜.mp                 hw
    obtain ⟨hwU,hwB⟩ := 𝒩.mp                hwU
    by_contra hwH
    rcases hC.2.2.2.2 v hv w (𝒩.mpr                ⟨hwU,hwH⟩) hvw with h | h
    · exact hwB (𝒴                        h)
    · exact hwB (h ▸ 𝓊                      _ _)
  have hcA (v : W) : (A v).card = 5 - ((E v.1).image f).card := by
    dsimp only [A]
    rw [𝓋                           (𝓜                  _),𝓌               ,𝓍               ]
  have hdeg (v : W) : dg J v ≤ (A v).card := by
    have hdis : Disjoint (B.filter (G.Adj v.1)) (E v.1) :=
      𝒢.mpr                    fun w hw he => (𝒩.mp                (𝒜.mp                 he).1).2
        (𝒜.mp                 hw).1
    have hsub : B.filter (G.Adj v.1) ∪ E v.1 ⊆ G.neighborFinset v.1 :=
      𝓫                   (fun w h => (G.mem_neighborFinset _ _).mpr (𝒜.mp                 h).2)
        (fun w h => (G.mem_neighborFinset _ _).mpr (𝒜.mp                 h).2)
    have hbound := 𝒰                   hsub
    rw [𝒲                             hdis,card_neighborFinset_eq_degree,
      hlow _ (𝒩.mp                (hB v.2)).2] at hbound
    have := 𝒽                    (s := E v.1) (f := f)
    rw [hcA, show dg J v = (B.filter (G.Adj v.1)).card from dg_induce_eq G B v]
    omega
  have h2 (x : W) : (J.induce {w | w ≠ x}).Connected := by
    let T := B.erase x.1
    let inc : G.induce (T : Set V) →g J.induce {w | w ≠ x} := {
      toFun := fun v => ⟨⟨v.1,𝒬                       v.2⟩,
        fun h => (𝒞.mp                v.2).1 (congrArg Subtype.val h)⟩
      map_rel' := fun h => h }
    exact (hconn x.1 x.2).map inc (fun v =>
      ⟨⟨v.1.1,𝒞.mpr                ⟨fun h => v.2 (Subtype.ext h),v.1.2⟩⟩,rfl⟩)
  have hJ : J.Connected := by
    have : Nonempty W := ⟨⟨r,hrB⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨x,hxB,hxu,hxv⟩ : ∃ x ∈ B, x ≠ u.1 ∧ x ≠ v.1 := by
      by_contra! h
      have hsub : B ⊆ {u.1,v.1} := by
        intro w hw
        by_cases he : w = u.1
        · simp [he]
        · simp [h w hw he]
      have hle := (𝒰                   hsub).trans 𝓰                 
      change 4 ≤ B.card at hfour
      omega
    let inc : G.induce ((B.erase x : Finset V) : Set V) →g J := {
      toFun := fun y => ⟨y.1,𝒬                       y.2⟩
      map_rel' := fun h => h }
    exact ((hconn x hxB) ⟨u.1,𝒞.mpr                ⟨hxu.symm,u.2⟩⟩
      ⟨v.1,𝒞.mpr                ⟨hxv.symm,v.2⟩⟩).map inc
  have h₃ : 3 ≤ (A ⟨r,hrB⟩).card := by
    have := (𝒽                    (s := E r) (f := f)).trans ((𝒰                   (haway hr)).trans hH)
    rw [hcA]
    change 3 ≤ 5 - ((E r).image f).card
    omega
  have hnlist : ¬ ListColorable J A := by
    rintro ⟨g,hg,hproper⟩
    let F (v : V) := if hv : v ∈ B then g ⟨v,hv⟩ else f v
    have cross {u v} (hu : u ∈ B) (hv : v ∉ B) (hvU : v ∈ U) (huv : G.Adj u v) : F u ≠ F v := by
      simp only [F,dif_pos hu,dif_neg hv]
      intro he
      exact (𝒩.mp                (hg ⟨u,hu⟩)).2 (he ▸ 𝓃                       f
        (𝒜.mpr                 ⟨𝒩.mpr                ⟨hvU,hv⟩,huv⟩))
    apply hbad
    refine ⟨F, ?_, ?_⟩
    · intro u huU v hvU huv
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simpa only [F,dif_pos hu,dif_pos hv] using hproper ⟨u,hu⟩ ⟨v,hv⟩ huv
      · exact cross hu hv hvU huv
      · exact (cross hv hu huU huv.symm).symm
      · have hur : u ≠ r := fun h => hu (h ▸ hrB)
        have hvr : v ≠ r := fun h => hv (h ▸ hrB)
        simpa [F,hu,hv] using hf u (𝒞.mpr                ⟨hur,huU⟩) v
          (𝒞.mpr                ⟨hvr,hvU⟩) huv
    · intro u hu v hv he
      have huB : u ∉ B := fun h => (𝒩.mp                (hB h)).2 hu
      have hvB : v ∉ B := fun h => (𝒩.mp                (hB h)).2 hv
      exact hinj hu hv (by simpa [F,huB,hvB] using he)
  obtain ⟨hEq,hclique⟩ := bad_block J A hdeg hJ h2 ⟨⟨r,hrB⟩,h₃⟩ hnlist
  have hEeq {v} (hv : v ∈ C) : E v = E r := by
    have hvB : v ∈ B := 𝒴                        hv
    have he := hEq ⟨v,hvB⟩ ⟨r,hrB⟩
    have heim : (E v).image f = (E r).image f := by
      ext k
      have hk := 𝔨.mp              he k
      simpa [A] using (not_congr hk)
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,hyf⟩ := 𝒹.mp                (heim ▸ 𝓃                       f hw)
      exact hinj (haway hr hy) (haway hv hw) hyf ▸ hy
    · intro hw
      obtain ⟨y,hy,hyf⟩ := 𝒹.mp                (heim.symm ▸ 𝓃                       f hw)
      exact hinj (haway hv hy) (haway hr hw) hyf ▸ hy
  let K := B ∪ E r
  have hsat {v} (hv : v ∈ C) (w : V) : G.Adj v w ↔ w ∈ K ∧ w ≠ v := by
    have hvB : v ∈ B := 𝒴                        hv
    constructor
    · intro ha
      refine ⟨?_,ha.ne.symm⟩
      by_cases hw : w ∈ B
      · exact 𝒿                     _ hw
      · apply 𝓁                     
        rw [← hEeq hv]
        exact 𝒜.mpr                 ⟨𝒩.mpr                ⟨hclosed _ (hB hvB) _ ha,hw⟩,ha⟩
    · rintro ⟨hw,hne⟩
      rcases 𝒱.mp                hw with hb | he
      · exact hclique ⟨v,hvB⟩ ⟨w,hb⟩ (fun e => hne (congrArg Subtype.val e).symm)
      · rw [← hEeq hv] at he
        exact (𝒜.mp                 he).2
  have hk : r ∈ K := 𝒿                     _ hrB
  have he : G.neighborFinset r = K.erase r := by
    ext w; simp [hsat hr, and_comm]
  have h6 := 𝒥                        hk
  rw [← he,card_neighborFinset_eq_degree,hlow r (𝒩.mp                (hB hrB)).2] at h6
  have hp := 𝓶                            hC.2.1
  refine ⟨K,C,c,by omega,by omega,fun x hx => 𝒿                     _ (𝒴                        hx),?_,
    fun _ hx w => hsat hx w⟩
  intro w hw
  obtain ⟨hwK,hwC⟩ := 𝒩.mp                hw
  rcases 𝒱.mp                hwK with hwB | hwE
  · exact (𝒶.mp                 hwB).resolve_right hwC ▸ 𝓊                      _ _
  · exact 𝒴                        (haway hr hwE)
end OMA.LowExcess

namespace OMA.LowExcess
open SimpleGraph

theorem exclude : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 7 ≤ 𝓀            V → ¬ G.Colorable 5 →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) →
    (∀ v : V, 5 ≤ G.degree v) → ∑ v, (G.degree v - 5) ≤ 2 → False := by
  intro V _ _ G _ hcard hn hcrit hmin hsum
  classical
  let e (v : V) := G.degree v - 5
  let H := 𝒦.filter           fun v => 0 < e v
  have he (v : V) : G.degree v = 5 + e v := by
    have := hmin v
    dsimp only [e]
    omega
  have total (S : Finset V) : ∑ v ∈ S, e v ≤ 2 := by
    calc
      _ ≤ ∑ v, e v := 𝔜                                (fun _ => 𝔃           _)
      _ ≤ 2 := hsum
  have hH : H.card ≤ 2 := by
    calc
      H.card = ∑ _v ∈ H, 1 := by simp
      _ ≤ ∑ v ∈ H, e v := 𝔇                 (fun v hv => (𝒜.mp                 hv).2)
      _ ≤ 2 := total H
  have hlow (v : V) (hv : v ∉ H) : G.degree v = 5 := by
    have h : ¬ 0 < e v := fun h => hv (𝒜.mpr                 ⟨𝒪               _,h⟩)
    have := he v
    omega
  obtain ⟨K,C,c,h6,hsize,hCK,hout,hCsat⟩ := extract_six G H hH hlow hn
  let X := K.filter fun x => G.degree x = 5 ∧ ∀ y ∈ K, x ≠ y → G.Adj x y
  have hXK : X ⊆ K := 𝒻                    _ _
  have hCX : C ⊆ X := by
    intro x hx
    have hk := hCK hx
    have heq : G.neighborFinset x = K.erase x := by ext w; simp [hCsat x hx, and_comm]
    refine 𝒜.mpr                 ⟨hk, ?_, fun y hy h => (hCsat x hx y).mpr ⟨hy,h.symm⟩⟩
    rw [← card_neighborFinset_eq_degree,heq,𝒥                        hk,h6]
  have hp := hsize.trans (𝒰                   hCX)
  have hsat (x : V) (hx : x ∈ X) (w : V) : G.Adj x w ↔ w ∈ K ∧ w ≠ x := by
    obtain ⟨hxK,hd,hu⟩ := 𝒜.mp                 hx
    have hsub : K.erase x ⊆ G.neighborFinset x := by
      intro y hy
      obtain ⟨hxy,hyK⟩ := 𝒞.mp                hy
      exact (G.mem_neighborFinset _ _).mpr (hu y hyK hxy.symm)
    have heq := 𝓙                              hsub (by
      rw [𝒥                        hxK,h6,card_neighborFinset_eq_degree,hd])
    rw [← G.mem_neighborFinset x w, ← heq, 𝒞               , and_comm]
  let N := K \ X
  have hN : N.card = 6 - X.card := by dsimp only [N]; rw [𝓋                           hXK,h6]
  have hNX : N ⊆ insert c H := fun v hv =>
    hout (𝒩.mpr                ⟨(𝒩.mp                hv).1,fun h => (𝒩.mp                hv).2 (hCX h)⟩)
  have nonedge : ∃ s ∈ K, ∃ t ∈ K, s ≠ t ∧ ¬ G.Adj s t := by
    by_contra! h
    obtain ⟨w, hw⟩ : ∃ w, w ∉ K := by
      by_contra! hall
      have := 𝒰                   (show (𝒦           : Finset V) ⊆ K from fun v _ => hall v)
      rw [𝓌               ,h6] at this
      omega
    obtain ⟨f⟩ := hcrit w
    let g (x : K) := f ⟨x.1,fun h => hw (h ▸ x.2)⟩
    have hi : 𝓻                  g := by
      intro x y heq
      by_contra hne
      have hadj := h x.1 x.2 y.1 y.2 (fun he => hne (Subtype.ext he))
      exact f.valid (show (G.induce {v : V | v ≠ w}).Adj
        ⟨x.1,fun h => hw (h ▸ x.2)⟩ ⟨y.1,fun h => hw (h ▸ y.2)⟩ from hadj) heq
    have := 𝓳                            g hi
    simp [h6] at this
  have liftN {s t : V} (hs : s ∈ K) (ht : t ∈ K) (hst : s ≠ t) (ha : ¬ G.Adj s t) : s ∈ N :=
    𝒩.mpr                ⟨hs, fun hx => ha ((hsat s hx t).mpr ⟨ht,hst.symm⟩)⟩
  have pair : ∃ s ∈ N, ∃ t ∈ N, s ≠ t ∧ ¬ G.Adj s t ∧ G.degree s + G.degree t ≤ 8 + X.card := by
    by_cases h4 : 4 ≤ X.card
    · obtain ⟨s,hs,t,ht,hst,ha⟩ := nonedge
      have hh := total {s,t}
      simp only [𝔛               hst] at hh
      exact ⟨s,liftN hs ht hst ha,t,liftN ht hs hst.symm (fun h => ha h.symm),hst,ha,
        by rw [he s, he t]; omega⟩
    · have h3 : N.card = 3 := by omega
      obtain ⟨s, hs, hsH⟩ : ∃ s ∈ N, s ∉ H := by
        by_contra! h
        have := 𝒰                   h
        omega
      have hsc : s = c := (𝒶.mp                 (hNX hs)).resolve_right hsH
      obtain ⟨hsK,hsX⟩ := 𝒩.mp                hs
      obtain ⟨t, htK, hst, ha⟩ : ∃ t ∈ K, s ≠ t ∧ ¬ G.Adj s t := by
        by_contra! h
        exact hsX (𝒜.mpr                 ⟨hsK,hlow s hsH,h⟩)
      have ht := liftN htK hsK hst.symm (fun h => ha h.symm)
      obtain ⟨w, hw⟩ := 𝒳.mp               (show 0 < ((N.erase s).erase t).card by
        rw [𝒥                        (𝒞.mpr                ⟨hst.symm,ht⟩),𝒥                        hs,h3]; decide)
      obtain ⟨hwt,hws,hwN⟩ := (show w ≠ t ∧ w ≠ s ∧ w ∈ N by simpa [and_assoc] using hw)
      have hwH := (𝒶.mp                 (hNX hwN)).resolve_left (hsc ▸ hws)
      have hwpos := (𝒜.mp                 hwH).2
      have hb := total {s,t,w}
      simp [hst,hws.symm,hwt.symm] at hb
      exact ⟨s,hs,t,ht,hst,ha,by rw [he s,he t]; omega⟩
  obtain ⟨s, hs, t, ht, hst, ha, hbudget⟩ := pair
  have hmax (v : V) : G.degree v ≤ 7 := by
    have ht := total {v}
    simp only [𝔚                   ] at ht
    rw [he]; omega
  exact hn (reduce_six G K X hXK hp h6 hsat hs ht hst ha hmax hbudget (hcrit s))
end OMA.LowExcess

section P62_Part_GallaiStructure


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def localDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def noCross (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

inductive GallaiTreeOn (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
  | singleton (v : V) : GallaiTreeOn G {v}
  | clique (S : Finset V) (hcard : 2 ≤ S.card)
      (hclique : G.IsClique (S : Set V)) : GallaiTreeOn G S
  | regular (S : Finset V) (hcard : 3 ≤ S.card)
      (hconn : (G.induce (S : Set V)).Connected)
      (hdegree : ∀ v ∈ S, localDegree G S v = 2) : GallaiTreeOn G S
  | glue (S T : Finset V) (v : V)
      (hS : GallaiTreeOn G S) (hT : GallaiTreeOn G T)
      (hcardS : 2 ≤ S.card) (hcardT : 2 ≤ T.card)
      (hinter : S ∩ T = {v})
      (hcross : noCross G (S.erase v) (T.erase v)) : GallaiTreeOn G (S ∪ T)

inductive GallaiForestOn (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
  | empty : GallaiForestOn G ∅
  | tree (S : Finset V) (h : GallaiTreeOn G S) : GallaiForestOn G S
  | union (S T : Finset V) (hS : GallaiForestOn G S) (hT : GallaiForestOn G T)
      (hdisjoint : Disjoint S T) (hcross : noCross G S T) : GallaiForestOn G (S ∪ T)

lemma GallaiTreeOn.nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : S.Nonempty := by
  induction h with
  | singleton v => exact singleton_nonempty v
  | clique S hcard hclique => exact card_pos.mp (by omega)
  | regular S hcard hconn hdegree => exact card_pos.mp (by omega)
  | glue S T v hS hT hcardS hcardT hinter hcross ihS ihT =>
      exact ihS.mono (subset_union_left)

omit [DecidableEq V] in
lemma localDegree_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : S ⊆ T) (v : V) :
    localDegree G S v ≤ localDegree G T v := by
  exact card_le_card (filter_subset_filter _ h)

lemma localDegree_eq_card_sub_one_of_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : G.IsClique (S : Set V)) {v : V} (hv : v ∈ S) :
    localDegree G S v = S.card - 1 := by
  have heq : S.filter (G.Adj v) = S.erase v := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, hadj⟩
      exact ⟨hadj.ne.symm, hw⟩
    · rintro ⟨hne, hw⟩
      exact ⟨hw, h hv hw hne.symm⟩
  simp only [localDegree, heq, card_erase_of_mem hv]

end P62
end P62_Part_GallaiStructure

section P62_Part_ListColoring


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def HasListColoringOn (S : Finset V) (L : V → Finset (Fin 5)) : Prop :=
  ∃ f : V → Fin 5,
    (∀ v ∈ S, f v ∈ L v) ∧
    ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma hasListColoringOn_empty (L : V → Finset (Fin 5)) :
    HasListColoringOn G ∅ L := by
  refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma HasListColoringOn.mono_lists {S : Finset V}
    {L M : V → Finset (Fin 5)} (h : HasListColoringOn G S L)
    (hLM : ∀ v ∈ S, L v ⊆ M v) : HasListColoringOn G S M := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨f, fun v hv => hLM v hv (hf v hv), hvalid⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma HasListColoringOn.restrict {S T : Finset V}
    {L : V → Finset (Fin 5)} (h : HasListColoringOn G S L)
    (hTS : T ⊆ S) : HasListColoringOn G T L := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨f, fun v hv => hf v (hTS hv),
    fun v hv w hw => hvalid v (hTS hv) w (hTS hw)⟩

lemma greedy_order (S : Finset V) (L : V → Finset (Fin 5)) (rank : V → ℕ)
    (hbound : ∀ v ∈ S,
      (S.filter fun w => G.Adj v w ∧ rank v ≤ rank w).card < (L v).card) :
    HasListColoringOn G S L := by
  induction S using 𝓢                        with
  | _ S ih =>
    by_cases hS : S = ∅
    · subst S
      exact hasListColoringOn_empty G L
    obtain ⟨v, hv, hmin⟩ := S.exists_min_image rank (𝓵.mpr                            hS)
    have hsmall : ∀ w ∈ S.erase v,
        ((S.erase v).filter fun z => G.Adj w z ∧ rank w ≤ rank z).card < (L w).card := by
      intro w hw
      exact (𝒰                   (𝓚                           _ (𝓉                   _ _))).trans_lt
        (hbound w (𝒬                       hw))
    obtain ⟨f, hf, hvalid⟩ := ih (S.erase v) (𝓪                    hv) hsmall
    let N := (S.erase v).filter (G.Adj v)
    have hN : N.card < (L v).card := by
      apply lt_of_le_of_lt _ (hbound v hv)
      apply 𝒰                  
      intro w hw
      obtain ⟨hw, hadj⟩ := 𝒜.mp                 hw
      have hwS := 𝒬                       hw
      exact 𝒜.mpr                 ⟨hwS, hadj, hmin w hwS⟩
    have hcolors : (N.image f).card < (L v).card :=
      (𝒽                   ).trans_lt hN
    obtain ⟨c, hc, hcf⟩ := 𝔩                                        hcolors
    refine ⟨𝒾               f v c, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst w
        simpa using hc
      · simpa [𝒯                     hwv] using hf w (𝒞.mpr                ⟨hwv, hw⟩)
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · subst x
        have hyv : y ≠ v := hxy.ne.symm
        simp only [𝒷                   , 𝒯                     hyv]
        intro he
        apply hcf
        exact 𝒹.mpr                ⟨y,
          𝒜.mpr                 ⟨𝒞.mpr                ⟨hyv, hy⟩, hxy⟩, he.symm⟩
      · by_cases hyv : y = v
        · subst y
          simp only [𝒷                   , 𝒯                     hxv]
          intro he
          apply hcf
          exact 𝒹.mpr                ⟨x,
            𝒜.mpr                 ⟨𝒞.mpr                ⟨hxv, hx⟩, hxy.symm⟩, he⟩
        · simpa only [𝒯                     hxv, 𝒯                     hyv] using
            hvalid x (𝒞.mpr                ⟨hxv, hx⟩)
              y (𝒞.mpr                ⟨hyv, hy⟩) hxy

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma exists_neighbor_nearer [Fintype V] (hconn : G.Connected) {v r : V}
    (hne : v ≠ r) : ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons v w r h_vw p =>
    refine ⟨w, h_vw, ?_⟩
    have hle := G.dist_le p
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

omit [DecidableEq V] in
lemma localDegree_univ [Fintype V] (v : V) :
    localDegree G 𝒦           v = G.degree v := by
  rw [localDegree, SimpleGraph.degree]
  congr 1
  ext w
  simp

lemma connected_strict_univ [Fintype V] (hconn : G.Connected)
    (L : V → Finset (Fin 5)) (r : V)
    (hbound : ∀ v, G.degree v ≤ (L v).card)
    (hstrict : G.degree r < (L r).card) :
    HasListColoringOn G 𝒦           L := by
  apply greedy_order G 𝒦           L (fun v => G.dist v r)
  intro v _
  by_cases hvr : v = r
  · subst v
    have hle : (𝒦.filter           fun w => G.Adj r w ∧ G.dist r r ≤ G.dist w r).card ≤
        G.degree r := by
      rw [← localDegree_univ G]
      apply 𝒰                  
      intro w hw
      exact 𝒜.mpr                 ⟨𝒪               w, (𝒜.mp                 hw).2.1⟩
    exact hle.trans_lt hstrict
  · obtain ⟨w, hadj, hnear⟩ := exists_neighbor_nearer G hconn hvr
    have hsub : (𝒦.filter           fun z => G.Adj v z ∧ G.dist v r ≤ G.dist z r) ⊂
        𝒦.filter           (G.Adj v) := by
      apply 𝒵.mpr                           
      refine ⟨?_, ?_⟩
      · intro z hz
        exact 𝒜.mpr                 ⟨𝒪               z, (𝒜.mp                 hz).2.1⟩
      · intro he
        have hw : w ∈ 𝒦.filter           (G.Adj v) := by simpa using hadj
        rw [← he] at hw
        exact hnear.not_ge (𝒜.mp                 hw).2.2
    have hlt := 𝓂                   hsub
    have hdeg : (𝒦.filter           (G.Adj v)).card = G.degree v := localDegree_univ G v
    rw [hdeg] at hlt
    exact hlt.trans_le (hbound v)

omit [DecidableEq V] in
lemma degree_induce_finset (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = localDegree G S v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold localDegree
  apply 𝔵               (fun w _ => w.val)
  · intro w hw
    exact 𝒜.mpr                 ⟨w.property,
      ((G.induce (S : Set V)).mem_neighborFinset v w).mp hw⟩
  · intro w hw z hz he
    exact Subtype.ext he
  · intro w hw
    obtain ⟨hwS, hadj⟩ := 𝒜.mp                 hw
    exact ⟨⟨w, hwS⟩,
      ((G.induce (S : Set V)).mem_neighborFinset v ⟨w, hwS⟩).mpr hadj, rfl⟩

omit [DecidableRel G.Adj] in
lemma HasListColoringOn.of_induce (S : Finset V) (L : V → Finset (Fin 5))
    (h : HasListColoringOn (G.induce (S : Set V)) 𝒦           (fun v => L v.val)) :
    HasListColoringOn G S L := by
  obtain ⟨f, hf, hvalid⟩ := h
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simpa only [dif_pos hv] using hf ⟨v, hv⟩ (𝒪               _)
  · intro v hv w hw hadj
    simpa only [dif_pos hv, dif_pos hw] using
      hvalid ⟨v, hv⟩ (𝒪               _) ⟨w, hw⟩ (𝒪               _) hadj

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma HasListColoringOn.to_induce {S : Finset V} {L : V → Finset (Fin 5)}
    (h : HasListColoringOn G S L) :
    HasListColoringOn (G.induce (S : Set V)) 𝒦           (fun v => L v.val) := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨fun v => f v.val, fun v _ => hf v.val v.property,
    fun v _ w _ => hvalid v.val v.property w.val w.property⟩

lemma connected_strict (S : Finset V) (hconn : (G.induce (S : Set V)).Connected)
    (L : V → Finset (Fin 5)) {r : V} (hr : r ∈ S)
    (hbound : ∀ v ∈ S, localDegree G S v ≤ (L v).card)
    (hstrict : localDegree G S r < (L r).card) :
    HasListColoringOn G S L := by
  apply HasListColoringOn.of_induce G S L
  apply connected_strict_univ (G.induce (S : Set V)) hconn
    (fun v => L v.val) ⟨r, hr⟩
  · intro v
    rw [degree_induce_finset]
    exact hbound v.val v.property
  · rw [degree_induce_finset]
    exact hstrict

lemma localDegree_erase (S : Finset V) (u v : V) :
    localDegree G (S.erase u) v =
      ((S.filter (G.Adj v)).erase u).card := by
  unfold localDegree
  congr 1
  ext w
  simp only [𝒜                , 𝒞               ]
  tauto

lemma edge_list_difference (S : Finset V) (L : V → Finset (Fin 5))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hvu : G.Adj v u)
    (hconn : (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    {c : Fin 5} (hcu : c ∈ L u) (hcv : c ∉ L v) :
    HasListColoringOn G S L := by
  let M : V → Finset (Fin 5) := fun w => if G.Adj w u then (L w).erase c else L w
  have hM : ∀ w ∈ S.erase u, localDegree G (S.erase u) w ≤ (M w).card := by
    intro w hw
    have hL := hbound w (𝒬                       hw)
    rw [localDegree_erase]
    by_cases hwu : G.Adj w u
    · have humem : u ∈ S.filter (G.Adj w) := 𝒜.mpr                 ⟨hu, hwu⟩
      rw [𝒥                        humem]
      change _ ≤ ((if G.Adj w u then (L w).erase c else L w)).card
      rw [if_pos hwu]
      have hcard : (L w).card - 1 ≤ ((L w).erase c).card := by
        by_cases hc : c ∈ L w
        · rw [𝒥                        hc]
        · rw [𝓓                         hc]
          omega
      exact (Nat.sub_le_sub_right hL 1).trans hcard
    · have hunot : u ∉ S.filter (G.Adj w) := by simp [hwu]
      rw [𝓓                         hunot]
      simpa only [M, if_neg hwu, localDegree] using hL
  have hMv : localDegree G (S.erase u) v < (M v).card := by
    rw [localDegree_erase, 𝒥                        (𝒜.mpr                 ⟨hu, hvu⟩)]
    have hpos : 0 < (S.filter (G.Adj v)).card := 𝒳.mpr              
      ⟨u, 𝒜.mpr                 ⟨hu, hvu⟩⟩
    have hL := hbound v hv
    simp only [M, if_pos hvu, 𝓓                         hcv]
    unfold localDegree at hL
    omega
  obtain ⟨f, hf, hvalid⟩ := connected_strict G (S.erase u) hconn M
    (𝒞.mpr                ⟨hvu.ne, hv⟩) hM hMv
  refine ⟨𝒾               f u c, ?_, ?_⟩
  · intro w hw
    by_cases hwu : w = u
    · subst w
      simpa using hcu
    · rw [𝒯                     hwu]
      have h := hf w (𝒞.mpr                ⟨hwu, hw⟩)
      dsimp only [M] at h
      split_ifs at h with hwu'
      · exact 𝒬                       h
      · exact h
  · intro x hx y hy hxy
    by_cases hxu : x = u
    · subst x
      have hyu := hxy.ne.symm
      have hyM := hf y (𝒞.mpr                ⟨hyu, hy⟩)
      simp only [M, if_pos hxy.symm, 𝒞               ] at hyM
      simpa only [𝒷                   , 𝒯                     hyu] using hyM.1.symm
    · by_cases hyu : y = u
      · subst y
        have hxM := hf x (𝒞.mpr                ⟨hxu, hx⟩)
        simp only [M, if_pos hxy, 𝒞               ] at hxM
        simpa only [𝒷                   , 𝒯                     hxu] using hxM.1
      · simpa only [𝒯                     hxu, 𝒯                     hyu] using
          hvalid x (𝒞.mpr                ⟨hxu, hx⟩)
            y (𝒞.mpr                ⟨hyu, hy⟩) hxy

end P62
end P62_Part_ListColoring

section P62_Part_RootBadColors



namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def rootColorableOn (S : Finset V) (L : V → Finset (Fin 5))
    (v : V) (c : Fin 5) : Prop :=
  ∃ f : V → Fin 5,
    (∀ w ∈ S, f w ∈ L w) ∧
    (∀ w ∈ S, ∀ z ∈ S, G.Adj w z → f w ≠ f z) ∧ f v = c

noncomputable def badColors (S : Finset V) (L : V → Finset (Fin 5))
    (v : V) : Finset (Fin 5) := by
  classical
  exact (L v).filter (fun c => ¬ rootColorableOn G S L v c)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_badColors {S : Finset V} {L : V → Finset (Fin 5)}
    {v : V} {c : Fin 5} :
    c ∈ badColors G S L v ↔ c ∈ L v ∧ ¬ rootColorableOn G S L v c := by
  classical
  simp only [badColors, 𝒜                ]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma badColors_subset (S : Finset V) (L : V → Finset (Fin 5)) (v : V) :
    badColors G S L v ⊆ L v := by
  intro c hc
  exact ((mem_badColors G).mp hc).1

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma rootColorableOn.hasListColoringOn {S : Finset V} {L : V → Finset (Fin 5)}
    {v : V} {c : Fin 5} (h : rootColorableOn G S L v c) :
    HasListColoringOn G S L := by
  obtain ⟨f, hf, hvalid, hroot⟩ := h
  exact ⟨f, hf, hvalid⟩

omit [DecidableRel G.Adj] in
lemma not_hasListColoringOn_update_bad (S : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hv : v ∈ S) :
    ¬ HasListColoringOn G S (𝒾               L v (badColors G S L v)) := by
  intro h
  obtain ⟨f, hf, hvalid⟩ := h
  have hbad : f v ∈ badColors G S L v := by
    simpa only [𝒷                   ] using hf v hv
  apply ((mem_badColors G).mp hbad).2
  refine ⟨f, ?_, hvalid, rfl⟩
  intro w hw
  by_cases hwv : w = v
  · subst w
    exact (badColors_subset G S L v) hbad
  · simpa only [𝒯                     hwv] using hf w hw

lemma badColors_card_le (S : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hv : v ∈ S) (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, w ≠ v → localDegree G S w ≤ (L w).card) :
    (badColors G S L v).card ≤ localDegree G S v := by
  classical
  by_contra hle
  have hstrict : localDegree G S v < (badColors G S L v).card :=
    𝔑                hle
  apply not_hasListColoringOn_update_bad G S L hv
  apply connected_strict G S hconn (𝒾               L v (badColors G S L v)) hv
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [𝒷                   ] using hstrict.le
    · simpa only [𝒯                     hwv] using hbound w hw hwv
  · simpa only [𝒷                   ] using hstrict

omit [DecidableRel G.Adj] in
lemma rootColorableOn_glue (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} {c : Fin 5} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hA : rootColorableOn G A L v c) (hB : rootColorableOn G B L v c) :
    rootColorableOn G (A ∪ B) L v c := by
  obtain ⟨f, hf, hfvalid, hfv⟩ := hA
  obtain ⟨g, hg, hgvalid, hgv⟩ := hB
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply 𝓏.mp               
    rw [hinter]
    exact 𝓒                         v
  have heq : ∀ w ∈ A, w ∈ B → f w = g w := by
    intro w hwA hwB
    have hwv : w = v := by
      have hw : w ∈ A ∩ B := 𝓏.mpr                ⟨hwA, hwB⟩
      rw [hinter] at hw
      exact 𝒸.mp                    hw
    simpa only [hwv] using hfv.trans hgv.symm
  refine ⟨fun w => if w ∈ A then f w else g w, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwA : w ∈ A
    · simpa only [if_pos hwA] using hf w hwA
    · have hwB := (𝒱.mp                hw).resolve_left hwA
      simpa only [if_neg hwA] using hg w hwB
  · intro w hw z hz hwz
    by_cases hwA : w ∈ A
    · by_cases hzA : z ∈ A
      · simpa only [if_pos hwA, if_pos hzA] using hfvalid w hwA z hzA hwz
      · have hzB := (𝒱.mp                hz).resolve_left hzA
        by_cases hwB : w ∈ B
        · simpa only [if_pos hwA, if_neg hzA, heq w hwA hwB] using
            hgvalid w hwB z hzB hwz
        · have hwv : w ≠ v := fun e => hwB (e.symm ▸ hvAB.2)
          have hzv : z ≠ v := fun e => hzA (e.symm ▸ hvAB.1)
          exact (hcross w (𝒞.mpr                ⟨hwv, hwA⟩)
            z (𝒞.mpr                ⟨hzv, hzB⟩) hwz).elim
    · have hwB := (𝒱.mp                hw).resolve_left hwA
      by_cases hzA : z ∈ A
      · by_cases hzB : z ∈ B
        · simpa only [if_neg hwA, if_pos hzA, heq z hzA hzB] using
            hgvalid w hwB z hzB hwz
        · have hzv : z ≠ v := fun e => hzB (e.symm ▸ hvAB.2)
          have hwv : w ≠ v := fun e => hwA (e.symm ▸ hvAB.1)
          exact (hcross z (𝒞.mpr                ⟨hzv, hzA⟩)
            w (𝒞.mpr                ⟨hwv, hwB⟩) hwz.symm).elim
      · have hzB := (𝒱.mp                hz).resolve_left hzA
        simpa only [if_neg hwA, if_neg hzA] using hgvalid w hwB z hzB hwz
  · simpa only [if_pos hvAB.1] using hfv

omit [DecidableRel G.Adj] in
lemma lists_subset_badColors_union (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    L v ⊆ badColors G A L v ∪ badColors G B L v := by
  classical
  intro c hc
  by_cases hA : rootColorableOn G A L v c
  · by_cases hB : rootColorableOn G B L v c
    · exact (hbad (rootColorableOn.hasListColoringOn G
        (rootColorableOn_glue G A B L hinter hcross hA hB))).elim
    · exact 𝓁                      _ ((mem_badColors G).mpr ⟨hc, hB⟩)
  · exact 𝒿                     _ ((mem_badColors G).mpr ⟨hc, hA⟩)

lemma localDegree_union_at_root (A B : Finset V) {v : V}
    (hinter : A ∩ B = {v}) :
    localDegree G (A ∪ B) v = localDegree G A v + localDegree G B v := by
  have hd : Disjoint (A.filter (G.Adj v)) (B.filter (G.Adj v)) := by
    apply 𝒢.mpr                   
    intro w hwA hwB
    have hwv : w = v := by
      have hw : w ∈ A ∩ B := 𝓏.mpr               
        ⟨(𝒜.mp                 hwA).1, (𝒜.mp                 hwB).1⟩
      rw [hinter] at hw
      exact 𝒸.mp                    hw
    have hadj := (𝒜.mp                 hwA).2
    exact hadj.ne hwv.symm
  simp only [localDegree, 𝓭                  , 𝒲                             hd]

lemma cutvertex_badColors_cards (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hconnA : (G.induce (A : Set V)).Connected)
    (hconnB : (G.induce (B : Set V)).Connected)
    (hbound : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    (badColors G A L v).card = localDegree G A v ∧
      (badColors G B L v).card = localDegree G B v := by
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply 𝓏.mp               
    rw [hinter]
    exact 𝓒                         v
  have hA : (badColors G A L v).card ≤ localDegree G A v := by
    apply badColors_card_le G A L hvAB.1 hconnA
    intro w hw hne
    exact (localDegree_mono (G := G) (𝓈                       ) w).trans
      (hbound w (𝒿                     B hw))
  have hB : (badColors G B L v).card ≤ localDegree G B v := by
    apply badColors_card_le G B L hvAB.2 hconnB
    intro w hw hne
    exact (localDegree_mono (G := G) (𝓇                        ) w).trans
      (hbound w (𝓁                      A hw))
  have hcover : (L v).card ≤ (badColors G A L v ∪ badColors G B L v).card :=
    𝒰                   (lists_subset_badColors_union G A B L hinter hcross hbad)
  have hsum := 𝓾                    (badColors G A L v) (badColors G B L v)
  have hvbound := hbound v (𝒿                     B hvAB.1)
  rw [localDegree_union_at_root G A B hinter] at hvbound
  omega

lemma cutvertex_bad_lists (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hconnA : (G.induce (A : Set V)).Connected)
    (hconnB : (G.induce (B : Set V)).Connected)
    (hbound : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    (∀ w ∈ A, localDegree G A w ≤
      ((𝒾               L v (badColors G A L v)) w).card) ∧
    (¬ HasListColoringOn G A (𝒾               L v (badColors G A L v))) ∧
    (∀ w ∈ B, localDegree G B w ≤
      ((𝒾               L v (badColors G B L v)) w).card) ∧
    ¬ HasListColoringOn G B (𝒾               L v (badColors G B L v)) := by
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply 𝓏.mp               
    rw [hinter]
    exact 𝓒                         v
  obtain ⟨hA, hB⟩ := cutvertex_badColors_cards G A B L hinter hcross
    hconnA hconnB hbound hbad
  refine ⟨?_, not_hasListColoringOn_update_bad G A L hvAB.1,
    ?_, not_hasListColoringOn_update_bad G B L hvAB.2⟩
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [𝒷                   ] using hA.ge
    · rw [𝒯                     hwv]
      exact (localDegree_mono (G := G) (𝓈                       ) w).trans
        (hbound w (𝒿                     B hw))
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [𝒷                   ] using hB.ge
    · rw [𝒯                     hwv]
      exact (localDegree_mono (G := G) (𝓇                        ) w).trans
        (hbound w (𝓁                      A hw))

end P62
end P62_Part_RootBadColors

section P62_Part_CutVertex


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
lemma connected_induce_of_boundary (S T : Finset V) {r : V}
    (hTS : T ⊆ S) (hr : r ∈ T) (hconn : (G.induce (S : Set V)).Connected)
    (hboundary : ∀ x ∈ T, x ≠ r → ∀ y ∈ S, G.Adj x y → y ∈ T) :
    (G.induce (T : Set V)).Connected := by
  have lift_path {x y : (S : Set V)} (p : (G.induce (S : Set V)).Walk x y) :
      ∀ hx : x.val ∈ T, y.val = r →
        (G.induce (T : Set V)).Reachable ⟨x.val, hx⟩ ⟨r, hr⟩ := by
    induction p with
    | @nil x =>
      intro hx he
      have he' : (⟨x.val, hx⟩ : (T : Set V)) = ⟨r, hr⟩ := Subtype.ext he
      rw [he']
    | @cons x z y hadj p ih =>
      intro hx he
      by_cases hxr : x.val = r
      · have he' : (⟨x.val, hx⟩ : (T : Set V)) = ⟨r, hr⟩ := Subtype.ext hxr
        rw [he']
      · have hz : z.val ∈ T := hboundary x.val hx hxr z.val z.property hadj
        have hxz : (G.induce (T : Set V)).Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ := hadj
        exact hxz.reachable.trans (ih hz he)
  have reach (x : (T : Set V)) :
      (G.induce (T : Set V)).Reachable x ⟨r, hr⟩ := by
    obtain ⟨p⟩ := hconn ⟨x.val, hTS x.property⟩ ⟨r, hTS hr⟩
    exact lift_path p x.property rfl
  exact { preconnected := fun x y => (reach x).trans (reach y).symm
          nonempty := ⟨⟨r, hr⟩⟩ }

lemma cutvertex_split (S : Finset V) (hcard : 2 ≤ S.card) {r : V} (hr : r ∈ S)
    (hconn : (G.induce (S : Set V)).Connected)
    (hcut : ¬ (G.induce ((S.erase r : Finset V) : Set V)).Connected) :
    ∃ A B : Finset V,
      A ∪ B = S ∧ A ∩ B = {r} ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      A.card < S.card ∧ B.card < S.card ∧
      noCross G (A.erase r) (B.erase r) ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected := by
  classical
  let T := S.erase r
  let H := G.induce (T : Set V)
  have hT : T.Nonempty := by
    apply 𝒳.mp              
    dsimp only [T]
    rw [𝒥                        hr]
    omega
  have hnotpre : ¬ H.Preconnected := by
    intro hpre
    apply hcut
    exact { preconnected := hpre
            nonempty := ⟨⟨hT.choose, hT.choose_spec⟩⟩ }
  obtain ⟨a, b, hab⟩ : ∃ a b : (T : Set V), ¬ H.Reachable a b := by
    simpa only [SimpleGraph.Preconnected, not_forall] using hnotpre
  let C := T.filter fun x => ∃ hx : x ∈ T, H.Reachable a ⟨x, hx⟩
  have hCT : C ⊆ T := 𝒻                    _ _
  have hCS : C ⊆ S := hCT.trans (𝓉                   _ _)
  have haC : a.val ∈ C := 𝒜.mpr                 ⟨a.property, a.property, .rfl⟩
  have hbC : b.val ∉ C := by
    intro hb
    obtain ⟨_, hbT, hreach⟩ := 𝒜.mp                 hb
    exact hab hreach
  have hrC : r ∉ C := by
    intro h
    exact (𝒞.mp                (hCT h)).1 rfl
  have ha_ne : a.val ≠ r := (𝒞.mp                a.property).1
  have hb_ne : b.val ≠ r := (𝒞.mp                b.property).1
  have closedC : ∀ x ∈ C, ∀ y ∈ T, G.Adj x y → y ∈ C := by
    intro x hx y hy hxy
    obtain ⟨_, hxT, hreach⟩ := 𝒜.mp                 hx
    have hxy' : H.Adj ⟨x, hxT⟩ ⟨y, hy⟩ := hxy
    exact 𝒜.mpr                 ⟨hy, hy, hreach.trans hxy'.reachable⟩
  let A := insert r C
  let B := S \ C
  have hrA : r ∈ A := 𝓊                      _ _
  have hrB : r ∈ B := 𝒩.mpr                ⟨hr, hrC⟩
  have hAS : A ⊆ S := 𝓽                    hr hCS
  have hBS : B ⊆ S := 𝓬                  
  have haA : a.val ∈ A := 𝒴                        haC
  have hbB : b.val ∈ B := 𝒩.mpr                ⟨𝒬                       b.property, hbC⟩
  have haB : a.val ∉ B := by simp [B, haC]
  have hbA : b.val ∉ A := by simp [A, hb_ne, hbC]
  have hAB : A ∪ B = S := by
    ext x
    simp only [A, B, 𝒱               , 𝒶                , 𝒩               ]
    constructor
    · rintro ((rfl | hx) | ⟨hx, _⟩)
      · exact hr
      · exact hCS hx
      · exact hx
    · intro hx
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inr hxC)
      · exact Or.inr ⟨hx, hxC⟩
  have hinter : A ∩ B = {r} := by
    ext x
    simp only [A, B, 𝓏               , 𝒶                ,
      𝒩               , 𝒸                   ]
    constructor
    · rintro ⟨rfl | hxC, hxS, hxnot⟩
      · rfl
      · exact (hxnot hxC).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hr, hrC⟩
  have hcardA : 2 ≤ A.card := by
    have : 1 < A.card := 𝔁.mpr                  ⟨r, hrA, a.val, haA, ha_ne.symm⟩
    omega
  have hcardB : 2 ≤ B.card := by
    have : 1 < B.card := 𝔁.mpr                  ⟨r, hrB, b.val, hbB, hb_ne.symm⟩
    omega
  have hltA : A.card < S.card := 𝓂                  
    (𝒵.mpr                            ⟨hAS, fun he => hbA (he ▸ 𝒬                       b.property)⟩)
  have hltB : B.card < S.card := 𝓂                  
    (𝒵.mpr                            ⟨hBS, fun he => haB (he ▸ hCS haC)⟩)
  have hcross : noCross G (A.erase r) (B.erase r) := by
    intro x hx y hy hxy
    obtain ⟨hxr, hxA⟩ := 𝒞.mp                hx
    obtain ⟨hyr, hyB⟩ := 𝒞.mp                hy
    have hxC : x ∈ C := (𝒶.mp                 hxA).resolve_left hxr
    obtain ⟨hyS, hyC⟩ := 𝒩.mp                hyB
    exact hyC (closedC x hxC y (𝒞.mpr                ⟨hyr, hyS⟩) hxy)
  have hconnA : (G.induce (A : Set V)).Connected := by
    apply connected_induce_of_boundary G S A hAS hrA hconn
    intro x hx hxr y hy hxy
    by_cases hyr : y = r
    · simpa [hyr] using hrA
    · have hxC : x ∈ C := (𝒶.mp                 hx).resolve_left hxr
      exact 𝒴                        (closedC x hxC y
        (𝒞.mpr                ⟨hyr, hy⟩) hxy)
  have hconnB : (G.induce (B : Set V)).Connected := by
    apply connected_induce_of_boundary G S B hBS hrB hconn
    intro x hx hxr y hy hxy
    by_cases hyr : y = r
    · simpa [hyr] using hrB
    · apply 𝒩.mpr               
      refine ⟨hy, ?_⟩
      intro hyC
      obtain ⟨hxS, hxC⟩ := 𝒩.mp                hx
      exact hxC (closedC y hyC x (𝒞.mpr                ⟨hxr, hxS⟩) hxy.symm)
  exact ⟨A, B, hAB, hinter, hcardA, hcardB, hltA, hltB, hcross, hconnA, hconnB⟩

end P62
end P62_Part_CutVertex

section P62_Part_GallaiList


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma adjacent_lists_eq_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : L u = L v := by
  apply 𝓔                     
  · intro c hcu
    by_contra hcv
    exact hbad (edge_list_difference G S L hu hv huv.symm (hdelete u hu)
      hbound hcu hcv)
  · intro c hcv
    by_contra hcu
    exact hbad (edge_list_difference G S L hv hu huv (hdelete v hv)
      hbound hcv hcu)

lemma constant_lists_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ u ∈ S, ∀ v ∈ S, L u = L v := by
  intro u hu v hv
  have along {x y : (S : Set V)} (p : (G.induce (S : Set V)).Walk x y) : L x.val = L y.val := by
    induction p with
    | nil => rfl
    | @cons a b _ h _ ih =>
      exact (adjacent_lists_eq_of_bad G S L hdelete hbound hbad a.property b.property h).trans ih
  exact along (hconn ⟨u, hu⟩ ⟨v, hv⟩).some

lemma degree_eq_list_card_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ v ∈ S, localDegree G S v = (L v).card := by
  intro v hv
  apply 𝔒               (hbound v hv)
  by_contra hle
  exact hbad (connected_strict G S hconn L hv hbound (𝔑                hle))

lemma two_connected_bad_lists_gallai (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hconn : (G.induce (S : Set V)).Connected)
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) : GallaiTreeOn G S := by
  classical
  let H := G.induce (S : Set V)
  let : Nonempty (S : Set V) := hconn.nonempty
  obtain ⟨r, hr⟩ : S.Nonempty := 𝒳.mp               (by omega)
  let C := L r
  have hconstant : ∀ v ∈ S, L v = C :=
    fun v hv => constant_lists_of_bad G S L hconn hdelete hbound hbad v hv r hr
  have hdegree : ∀ v ∈ S, localDegree G S v = C.card := by
    intro v hv
    rw [degree_eq_list_card_of_bad G S L hconn hbound hbad v hv, hconstant v hv]
  by_cases htwo : C.card = 2
  · have hdegree2 : ∀ v ∈ S, localDegree G S v = 2 :=
      fun v hv => (hdegree v hv).trans htwo
    apply GallaiTreeOn.regular S _ hconn hdegree2
    have hsmall := H.degree_lt_card_verts (⟨r, hr⟩ : (S : Set V))
    rw [degree_induce_finset G S, hdegree2 r hr] at hsmall
    have hsize : 2 < S.card := by simpa using hsmall
    omega
  apply GallaiTreeOn.clique S hcard
  intro a ha b hb hab
  have hdel (x : (S : Set V)) : (H.induce {w | w ≠ x}).Connected := by
    let T := S.erase x.1
    let inc : G.induce (T : Set V) →g H.induce {w | w ≠ x} := {
      toFun := fun v => ⟨⟨v.1,𝒬                       v.2⟩,
        fun h => (𝒞.mp                v.2).1 (congrArg Subtype.val h)⟩
      map_rel' := fun h => h }
    exact (hdelete x.1 x.2).map inc (fun v =>
      ⟨⟨v.1.1,𝒞.mpr                ⟨fun h => v.2 (Subtype.ext h),v.1.2⟩⟩,rfl⟩)
  by_cases hthree : 3 ≤ C.card
  · let A (v : (S : Set V)) := L v.val
    have hdeg (v : (S : Set V)) : OMA.LowExcess.dg H v ≤ (A v).card := by
      rw [OMA.LowExcess.dg_eq_card, ← SimpleGraph.neighborFinset_eq_filter,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact (degree_induce_finset G S v).le.trans (hbound _ v.property)
    have hno : ¬ OMA.LowExcess.ListColorable H A := by
      rintro ⟨f, hf, hf'⟩
      exact hbad (HasListColoringOn.of_induce G S L
        ⟨f, fun v _ => hf v, fun u _ v _ => hf' u v⟩)
    exact (OMA.LowExcess.bad_block H A hdeg hconn hdel ⟨⟨r, hr⟩, hthree⟩ hno).2
      ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e))
  · have first {W : Type} {J : SimpleGraph W} {x y : W}
        (h : J.Connected) (hxy : x ≠ y) : ∃ z, J.Adj x z := by
      obtain ⟨p⟩ := h x y
      cases p with
      | nil => exact (hxy rfl).elim
      | cons he _ => exact ⟨_, he⟩
    let u : (S : Set V) := ⟨a, ha⟩
    let v : (S : Set V) := ⟨b, hb⟩
    have huv : u ≠ v := fun h => hab (congrArg Subtype.val h)
    obtain ⟨w, hw⟩ := first hconn huv
    by_contra hn
    have hvw : v ≠ w := fun e => hn (show H.Adj u v from e.symm ▸ hw)
    obtain ⟨z, hz⟩ := first (hdel w) (show (⟨u, hw.ne⟩ : {i // i ≠ w}) ≠ ⟨v, hvw⟩ from
      fun e => huv (congrArg Subtype.val e))
    have hsmall : (H.neighborFinset u).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree_induce_finset G S, hdegree a ha]
      omega
    exact z.property (𝓱.mp                  hsmall z.val
      ((H.mem_neighborFinset u z.val).mpr hz) w ((H.mem_neighborFinset u w).mpr hw))

theorem bad_lists_gallai_tree (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) : GallaiTreeOn G S := by
  classical
  induction S using 𝓢                        generalizing L with
  | _ S ih =>
    have hnonempty : S.Nonempty := by
      obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v.val, v.property⟩
    by_cases hone : S.card = 1
    · obtain ⟨v, rfl⟩ := 𝓗.mp                  hone
      exact GallaiTreeOn.singleton v
    have hcard : 2 ≤ S.card := by
      have := 𝒳.mpr               hnonempty
      omega
    by_cases hcut : ∃ r ∈ S, ¬ (G.induce ((S.erase r : Finset V) : Set V)).Connected
    · obtain ⟨r, hr, hcut⟩ := hcut
      obtain ⟨A, B, hAB, hinter, hcardA, hcardB, hltA, hltB,
        hcross, hconnA, hconnB⟩ := cutvertex_split G S hcard hr hconn hcut
      have hboundAB : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card := by
        simpa only [hAB] using hbound
      have hbadAB : ¬ HasListColoringOn G (A ∪ B) L := by simpa only [hAB] using hbad
      obtain ⟨hboundA, hbadA, hboundB, hbadB⟩ :=
        cutvertex_bad_lists G A B L hinter hcross hconnA hconnB hboundAB hbadAB
      have hAS : A ⊂ S := 𝒵.mpr                           
        ⟨hAB ▸ 𝓈                       , fun he => by
          have hecard := congrArg 𝓩           he
          omega⟩
      have hBS : B ⊂ S := 𝒵.mpr                           
        ⟨hAB ▸ 𝓇                        , fun he => by
          have hecard := congrArg 𝓩           he
          omega⟩
      have hA := ih A hAS (𝒾               L r (badColors G A L r)) hconnA hboundA hbadA
      have hB := ih B hBS (𝒾               L r (badColors G B L r)) hconnB hboundB hbadB
      rw [← hAB]
      exact GallaiTreeOn.glue A B r hA hB hcardA hcardB hinter hcross
    · apply two_connected_bad_lists_gallai G S L hcard hconn _ hbound hbad
      intro u hu
      by_contra h
      exact hcut ⟨u, hu, h⟩

end P62
end P62_Part_GallaiList

section P62_Part_CriticalGallai


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def availableColors (S : Finset V) (f : V → Fin 5) (v : V) : Finset (Fin 5) :=
  𝒦           \ ((𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).image f)

lemma mem_availableColors (S : Finset V) (f : V → Fin 5) (v : V) (c : Fin 5) :
    c ∈ availableColors G S f v ↔ ∀ w, w ∉ S → G.Adj v w → f w ≠ c := by
  simp only [availableColors, 𝒩               , 𝒪              , true_and,
    𝒹               , 𝒜                , not_exists, not_and]
  tauto

lemma degree_split (S : Finset V) (v : V) :
    localDegree G S v + (𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).card =
      G.degree v := by
  have heq : (S.filter (G.Adj v)) ∪
      (𝒦.filter           fun w => w ∉ S ∧ G.Adj v w) = G.neighborFinset v := by
    ext w
    simp only [𝒱               , 𝒜                , 𝒪              , true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  have hdisjoint : Disjoint (S.filter (G.Adj v))
      (𝒦.filter           fun w => w ∉ S ∧ G.Adj v w) := by
    apply 𝒢.mpr                   
    intro w hw1 hw2
    exact (𝒜.mp                 hw2).2.1 (𝒜.mp                 hw1).1
  rw [localDegree, ← 𝒲                             hdisjoint, heq,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma degree_le_availableColors (S : Finset V) (f : V → Fin 5) {v : V}
    (hdegree : G.degree v ≤ 5) :
    localDegree G S v ≤ (availableColors G S f v).card := by
  have hsplit := degree_split G S v
  have himage : ((𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).image f).card ≤
      (𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).card := 𝒽                   
  have hcard : (availableColors G S f v).card =
      5 - ((𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).image f).card := by
    simp [availableColors, 𝓠                ]
  omega

lemma colorable_of_availableColors (S : Finset V) (f : V → Fin 5)
    (hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v)
    (hinside : HasListColoringOn G S (availableColors G S f)) : G.Colorable 5 := by
  obtain ⟨g, hg, hvalid⟩ := hinside
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ S then g v else f v) ?_⟩
  intro u v huv
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simpa only [if_pos hu, if_pos hv] using hvalid u hu v hv huv
    · have h := (mem_availableColors G S f u (g u)).mp (hg u hu) v hv huv
      simpa only [if_pos hu, if_neg hv] using h.symm
  · by_cases hv : v ∈ S
    · have h := (mem_availableColors G S f v (g v)).mp (hg v hv) u hu huv.symm
      simpa only [if_neg hu, if_pos hv] using h
    · simpa only [if_neg hu, if_neg hv] using hout u hu v hv huv

lemma card_availableColors_of_injOn (S : Finset V) (f : V → Fin 5)
    (hinj : 𝓯         f ((S : Set V)ᶜ)) {v : V} (hdegree : G.degree v = 5) :
    (availableColors G S f v).card = localDegree G S v := by
  have hsplit := degree_split G S v
  rw [hdegree] at hsplit
  have himage : ((𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).image f).card =
      (𝒦.filter           fun w => w ∉ S ∧ G.Adj v w).card := by
    apply 𝓷                         
    intro x hx y hy hxy
    exact hinj (𝒜.mp                 hx).2.1 (𝒜.mp                 hy).2.1 hxy
  simp only [availableColors, 𝓠                , 𝔈                ,
    𝓌               , 𝓍               , himage]
  omega

lemma degree_lt_availableColors_of_collision (S : Finset V) (f : V → Fin 5)
    {v x y : V} (hdegree : G.degree v ≤ 5) (hx : x ∉ S) (hy : y ∉ S)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hfxy : f x = f y) :
    localDegree G S v < (availableColors G S f v).card := by
  let N := 𝒦.filter           fun w => w ∉ S ∧ G.Adj v w
  have hxN : x ∈ N := 𝒜.mpr                 ⟨𝒪               x, hx, hvx⟩
  have hyN : y ∈ N := 𝒜.mpr                 ⟨𝒪               y, hy, hvy⟩
  have heq : (N.erase x).image f = N.image f := by
    apply 𝓔                     
    · exact 𝔧                         (𝓉                   x N)
    · intro c hc
      obtain ⟨w, hw, rfl⟩ := 𝒹.mp                hc
      by_cases hwx : w = x
      · subst w
        exact 𝒹.mpr                ⟨y, 𝒞.mpr                ⟨hxy.symm, hyN⟩, hfxy.symm⟩
      · exact 𝒹.mpr                ⟨w, 𝒞.mpr                ⟨hwx, hw⟩, rfl⟩
  have hlt : (N.image f).card < N.card := by
    rw [← heq]
    exact 𝒽.trans_lt                   
      (𝓂                   (𝓪                    hxN))
  have hsplit := degree_split G S v
  change localDegree G S v + N.card = G.degree v at hsplit
  have hcard : (availableColors G S f v).card = 5 - (N.image f).card := by
    simp only [availableColors, 𝓠                , 𝔈                ,
      𝓌               , 𝓍               , N]
  omega

theorem critical_low_connected_gallai (S : Finset V)
    (hconn : (G.induce (S : Set V)).Connected)
    (hdegree : ∀ v ∈ S, G.degree v = 5)
    (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5) :
    GallaiTreeOn G S := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨c⟩ := hcrit r.val
  let f : V → Fin 5 := fun v => if h : v = r.val then 0 else c ⟨v, h⟩
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    have hur : u ≠ r.val := fun e => hu (e.symm ▸ r.property)
    have hvr : v ≠ r.val := fun e => hv (e.symm ▸ r.property)
    simpa only [f, dif_neg hur, dif_neg hvr] using
      c.valid (show (G.induce {u : V | u ≠ r.val}).Adj ⟨u, hur⟩ ⟨v, hvr⟩ from huv)
  apply bad_lists_gallai_tree G S (availableColors G S f) hconn
  · intro v hv
    exact degree_le_availableColors G S f (by rw [hdegree v hv])
  · intro hinside
    exact hnc (colorable_of_availableColors G S f hout hinside)

end P62
end P62_Part_CriticalGallai

section P62_Part_Forest


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

lemma gallaiForestOn_of_connected_induces (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V)
    (h : ∀ T ⊆ S, (G.induce (T : Set V)).Connected → GallaiTreeOn G T) :
    GallaiForestOn G S := by
  classical
  revert h
  refine 𝓢                        S ?_
  intro S ih h
  by_cases hS : S = ∅
  · subst S
    exact GallaiForestOn.empty
  by_cases hconn : (G.induce (S : Set V)).Connected
  · exact GallaiForestOn.tree S (h S (𝓸                  S) hconn)
  obtain ⟨v, hv⟩ := 𝓵.mpr                            hS
  let H := G.induce (S : Set V)
  let R : V → Prop := fun x => ∃ hx : x ∈ S, H.Reachable ⟨v, hv⟩ ⟨x, hx⟩
  let C := S.filter R
  have hCS : C ⊆ S := 𝒻                    _ _
  have hvC : v ∈ C := by
    exact 𝒜.mpr                 ⟨hv, hv, SimpleGraph.Reachable.rfl⟩
  have hCne : C ≠ S := by
    intro heq
    apply hconn
    apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
    refine ⟨⟨v, hv⟩, ?_⟩
    intro x
    have hxC : x.val ∈ C := by
      rw [heq]
      exact x.property
    obtain ⟨hx, hr⟩ := (𝒜.mp                 hxC).2
    exact hr
  have hCstrict : C ⊂ S := 𝒵.mpr                            ⟨hCS, hCne⟩
  have hDS : S \ C ⊆ S := 𝓬                  
  have hDne : S \ C ≠ S := by
    intro heq
    have hvD : v ∈ S \ C := by
      rw [heq]
      exact hv
    exact (𝒩.mp                hvD).2 hvC
  have hDstrict : S \ C ⊂ S := 𝒵.mpr                            ⟨hDS, hDne⟩
  have hCF : GallaiForestOn G C :=
    ih C hCstrict (fun T hTC hT => h T (hTC.trans hCS) hT)
  have hDF : GallaiForestOn G (S \ C) :=
    ih (S \ C) hDstrict (fun T hTD hT => h T (hTD.trans hDS) hT)
  have hcross : noCross G C (S \ C) := by
    intro x hx y hy hadj
    obtain ⟨hxS, hr⟩ := (𝒜.mp                 hx).2
    obtain ⟨hyS, hyC⟩ := 𝒩.mp                hy
    apply hyC
    refine 𝒜.mpr                 ⟨hyS, hyS, ?_⟩
    exact hr.trans (SimpleGraph.Adj.reachable
      (show H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hadj))
  have hunion : C ∪ (S \ C) = S := 𝔙                            hCS
  simpa only [hunion] using
    (GallaiForestOn.union C (S \ C) hCF hDF 𝔬                     hcross)

end P62
end P62_Part_Forest

section P62_Part_Structural


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

def highVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => 5 < G.degree v)

def lowVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v = 5)

omit [DecidableEq V] in
lemma sum_degree_excess_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 𝓀            V = 11) (hedges : G.edgeFinset.card = 29)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    ∑ v, (G.degree v - 5) = 3 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hedges] at hsum
  have hsplit : (∑ v, (G.degree v - 5)) + 5 * 𝓀            V = ∑ v, G.degree v := by
    calc
      _ = ∑ v, ((G.degree v - 5) + 5) := by simp [sum_add_distrib, mul_comm]
      _ = ∑ v, G.degree v := by
        apply sum_congr rfl
        intro v hv
        exact 𝔎                  (hmin v)
  rw [hcard] at hsplit
  omega

omit [DecidableEq V] in
lemma degree_le_eight_of_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) (v : V) : G.degree v ≤ 8 := by
  have hle : G.degree v - 5 ≤ ∑ w, (G.degree w - 5) :=
    single_le_sum (f := fun w => G.degree w - 5) (fun w _ => 𝔃           _) (mem_univ v)
  rw [hexcess] at hle
  omega

omit [DecidableEq V] in
lemma highVertices_card_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) : (highVertices G).card ≤ 3 := by
  have hle : (highVertices G).card ≤ ∑ v ∈ highVertices G, (G.degree v - 5) := by
    calc
      _ = ∑ _v ∈ highVertices G, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        have hv' : 5 < G.degree v := (mem_filter.mp hv).2
        omega
  have hle' : (∑ v ∈ highVertices G, (G.degree v - 5)) ≤ ∑ v, (G.degree v - 5) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => 𝔃           _)
  omega

omit [DecidableEq V] in
lemma highVertices_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) : (highVertices G).Nonempty := by
  by_contra hn
  have hz : ∀ v, G.degree v - 5 = 0 := by
    intro v
    by_contra hne
    have hhigh : 5 < G.degree v := by omega
    exact hn ⟨v, mem_filter.mpr ⟨mem_univ v, hhigh⟩⟩
  simp only [hz, sum_const_zero] at hexcess
  omega

lemma low_high_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) :
    Disjoint (lowVertices G) (highVertices G) ∧
      lowVertices G ∪ highVertices G = univ := by
  constructor
  · rw [𝒢                   ]
    intro v hlow hhigh
    have hl : G.degree v = 5 := (mem_filter.mp hlow).2
    have hh : 5 < G.degree v := (mem_filter.mp hhigh).2
    omega
  · ext v
    simp only [lowVertices, highVertices, mem_union, mem_filter, mem_univ, true_and,
      iff_true]
    have hv := hmin v
    omega

lemma low_high_card_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 𝓀            V = 11) (hmin : ∀ v, 5 ≤ G.degree v) :
    (lowVertices G).card + (highVertices G).card = 11 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  rw [← card_union_of_disjoint hd, hu, card_univ, hcard]

end P62
end P62_Part_Structural

section P62_Part_AtomCover


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def GallaiAtom (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  2 ≤ B.card ∧ (G.IsClique (B : Set V) ∨
    (3 ≤ B.card ∧ ∀ v ∈ B, localDegree G B v = 2))

def localTerm (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (B : Finset V) : ℕ :=
  if v ∈ B then localDegree G B v else 0

structure AtomCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) where
  blocks : List (Finset V)
  contained : ∀ B ∈ blocks, B ⊆ S
  atomic : ∀ B ∈ blocks, GallaiAtom G B
  cost_sum : (blocks.map (fun B => B.card - 1)).sum = S.card - 1
  local_sum : ∀ v ∈ S, (blocks.map (localTerm G v)).sum = localDegree G S v
  vertex_cover : 2 ≤ S.card → ∀ v ∈ S, ∃ B ∈ blocks, v ∈ B
  edge_cover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ B ∈ blocks, u ∈ B ∧ v ∈ B

lemma mem_both_eq_of_inter_singleton {S T : Finset V} {r v : V}
    (hinter : S ∩ T = {r}) (hS : v ∈ S) (hT : v ∈ T) : v = r := by
  have hv : v ∈ S ∩ T := mem_inter.mpr ⟨hS, hT⟩
  simpa only [hinter, mem_singleton] using hv

lemma adj_same_piece {G : SimpleGraph V} {S T : Finset V} {r u v : V}
    (hinter : S ∩ T = {r}) (hcross : noCross G (S.erase r) (T.erase r))
    (hu : u ∈ S ∪ T) (hv : v ∈ S ∪ T) (hadj : G.Adj u v) :
    (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
  have hr : r ∈ S ∩ T := by rw [hinter]; exact mem_singleton_self r
  obtain ⟨hrS, hrT⟩ := mem_inter.mp hr
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · exact Or.inl ⟨huS, hvS⟩
    · have hvT : v ∈ T := (mem_union.mp hv).resolve_left hvS
      by_cases huT : u ∈ T
      · exact Or.inr ⟨huT, hvT⟩
      · have hur : u ≠ r := fun h => huT (h ▸ hrT)
        have hvr : v ≠ r := fun h => hvS (h ▸ hrS)
        exact False.elim (hcross u (mem_erase.mpr ⟨hur, huS⟩)
          v (mem_erase.mpr ⟨hvr, hvT⟩) hadj)
  · have huT : u ∈ T := (mem_union.mp hu).resolve_left huS
    by_cases hvT : v ∈ T
    · exact Or.inr ⟨huT, hvT⟩
    · have hvS : v ∈ S := (mem_union.mp hv).resolve_right hvT
      have hur : u ≠ r := fun h => huS (h ▸ hrS)
      have hvr : v ≠ r := fun h => hvT (h ▸ hrT)
      exact False.elim (hcross v (mem_erase.mpr ⟨hvr, hvS⟩)
        u (mem_erase.mpr ⟨hur, huT⟩) hadj.symm)

lemma localDegree_glue {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {r v : V} (hinter : S ∩ T = {r})
    (hcross : noCross G (S.erase r) (T.erase r)) (hv : v ∈ S ∪ T) :
    localDegree G (S ∪ T) v =
      (if v ∈ S then localDegree G S v else 0) +
        (if v ∈ T then localDegree G T v else 0) := by
  let A := if v ∈ S then S.filter (G.Adj v) else ∅
  let B := if v ∈ T then T.filter (G.Adj v) else ∅
  have hA (w : V) : w ∈ A ↔ v ∈ S ∧ w ∈ S ∧ G.Adj v w := by
    by_cases hs : v ∈ S <;> simp [A, hs]
  have hB (w : V) : w ∈ B ↔ v ∈ T ∧ w ∈ T ∧ G.Adj v w := by
    by_cases ht : v ∈ T <;> simp [B, ht]
  have heq : (S ∪ T).filter (G.Adj v) = A ∪ B := by
    ext w
    constructor
    · intro hmem
      obtain ⟨hw, hadj⟩ := mem_filter.mp hmem
      rcases adj_same_piece hinter hcross hv hw hadj with h | h
      · exact mem_union.mpr (Or.inl ((hA w).mpr ⟨h.1, h.2, hadj⟩))
      · exact mem_union.mpr (Or.inr ((hB w).mpr ⟨h.1, h.2, hadj⟩))
    · intro hmem
      rcases mem_union.mp hmem with ha | hb
      · obtain ⟨hvS, hwS, hadj⟩ := (hA w).mp ha
        exact mem_filter.mpr ⟨mem_union_left T hwS, hadj⟩
      · obtain ⟨hvT, hwT, hadj⟩ := (hB w).mp hb
        exact mem_filter.mpr ⟨mem_union_right S hwT, hadj⟩
  have hd : Disjoint A B := by
    rw [𝒢                   ]
    intro w hwA hwB
    obtain ⟨hvS, hwS, hadj⟩ := (hA w).mp hwA
    obtain ⟨hvT, hwT, _⟩ := (hB w).mp hwB
    have hvr := mem_both_eq_of_inter_singleton hinter hvS hvT
    have hwr := mem_both_eq_of_inter_singleton hinter hwS hwT
    exact hadj.ne (hvr.trans hwr.symm)
  have hh : localDegree G (S ∪ T) v = A.card + B.card := by
    rw [localDegree, heq, card_union_of_disjoint hd]
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;>
    simpa only [A, B, hs, ht, if_true, if_false, localDegree, card_empty] using hh

lemma AtomCover.local_sum_if {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (v : V) :
    (h.blocks.map (localTerm G v)).sum = if v ∈ S then localDegree G S v else 0 := by
  by_cases hv : v ∈ S
  · simpa only [if_pos hv] using h.local_sum v hv
  · rw [if_neg hv]
    apply 𝔶               
    intro x hx
    obtain ⟨B, hB, rfl⟩ := 𝔔.mp            hx
    have hvB : v ∉ B := fun hmem => hv (h.contained B hB hmem)
    exact if_neg hvB

lemma GallaiTreeOn.atomCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : Nonempty (AtomCover G S) := by
  induction h with
  | singleton v =>
      refine ⟨⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp
      · simp
      · simp
      · intro w hw
        have hwv : w = v := mem_singleton.mp hw
        subst w
        have hf : ({v} : Finset V).filter (G.Adj v) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro x hx
          have he : x = v := mem_singleton.mp hx
          subst x
          exact G.irrefl
        simp only [𝓛           , 𝓲           , localDegree, hf, card_empty]
      · intro hcard
        simp only [card_singleton] at hcard
        omega
      · intro u hu w hw hadj
        have huv := mem_singleton.mp hu
        have hwv := mem_singleton.mp hw
        exact False.elim (hadj.ne (huv.trans hwv.symm))
  | clique S hcard hclique =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact subset_rfl
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact ⟨hcard, Or.inl hclique⟩
      · simp
      · intro v hv
        simp [localTerm, hv]
      · intro hc v hv
        exact ⟨S, by simp, hv⟩
      · intro u hu v hv hadj
        exact ⟨S, by simp, hu, hv⟩
  | regular S hcard hconn hdegree =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact subset_rfl
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact ⟨by omega, Or.inr ⟨hcard, hdegree⟩⟩
      · simp
      · intro v hv
        simp [localTerm, hv]
      · intro hc v hv
        exact ⟨S, by simp, hv⟩
      · intro u hu v hv hadj
        exact ⟨S, by simp, hu, hv⟩
  | glue S T r hS hT hcardS hcardT hinter hcross ihS ihT =>
      obtain ⟨A⟩ := ihS
      obtain ⟨B⟩ := ihT
      refine ⟨⟨A.blocks ++ B.blocks, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        rcases 𝓅.mp               hC with ha | hb
        · exact (A.contained C ha).trans subset_union_left
        · exact (B.contained C hb).trans subset_union_right
      · intro C hC
        rcases 𝓅.mp               hC with ha | hb
        · exact A.atomic C ha
        · exact B.atomic C hb
      · rw [𝓨              , 𝓧              , A.cost_sum, B.cost_sum]
        have hc := card_union_add_card_inter S T
        rw [hinter, card_singleton] at hc
        omega
      · intro v hv
        rw [𝓨              , 𝓧              , A.local_sum_if, B.local_sum_if]
        exact (localDegree_glue hinter hcross hv).symm
      · intro hc v hv
        rcases mem_union.mp hv with hvS | hvT
        · obtain ⟨C, hC, hvC⟩ := A.vertex_cover hcardS v hvS
          exact ⟨C, 𝓅.mpr               (Or.inl hC), hvC⟩
        · obtain ⟨C, hC, hvC⟩ := B.vertex_cover hcardT v hvT
          exact ⟨C, 𝓅.mpr               (Or.inr hC), hvC⟩
      · intro u hu v hv hadj
        rcases adj_same_piece hinter hcross hu hv hadj with hh | hh
        · obtain ⟨C, hC, huC, hvC⟩ := A.edge_cover u hh.1 v hh.2 hadj
          exact ⟨C, 𝓅.mpr               (Or.inl hC), huC, hvC⟩
        · obtain ⟨C, hC, huC, hvC⟩ := B.edge_cover u hh.1 v hh.2 hadj
          exact ⟨C, 𝓅.mpr               (Or.inr hC), huC, hvC⟩

def degreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, localDegree G S v

lemma localDegree_le_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) : localDegree G S v ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hadj.ne.symm, hwS⟩
  exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)

lemma localTerm_sum_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {B S : Finset V} (hBS : B ⊆ S) :
    (∑ v ∈ S, localTerm G v B) = degreeSum G B := by
  have hf : S.filter (fun v => v ∈ B) = B := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBS h, h⟩⟩
  simp only [localTerm]
  rw [← sum_filter, hf]
  rfl

lemma AtomCover.degreeSum_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) :
    degreeSum G S = (h.blocks.map (degreeSum G)).sum := by
  have hcomm (bs : List (Finset V)) (hsub : ∀ B ∈ bs, B ⊆ S) :
      (∑ v ∈ S, (bs.map (localTerm G v)).sum) = (bs.map (degreeSum G)).sum := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
        have hBS : B ⊆ S := hsub B (𝔉                 )
        have hbs : ∀ C ∈ bs, C ⊆ S := fun C hC => hsub C (𝓿                    _ hC)
        simp only [𝓖            , 𝓣            , sum_add_distrib]
        rw [localTerm_sum_subset hBS, ih hbs]
  calc
    _ = ∑ v ∈ S, (h.blocks.map (localTerm G v)).sum := by
      apply sum_congr rfl
      intro v hv
      exact (h.local_sum v hv).symm
    _ = _ := hcomm h.blocks h.contained

lemma degreeSum_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hc : G.IsClique (B : Set V)) :
    degreeSum G B = B.card * (B.card - 1) := by
  unfold degreeSum
  calc
    _ = ∑ _v ∈ B, (B.card - 1) := by
      apply sum_congr rfl
      intro v hv
      exact localDegree_eq_card_sub_one_of_clique hc hv
    _ = _ := by simp

omit [DecidableEq V] in
lemma degreeSum_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hd : ∀ v ∈ B, localDegree G B v = 2) :
    degreeSum G B = 2 * B.card := by
  unfold degreeSum
  calc
    _ = ∑ _v ∈ B, 2 := by
      apply sum_congr rfl
      exact hd
    _ = _ := by simp [mul_comm]

lemma clique_of_localDegree_eq_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hd : ∀ v ∈ B, localDegree G B v = B.card - 1) :
    G.IsClique (B : Set V) := by
  intro v hv w hw hvw
  have hsub : B.filter (G.Adj v) ⊆ B.erase v := by
    intro x hx
    obtain ⟨hxB, hAdj⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hAdj.ne.symm, hxB⟩
  have hcard : (B.erase v).card ≤ (B.filter (G.Adj v)).card := by
    rw [card_erase_of_mem hv]
    exact (hd v hv).ge
  have heq : B.filter (G.Adj v) = B.erase v := eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ B.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  rw [← heq] at hw'
  exact (mem_filter.mp hw').2

lemma clique_of_regular_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hcard : B.card = 3)
    (hd : ∀ v ∈ B, localDegree G B v = 2) : G.IsClique (B : Set V) := by
  apply clique_of_localDegree_eq_card_sub_one
  intro v hv
  rw [hd v hv, hcard]

def AtomCover.reorder {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {bs : List (Finset V)}
    (hp : h.blocks.Perm bs) : AtomCover G S := by
  refine ⟨bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    exact h.contained B (hp.mem_iff.mpr hB)
  · intro B hB
    exact h.atomic B (hp.mem_iff.mpr hB)
  · exact (hp.map _).sum_eq.symm.trans h.cost_sum
  · intro v hv
    exact (hp.map _).sum_eq.symm.trans (h.local_sum v hv)
  · intro hc v hv
    obtain ⟨B, hB, hvB⟩ := h.vertex_cover hc v hv
    exact ⟨B, hp.mem_iff.mp hB, hvB⟩
  · intro u hu v hv hadj
    obtain ⟨B, hB, huB, hvB⟩ := h.edge_cover u hu v hv hadj
    exact ⟨B, hp.mem_iff.mp hB, huB, hvB⟩

end P62
end P62_Part_AtomCover

section P62_Part_Bookkeeping


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
lemma localDegree_add_of_disjoint (S T : Finset V) (hdisjoint : Disjoint S T) (v : V) :
    localDegree G S v + localDegree G T v = localDegree G (S ∪ T) v := by
  unfold localDegree
  rw [𝓭                  , 𝒲                            ]
  exact hdisjoint.mono (𝒻                    _ _) (𝒻                    _ _)

lemma localDegree_add_of_partition (S T : Finset V) (hdisjoint : Disjoint S T)
    (hunion : S ∪ T = 𝒦          ) (v : V) :
    localDegree G S v + localDegree G T v = G.degree v := by
  rw [localDegree_add_of_disjoint G S T hdisjoint, hunion, localDegree_univ]

omit [Fintype V] [DecidableEq V] in
lemma cross_degree_sum_comm (S T : Finset V) :
    (∑ v ∈ S, localDegree G T v) = ∑ w ∈ T, localDegree G S w := by
  simp only [localDegree, 𝔳                      , 𝔟                ]
  rw [𝔢              ]
  apply 𝓆                rfl
  intro w hw
  apply 𝓆                rfl
  intro v hv
  simp only [G.adj_comm]

lemma sum_degrees_on_high (hcard : 𝓀            V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v) :
    (∑ v ∈ highVertices G, G.degree v) = 5 * (highVertices G).card + 3 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have hc := low_high_card_add G hcard hmin
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hedges] at hsum
  have hlow : (∑ v ∈ lowVertices G, G.degree v) = 5 * (lowVertices G).card := by
    calc
      _ = ∑ _v ∈ lowVertices G, 5 := by
        apply 𝓆                rfl
        intro v hv
        exact (𝒜.mp                 hv).2
      _ = _ := by simp [mul_comm]
  have hsplit : (∑ v ∈ lowVertices G, G.degree v) +
      (∑ v ∈ highVertices G, G.degree v) = 58 := by
    rw [← 𝔍                hd, hu]
    exact hsum
  omega

lemma degree_high_add_card_le_nine (hcard : 𝓀            V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v)
    {v : V} (hv : v ∈ highVertices G) :
    G.degree v + (highVertices G).card ≤ 9 := by
  have hsum := sum_degrees_on_high G hcard hedges hmin
  have htail : 6 * ((highVertices G).card - 1) ≤
      ∑ w ∈ (highVertices G).erase v, G.degree w := by
    calc
      _ = ∑ _w ∈ (highVertices G).erase v, 6 := by
        simp [𝒥                        hv, mul_comm]
      _ ≤ _ := by
        apply 𝔇                
        intro w hw
        have hh : 5 < G.degree w :=
          (𝒜.mp                 (𝒬                       hw)).2
        omega
  have heq := 𝓼                    (s := highVertices G) (f := fun w => G.degree w) hv
  have hpos := 𝒳.mpr               ⟨v, hv⟩
  omega

lemma high_degree_eq_six_of_card_three (hcard : 𝓀            V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v)
    (hthree : (highVertices G).card = 3) :
    ∀ v ∈ highVertices G, G.degree v = 6 := by
  intro v hv
  have hle := degree_high_add_card_le_nine G hcard hedges hmin hv
  have hgt : 5 < G.degree v := (𝒜.mp                 hv).2
  omega

lemma low_internal_degree_bounds (hmin : ∀ v, 5 ≤ G.degree v)
    {v : V} (hv : v ∈ lowVertices G) :
    5 - (highVertices G).card ≤ localDegree G (lowVertices G) v ∧
      localDegree G (lowVertices G) v ≤ 5 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have heq := localDegree_add_of_partition G (lowVertices G) (highVertices G) hd hu v
  have hdeg : G.degree v = 5 := (𝒜.mp                 hv).2
  have hcard : localDegree G (highVertices G) v ≤ (highVertices G).card :=
    𝓦                     _ _
  omega

lemma low_high_internal_degree_sum (hcard : 𝓀            V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v) :
    degreeSum G (lowVertices G) + 10 * (highVertices G).card =
      52 + degreeSum G (highVertices G) := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have hc := low_high_card_add G hcard hmin
  have hhigh := sum_degrees_on_high G hcard hedges hmin
  have hlow : degreeSum G (lowVertices G) +
      (∑ v ∈ lowVertices G, localDegree G (highVertices G) v) =
        5 * (lowVertices G).card := by
    calc
      _ = ∑ v ∈ lowVertices G,
          (localDegree G (lowVertices G) v + localDegree G (highVertices G) v) := by
        rw [𝓥                     ]
        rfl
      _ = ∑ _v ∈ lowVertices G, 5 := by
        apply 𝓆                rfl
        intro v hv
        rw [localDegree_add_of_partition G _ _ hd hu]
        exact (𝒜.mp                 hv).2
      _ = _ := by simp [mul_comm]
  have hhigh' : degreeSum G (highVertices G) +
      (∑ v ∈ highVertices G, localDegree G (lowVertices G) v) =
        5 * (highVertices G).card + 3 := by
    calc
      _ = ∑ v ∈ highVertices G,
          (localDegree G (highVertices G) v + localDegree G (lowVertices G) v) := by
        rw [𝓥                     ]
        rfl
      _ = ∑ v ∈ highVertices G, G.degree v := by
        apply 𝓆                rfl
        intro v hv
        rw [Nat.add_comm, localDegree_add_of_partition G _ _ hd hu]
      _ = _ := hhigh
  rw [cross_degree_sum_comm G] at hlow
  omega

end P62
end P62_Part_Bookkeeping

section P62_Part_CriticalSetup


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma critical_low_forest (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5) :
    GallaiForestOn G (lowVertices G) := by
  apply gallaiForestOn_of_connected_induces G (lowVertices G)
  intro T hT hconn
  apply critical_low_connected_gallai G T hconn _ hnc hcrit
  intro v hv
  exact (𝒜.mp                 (hT hv)).2

omit [Fintype V] [DecidableRel G.Adj] in
lemma clique_card_le_five_of_deleted_colorable (B : Finset V) {r : V}
    (hr : r ∉ B) (hclique : G.IsClique (B : Set V))
    (hcolor : (G.induce {u : V | u ≠ r}).Colorable 5) : B.card ≤ 5 := by
  classical
  obtain ⟨c⟩ := hcolor
  have hne (v : (B : Set V)) : v.val ≠ r := fun he => hr (he ▸ v.property)
  let f : ↥(B : Set V) → Fin 5 := fun v => c ⟨v.val, hne v⟩
  have hinj : 𝓻                  f := by
    intro v w hfw
    by_contra hvw
    have hvals : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    have hadj : (G.induce {u : V | u ≠ r}).Adj ⟨v.val, hne v⟩ ⟨w.val, hne w⟩ :=
      hclique v.property w.property hvals
    exact c.valid hadj hfw
  have hcard := 𝓳                            f hinj
  simpa using hcard

lemma critical_low_clique_bound
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5)
    (hhigh : (highVertices G).Nonempty) :
    ∀ B ⊆ lowVertices G, G.IsClique (B : Set V) → B.card ≤ 5 := by
  obtain ⟨r, hr⟩ := hhigh
  intro B hB hclique
  apply clique_card_le_five_of_deleted_colorable G B _ hclique (hcrit r)
  intro hrB
  have hlow : G.degree r = 5 := (𝒜.mp                 (hB hrB)).2
  have hhigh' : 5 < G.degree r := (𝒜.mp                 hr).2
  omega

omit [Fintype V] [DecidableEq V] in
lemma degreeSum_eq_zero_of_card_one {S : Finset V} (hcard : S.card = 1) :
    degreeSum G S = 0 := by
  obtain ⟨r, rfl⟩ := 𝓗.mp                  hcard
  simp [degreeSum, localDegree]

omit [Fintype V] in
lemma two_vertices_dichotomy (S : Finset V) (hcard : S.card = 2) :
    (G.IsIndepSet (S : Set V) ∧ degreeSum G S = 0) ∨
      (G.IsClique (S : Set V) ∧ degreeSum G S = 2) := by
  obtain ⟨x, y, hxy, rfl⟩ := 𝔂.mp                  hcard
  by_cases hadj : G.Adj x y
  · right
    have hclique : G.IsClique (({x, y} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [𝔦             , 𝒶                , 𝒸                   ] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    refine ⟨hclique, ?_⟩
    rw [degreeSum_clique hclique]
    simp [hxy]
  · left
    have hno : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), ¬ G.Adj a b := by
      intro a ha b hb
      simp only [𝒶                , 𝒸                   ] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => h.ne rfl
      · exact hadj
      · exact fun h => hadj h.symm
      · exact fun h => h.ne rfl
    refine ⟨?_, ?_⟩
    · apply (G.isIndepSet_iff).mpr
      intro a ha b hb hne
      exact hno a ha b hb
    · unfold degreeSum
      apply 𝔡                 
      intro v hv
      unfold localDegree
      have hfilter : ({x, y} : Finset V).filter (G.Adj v) = ∅ := by
        apply 𝓑.mpr                         
        intro w hw
        exact hno v hv w hw
      rw [hfilter, 𝔴                ]

end P62
end P62_Part_CriticalSetup

section P62_Part_ShapeDefs


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def BridgeCliquesOn (G : SimpleGraph V) (S : Finset V) (a b : ℕ) : Prop :=
  ∃ A B : Finset V, ∃ x y : V,
    Disjoint A B ∧ A ∪ B = S ∧ A.card = a ∧ B.card = b ∧
      G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧ x ∈ A ∧ y ∈ B ∧
        ∀ u ∈ A, ∀ v ∈ B, (G.Adj u v ↔ u = x ∧ v = y)

def SeparateCliquesOn (G : SimpleGraph V) (S : Finset V) (a b : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.card = a ∧ B.card = b ∧
    G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧ noCross G A B

end P62
end P62_Part_ShapeDefs

section P62_Part_NumericAtoms



namespace P62

abbrev AtomCode := Fin 11

def atomCost (a : AtomCode) : ℕ :=
  if a.val < 4 then a.val + 1 else a.val - 1

def atomWeight (a : AtomCode) : ℕ :=
  if a.val < 4 then (a.val + 1) * (a.val + 2) else 2 * a.val

lemma atomCost_pos : ∀ a : AtomCode, 0 < atomCost a := by decide

lemma atomCost_le_nine : ∀ a : AtomCode, atomCost a ≤ 9 := by decide

lemma atomWeight_le_five_mul_cost :
    ∀ a : AtomCode, atomWeight a ≤ 5 * atomCost a := by decide

lemma length_le_atomCost_sum (xs : List AtomCode) :
    xs.length ≤ (xs.map atomCost).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [𝓴               , 𝓖            , 𝓣            ]
    have ha := atomCost_pos a
    omega

lemma atomWeight_sum_le_five_mul_cost_sum (xs : List AtomCode) :
    (xs.map atomWeight).sum ≤ 5 * (xs.map atomCost).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [𝓖            , 𝓣            ]
    have ha := atomWeight_le_five_mul_cost a
    omega

def packs : ℕ → ℕ → ℕ → List (List AtomCode)
  | 0, cost, weight => if cost = 0 ∧ weight = 0 then [[]] else []
  | fuel + 1, cost, weight =>
      (if cost = 0 ∧ weight = 0 then [[]] else []) ++
        (𝕄             11).flatMap (fun a =>
          if atomCost a ≤ cost ∧ atomWeight a ≤ weight then
            (packs fuel (cost - atomCost a) (weight - atomWeight a)).map (List.cons a)
          else [])

lemma mem_packs_of_sums {fuel cost weight : ℕ} {xs : List AtomCode}
    (hlen : xs.length ≤ fuel) (hcost : (xs.map atomCost).sum = cost)
    (hweight : (xs.map atomWeight).sum = weight) :
    xs ∈ packs fuel cost weight := by
  induction fuel generalizing xs cost weight with
  | zero =>
    have hxs : xs = [] := 𝓹.mp                       (by omega)
    subst xs
    simp only [𝓛           , 𝓲           ] at hcost hweight
    subst cost
    subst weight
    simp [packs]
  | succ fuel ih =>
    cases xs with
    | nil =>
      simp only [𝓛           , 𝓲           ] at hcost hweight
      subst cost
      subst weight
      simp [packs]
    | cons a xs =>
      simp only [𝓴               ] at hlen
      simp only [𝓖            , 𝓣            ] at hcost hweight
      have hca : atomCost a ≤ cost := by omega
      have hwa : atomWeight a ≤ weight := by omega
      have hcm : (xs.map atomCost).sum = cost - atomCost a := by omega
      have hwm : (xs.map atomWeight).sum = weight - atomWeight a := by omega
      have hm := ih (xs := xs) (cost := cost - atomCost a)
        (weight := weight - atomWeight a) (by omega) hcm hwm
      apply 𝔾                     _
      apply 𝔸.mpr               
      refine ⟨a, 𝔹                 a, ?_⟩
      simp only [if_pos (And.intro hca hwa)]
      exact 𝔔.mpr            ⟨xs, hm, rfl⟩

lemma atom_list_mem_packs (xs : List AtomCode) :
    xs ∈ packs (xs.map atomCost).sum (xs.map atomCost).sum (xs.map atomWeight).sum :=
  mem_packs_of_sums (length_le_atomCost_sum xs) rfl rfl

lemma packs_9_9_42 :
    packs 9 9 42 = [[0, 3, 3], [3, 0, 3], [3, 3, 0]] := by decide

lemma packs_8_8_34 :
    packs 8 8 34 = [[0, 2, 3], [0, 3, 2], [2, 0, 3],
      [2, 3, 0], [3, 0, 2], [3, 2, 0]] := by decide

lemma packs_8_8_32 :
    packs 8 8 32 = [[1, 1, 3], [1, 3, 1], [3, 1, 1]] := by decide

lemma packs_7_7_28 :
    packs 7 7 28 = [[0, 1, 3], [0, 3, 1], [1, 0, 3],
      [1, 3, 0], [3, 0, 1], [3, 1, 0], [3, 4], [4, 3]] := by decide

lemma packs_cost3_large :
    ∀ weight : Fin 51, 10 ≤ weight.val →
      ∀ xs ∈ packs 3 3 weight.val, xs = [2] := by decide

lemma packs_cost4_large :
    ∀ weight : Fin 51, 16 ≤ weight.val →
      ∀ xs ∈ packs 4 4 weight.val, xs = [3] := by decide

lemma packs_cost3_weight_bound :
    ∀ weight : Fin 51, ∀ xs ∈ packs 3 3 weight.val, weight.val ≤ 12 := by decide

lemma atomWeight_sum_le_twelve_of_cost3 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 3) : (xs.map atomWeight).sum ≤ 12 := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost3_weight_bound ⟨(xs.map atomWeight).sum, hwlt⟩ xs hm

lemma atom_profile_cost3 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 3) (hweight : 10 ≤ (xs.map atomWeight).sum) :
    xs = [2] := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost3_large ⟨(xs.map atomWeight).sum, hwlt⟩ hweight xs hm

lemma atom_profile_cost4 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 4) (hweight : 16 ≤ (xs.map atomWeight).sum) :
    xs = [3] := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost4_large ⟨(xs.map atomWeight).sum, hwlt⟩ hweight xs hm

end P62
end P62_Part_NumericAtoms

section P62_Part_GraphAtoms


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

def CodeDescribes (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (c : AtomCode) : Prop :=
  match c.val with
  | 0 => B.card = 2 ∧ G.IsClique (B : Set V)
  | 1 => B.card = 3 ∧ G.IsClique (B : Set V)
  | 2 => B.card = 4 ∧ G.IsClique (B : Set V)
  | 3 => B.card = 5 ∧ G.IsClique (B : Set V)
  | r => B.card = r ∧ ∀ v ∈ B, localDegree G B v = 2

noncomputable def blockCode (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : AtomCode := by
  classical
  exact ⟨(if G.IsClique (B : Set V) then B.card - 2 else B.card) % 11,
    Nat.mod_lt _ (by decide)⟩

lemma blockCode_describes {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (h : GallaiAtom G B) (hcard : B.card ≤ 10)
    (hclique : G.IsClique (B : Set V) → B.card ≤ 5) :
    CodeDescribes G B (blockCode G B) := by
  classical
  by_cases hc : G.IsClique (B : Set V)
  · have hlo := h.1
    have hhi := hclique hc
    have hcases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hcases with he | he | he | he <;>
      simp [CodeDescribes, blockCode, hc, he]
  · obtain ⟨hthree, hd⟩ := h.2.resolve_left hc
    have hfour : 4 ≤ B.card := by
      by_contra hn
      have he : B.card = 3 := by omega
      exact hc (clique_of_regular_three he hd)
    have hcases : B.card = 4 ∨ B.card = 5 ∨ B.card = 6 ∨ B.card = 7 ∨
        B.card = 8 ∨ B.card = 9 ∨ B.card = 10 := by omega
    rcases hcases with he | he | he | he | he | he | he <;>
      simp [CodeDescribes, blockCode, hc, he] <;> exact hd

omit [DecidableEq V] in
lemma CodeDescribes.cost {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) :
    atomCost c = B.card - 1 := by
  fin_cases c <;> simp [CodeDescribes] at h <;> simp [atomCost, h.1]

lemma CodeDescribes.weight {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) :
    atomWeight c = degreeSum G B := by
  fin_cases c <;> simp [CodeDescribes] at h
  all_goals first
    | simpa [atomWeight, h.1] using (degreeSum_clique h.2).symm
    | simpa [atomWeight, h.1] using (degreeSum_regular h.2).symm

omit [DecidableEq V] in
lemma CodeDescribes.clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) (hc : c.val < 4) :
    B.card = c.val + 2 ∧ G.IsClique (B : Set V) := by
  fin_cases c <;> simp_all [CodeDescribes]

lemma AtomCover.block_described {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card ≤ 10)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    {B : Finset V} (hB : B ∈ h.blocks) : CodeDescribes G B (blockCode G B) :=
  blockCode_describes (h.atomic B hB)
    ((card_le_card (h.contained B hB)).trans hcard) (hclique B (h.contained B hB))

lemma AtomCover.code_sums {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card ≤ 10)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5) :
    ((h.blocks.map (blockCode G)).map atomCost).sum = S.card - 1 ∧
      ((h.blocks.map (blockCode G)).map atomWeight).sum = degreeSum G S := by
  have hdesc (B : Finset V) (hB : B ∈ h.blocks) : CodeDescribes G B (blockCode G B) :=
    blockCode_describes (h.atomic B hB)
      ((card_le_card (h.contained B hB)).trans hcard) (hclique B (h.contained B hB))
  constructor
  · calc
      _ = (h.blocks.map (fun B => B.card - 1)).sum := by
        rw [𝔖           ]
        congr 1
        apply 𝔄                  
        intro B hB
        exact (hdesc B hB).cost
      _ = _ := h.cost_sum
  · calc
      _ = (h.blocks.map (degreeSum G)).sum := by
        rw [𝔖           ]
        congr 1
        apply 𝔄                  
        intro B hB
        exact (hdesc B hB).weight
      _ = _ := h.degreeSum_eq.symm

end P62
end P62_Part_GraphAtoms

section P62_Part_ForestAtoms


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma noCross_symm {G : SimpleGraph V} {S T : Finset V} (h : noCross G S T) :
    noCross G T S := by
  intro v hv u hu hadj
  exact h u hu v hv hadj.symm

lemma localDegree_union_of_noCross_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : noCross G S T) {v : V} (hv : v ∈ S) :
    localDegree G (S ∪ T) v = localDegree G S v := by
  have ht : T.filter (G.Adj v) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w hw
    exact h v hv w hw
  simp only [localDegree, filter_union, ht, union_empty]

lemma localDegree_union_of_noCross_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : noCross G S T) {v : V} (hv : v ∈ T) :
    localDegree G (S ∪ T) v = localDegree G T v := by
  rw [union_comm]
  exact localDegree_union_of_noCross_left (noCross_symm h) hv

lemma degreeSum_disjoint_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hd : Disjoint S T) (hc : noCross G S T) :
    degreeSum G (S ∪ T) = degreeSum G S + degreeSum G T := by
  unfold degreeSum
  rw [sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro v hv
    exact localDegree_union_of_noCross_left hc hv
  · apply sum_congr rfl
    intro v hv
    exact localDegree_union_of_noCross_right hc hv

lemma GallaiTreeOn.connected {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : (G.induce (S : Set V)).Connected := by
  induction h with
  | singleton v =>
      let : Nonempty (↑({v} : Finset V) : Set V) := ⟨⟨v, mem_singleton_self v⟩⟩
      let : Subsingleton (↑({v} : Finset V) : Set V) :=
        ⟨fun x y => Subtype.ext ((mem_singleton.mp x.property).trans
          (mem_singleton.mp y.property).symm)⟩
      exact Connected.of_subsingleton
  | clique S hcard hclique =>
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
      let : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
      rw [SimpleGraph.induce_eq_top.mpr hclique]
      exact connected_top
  | regular S hcard hconn hdegree => exact hconn
  | glue S T r hS hT hcardS hcardT hinter hcross ihS ihT =>
      have hr : r ∈ S ∩ T := by rw [hinter]; exact mem_singleton_self r
      obtain ⟨hrS, hrT⟩ := mem_inter.mp hr
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨r, mem_union_left T hrS⟩, ?_⟩
      intro v
      rcases mem_union.mp v.property with hvS | hvT
      · let emb := G.induceHomOfLE
          (show (S : Set V) ⊆ (↑(S ∪ T) : Set V) from fun x hx => mem_union_left T hx)
        exact (ihS ⟨r, hrS⟩ ⟨v.val, hvS⟩).map emb.toHom
      · let emb := G.induceHomOfLE
          (show (T : Set V) ⊆ (↑(S ∪ T) : Set V) from fun x hx => mem_union_right S hx)
        exact (ihT ⟨r, hrT⟩ ⟨v.val, hvT⟩).map emb.toHom

structure ForestCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) where
  components : List (Finset V)
  contained : ∀ C ∈ components, C ⊆ S
  trees : ∀ C ∈ components, GallaiTreeOn G C
  separated : components.Pairwise (fun C D => Disjoint C D ∧ noCross G C D)
  card_sum : (components.map 𝓩          ).sum = S.card
  degree_sum : (components.map (degreeSum G)).sum = degreeSum G S
  local_eq : ∀ C ∈ components, ∀ v ∈ C, localDegree G C v = localDegree G S v
  vertex_cover : ∀ v ∈ S, ∃ C ∈ components, v ∈ C

lemma GallaiForestOn.forestCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiForestOn G S) : Nonempty (ForestCover G S) := by
  induction h with
  | empty =>
      refine ⟨⟨[], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [degreeSum]
  | tree S htree =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        have heq : C = S := by simpa using hC
        subst C
        exact subset_rfl
      · intro C hC
        have heq : C = S := by simpa using hC
        subst C
        exact htree
      · simp
      · simp
      · simp
      · intro C hC v hv
        have heq : C = S := by simpa using hC
        subst C
        rfl
      · intro v hv
        exact ⟨S, by simp, hv⟩
  | union S T hS hT hd hc ihS ihT =>
      obtain ⟨A⟩ := ihS
      obtain ⟨B⟩ := ihT
      refine ⟨⟨A.components ++ B.components, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        rcases 𝓅.mp               hC with ha | hb
        · exact (A.contained C ha).trans subset_union_left
        · exact (B.contained C hb).trans subset_union_right
      · intro C hC
        rcases 𝓅.mp               hC with ha | hb
        · exact A.trees C ha
        · exact B.trees C hb
      · rw [𝔷                   ]
        refine ⟨A.separated, B.separated, ?_⟩
        intro C hC D hD
        have hCS := A.contained C hC
        have hDT := B.contained D hD
        refine ⟨Disjoint.mono hCS hDT hd, ?_⟩
        intro u hu v hv hadj
        exact hc u (hCS hu) v (hDT hv) hadj
      · rw [𝓨              , 𝓧              , A.card_sum, B.card_sum,
          card_union_of_disjoint hd]
      · rw [𝓨              , 𝓧              , A.degree_sum, B.degree_sum,
          degreeSum_disjoint_union hd hc]
      · intro C hC v hv
        rcases 𝓅.mp               hC with ha | hb
        · exact (A.local_eq C ha v hv).trans
            (localDegree_union_of_noCross_left hc (A.contained C ha hv)).symm
        · exact (B.local_eq C hb v hv).trans
            (localDegree_union_of_noCross_right hc (B.contained C hb hv)).symm
      · intro v hv
        rcases mem_union.mp hv with hvS | hvT
        · obtain ⟨C, hC, hvC⟩ := A.vertex_cover v hvS
          exact ⟨C, 𝓅.mpr               (Or.inl hC), hvC⟩
        · obtain ⟨C, hC, hvC⟩ := B.vertex_cover v hvT
          exact ⟨C, 𝓅.mpr               (Or.inr hC), hvC⟩

lemma ForestCover.component_card_lower {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : ForestCover G S) {d : ℕ}
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) {C : Finset V}
    (hC : C ∈ h.components) : d + 1 ≤ C.card := by
  obtain ⟨v, hv⟩ := (h.trees C hC).nonempty
  have hlo := hmin v (h.contained C hC hv)
  rw [← h.local_eq C hC v hv] at hlo
  have hhi := localDegree_le_card_sub_one (G := G) hv
  have hpos : 0 < C.card := card_pos.mpr ⟨v, hv⟩
  omega

lemma ForestCover.component_card_sum_lower {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : ForestCover G S) {d : ℕ}
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) :
    h.components.length * (d + 1) ≤ S.card := by
  rw [← h.card_sum]
  have haux (cs : List (Finset V)) (hc : ∀ C ∈ cs, d + 1 ≤ C.card) :
      cs.length * (d + 1) ≤ (cs.map 𝓩          ).sum := by
    induction cs with
    | nil => simp
    | cons C cs ih =>
        have hC := hc C (𝔉                 )
        have hcs : ∀ D ∈ cs, d + 1 ≤ D.card := fun D hD => hc D (𝓿                    _ hD)
        have hit := ih hcs
        simp only [𝓴               , 𝓖            , 𝓣            , Nat.add_mul]
        omega
  exact haux h.components (fun C hC => h.component_card_lower hmin hC)

end P62
end P62_Part_ForestAtoms

section P62_Part_Shapes


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

lemma exists_cross_edge_of_connected {G : SimpleGraph V}
    {S A B : Finset V} (hconn : (G.induce (S : Set V)).Connected)
    (hu : A ∪ B = S) (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  classical
  by_contra hn
  have hc : noCross G A B := by
    intro x hx y hy hadj
    exact hn ⟨x, hx, y, hy, hadj⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have haS : a ∈ S := hu ▸ mem_union_left B ha
  have hbS : b ∈ S := hu ▸ mem_union_right A hb
  have stay : ∀ {u v : (S : Set V)}, (G.induce (S : Set V)).Walk u v →
      u.val ∈ A → v.val ∈ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v hadj p ih =>
        intro huA
        apply ih
        by_cases hwA : w.val ∈ A
        · exact hwA
        · have hwU : w.val ∈ A ∪ B := hu.symm ▸ w.property
          have hwB : w.val ∈ B := (mem_union.mp hwU).resolve_left hwA
          exact False.elim (hc u.val huA w.val hwB hadj)
  obtain ⟨p⟩ := hconn ⟨a, haS⟩ ⟨b, hbS⟩
  exact 𝒢.mp                    hd (stay p ha) hb

lemma AtomCover.local_sum_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B C : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B, C])
    {v : V} (hv : v ∈ S) :
    localDegree G S v = localTerm G v A + localTerm G v B + localTerm G v C := by
  have hh := (hp.map (localTerm G v)).sum_eq
  rw [h.local_sum v hv] at hh
  simpa [Nat.add_assoc] using hh

lemma AtomCover.local_sum_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B])
    {v : V} (hv : v ∈ S) :
    localDegree G S v = localTerm G v A + localTerm G v B := by
  have hh := (hp.map (localTerm G v)).sum_eq
  rw [h.local_sum v hv] at hh
  simpa using hh

lemma AtomCover.bridge_of_three_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B E : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B, E])
    (hconn : (G.induce (S : Set V)).Connected)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hE : E.card = 2) (hAs : 2 ≤ A.card) (hBs : 2 ≤ B.card)
    (hcard : A.card + B.card = S.card)
    (hlarge : 5 < (A.card - 1) + (B.card - 1))
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) :
    BridgeCliquesOn G S A.card B.card := by
  have hAm : A ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hBm : B ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hEm : E ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hAS := h.contained A hAm
  have hBS := h.contained B hBm
  have hd : Disjoint A B := by
    rw [𝒢                   ]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h.local_sum_three hp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hA hvA
    have hb := localDegree_eq_card_sub_one_of_clique hB hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hu : A ∪ B = S := by
    apply eq_of_subset_of_card_le (union_subset hAS hBS)
    rw [card_union_of_disjoint hd, hcard]
  obtain ⟨x, hxA, y, hyB, hxy⟩ := exists_cross_edge_of_connected hconn hu hd
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have cross_in_E : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u ∈ E ∧ v ∈ E := by
    intro u huA v hvB hadj
    obtain ⟨C, hC, huC, hvC⟩ := h.edge_cover u (hAS huA) v (hBS hvB) hadj
    have hcases : C = A ∨ C = B ∨ C = E := by simpa using hp.mem_iff.mp hC
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (𝒢.mp                    hd hvC hvB)
    · exact False.elim (𝒢.mp                    hd huA huC)
    · exact ⟨huC, hvC⟩
  obtain ⟨hxE, hyE⟩ := cross_in_E x hxA y hyB hxy
  have hpair : ({x, y} : Finset V) ⊆ E := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxE
    · exact hyE
  have heq : E = {x, y} := by
    symm
    apply eq_of_subset_of_card_le hpair
    simp [hE, hxy.ne]
  refine ⟨A, B, x, y, hd, hu, rfl, rfl, hA, hB, hxA, hyB, ?_⟩
  intro u huA v hvB
  constructor
  · intro hadj
    obtain ⟨huE, hvE⟩ := cross_in_E u huA v hvB hadj
    have hue : u = x ∨ u = y := by simpa [heq] using huE
    have hve : v = x ∨ v = y := by simpa [heq] using hvE
    have huy : u ≠ y := by
      intro he
      exact 𝒢.mp                    hd (he ▸ huA) hyB
    have hvx : v ≠ x := by
      intro he
      exact 𝒢.mp                    hd hxA (he ▸ hvB)
    exact ⟨hue.resolve_right huy, hve.resolve_left hvx⟩
  · rintro ⟨rfl, rfl⟩
    exact hxy

lemma AtomCover.reorder_codes {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {cs : List AtomCode}
    (hp : (h.blocks.map (blockCode G)).Perm cs) :
    ∃ h' : AtomCover G S, h'.blocks.map (blockCode G) = cs := by
  have hr : Relation.Comp (fun a b => a = 𝕁        (blockCode G) b) 𝕊        
      cs h.blocks := by
    rw [𝕆                    ]
    exact hp.symm
  obtain ⟨bs, hmap, hperm⟩ := hr
  exact ⟨h.reorder hperm.symm, hmap.symm⟩

lemma map_eq_three {α β : Type} {f : α → β} {xs : List α} {a b c : β}
    (h : xs.map f = [a, b, c]) :
    ∃ x y z, xs = [x, y, z] ∧ f x = a ∧ f y = b ∧ f z = c := by
  have hlen : xs.length = 3 := by
    have hh := congrArg 𝔗           h
    simpa using hh
  obtain ⟨x, y, z, heq⟩ := 𝕂.mp                    hlen
  subst xs
  simp only [𝓖            , 𝓛           , List.cons.injEq, and_true] at h
  exact ⟨x, y, z, rfl, h.1, h.2.1, h.2.2⟩

lemma map_eq_two {α β : Type} {f : α → β} {xs : List α} {a b : β}
    (h : xs.map f = [a, b]) :
    ∃ x y, xs = [x, y] ∧ f x = a ∧ f y = b := by
  have hlen : xs.length = 2 := by
    have hh := congrArg 𝔗           h
    simpa using hh
  obtain ⟨x, y, heq⟩ := 𝔊.mp                  hlen
  subst xs
  simp only [𝓖            , 𝓛           , List.cons.injEq, and_true] at h
  exact ⟨x, y, rfl, h.1, h.2⟩

lemma AtomCover.bridge_of_code_profile {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {c : AtomCode}
    (hc0 : 0 < c.val) (hc4 : c.val < 4) (hcard : S.card = 7 + c.val)
    (hconn : (G.induce (S : Set V)).Connected)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, c, 0]) :
    BridgeCliquesOn G S 5 (c.val + 2) := by
  have hbound : S.card ≤ 10 := by omega
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, E, hlist, hAc, hBc, hEc⟩ := map_eq_three hmap
  have hAd := h'.block_described hbound hclique (B := A) (by rw [hlist]; simp)
  have hBd := h'.block_described hbound hclique (B := B) (by rw [hlist]; simp)
  have hEd := h'.block_described hbound hclique (B := E) (by rw [hlist]; simp)
  rw [hAc] at hAd
  rw [hBc] at hBd
  rw [hEc] at hEd
  obtain ⟨hAcard, hAclique⟩ := hAd.clique (by decide)
  obtain ⟨hBcard, hBclique⟩ := hBd.clique hc4
  obtain ⟨hEcard, hEclique⟩ := hEd.clique (by decide)
  have hA5 : A.card = 5 := by simpa using hAcard
  have hE2 : E.card = 2 := by simpa using hEcard
  have hpp : h'.blocks.Perm [A, B, E] := by rw [hlist]
  have hh := h'.bridge_of_three_cliques hpp hconn hAclique hBclique hE2
    (by omega) (by omega) (by omega) (by omega) hmax
  simpa only [hA5, hBcard] using hh

lemma AtomCover.not_code_profile_five_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card = 8)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, 4]) : False := by
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, hlist, hAc, hBc⟩ := map_eq_two hmap
  have hAm : A ∈ h'.blocks := by rw [hlist]; simp
  have hBm : B ∈ h'.blocks := by rw [hlist]; simp
  have hAd := h'.block_described (by omega) hclique hAm
  have hBd := h'.block_described (by omega) hclique hBm
  rw [hAc] at hAd
  rw [hBc] at hBd
  change A.card = 5 ∧ G.IsClique (A : Set V) at hAd
  change B.card = 4 ∧ ∀ v ∈ B, localDegree G B v = 2 at hBd
  have hAS := h'.contained A hAm
  have hBS := h'.contained B hBm
  have hpp : h'.blocks.Perm [A, B] := by rw [hlist]
  have hd : Disjoint A B := by
    rw [𝒢                   ]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h'.local_sum_two hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hb := hBd.2 v hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hc := card_le_card (union_subset hAS hBS)
  rw [card_union_of_disjoint hd, hAd.1, hBd.1, hcard] at hc
  omega

lemma AtomCover.not_connected_profile_five_three_three {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (h : AtomCover G S) (hcard : S.card = 9)
    (hconn : (G.induce (S : Set V)).Connected)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, 1, 1]) : False := by
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, C, hlist, hAc, hBc, hCc⟩ := map_eq_three hmap
  have hAm : A ∈ h'.blocks := by rw [hlist]; simp
  have hBm : B ∈ h'.blocks := by rw [hlist]; simp
  have hCm : C ∈ h'.blocks := by rw [hlist]; simp
  have hAd := h'.block_described (by omega) hclique hAm
  have hBd := h'.block_described (by omega) hclique hBm
  have hCd := h'.block_described (by omega) hclique hCm
  rw [hAc] at hAd
  rw [hBc] at hBd
  rw [hCc] at hCd
  change A.card = 5 ∧ G.IsClique (A : Set V) at hAd
  change B.card = 3 ∧ G.IsClique (B : Set V) at hBd
  change C.card = 3 ∧ G.IsClique (C : Set V) at hCd
  have hAS := h'.contained A hAm
  have hBS := h'.contained B hBm
  have hCS := h'.contained C hCm
  have hpp : h'.blocks.Perm [A, B, C] := by rw [hlist]
  have hdAB : Disjoint A B := by
    rw [𝒢                   ]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h'.local_sum_three hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hb := localDegree_eq_card_sub_one_of_clique hBd.2 hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hdAC : Disjoint A C := by
    rw [𝒢                   ]
    intro v hvA hvC
    have hvS := hAS hvA
    have hh := h'.local_sum_three hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hc := localDegree_eq_card_sub_one_of_clique hCd.2 hvC
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvC] at hh
    omega
  have hu : A ∪ (B ∪ C) = S := by
    apply Subset.antisymm (union_subset hAS (union_subset hBS hCS))
    intro v hv
    obtain ⟨D, hD, hvD⟩ := h'.vertex_cover (by omega) v hv
    rw [hlist] at hD
    simp only [𝔓            , 𝔏               , or_false] at hD
    rcases hD with rfl | rfl | rfl
    · exact mem_union_left _ hvD
    · exact mem_union_right _ (mem_union_left _ hvD)
    · exact mem_union_right _ (mem_union_right _ hvD)
  have hd : Disjoint A (B ∪ C) := disjoint_union_right.mpr ⟨hdAB, hdAC⟩
  have hc : noCross G A (B ∪ C) := by
    intro u huA v hvBC hadj
    have huS := hAS huA
    have hvS := union_subset hBS hCS hvBC
    obtain ⟨D, hD, huD, hvD⟩ := h'.edge_cover u huS v hvS hadj
    rw [hlist] at hD
    simp only [𝔓            , 𝔏               , or_false] at hD
    rcases hD with rfl | rfl | rfl
    · exact 𝒢.mp                    hd hvD hvBC
    · exact 𝒢.mp                    hdAB huA huD
    · exact 𝒢.mp                    hdAC huA huD
  obtain ⟨u, huA, v, hvBC, hadj⟩ := exists_cross_edge_of_connected hconn hu hd
    (card_pos.mp (by omega)) ((card_pos.mp (by omega : 0 < B.card)).mono subset_union_left)
  exact hc u huA v hvBC hadj

lemma tree_ten_degree42_bridge55 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 10)
    (hsum : degreeSum G S = 42)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 5 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 10 - 1 = 9 by decide, packs_9_9_42] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 3, 3] ∨
      h.blocks.map (blockCode G) = [3, 0, 3] ∨
      h.blocks.map (blockCode G) = [3, 3, 0] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 3, 0] := by
    rcases hcases with he | he | he <;> rw [he] <;> decide
  exact h.bridge_of_code_profile (c := 3) (by decide) (by decide)
    (by simpa using hcard) htree.connected hclique hmax hp

lemma tree_nine_degree34_bridge54 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 34)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 4 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 9 - 1 = 8 by decide, packs_8_8_34] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 2, 3] ∨
      h.blocks.map (blockCode G) = [0, 3, 2] ∨
      h.blocks.map (blockCode G) = [2, 0, 3] ∨
      h.blocks.map (blockCode G) = [2, 3, 0] ∨
      h.blocks.map (blockCode G) = [3, 0, 2] ∨
      h.blocks.map (blockCode G) = [3, 2, 0] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 2, 0] := by
    rcases hcases with he | he | he | he | he | he <;> rw [he] <;> decide
  exact h.bridge_of_code_profile (c := 2) (by decide) (by decide)
    (by simpa using hcard) htree.connected hclique hmax hp

lemma not_tree_nine_degree32 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 32)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : False := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 9 - 1 = 8 by decide, packs_8_8_32] at hm
  have hcases : h.blocks.map (blockCode G) = [1, 1, 3] ∨
      h.blocks.map (blockCode G) = [1, 3, 1] ∨
      h.blocks.map (blockCode G) = [3, 1, 1] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 1, 1] := by
    rcases hcases with he | he | he <;> rw [he] <;> decide
  exact h.not_connected_profile_five_three_three hcard htree.connected hclique hmax hp

lemma tree_eight_degree28_bridge53 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 8)
    (hsum : degreeSum G S = 28)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 3 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 8 - 1 = 7 by decide, packs_7_7_28] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 1, 3] ∨
      h.blocks.map (blockCode G) = [0, 3, 1] ∨
      h.blocks.map (blockCode G) = [1, 0, 3] ∨
      h.blocks.map (blockCode G) = [1, 3, 0] ∨
      h.blocks.map (blockCode G) = [3, 0, 1] ∨
      h.blocks.map (blockCode G) = [3, 1, 0] ∨
      h.blocks.map (blockCode G) = [3, 4] ∨
      h.blocks.map (blockCode G) = [4, 3] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 1, 0] ∨
      (h.blocks.map (blockCode G)).Perm [3, 4] := by
    rcases hcases with he | he | he | he | he | he | he | he
    · exact Or.inl (by rw [he]; decide)
    · exact Or.inl (by rw [he]; decide)
    · exact Or.inl (by rw [he]; decide)
    · exact Or.inl (by rw [he]; decide)
    · exact Or.inl (by rw [he]; decide)
    · exact Or.inl (by rw [he])
    · exact Or.inr (by rw [he])
    · exact Or.inr (by rw [he]; decide)
  rcases hp with hp | hp
  · exact h.bridge_of_code_profile (c := 1) (by decide) (by decide)
      (by simpa using hcard) htree.connected hclique hmax hp
  · exact False.elim (h.not_code_profile_five_four hcard hclique hmax hp)

end P62
end P62_Part_Shapes

section P62_Part_ForestShapes


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

lemma degreeSum_le_card_mul {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    degreeSum G S ≤ S.card * (S.card - 1) := by
  unfold degreeSum
  calc
    _ ≤ ∑ _v ∈ S, (S.card - 1) := by
      apply sum_le_sum
      intro v hv
      exact localDegree_le_card_sub_one hv
    _ = _ := by simp

lemma clique_of_min_local_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hmin : ∀ v ∈ S, S.card - 1 ≤ localDegree G S v) :
    G.IsClique (S : Set V) := by
  apply clique_of_localDegree_eq_card_sub_one
  intro v hv
  exact 𝔒               (localDegree_le_card_sub_one hv) (hmin v hv)

lemma AtomCover.clique_of_single_code {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {c : AtomCode}
    (hcardlo : 2 ≤ S.card) (hcardhi : S.card ≤ 10) (hc : c.val < 4)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmap : h.blocks.map (blockCode G) = [c]) : G.IsClique (S : Set V) := by
  obtain ⟨B, hlist, hcode⟩ := 𝕀.mp                         hmap
  have hBm : B ∈ h.blocks := by rw [hlist]; simp
  have hBS := h.contained B hBm
  have hSB : S ⊆ B := by
    intro v hv
    obtain ⟨C, hC, hvC⟩ := h.vertex_cover hcardlo v hv
    have hCB : C = B := by simpa [hlist] using hC
    exact hCB ▸ hvC
  have heq : B = S := Subset.antisymm hBS hSB
  have hd := h.block_described hcardhi hclique hBm
  rw [hcode] at hd
  exact heq ▸ (hd.clique hc).2

lemma tree_four_dense_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 4)
    (hsum : 10 ≤ degreeSum G S) : G.IsClique (S : Set V) := by
  obtain ⟨h⟩ := htree.atomCover
  have hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 := by
    intro B hBS hc
    have hh := card_le_card hBS
    omega
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hcost3 : ((h.blocks.map (blockCode G)).map atomCost).sum = 3 := by
    simpa only [hcard] using hcost
  have hm := atom_profile_cost3 hcost3 (by omega)
  exact h.clique_of_single_code (by omega) (by omega) (by decide) hclique hm

lemma tree_five_dense_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 5)
    (hsum : 16 ≤ degreeSum G S) : G.IsClique (S : Set V) := by
  obtain ⟨h⟩ := htree.atomCover
  have hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 := by
    intro B hBS hc
    have hh := card_le_card hBS
    omega
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hcost4 : ((h.blocks.map (blockCode G)).map atomCost).sum = 4 := by
    simpa only [hcard] using hcost
  have hm := atom_profile_cost4 hcost4 (by omega)
  exact h.clique_of_single_code (by omega) (by omega) (by decide) hclique hm

def SeparateTreesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧
    GallaiTreeOn G A ∧ GallaiTreeOn G B ∧ noCross G A B ∧
      d + 1 ≤ A.card ∧ d + 1 ≤ B.card

lemma forest_one_or_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) {d : ℕ}
    (hpos : 0 < S.card) (hmin : ∀ v ∈ S, d ≤ localDegree G S v)
    (hthree : S.card < 3 * (d + 1)) : GallaiTreeOn G S ∨ SeparateTreesOn G S d := by
  obtain ⟨h⟩ := hforest.forestCover
  have hlenpos : 0 < h.components.length := by
    by_contra hn
    have hl : h.components = [] := 𝓹.mp                       (by omega)
    have hh := h.card_sum
    simp only [hl, 𝓛           , 𝓲           ] at hh
    omega
  have hlenle : h.components.length ≤ 2 := by
    have hh := h.component_card_sum_lower hmin
    by_contra hn
    have h3 : 3 ≤ h.components.length := by omega
    have hm := Nat.mul_le_mul_right (d + 1) h3
    omega
  have hlens : h.components.length = 1 ∨ h.components.length = 2 := by omega
  rcases hlens with hlen | hlen
  · obtain ⟨A, hlist⟩ := 𝕃.mp                      hlen
    have hAm : A ∈ h.components := by rw [hlist]; simp
    have hAS := h.contained A hAm
    have hcards : A.card = S.card := by simpa [hlist] using h.card_sum
    have heq : A = S := eq_of_subset_of_card_le hAS hcards.ge
    exact Or.inl (heq ▸ h.trees A hAm)
  · obtain ⟨A, B, hlist⟩ := 𝔊.mp                  hlen
    have hAm : A ∈ h.components := by rw [hlist]; simp
    have hBm : B ∈ h.components := by rw [hlist]; simp
    have hAS := h.contained A hAm
    have hBS := h.contained B hBm
    have hsep : Disjoint A B ∧ noCross G A B := by simpa [hlist] using h.separated
    have hu : A ∪ B = S := by
      apply Subset.antisymm (union_subset hAS hBS)
      intro v hv
      obtain ⟨C, hC, hvC⟩ := h.vertex_cover v hv
      have hcases : C = A ∨ C = B := by simpa [hlist] using hC
      rcases hcases with rfl | rfl
      · exact mem_union_left _ hvC
      · exact mem_union_right _ hvC
    exact Or.inr ⟨A, B, hsep.1, hu, h.trees A hAm, h.trees B hBm, hsep.2,
      h.component_card_lower hmin hAm, h.component_card_lower hmin hBm⟩

lemma min_local_degree_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {d : ℕ} (hu : A ∪ B = S) (hc : noCross G A B)
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) : ∀ v ∈ A, d ≤ localDegree G A v := by
  intro v hv
  have hvS : v ∈ S := hu ▸ mem_union_left B hv
  have hh := hmin v hvS
  rw [← hu, localDegree_union_of_noCross_left hc hv] at hh
  exact hh

lemma min_local_degree_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {d : ℕ} (hu : A ∪ B = S) (hc : noCross G A B)
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) : ∀ v ∈ B, d ≤ localDegree G B v := by
  intro v hv
  have hvS : v ∈ S := hu ▸ mem_union_right A hv
  have hh := hmin v hvS
  rw [← hu, localDegree_union_of_noCross_right hc hv] at hh
  exact hh

lemma forest_ten_degree42_bridge55 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 10)
    (hsum : degreeSum G S = 42) (hmin : ∀ v ∈ S, 4 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 5 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact tree_ten_degree42_bridge55 ht hcard hsum hclique hmax
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hA5 : A.card = 5 := by omega
    have hB5 : B.card = 5 := by omega
    have hA := clique_of_min_local_degree (S := A)
      (by simpa only [hA5] using min_local_degree_left hu hc hmin)
    have hB := clique_of_min_local_degree (S := B)
      (by simpa only [hB5] using min_local_degree_right hu hc hmin)
    have hh := degreeSum_disjoint_union hd hc
    rw [hu, hsum, degreeSum_clique hA, degreeSum_clique hB, hA5, hB5] at hh
    omega

lemma forest_nine_degree34_bridge54 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 34) (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 4 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact tree_nine_degree34_bridge54 ht hcard hsum hclique hmax
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 4 ∧ B.card = 5) ∨ (A.card = 5 ∧ B.card = 4) := by omega
    have hA := degreeSum_le_card_mul (G := G) A
    have hB := degreeSum_le_card_mul (G := G) B
    have hh := degreeSum_disjoint_union hd hc
    rw [hu, hsum] at hh
    rcases hcases with ⟨ha4, hb5⟩ | ⟨ha5, hb4⟩
    · rw [ha4] at hA
      rw [hb5] at hB
      omega
    · rw [ha5] at hA
      rw [hb4] at hB
      omega

lemma split_four_five_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hc : noCross G A B) (htB : GallaiTreeOn G B)
    (ha : A.card = 4) (hb : B.card = 5) (hsum : degreeSum G S = 32)
    (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v) : SeparateCliquesOn G S 4 5 := by
  have hA := clique_of_min_local_degree (S := A)
    (by simpa only [ha] using min_local_degree_left hu hc hmin)
  have hh := degreeSum_disjoint_union hd hc
  rw [hu, hsum, degreeSum_clique hA, ha] at hh
  have hB := tree_five_dense_clique htB hb (by omega)
  exact ⟨A, B, hd, hu, ha, hb, hA, hB, hc⟩

lemma forest_nine_degree32_separate45 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 32) (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : SeparateCliquesOn G S 4 5 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact False.elim (not_tree_nine_degree32 ht hcard hsum hclique hmax)
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 4 ∧ B.card = 5) ∨ (A.card = 5 ∧ B.card = 4) := by omega
    rcases hcases with ⟨ha4, hb5⟩ | ⟨ha5, hb4⟩
    · exact split_four_five_cliques hd hu hc htB ha4 hb5 hsum hmin
    · exact split_four_five_cliques hd.symm (by simpa [union_comm] using hu)
        (noCross_symm hc) htA hb4 ha5 hsum hmin

lemma split_three_five_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hc : noCross G A B) (htB : GallaiTreeOn G B)
    (ha : A.card = 3) (hb : B.card = 5) (hsum : 22 ≤ degreeSum G S)
    (hmin : ∀ v ∈ S, 2 ≤ localDegree G S v) : SeparateCliquesOn G S 3 5 := by
  have hA := clique_of_min_local_degree (S := A)
    (by simpa only [ha] using min_local_degree_left hu hc hmin)
  have hh := degreeSum_disjoint_union hd hc
  rw [hu, degreeSum_clique hA, ha] at hh
  have hB := tree_five_dense_clique htB hb (by omega)
  exact ⟨A, B, hd, hu, ha, hb, hA, hB, hc⟩

lemma forest_eight_cases {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 8)
    (hsum : 22 ≤ degreeSum G S) (hmin : ∀ v ∈ S, 2 ≤ localDegree G S v) :
    GallaiTreeOn G S ∨ SeparateCliquesOn G S 3 5 ∨ SeparateCliquesOn G S 4 4 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact Or.inl ht
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 3 ∧ B.card = 5) ∨ (A.card = 4 ∧ B.card = 4) ∨
        (A.card = 5 ∧ B.card = 3) := by omega
    rcases hcases with ⟨ha3, hb5⟩ | ⟨ha4, hb4⟩ | ⟨ha5, hb3⟩
    · exact Or.inr (Or.inl (split_three_five_cliques hd hu hc htB ha3 hb5 hsum hmin))
    · have hAmax := degreeSum_le_card_mul (G := G) A
      have hBmax := degreeSum_le_card_mul (G := G) B
      rw [ha4] at hAmax
      rw [hb4] at hBmax
      have hh := degreeSum_disjoint_union hd hc
      rw [hu] at hh
      have hA := tree_four_dense_clique htA ha4 (by omega)
      have hB := tree_four_dense_clique htB hb4 (by omega)
      exact Or.inr (Or.inr ⟨A, B, hd, hu, ha4, hb4, hA, hB, hc⟩)
    · exact Or.inr (Or.inl (split_three_five_cliques hd.symm
        (by simpa [union_comm] using hu) (noCross_symm hc) htA hb3 ha5 hsum hmin))

end P62
end P62_Part_ForestShapes

section P62_Part_OreConstructions



namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def OrePartition : Prop :=
  ∃ (A B : Finset V) (x y : V),
    Disjoint A B ∧ A ∪ B = 𝒦           ∧ A.card = 6 ∧ B.card = 5 ∧
      x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (∑ u ∈ A, (A.filter fun w => G.Adj u w).card = 28) ∧
      (∀ a ∈ A, a ≠ x → a ≠ y → ∀ b ∈ B, ¬ G.Adj a b) ∧
      (∀ b ∈ B, ¬ (G.Adj b x ∧ G.Adj b y))

omit [Fintype V] in
lemma ore_localDegree_union (A B : Finset V) (hd : Disjoint A B) (v : V) :
    localDegree G (A ∪ B) v = localDegree G A v + localDegree G B v := by
  have hd' : Disjoint (A.filter (G.Adj v)) (B.filter (G.Adj v)) :=
    hd.mono (𝒻                    _ _) (𝒻                    _ _)
  simp only [localDegree, 𝓭                  , 𝒲                             hd']

lemma ore_degree_partition (S H : Finset V) (hd : Disjoint S H)
    (hu : S ∪ H = 𝒦          ) (v : V) :
    G.degree v = localDegree G S v + localDegree G H v := by
  rw [← localDegree_univ G v, ← hu, ore_localDegree_union G S H hd v]

omit [Fintype V] [DecidableEq V] in
lemma ore_localDegree_singleton (z u : V) :
    localDegree G {z} u = if G.Adj u z then 1 else 0 := by
  by_cases h : G.Adj u z
  · rw [if_pos h]
    apply 𝓗.mpr                 
    refine ⟨z, ?_⟩
    apply 𝓺.mpr                    
    intro w hw
    have hwz : w = z := 𝒸.mp                    hw
    simpa only [hwz] using h
  · rw [if_neg h]
    apply 𝓮.mpr                  
    apply 𝓑.mpr                         
    intro w hw hadj
    have hwz : w = z := 𝒸.mp                    hw
    exact h (by simpa only [hwz] using hadj)

omit [Fintype V] in
lemma ore_localDegree_insert (A : Finset V) (z u : V) (hz : z ∉ A) :
    localDegree G (insert z A) u =
      localDegree G A u + if G.Adj u z then 1 else 0 := by
  have hd : Disjoint A {z} := by
    rw [𝒢                   ]
    intro w hw hwz
    exact hz ((𝒸.mp                    hwz) ▸ hw)
  rw [← 𝔘                     , ore_localDegree_union G A {z} hd u,
    ore_localDegree_singleton G z u]

omit [Fintype V] [DecidableEq V] in
lemma ore_localDegree_noCross {A B : Finset V}
    (hcross : noCross G A B) {u : V} (hu : u ∈ A) :
    localDegree G B u = 0 := by
  apply 𝓮.mpr                  
  apply 𝓑.mpr                         
  intro w hw hadj
  exact hcross u hu w hw hadj

omit [Fintype V] in
lemma ore_localDegree_bridge_right {A B : Finset V} {x y : V}
    (hy : y ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v ↔ u = x ∧ v = y)
    {u : V} (hu : u ∈ A) :
    localDegree G B u = if u = x then 1 else 0 := by
  by_cases hux : u = x
  · subst u
    simp only
    apply 𝓗.mpr                 
    refine ⟨y, ?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨hwB, hadj⟩ := 𝒜.mp                 hw
      exact 𝒸.mpr                    ((hcross x hu w hwB).mp hadj).2
    · intro hw
      have hwy : w = y := 𝒸.mp                    hw
      subst w
      exact 𝒜.mpr                 ⟨hy, (hcross x hu y hy).mpr ⟨rfl, rfl⟩⟩
  · simp only [if_neg hux]
    apply 𝓮.mpr                  
    apply 𝓑.mpr                         
    intro w hw hadj
    exact hux ((hcross u hu w hw).mp hadj).1

lemma ore_of_bridge55 (S H : Finset V) (hSH : Disjoint S H)
    (hunion : S ∪ H = 𝒦          ) (hH : H.card = 1)
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hshape : BridgeCliquesOn G S 5 5) : OrePartition G := by
  obtain ⟨z, rfl⟩ := 𝓗.mp                  hH
  obtain ⟨A, B, x, y, hd, hAB, hAc, hBc, hAcl, hBcl, hxA, hyB, hcross⟩ := hshape
  have hAS : A ⊆ S := by
    intro a ha
    exact hAB ▸ 𝒿                     B ha
  have hBS : B ⊆ S := by
    intro b hb
    exact hAB ▸ 𝓁                      A hb
  have hzS : z ∉ S := by
    intro hz
    exact 𝒢.mp                    hSH hz (𝓒                         z)
  have hzA : z ∉ A := fun hz => hzS (hAS hz)
  have hzB : z ∉ B := fun hz => hzS (hBS hz)
  have hcross' : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a ↔ b = y ∧ a = x := by
    intro b hb a ha
    constructor
    · intro hba
      have h := (hcross a ha b hb).mp hba.symm
      exact ⟨h.2, h.1⟩
    · rintro ⟨hby, hax⟩
      exact ((hcross a ha b hb).mpr ⟨hax, hby⟩).symm
  have hAz : ∀ a ∈ A, G.Adj a z ↔ a ≠ x := by
    intro a ha
    have hp := ore_degree_partition G S {z} hSH hunion a
    rw [hlow a (hAS ha), ← hAB, ore_localDegree_union G A B hd a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc,
      ore_localDegree_bridge_right G hyB hcross ha,
      ore_localDegree_singleton G z a] at hp
    constructor
    · intro haz hax
      simp only [if_pos haz, if_pos hax] at hp
      omega
    · intro hax
      by_contra haz
      simp only [if_neg haz, if_neg hax] at hp
      omega
  have hyz : ¬ G.Adj y z := by
    have hp := ore_degree_partition G S {z} hSH hunion y
    rw [hlow y (hBS hyB), ← hAB, ore_localDegree_union G A B hd y,
      ore_localDegree_bridge_right G hxA hcross' hyB,
      localDegree_eq_card_sub_one_of_clique hBcl hyB, hBc,
      ore_localDegree_singleton G z y] at hp
    intro hyz
    have hfalse : (5 : ℕ) = 6 := by simpa only [if_pos True.intro, if_pos hyz] using hp
    exact (by decide : (5 : ℕ) ≠ 6) hfalse
  have hrowA : ∀ a ∈ A,
      localDegree G (insert z A) a = if a = x then 4 else 5 := by
    intro a ha
    rw [ore_localDegree_insert G A z a hzA,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc]
    by_cases hax : a = x
    · have haz : ¬ G.Adj a z := fun h => (hAz a ha).mp h hax
      simp only [if_neg haz, if_pos hax]
    · have haz : G.Adj a z := (hAz a ha).mpr hax
      simp only [if_pos haz, if_neg hax]
  have hrowz : localDegree G (insert z A) z = 4 := by
    have heq : (insert z A).filter (G.Adj z) = A.erase x := by
      ext w
      constructor
      · intro hw
        obtain ⟨hw, hzw⟩ := 𝒜.mp                 hw
        rcases 𝒶.mp                 hw with rfl | hwA
        · exact False.elim (hzw.ne rfl)
        · exact 𝒞.mpr                ⟨(hAz w hwA).mp hzw.symm, hwA⟩
      · intro hw
        obtain ⟨hwx, hwA⟩ := 𝒞.mp                hw
        exact 𝒜.mpr                
          ⟨𝒴                        hwA, ((hAz w hwA).mpr hwx).symm⟩
    simp only [localDegree, heq, 𝒥                        hxA, hAc]
  have hsumA : ∑ a ∈ A, localDegree G (insert z A) a = 24 := by
    have hrest : ∑ a ∈ A.erase x, localDegree G (insert z A) a = 20 := by
      calc
        _ = ∑ _a ∈ A.erase x, 5 := by
          apply 𝓆                rfl
          intro a ha
          rw [hrowA a (𝒬                       ha), if_neg (𝒞.mp                ha).1]
        _ = 20 := by simp [𝒥                        hxA, hAc]
    have hsum := 𝓼                    A (localDegree G (insert z A)) hxA
    have hxrow : localDegree G (insert z A) x = 4 := by simpa using hrowA x hxA
    rw [hrest, hxrow] at hsum
    omega
  have hd' : Disjoint (insert z A) B := by
    rw [𝒢                   ]
    intro w hw hwB
    rcases 𝒶.mp                 hw with rfl | hwA
    · exact hzB hwB
    · exact 𝒢.mp                    hd hwA hwB
  have hcover : (insert z A) ∪ B = 𝒦           := by
    calc
      _ = (A ∪ B) ∪ {z} := by ext w; simp only [𝒱               , 𝒶                ,
          𝒸                   ]; tauto
      _ = 𝒦           := by rw [hAB]; exact hunion
  have hxz : x ≠ z := by
    intro h
    exact hzA (h ▸ hxA)
  refine ⟨insert z A, B, x, z, hd', hcover, ?_, hBc,
    𝒴                        hxA, 𝓊                      z A, hxz,
    ?_, ?_, ?_, ?_⟩
  · simp [𝓶                            hzA, hAc]
  · intro hxzad
    exact (hAz x hxA).mp hxzad rfl
  · change ∑ a ∈ insert z A, localDegree G (insert z A) a = 28
    rw [𝔞                 hzA, hrowz, hsumA]
  · intro a ha hax haz b hb hab
    have haA : a ∈ A := (𝒶.mp                 ha).resolve_left haz
    exact hax ((hcross a haA b hb).mp hab).1
  · intro b hb hbad
    have hby : b = y := ((hcross x hxA b hb).mp hbad.1.symm).2
    exact hyz (hby ▸ hbad.2)

lemma ore_of_separate45 (S H : Finset V) (hSH : Disjoint S H)
    (hunion : S ∪ H = 𝒦          ) (hH : H.card = 2)
    (hHind : G.IsIndepSet (H : Set V))
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hshape : SeparateCliquesOn G S 4 5) : OrePartition G := by
  obtain ⟨A, B, hd, hAB, hAc, hBc, hAcl, hBcl, hcross⟩ := hshape
  obtain ⟨x, y, hxy, hHxy⟩ := 𝔂.mp                  hH
  have hxH : x ∈ H := by simp [hHxy]
  have hyH : y ∈ H := by simp [hHxy]
  have hAS : A ⊆ S := by
    intro a ha
    exact hAB ▸ 𝒿                     B ha
  have hBS : B ⊆ S := by
    intro b hb
    exact hAB ▸ 𝓁                      A hb
  have hAH : Disjoint A H := hSH.mono hAS (𝓸                  H)
  have hcross' : noCross G B A := by
    intro b hb a ha hba
    exact hcross a ha b hb hba.symm
  have hhighA : ∀ a ∈ A, localDegree G H a = 2 := by
    intro a ha
    have hp := ore_degree_partition G S H hSH hunion a
    rw [hlow a (hAS ha), ← hAB, ore_localDegree_union G A B hd a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc,
      ore_localDegree_noCross G hcross ha] at hp
    omega
  have hhighB : ∀ b ∈ B, localDegree G H b = 1 := by
    intro b hb
    have hp := ore_degree_partition G S H hSH hunion b
    rw [hlow b (hBS hb), ← hAB, ore_localDegree_union G A B hd b,
      ore_localDegree_noCross G hcross' hb,
      localDegree_eq_card_sub_one_of_clique hBcl hb, hBc] at hp
    omega
  have hjoin : ∀ a ∈ A, ∀ h ∈ H, G.Adj a h := by
    intro a ha h hh
    have heq : H.filter (G.Adj a) = H := by
      apply 𝓙                              (𝒻                    _ _)
      change H.card ≤ localDegree G H a
      rw [hH, hhighA a ha]
    have hm : h ∈ H.filter (G.Adj a) := by rw [heq]; exact hh
    exact (𝒜.mp                 hm).2
  have hrowA : ∀ a ∈ A, localDegree G (A ∪ H) a = 5 := by
    intro a ha
    rw [ore_localDegree_union G A H hAH a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc, hhighA a ha]
  have hrowH : ∀ h ∈ H, localDegree G (A ∪ H) h = 4 := by
    intro h hh
    have hHA : localDegree G A h = 4 := by
      have heq : A.filter (G.Adj h) = A := 𝓺.mpr                    
        (fun a ha => (hjoin a ha h hh).symm)
      simp only [localDegree, heq, hAc]
    have hHH : localDegree G H h = 0 := by
      apply ore_localDegree_noCross G (A := H) (B := H) ?_ hh
      intro u hu v hv hadj
      exact hHind hu hv hadj.ne hadj
    rw [ore_localDegree_union G A H hAH h, hHA, hHH]
  have hd' : Disjoint (A ∪ H) B := by
    rw [𝒢                   ]
    intro w hw hwB
    rcases 𝒱.mp                hw with hwA | hwH
    · exact 𝒢.mp                    hd hwA hwB
    · exact 𝒢.mp                    hSH (hBS hwB) hwH
  have hcover : (A ∪ H) ∪ B = 𝒦           := by
    calc
      _ = (A ∪ B) ∪ H := by ext w; simp only [𝒱               ]; tauto
      _ = 𝒦           := by rw [hAB]; exact hunion
  refine ⟨A ∪ H, B, x, y, hd', hcover, ?_, hBc,
    𝓁                      A hxH, 𝓁                      A hyH, hxy,
    hHind hxH hyH hxy, ?_, ?_, ?_⟩
  · rw [𝒲                             hAH, hAc, hH]
  · change ∑ u ∈ A ∪ H, localDegree G (A ∪ H) u = 28
    rw [𝔍                hAH]
    have hsA : ∑ a ∈ A, localDegree G (A ∪ H) a = 20 := by
      calc
        _ = ∑ _a ∈ A, 5 := 𝓆                rfl hrowA
        _ = 20 := by simp [hAc]
    have hsH : ∑ h ∈ H, localDegree G (A ∪ H) h = 8 := by
      calc
        _ = ∑ _h ∈ H, 4 := 𝓆                rfl hrowH
        _ = 8 := by simp [hH]
    rw [hsA, hsH]
  · intro a ha hax hay b hb hab
    rcases 𝒱.mp                ha with haA | haH
    · exact hcross a haA b hb hab
    · have hae : a = x ∨ a = y := by simpa [hHxy] using haH
      exact (hae.elim hax hay).elim
  · intro b hb hbad
    have hcard : (H.filter (G.Adj b)).card ≤ 1 := by
      change localDegree G H b ≤ 1
      rw [hhighB b hb]
    exact hxy ((𝔰.mp                      hcard)
      (𝒜.mpr                 ⟨hxH, hbad.1⟩) (𝒜.mpr                 ⟨hyH, hbad.2⟩))

end P62
end P62_Part_OreConstructions

section P62_Part_CliqueLists


namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
lemma clique_induce_connected (S : Finset V) (hne : S.Nonempty)
    (hclique : G.IsClique (S : Set V)) : (G.induce (S : Set V)).Connected := by
  obtain ⟨r, hr⟩ := hne
  refine { preconnected := ?_, nonempty := ⟨⟨r, hr⟩⟩ }
  intro u v
  by_cases huv : u = v
  · subst v
    exact .rfl
  · have hadj : (G.induce (S : Set V)).Adj u v :=
      hclique u.property v.property (fun he => huv (Subtype.ext he))
    exact hadj.reachable

omit [DecidableRel G.Adj] in
lemma clique_delete_connected (S : Finset V) (hcard : 2 ≤ S.card)
    (hclique : G.IsClique (S : Set V)) {u : V} (hu : u ∈ S) :
    (G.induce ((S.erase u : Finset V) : Set V)).Connected := by
  apply clique_induce_connected G (S.erase u)
  · apply 𝒳.mp              
    rw [𝒥                        hu]
    omega
  · intro v hv w hw hvw
    exact hclique (𝒬                       hv) (𝒬                       hw) hvw

lemma bad_clique_lists_constant (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hclique : G.IsClique (S : Set V))
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ u ∈ S, ∀ v ∈ S, L u = L v := by
  apply constant_lists_of_bad G S L
    (clique_induce_connected G S (𝒳.mp               (by omega)) hclique)
  · intro u hu
    exact clique_delete_connected G S hcard hclique hu
  · exact hbound
  · exact hbad

lemma forced_clique_root_excludes_color (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hclique : G.IsClique (S : Set V)) {r : V} (hr : r ∈ S)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hstrict : localDegree G S r < (L r).card) {c : Fin 5}
    (hforced : ∀ d, rootColorableOn G S L r d → d = c) :
    ∀ v ∈ S, v ≠ r → c ∉ L v := by
  let M := 𝒾               L r ((L r).erase c)
  have hboundM : ∀ w ∈ S, localDegree G S w ≤ (M w).card := by
    intro w hw
    by_cases hwr : w = r
    · subst w
      simp only [M, 𝒷                   ]
      by_cases hc : c ∈ L r
      · rw [𝒥                        hc]
        omega
      · rw [𝓓                         hc]
        exact hstrict.le
    · simpa only [M, 𝒯                     hwr] using hbound w hw
  have hbadM : ¬ HasListColoringOn G S M := by
    rintro ⟨f, hf, hvalid⟩
    have hfr : f r ∈ (L r).erase c := by
      simpa only [M, 𝒷                   ] using hf r hr
    apply (𝒞.mp                hfr).1
    apply hforced (f r)
    refine ⟨f, ?_, hvalid, rfl⟩
    intro w hw
    by_cases hwr : w = r
    · subst w
      exact 𝒬                       hfr
    · simpa only [M, 𝒯                     hwr] using hf w hw
  intro v hv hvr
  have heq := bad_clique_lists_constant G S M hcard hclique hboundM hbadM v hv r hr
  simp only [M, 𝒯                     hvr, 𝒷                   ] at heq
  rw [heq]
  exact 𝓎                   _ _

omit [DecidableRel G.Adj] in
lemma rootColorableOn_glue_bridge (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    {c d : Fin 5} (hA : rootColorableOn G A L a c)
    (hB : rootColorableOn G B L b d) (hcd : c ≠ d) :
    HasListColoringOn G (A ∪ B) L := by
  obtain ⟨f, hf, hfvalid, hfa⟩ := hA
  obtain ⟨g, hg, hgvalid, hgb⟩ := hB
  have hnotA : ∀ v ∈ B, v ∉ A := by
    intro v hvB hvA
    exact 𝒢.mp                    hdisjoint hvA hvB
  refine ⟨fun v => if v ∈ A then f v else g v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simpa only [if_pos hvA] using hf v hvA
    · simpa only [if_neg hvA] using hg v ((𝒱.mp                hv).resolve_left hvA)
  · intro u hu v hv huv
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · simpa only [if_pos huA, if_pos hvA] using hfvalid u huA v hvA huv
      · have hvB := (𝒱.mp                hv).resolve_left hvA
        obtain ⟨rfl, rfl⟩ := hcross u huA v hvB huv
        simpa only [if_pos huA, if_neg hvA, hfa, hgb] using hcd
    · have huB := (𝒱.mp                hu).resolve_left huA
      by_cases hvA : v ∈ A
      · obtain ⟨rfl, rfl⟩ := hcross v hvA u huB huv.symm
        simpa only [if_neg huA, if_pos hvA, hfa, hgb] using hcd.symm
      · have hvB := (𝒱.mp                hv).resolve_left hvA
        simpa only [if_neg huA, if_neg hvA] using hgvalid u huB v hvB huv

omit [DecidableRel G.Adj] in
lemma bad_bridge_forces_one_root_color (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    (hA : HasListColoringOn G A L) (hB : HasListColoringOn G B L)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    ∃ c : Fin 5,
      rootColorableOn G A L a c ∧ rootColorableOn G B L b c ∧
      (∀ d, rootColorableOn G A L a d → d = c) ∧
      (∀ d, rootColorableOn G B L b d → d = c) := by
  obtain ⟨f, hf, hfvalid⟩ := hA
  obtain ⟨g, hg, hgvalid⟩ := hB
  have hfa : rootColorableOn G A L a (f a) := ⟨f, hf, hfvalid, rfl⟩
  have hgb : rootColorableOn G B L b (g b) := ⟨g, hg, hgvalid, rfl⟩
  have hequal : ∀ c d, rootColorableOn G A L a c → rootColorableOn G B L b d → c = d := by
    intro c d hc hd
    by_contra hne
    exact hbad (rootColorableOn_glue_bridge G A B L hdisjoint ha hb hcross hc hd hne)
  have hfg : f a = g b := hequal _ _ hfa hgb
  refine ⟨f a, hfa, hfg.symm ▸ hgb, ?_, ?_⟩
  · intro d hd
    exact (hequal d (g b) hd hgb).trans hfg.symm
  · intro d hd
    exact (hequal (f a) d hfa hd).symm

lemma bad_clique_bridge_excludes_color (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) (hcardA : 2 ≤ A.card) (hcardB : 2 ≤ B.card)
    (hcliqueA : G.IsClique (A : Set V)) (hcliqueB : G.IsClique (B : Set V))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    (hboundA : ∀ w ∈ A, localDegree G A w ≤ (L w).card)
    (hboundB : ∀ w ∈ B, localDegree G B w ≤ (L w).card)
    (hstrictA : localDegree G A a < (L a).card)
    (hstrictB : localDegree G B b < (L b).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    ∃ c : Fin 5,
      c ∈ L a ∧ c ∈ L b ∧
      (∀ u ∈ A, u ≠ a → c ∉ L u) ∧ (∀ v ∈ B, v ≠ b → c ∉ L v) := by
  have hA := connected_strict G A
    (clique_induce_connected G A ⟨a, ha⟩ hcliqueA) L ha hboundA hstrictA
  have hB := connected_strict G B
    (clique_induce_connected G B ⟨b, hb⟩ hcliqueB) L hb hboundB hstrictB
  obtain ⟨c, hcA, hcB, hforceA, hforceB⟩ :=
    bad_bridge_forces_one_root_color G A B L hdisjoint ha hb hcross hA hB hbad
  have hca : c ∈ L a := by
    obtain ⟨f, hf, _, hfc⟩ := hcA
    simpa only [hfc] using hf a ha
  have hcb : c ∈ L b := by
    obtain ⟨f, hf, _, hfc⟩ := hcB
    simpa only [hfc] using hf b hb
  exact ⟨c, hca, hcb,
    forced_clique_root_excludes_color G A L hcardA hcliqueA ha hboundA hstrictA hforceA,
    forced_clique_root_excludes_color G B L hcardB hcliqueB hb hboundB hstrictB hforceB⟩

end P62
end P62_Part_CliqueLists

section P62_Part_BridgeExclusion


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
lemma exists_injective_palette (H : Finset V) (hcard : H.card ≤ 5) :
    ∃ f : V → Fin 5, 𝓯         f (H : Set V) := by
  classical
  let e : (H : Set V) ↪ Fin 5 :=
    (𝓐                                      (by simpa using hcard)).some
  let f : V → Fin 5 := fun v => if hv : v ∈ H then e ⟨v, hv⟩ else 0
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  change x ∈ H at hx
  change y ∈ H at hy
  have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
    simpa only [f, dif_pos hx, dif_pos hy] using hxy
  exact congrArg Subtype.val (e.injective he)

lemma exists_outside_neighbor_of_unavailable (S : Finset V) (f : V → Fin 5)
    {v : V} {c : Fin 5} (hc : c ∉ availableColors G S f v) :
    ∃ w, w ∉ S ∧ G.Adj v w ∧ f w = c := by
  classical
  by_contra h
  apply hc
  apply (mem_availableColors G S f v c).mpr
  intro w hw hvw hfw
  exact h ⟨w, hw, hvw, hfw⟩

lemma colorable_of_bridge_and_high_clique (S H : Finset V)
    (hcardV : 𝓀            V = 11) (hpart : Disjoint S H)
    (hunion : S ∪ H = 𝒦          ) (hcardH : H.card ≤ 5)
    (hdegreeS : ∀ v ∈ S, G.degree v = 5)
    (hdegreeH : ∀ v ∈ H, G.degree v ≤ 7) (hcliqueH : G.IsClique (H : Set V))
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hbridge : BridgeCliquesOn G S p q) :
    G.Colorable 5 := by
  classical
  by_contra hnc
  obtain ⟨A, B, a, b, hdisjoint, hAB, hcardA, hcardB,
    hcliqueA, hcliqueB, ha, hb, hcross⟩ := hbridge
  have hAS : A ⊆ S := hAB ▸ 𝓈                       
  have hBS : B ⊆ S := hAB ▸ 𝓇                        
  have hab : G.Adj a b := (hcross a ha b hb).mpr ⟨rfl, rfl⟩
  have hbA : b ∉ A := fun h => 𝒢.mp                    hdisjoint h hb
  have haB : a ∉ B := fun h => 𝒢.mp                    hdisjoint ha h
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact 𝒢.mp                    hpart hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact 𝒪               v
    exact (𝒱.mp                hm).resolve_left hv
  obtain ⟨f, hinj⟩ := exists_injective_palette (V := V) H hcardH
  have hinjS : 𝓯         f ((S : Set V)ᶜ) := by
    intro x hx y hy hxy
    exact hinj (houtsideH x hx) (houtsideH y hy) hxy
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv he
    exact huv.ne (hinjS hu hv he)
  let L := availableColors G S f
  have hcards : ∀ v ∈ S, (L v).card = localDegree G S v := by
    intro v hv
    exact card_availableColors_of_injOn G S f hinjS (hdegreeS v hv)
  have hbad : ¬ HasListColoringOn G (A ∪ B) L := by
    intro h
    apply hnc
    apply colorable_of_availableColors G S f hout
    simpa only [hAB] using h
  have hboundA : ∀ v ∈ A, localDegree G A v ≤ (L v).card := by
    intro v hv
    rw [hcards v (hAS hv)]
    exact localDegree_mono (G := G) hAS v
  have hboundB : ∀ v ∈ B, localDegree G B v ≤ (L v).card := by
    intro v hv
    rw [hcards v (hBS hv)]
    exact localDegree_mono (G := G) hBS v
  have hstrictA : localDegree G A a < (L a).card := by
    rw [hcards a (hAS ha)]
    apply 𝓂                  
    apply 𝒵.mpr                           
    refine ⟨𝓚                           _ hAS, ?_⟩
    intro he
    have hm : b ∈ S.filter (G.Adj a) := 𝒜.mpr                 ⟨hBS hb, hab⟩
    rw [← he] at hm
    exact hbA (𝒜.mp                 hm).1
  have hstrictB : localDegree G B b < (L b).card := by
    rw [hcards b (hBS hb)]
    apply 𝓂                  
    apply 𝒵.mpr                           
    refine ⟨𝓚                           _ hBS, ?_⟩
    intro he
    have hm : a ∈ S.filter (G.Adj b) := 𝒜.mpr                 ⟨hAS ha, hab.symm⟩
    rw [← he] at hm
    exact haB (𝒜.mp                 hm).1
  obtain ⟨c, hca, hcb, hnotA, hnotB⟩ :=
    bad_clique_bridge_excludes_color G A B L hdisjoint (by omega) (by omega)
      hcliqueA hcliqueB ha hb (fun u hu v hv h => (hcross u hu v hv).mp h)
      hboundA hboundB hstrictA hstrictB hbad
  have hAe : (A.erase a).Nonempty := by
    apply 𝒳.mp              
    rw [𝒥                        ha]
    omega
  obtain ⟨u, hu⟩ := hAe
  obtain ⟨z, hzS, huz, hfz⟩ := exists_outside_neighbor_of_unavailable G S f
    (hnotA u (𝒞.mp                hu).2 (𝒞.mp                hu).1)
  have hzH : z ∈ H := houtsideH z hzS
  have hadj_low : ∀ w ∈ A.erase a ∪ B.erase b, G.Adj z w := by
    intro w hw
    have hcw : c ∉ L w := by
      rcases 𝒱.mp                hw with hwA | hwB
      · exact hnotA w (𝒞.mp                hwA).2 (𝒞.mp                hwA).1
      · exact hnotB w (𝒞.mp                hwB).2 (𝒞.mp                hwB).1
    obtain ⟨z', hz'S, hwz', hfz'⟩ := exists_outside_neighbor_of_unavailable G S f hcw
    have he : z' = z := hinjS hz'S hzS (hfz'.trans hfz.symm)
    simpa only [he] using hwz'.symm
  let N := (A.erase a ∪ B.erase b) ∪ H.erase z
  have hNsub : N ⊆ G.neighborFinset z := by
    intro w hw
    apply (G.mem_neighborFinset z w).mpr
    rcases 𝒱.mp                hw with hwL | hwH
    · exact hadj_low w hwL
    · exact hcliqueH hzH (𝒞.mp                hwH).2 (𝒞.mp                hwH).1.symm
  have hdisjointAB : Disjoint (A.erase a) (B.erase b) :=
    hdisjoint.mono (𝓉                   _ _) (𝓉                   _ _)
  have hdisjointH : Disjoint (A.erase a ∪ B.erase b) (H.erase z) := by
    apply hpart.mono _ (𝓉                   _ _)
    intro w hw
    rcases 𝒱.mp                hw with hwA | hwB
    · exact hAS (𝒬                       hwA)
    · exact hBS (𝒬                       hwB)
  have htotal : A.card + B.card + H.card = 11 := by
    rw [← 𝒲                             hdisjoint, hAB,
      ← 𝒲                             hpart, hunion, 𝓌               , hcardV]
  have hNcard : N.card = 8 := by
    dsimp only [N]
    rw [𝒲                             hdisjointH,
      𝒲                             hdisjointAB,
      𝒥                        ha, 𝒥                        hb, 𝒥                        hzH]
    have hHpos := 𝒳.mpr               ⟨z, hzH⟩
    omega
  have hle := 𝒰                   hNsub
  rw [hNcard, G.card_neighborFinset_eq_degree] at hle
  have hmax := hdegreeH z hzH
  omega

end P62
end P62_Part_BridgeExclusion

section P62_Part_ThreeHigh


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma three_high_isClique (S H : Finset V)
    (hunion : S ∪ H = 𝒦          ) (hdisjoint : Disjoint S H)
    (hS : S.card = 8) (hH : H.card = 3)
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6)
    (hconn : (G.induce (S : Set V)).Connected)
    (hnc : ¬ G.Colorable 5) : G.IsClique (H : Set V) := by
  classical
  have hpart (v : V) : v ∈ H ↔ v ∉ S := by
    constructor
    · intro hv hs
      exact 𝒢.mp                    hdisjoint hs hv
    · intro hv
      have hm : v ∈ S ∪ H := by
        rw [hunion]
        exact 𝒪               v
      exact (𝒱.mp                hm).resolve_left hv
  intro x hx y hy hne
  by_contra hnAdj
  let T := (H.erase x).erase y
  have hyErase : y ∈ H.erase x := 𝒞.mpr                ⟨hne.symm, hy⟩
  have hTcard : T.card = 1 := by
    dsimp only [T]
    rw [𝒥                        hyErase, 𝒥                        hx, hH]
  have hsmall (u : V) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y) :
      (𝒦.filter           fun w => w ∉ S ∧ G.Adj u w).card ≤ 1 := by
    have hsub : (𝒦.filter           fun w => w ∉ S ∧ G.Adj u w) ⊆ T := by
      intro w hw
      have hwS := (𝒜.mp                 hw).2.1
      have huw := (𝒜.mp                 hw).2.2
      exact 𝒞.mpr                ⟨fun he => huy (he ▸ huw),
        𝒞.mpr                ⟨fun he => hux (he ▸ huw), (hpart w).mpr hwS⟩⟩
    exact (𝒰                   hsub).trans_eq hTcard
  have hsmallx := hsmall x (fun h => h.ne rfl) hnAdj
  have hsmally := hsmall y (fun h => hnAdj h.symm) (fun h => h.ne rfl)
  let A := S.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  have hA : 5 ≤ A.card := by
    have hs := degree_split G S x
    have hd := hhigh x hx
    change 5 ≤ localDegree G S x
    omega
  have hB : 5 ≤ B.card := by
    have hs := degree_split G S y
    have hd := hhigh y hy
    change 5 ≤ localDegree G S y
    omega
  have hAB : (A ∪ B).card ≤ 8 := by
    rw [← hS]
    exact 𝒰                  
      (𝓫                   (𝒻                    _ _) (𝒻                    _ _))
  have hcard := 𝔮                                A B
  have hinter : 0 < (A ∩ B).card := by omega
  obtain ⟨v, hv⟩ := 𝒳.mp               hinter
  obtain ⟨hvA, hvB⟩ := 𝓏.mp                hv
  have hvS : v ∈ S := (𝒜.mp                 hvA).1
  have hvx : G.Adj v x := (𝒜.mp                 hvA).2.symm
  have hvy : G.Adj v y := (𝒜.mp                 hvB).2.symm
  let f : V → Fin 5 := fun w => if w = x ∨ w = y then 0 else 1
  have hout : ∀ a, a ∉ S → ∀ b, b ∉ S → G.Adj a b → f a ≠ f b := by
    intro a haS b hbS hab
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact (hab.ne rfl).elim
          · exact (hnAdj hab).elim
        · rcases hb with rfl | rfl
          · exact (hnAdj hab.symm).elim
          · exact (hab.ne rfl).elim
      · simpa only [f, if_pos ha, if_neg hb] using (show (0 : Fin 5) ≠ 1 by decide)
    · by_cases hb : b = x ∨ b = y
      · simpa only [f, if_neg ha, if_pos hb] using (show (1 : Fin 5) ≠ 0 by decide)
      · have haT : a ∈ T := 𝒞.mpr                ⟨(not_or.mp ha).2,
          𝒞.mpr                ⟨(not_or.mp ha).1, (hpart a).mpr haS⟩⟩
        have hbT : b ∈ T := 𝒞.mpr                ⟨(not_or.mp hb).2,
          𝒞.mpr                ⟨(not_or.mp hb).1, (hpart b).mpr hbS⟩⟩
        exact (hab.ne (𝓱.mp                  hTcard.le a haT b hbT)).elim
  have hbound : ∀ w ∈ S, localDegree G S w ≤ (availableColors G S f w).card := by
    intro w hw
    exact degree_le_availableColors G S f (hlow w hw).le
  have hstrict : localDegree G S v < (availableColors G S f v).card := by
    apply degree_lt_availableColors_of_collision G S f (hlow v hvS).le
      ((hpart x).mp hx) ((hpart y).mp hy) hvx hvy hne
    simp [f]
  exact hnc (colorable_of_availableColors G S f hout
    (connected_strict G S hconn (availableColors G S f) hvS hbound hstrict))

end P62
end P62_Part_ThreeHigh

section P62_Part_SmallHigh



namespace P62

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma degreeSum_eq_twice_induce_edges (S : Finset V) :
    degreeSum G S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  have hsum : (∑ v : (S : Set V), (G.induce (S : Set V)).degree v) =
      degreeSum G S := by
    calc
      _ = ∑ v : (S : Set V), localDegree G S v.val := by
        apply 𝓆                rfl
        intro v hv
        exact degree_induce_finset G S v
      _ = degreeSum G S := 𝔣                   S (localDegree G S)
  exact hsum.symm.trans (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
lemma localDegree_le_one_of_degreeSum_eq_two (S : Finset V)
    (hsum : degreeSum G S = 2) : ∀ v ∈ S, localDegree G S v ≤ 1 := by
  have hedge : (G.induce (S : Set V)).edgeFinset.card = 1 := by
    have h := degreeSum_eq_twice_induce_edges G S
    omega
  intro v hv
  have h := (G.induce (S : Set V)).degree_le_card_edgeFinset ⟨v, hv⟩
  rw [degree_induce_finset, hedge] at h
  exact h

lemma degreeSum_of_separate_cliques {S : Finset V} {p q : ℕ}
    (hshape : SeparateCliquesOn G S p q) :
    degreeSum G S = p * (p - 1) + q * (q - 1) := by
  obtain ⟨A, B, hd, hAB, hAc, hBc, hAcl, hBcl, hcross⟩ := hshape
  rw [← hAB, degreeSum_disjoint_union hd hcross, degreeSum_clique hAcl,
    degreeSum_clique hBcl, hAc, hBc]

end P62
end P62_Part_SmallHigh

section P62_Part_SeparateExclusion


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma unused_palette_subset_available (S H : Finset V) (f : V → Fin 5)
    (houtside : ∀ w, w ∉ S → w ∈ H) (v : V) :
    𝒦           \ H.image f ⊆ availableColors G S f v := by
  intro c hc
  apply (mem_availableColors G S f v c).mpr
  intro w hw _ he
  exact (𝒩.mp                hc).2
    (𝒹.mpr                ⟨w, houtside w hw, he⟩)

lemma listColoring_of_unused_palette (S H C : Finset V) (f : V → Fin 5)
    (houtside : ∀ w, w ∉ S → w ∈ H)
    (hbudget : C.card + (H.image f).card ≤ 5) :
    HasListColoringOn G C (availableColors G S f) := by
  have hcard : (𝒦           \ H.image f).card = 5 - (H.image f).card := by
    simp [𝓠                ]
  have hbound (v : V) : C.card ≤ (availableColors G S f v).card := by
    have hle := 𝒰                   (unused_palette_subset_available G S H f houtside v)
    omega
  apply greedy_order G C (availableColors G S f) (fun _ => 0)
  intro v hv
  simp only [le_refl, and_true]
  change localDegree G C v < (availableColors G S f v).card
  have hd := localDegree_le_card_sub_one (G := G) hv
  have hp := 𝒳.mpr               ⟨v, hv⟩
  have hb := hbound v
  omega

lemma clique_available_coloring_of_palette (S H C : Finset V) (f : V → Fin 5)
    (hCS : C ⊆ S) (hcard : 2 ≤ C.card) (hclique : G.IsClique (C : Set V))
    (hdegree : ∀ v ∈ S, G.degree v ≤ 5)
    (houtside : ∀ z ∈ H, z ∉ S)
    (hneighbors : ∀ z ∈ H, ∃ v ∈ C, G.Adj v z)
    (hbudget : 5 < C.card - 1 + (H.image f).card) :
    HasListColoringOn G C (availableColors G S f) := by
  classical
  let L := availableColors G S f
  by_contra hbad
  have hbound : ∀ v ∈ C, localDegree G C v ≤ (L v).card := by
    intro v hv
    exact (localDegree_mono (G := G) hCS v).trans
      (degree_le_availableColors G S f (hdegree v (hCS hv)))
  have hconstant := bad_clique_lists_constant G C L hcard hclique hbound hbad
  obtain ⟨r, hr⟩ := 𝒳.mp               (show 0 < C.card by omega)
  have hdisjoint : Disjoint (L r) (H.image f) := by
    apply 𝒢.mpr                   
    intro c hcL hcH
    obtain ⟨z, hz, hfz⟩ := 𝒹.mp                hcH
    obtain ⟨v, hv, hvz⟩ := hneighbors z hz
    have hcv : c ∈ L v := by
      rw [← hconstant r hr v hv]
      exact hcL
    exact (mem_availableColors G S f v c).mp hcv z (houtside z hz) hvz hfz
  have hupper : (L r ∪ H.image f).card ≤ 5 := by
    calc
      _ ≤ (𝒦           : Finset (Fin 5)).card := 𝒰                   (𝓜                  _)
      _ = 5 := by decide
  rw [𝒲                             hdisjoint] at hupper
  have hlower := hbound r hr
  rw [localDegree_eq_card_sub_one_of_clique hclique hr] at hlower
  omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma hasListColoringOn_union_of_noCross (A B : Finset V) (L : V → Finset (Fin 5))
    (hcross : noCross G A B) (hA : HasListColoringOn G A L)
    (hB : HasListColoringOn G B L) : HasListColoringOn G (A ∪ B) L := by
  obtain ⟨f, hf, hfvalid⟩ := hA
  obtain ⟨g, hg, hgvalid⟩ := hB
  refine ⟨fun v => if v ∈ A then f v else g v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simpa only [if_pos hvA] using hf v hvA
    · simpa only [if_neg hvA] using hg v ((𝒱.mp                hv).resolve_left hvA)
  · intro u hu v hv huv
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · simpa only [if_pos huA, if_pos hvA] using hfvalid u huA v hvA huv
      · exact (hcross u huA v ((𝒱.mp                hv).resolve_left hvA) huv).elim
    · have huB := (𝒱.mp                hu).resolve_left huA
      by_cases hvA : v ∈ A
      · exact (hcross v hvA u huB huv.symm).elim
      · simpa only [if_neg huA, if_neg hvA] using
          hgvalid u huB v ((𝒱.mp                hv).resolve_left hvA) huv

lemma neighbor_in_part_of_degree_gt (S H A B : Finset V)
    (hunion : S ∪ H = 𝒦          ) (hdisjoint : Disjoint S H)
    (hAB : A ∪ B = S) (hdisjointAB : Disjoint A B) (z : V)
    (hgt : B.card + localDegree G H z < G.degree z) :
    ∃ v ∈ A, G.Adj v z := by
  have hsplit := localDegree_add_of_partition G S H hdisjoint hunion z
  have hparts := localDegree_add_of_disjoint G A B hdisjointAB z
  rw [hAB] at hparts
  have hB : localDegree G B z ≤ B.card := 𝓦                     _ _
  have hpos : 0 < localDegree G A z := by omega
  obtain ⟨v, hv⟩ := 𝒳.mp               hpos
  exact ⟨v, (𝒜.mp                 hv).1, (𝒜.mp                 hv).2.symm⟩

omit [Fintype V] in
lemma two_color_three_nonclique (H : Finset V) (hH : H.card = 3)
    (hnot : ¬ G.IsClique (H : Set V)) :
    ∃ f : V → Fin 5, (H.image f).card = 2 ∧
      ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → f u ≠ f v := by
  classical
  have hex : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hh
    apply hnot
    intro x hx y hy hne
    by_contra hna
    exact hh ⟨x, hx, y, hy, hne, hna⟩
  obtain ⟨x, hx, y, hy, hne, hnAdj⟩ := hex
  let T := (H.erase x).erase y
  have hyErase : y ∈ H.erase x := 𝒞.mpr                ⟨hne.symm, hy⟩
  have hTcard : T.card = 1 := by
    dsimp only [T]
    rw [𝒥                        hyErase, 𝒥                        hx, hH]
  obtain ⟨z, hz⟩ := 𝒳.mp               (show 0 < T.card by omega)
  have hzy : z ≠ y := (𝒞.mp                hz).1
  have hzx : z ≠ x := (𝒞.mp                (𝒞.mp                hz).2).1
  have hzH : z ∈ H := 𝒬                       (𝒬                       hz)
  let f : V → Fin 5 := fun w => if w = x ∨ w = y then 0 else 1
  have himage : H.image f = {0, 1} := by
    ext c
    constructor
    · rintro hc
      obtain ⟨w, hw, rfl⟩ := 𝒹.mp                hc
      by_cases h : w = x ∨ w = y <;> simp [f, h]
    · intro hc
      simp only [𝒶                , 𝒸                   ] at hc
      rcases hc with rfl | rfl
      · exact 𝒹.mpr                ⟨x, hx, by simp [f]⟩
      · exact 𝒹.mpr                ⟨z, hzH, by simp [f, hzx, hzy]⟩
  refine ⟨f, ?_, ?_⟩
  · rw [himage]
    decide
  · intro a haH b hbH hab
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact (hab.ne rfl).elim
          · exact (hnAdj hab).elim
        · rcases hb with rfl | rfl
          · exact (hnAdj hab.symm).elim
          · exact (hab.ne rfl).elim
      · simpa only [f, if_pos ha, if_neg hb] using (show (0 : Fin 5) ≠ 1 by decide)
    · by_cases hb : b = x ∨ b = y
      · simpa only [f, if_neg ha, if_pos hb] using (show (1 : Fin 5) ≠ 0 by decide)
      · have haT : a ∈ T := 𝒞.mpr                ⟨(not_or.mp ha).2,
          𝒞.mpr                ⟨(not_or.mp ha).1, haH⟩⟩
        have hbT : b ∈ T := 𝒞.mpr                ⟨(not_or.mp hb).2,
          𝒞.mpr                ⟨(not_or.mp hb).1, hbH⟩⟩
        exact (hab.ne (𝓱.mp                  hTcard.le a haT b hbT)).elim

lemma colorable_of_separate_three_five (S H : Finset V)
    (hunion : S ∪ H = 𝒦          ) (hdisjoint : Disjoint S H)
    (hH : H.card = 3) (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6) (hsum : degreeSum G H = 4)
    (hshape : SeparateCliquesOn G S 3 5) : G.Colorable 5 := by
  classical
  obtain ⟨A, B, hdisjointAB, hAB, hA, hB, hcliqueA, hcliqueB, hcross⟩ := hshape
  have hAS : A ⊆ S := hAB ▸ 𝓈                       
  have hBS : B ⊆ S := hAB ▸ 𝓇                        
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact 𝒢.mp                    hdisjoint hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact 𝒪               v
    exact (𝒱.mp                hm).resolve_left hv
  have hnot : ¬ G.IsClique (H : Set V) := by
    intro hc
    have hs := degreeSum_clique hc
    rw [hH] at hs
    omega
  obtain ⟨f, hpalette, hproper⟩ := two_color_three_nonclique G H hH hnot
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    exact hproper u (houtsideH u hu) v (houtsideH v hv) huv
  have hcolorA : HasListColoringOn G A (availableColors G S f) :=
    listColoring_of_unused_palette G S H A f houtsideH (by omega)
  have hneighborsB : ∀ z ∈ H, ∃ v ∈ B, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H B A hunion hdisjoint
      ((𝔅                 B A).trans hAB) hdisjointAB.symm z
    have hlocal := localDegree_le_card_sub_one (G := G) hz
    have hdegree := hhigh z hz
    omega
  have hcolorB : HasListColoringOn G B (availableColors G S f) :=
    clique_available_coloring_of_palette G S H B f hBS (by omega) hcliqueB
      (fun v hv => (hlow v hv).le) hHoutside hneighborsB (by omega)
  apply colorable_of_availableColors G S f hout
  simpa only [hAB] using
    hasListColoringOn_union_of_noCross G A B (availableColors G S f) hcross hcolorA hcolorB

lemma colorable_of_separate_four_four (S H : Finset V)
    (hunion : S ∪ H = 𝒦          ) (hdisjoint : Disjoint S H)
    (hH : H.card = 3) (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6) (hsum : degreeSum G H = 2)
    (hshape : SeparateCliquesOn G S 4 4) : G.Colorable 5 := by
  classical
  obtain ⟨A, B, hdisjointAB, hAB, hA, hB, hcliqueA, hcliqueB, hcross⟩ := hshape
  have hAS : A ⊆ S := hAB ▸ 𝓈                       
  have hBS : B ⊆ S := hAB ▸ 𝓇                        
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact 𝒢.mp                    hdisjoint hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact 𝒪               v
    exact (𝒱.mp                hm).resolve_left hv
  obtain ⟨f, hinj⟩ := exists_injective_palette (V := V) H (by omega)
  have hpalette : (H.image f).card = 3 :=
    (𝓷                          hinj).trans hH
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv he
    exact huv.ne (hinj (houtsideH u hu) (houtsideH v hv) he)
  have hlocal := localDegree_le_one_of_degreeSum_eq_two G H hsum
  have hneighborsA : ∀ z ∈ H, ∃ v ∈ A, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H A B hunion hdisjoint hAB hdisjointAB z
    have hloc := hlocal z hz
    have hdegree := hhigh z hz
    omega
  have hneighborsB : ∀ z ∈ H, ∃ v ∈ B, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H B A hunion hdisjoint
      ((𝔅                 B A).trans hAB) hdisjointAB.symm z
    have hloc := hlocal z hz
    have hdegree := hhigh z hz
    omega
  have hcolorA : HasListColoringOn G A (availableColors G S f) :=
    clique_available_coloring_of_palette G S H A f hAS (by omega) hcliqueA
      (fun v hv => (hlow v hv).le) hHoutside hneighborsA (by omega)
  have hcolorB : HasListColoringOn G B (availableColors G S f) :=
    clique_available_coloring_of_palette G S H B f hBS (by omega) hcliqueB
      (fun v hv => (hlow v hv).le) hHoutside hneighborsB (by omega)
  apply colorable_of_availableColors G S f hout
  simpa only [hAB] using
    hasListColoringOn_union_of_noCross G A B (availableColors G S f) hcross hcolorA hcolorB

end P62
end P62_Part_SeparateExclusion

section P62_Part_Main


namespace P62

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem critical_eleven_ore (hcard : 𝓀            V = 11)
    (hedges : G.edgeFinset.card = 29) (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) : OrePartition G := by
  classical
  have hmin := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.min_degree_ge_five
    G hnc hcrit
  have hexcess := sum_degree_excess_eq_three G hcard hedges hmin
  let S := lowVertices G
  let H := highVertices G
  obtain ⟨hd, hu⟩ : Disjoint S H ∧ S ∪ H = 𝒦           := low_high_partition G hmin
  have hcards : S.card + H.card = 11 := low_high_card_add G hcard hmin
  have hHne : H.Nonempty := highVertices_nonempty G hexcess
  have hHle : H.card ≤ 3 := highVertices_card_le_three G hexcess
  have hHpos : 0 < H.card := 𝒳.mpr               hHne
  have hlow : ∀ v ∈ S, G.degree v = 5 := by
    intro v hv
    exact (𝒜.mp                 hv).2
  have hforest : GallaiForestOn G S := critical_low_forest G hnc hcrit
  have hclique_bound : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 :=
    critical_low_clique_bound G hcrit hHne
  have hdegrees : ∀ v ∈ S,
      5 - H.card ≤ localDegree G S v ∧ localDegree G S v ≤ 5 := by
    intro v hv
    exact low_internal_degree_bounds G hmin hv
  have hmax : ∀ v ∈ S, localDegree G S v ≤ 5 := fun v hv => (hdegrees v hv).2
  have hsums : degreeSum G S + 10 * H.card = 52 + degreeSum G H :=
    low_high_internal_degree_sum G hcard hedges hmin
  have hhigh_bound : ∀ v ∈ H, G.degree v + H.card ≤ 9 := by
    intro v hv
    exact degree_high_add_card_le_nine G hcard hedges hmin hv
  have hcases : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
  rcases hcases with hH | hH | hH
  · have hS : S.card = 10 := by omega
    have hHzero : degreeSum G H = 0 := degreeSum_eq_zero_of_card_one G hH
    have hsum : degreeSum G S = 42 := by omega
    have hlow_min : ∀ v ∈ S, 4 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    have hshape := forest_ten_degree42_bridge55 hforest hS hsum hlow_min hclique_bound hmax
    exact ore_of_bridge55 G S H hd hu hH hlow hshape
  · have hS : S.card = 9 := by omega
    have hlow_min : ∀ v ∈ S, 3 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    rcases two_vertices_dichotomy G H hH with ⟨hHind, hHzero⟩ | ⟨hHclique, hHtwo⟩
    · have hsum : degreeSum G S = 32 := by omega
      have hshape := forest_nine_degree32_separate45 hforest hS hsum
        hlow_min hclique_bound hmax
      exact ore_of_separate45 G S H hd hu hH hHind hlow hshape
    · have hsum : degreeSum G S = 34 := by omega
      have hshape := forest_nine_degree34_bridge54 hforest hS hsum
        hlow_min hclique_bound hmax
      have hhigh7 : ∀ v ∈ H, G.degree v ≤ 7 := by
        intro v hv
        have hh := hhigh_bound v hv
        omega
      exact (hnc (colorable_of_bridge_and_high_clique G S H hcard hd hu (by omega)
        hlow hhigh7 hHclique (by decide) (by decide) hshape)).elim
  · have hS : S.card = 8 := by omega
    have hhigh : ∀ v ∈ H, G.degree v = 6 :=
      high_degree_eq_six_of_card_three G hcard hedges hmin hH
    have hhigh7 : ∀ v ∈ H, G.degree v ≤ 7 := by
      intro v hv
      rw [hhigh v hv]
      decide
    have hlow_min : ∀ v ∈ S, 2 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    have hsum_ge : 22 ≤ degreeSum G S := by omega
    rcases forest_eight_cases hforest hS hsum_ge hlow_min with htree | hsep | hsep
    · have hconn := htree.connected
      have hHclique := three_high_isClique G S H hu hd hS hH hlow hhigh hconn hnc
      have hHsum : degreeSum G H = 6 := by rw [degreeSum_clique hHclique, hH]
      have hsum : degreeSum G S = 28 := by omega
      have hshape := tree_eight_degree28_bridge53 htree hS hsum hclique_bound hmax
      exact (hnc (colorable_of_bridge_and_high_clique G S H hcard hd hu (by omega)
        hlow hhigh7 hHclique (by decide) (by decide) hshape)).elim
    · have hsum : degreeSum G S = 26 := by
        obtain ⟨A, B, hABd, hAB, hAcard, hBcard, hAcl, hBcl, hcross⟩ := hsep
        rw [← hAB, degreeSum_disjoint_union hABd hcross,
          degreeSum_clique hAcl, degreeSum_clique hBcl, hAcard, hBcard]
      have hHsum : degreeSum G H = 4 := by omega
      exact (hnc (colorable_of_separate_three_five G S H hu hd hH hlow hhigh hHsum hsep)).elim
    · have hsum : degreeSum G S = 24 := by
        obtain ⟨A, B, hABd, hAB, hAcard, hBcard, hAcl, hBcl, hcross⟩ := hsep
        rw [← hAB, degreeSum_disjoint_union hABd hcross,
          degreeSum_clique hAcl, degreeSum_clique hBcl, hAcard, hBcard]
      have hHsum : degreeSum G H = 2 := by omega
      exact (hnc (colorable_of_separate_four_four G S H hu hd hH hlow hhigh hHsum hsep)).elim

end P62

end P62_Part_Main

open SimpleGraph OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1.H2 := by
  intro V _ _ F D _ _ hn hf hd hdis _ _ _ hmin _ _ hcrit _ hrange
  by_contra hbad
  have hbudget := edge_bound_union F D hf hd (by omega)
  have hsum : (∑ v, (F ⊔ D).degree v) = 2 * (F ⊔ D).edgeFinset.card :=
    (F ⊔ D).sum_degrees_eq_twice_card_edges.trans
      (congrArg (2 * ·) (card_edgeFinset_congr (F ⊔ D)))
  have excess : (∑ v, ((F ⊔ D).degree v - 5)) + 5 * 𝓀            V =
      2 * (F ⊔ D).edgeFinset.card := by
    have hc : 5 * 𝓀            V = ∑ _v : V, (5 : ℕ) := by simp [Nat.mul_comm]
    rw [← hsum, hc, ← 𝓥                     ]
    exact 𝓆                rfl fun v _ => 𝔎                  (hmin v)
  have lower : 3 ≤ ∑ v, ((F ⊔ D).degree v - 5) := by
    by_contra! h
    exact OMA.LowExcess.exclude V (F ⊔ D) (by omega) hbad hcrit hmin (by omega)
  have hn' : 𝓀            V = 11 := by omega
  have hm : (F ⊔ D).edgeFinset.card = 29 := by omega
  obtain ⟨A, B, x, y, hsep, hcover, ha, hb, hx, hy, hne, hna, hdeg, hcross, hboth⟩ :=
    P62.critical_eleven_ore (F ⊔ D) hn' ((card_edgeFinset_congr (F ⊔ D)).trans hm) hbad hcrit
  exact ore_11_not_union_degenerate F D hf hd hdis hn' hm A B x y hsep hcover ha hb
    hx hy hne hna hdeg hcross hboth
