import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2
import Mathlib

/-
# Burr's bound for all orientations of double stars

For an arc x → y covering the edges of the tree, distinguish four kinds of leaves.
A coloring argument on the two parts of a high-minimum-degree subgraph finds an
arc with the required neighborhood sizes. Hall's theorem assigns all leaves
simultaneously. When w → x → y → z occurs, the opposite neighborhoods at the
second center give the extra point in Hall's last case, saving one color.

Prior work in this project:
* The four coloring and minimum-degree lemmas below are adapted from zxcipo753,
  opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1, lines 32–321
  (wiki 2581838–2581841).
* The tie breaker for opposite arcs is from Air-crypto's R1.H2.R1, which treats
  double stars whose leaf arcs point the same way relative to their centers.
* Tree and containment definitions by LAPRAI. Parent reduction by bigdegenenergy.
-/

-- Reduction opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R3 of step opg-oriented-trees-in-n-chromatic-digraphs.R2.H2
-- Credit: @Falcury

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset
namespace TwoCentres


/-- If every nonempty subset `S ⊆ A` has a vertex with at most `d` neighbours in `S`, then `G`
admits a proper `(d + 1)`-colouring on `A`. -/
lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push Not at hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl

/-- If `G` admits a proper `m`-colouring on `A` and every vertex outside `A` has strictly fewer
than `m` neighbours in `G`, then `G` is `m`-colourable. -/
lemma colorable_of_coloring_on_low_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V)
    (hcA : ∃ c : V → Fin m, ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w)
    (hlow : ∀ v ∉ A, (Finset.univ.filter (fun w => G.Adj v w)).card < m) :
    G.Colorable m := by
  have key : ∀ B : Finset V, A ⊆ B →
      ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
    intro B hAB
    have hstep : ∀ n : ℕ, ∀ B : Finset V, A ⊆ B → (B \ A).card = n →
        ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
      intro n
      induction n with
      | zero =>
        intro B hAB hcard
        have hBA : B = A := by
          ext x
          constructor
          · intro hx
            by_contra hxA
            have hmem : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
            omega
          · exact fun hx => hAB hx
        rwa [hBA]
      | succ n ih =>
        intro B hAB hcard
        have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hAB' : A ⊆ B.erase v := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxv => hvA (hxv ▸ hx), hAB hx⟩
        have hsdiff : (B.erase v) \ A = (B \ A).erase v := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          tauto
        have hcard' : ((B.erase v) \ A).card = n := by
          rw [hsdiff, Finset.card_erase_of_mem hv]
          omega
        obtain ⟨c, hc⟩ := ih (B.erase v) hAB' hcard'
        have hdeg : (B.filter (fun w => G.Adj v w)).card < m := by
          calc (B.filter (fun w => G.Adj v w)).card
              ≤ (Finset.univ.filter (fun w => G.Adj v w)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
            _ < m := hlow v hvA
        have hex : ∃ col : Fin m, col ∉ (B.filter (fun w => G.Adj v w)).image c := by
          by_contra hcol
          push Not at hcol
          have h1 : (Finset.univ : Finset (Fin m)) ⊆ (B.filter (fun w => G.Adj v w)).image c :=
            fun col _ => hcol col
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_image_le (s := B.filter (fun w => G.Adj v w)) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨Function.update c v col, ?_⟩
        intro u hu w hw huw
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := (G.ne_of_adj huw).symm
          rw [Function.update_self, Function.update_of_ne hwv]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, heq.symm⟩)
        · by_cases hwv : w = v
          · subst hwv
            rw [Function.update_self, Function.update_of_ne huv]
            intro heq
            exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, heq⟩)
          · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
    exact hstep (B \ A).card B hAB rfl
  obtain ⟨c, hc⟩ := key Finset.univ (Finset.subset_univ A)
  exact ⟨SimpleGraph.Coloring.mk c
    (fun {u w} huw => hc u (Finset.mem_univ _) w (Finset.mem_univ _) huw)⟩

/-- If every vertex in `A` has out-degree at most `d` in `D`, then `SimpleGraph.fromRel D.Adj`
admits a proper `(2 * d + 1)`-colouring on `A`. -/
lemma coloring_on_of_outdeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hout : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  push Not at hall
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card =
      ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => v ≠ w ∧ R v w)).card
          ≤ (A.filter (fun w => v ≠ w ∧ R v w)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hout v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hin]; exact add_le_add hsum_out hsum_out
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) (fun v hv => hall v hv)
  have hpos := hS.card_pos
  nlinarith

/-- Any finite digraph `D` with chromatic number at least `m` (`1 ≤ m`) admits an induced
subdigraph `D'` on a subtype `U` with chromatic number at least `m` and minimum undirected degree
at least `m - 1`. -/
lemma exists_minDegree_subdigraph {V : Type} [Fintype V] (D : Digraph V) (m : ℕ)
    (hm : 1 ≤ m)
    (hχ : ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ (U : Finset V),
      let D' : Digraph ↥U := ⟨fun a b => D.Adj a.1 b.1⟩
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D'.Adj).chromaticNumber ∧
      ∀ v : ↥U, m - 1 ≤ ((SimpleGraph.fromRel D'.Adj).neighborSet v).ncard := by
  classical
  let G := SimpleGraph.fromRel D.Adj
  have ind_step : ∀ U : Finset V,
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)).chromaticNumber →
      ∃ U' : Finset V, U' ⊆ U ∧
        ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).chromaticNumber ∧
        ∀ v : ↥U', m - 1 ≤
          ((SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).neighborSet v).ncard := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hχU
      let GU : SimpleGraph ↥U := SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)
      by_cases hall : ∀ v : ↥U, m - 1 ≤ (GU.neighborSet v).ncard
      · exact ⟨U, Finset.Subset.rfl, hχU, hall⟩
      · push Not at hall
        obtain ⟨v0, hv0⟩ := hall
        let U1 := U.erase v0.1
        let GU1 : SimpleGraph ↥U1 := SimpleGraph.fromRel (fun a b : ↥U1 => D.Adj a.1 b.1)
        have hχU1 : ((m : ℕ) : ℕ∞) ≤ GU1.chromaticNumber := by
          by_contra hlt
          push Not at hlt
          have hle : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := by
            cases hcn : GU1.chromaticNumber with
            | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
            | coe c =>
              rw [hcn] at hlt
              have hc : c < m := by exact_mod_cast hlt
              exact_mod_cast (show c ≤ m - 1 by omega)
          have hcol1 : GU1.Colorable (m - 1) := by
            have hle' : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := hle
            exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle'
          obtain ⟨c1⟩ := hcol1
          -- Extend `c1` to `v0` using the fact that `v0` has `< m - 1` neighbours in `GU`.
          let N0 : Finset ↥U := GU.neighborFinset v0
          have hN0_card : N0.card < m - 1 := by
            rw [← Set.ncard_coe_finset, coe_neighborFinset]
            exact hv0
          let c_ext : ↥U → Fin (m - 1) := fun w =>
            if hw : w.1 = v0.1 then ⟨0, by omega⟩
            else c1 ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩
          have hex : ∃ col : Fin (m - 1), col ∉ N0.image c_ext := by
            by_contra hno
            push Not at hno
            have h1 : (Finset.univ : Finset (Fin (m - 1))) ⊆ N0.image c_ext := fun k _ => hno k
            have h2 := Finset.card_le_card h1
            have h3 := Finset.card_image_le (s := N0) (f := c_ext)
            simp only [Finset.card_univ, Fintype.card_fin] at h2
            omega
          obtain ⟨col, hcol⟩ := hex
          have hcolU : GU.Colorable (m - 1) := by
            refine ⟨SimpleGraph.Coloring.mk (Function.update c_ext v0 col) ?_⟩
            intro a b hab
            by_cases ha : a = v0
            · subst ha
              have hba : b ≠ a := (GU.ne_of_adj hab).symm
              rw [Function.update_self, Function.update_of_ne hba]
              intro heq
              exact hcol (Finset.mem_image.mpr ⟨b, (mem_neighborFinset GU a b).mpr hab, heq.symm⟩)
            · by_cases hb : b = v0
              · subst hb
                rw [Function.update_self, Function.update_of_ne ha]
                intro heq
                exact hcol (Finset.mem_image.mpr ⟨a, (mem_neighborFinset GU b a).mpr hab.symm, heq⟩)
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                have ha1 : a.1 ≠ v0.1 := fun h => ha (Subtype.ext h)
                have hb1 : b.1 ≠ v0.1 := fun h => hb (Subtype.ext h)
                dsimp [c_ext]
                rw [dif_neg ha1, dif_neg hb1]
                apply c1.valid
                rcases hab with ⟨hne, hadj⟩
                refine ⟨fun h => hne (Subtype.ext (congrArg (fun z : ↥U1 => z.1) h)), hadj⟩
          have hleU := le_trans hχU hcolU.chromaticNumber_le
          have hnat : m ≤ m - 1 := by exact_mod_cast hleU
          omega
        obtain ⟨U', hU'sub, hχ', hdeg'⟩ := ih U1 (Finset.erase_ssubset v0.2) hχU1
        exact ⟨U', hU'sub.trans (Finset.erase_subset v0.1 U), hχ', hdeg'⟩
  -- Transfer `hχ` from `V` to `Finset.univ : Finset V`.
  have hχ_univ : ((m : ℕ) : ℕ∞) ≤
      (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber := by
    by_contra hlt
    push Not at hlt
    have hle : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber ≤
        ((m - 1 : ℕ) : ℕ∞) := by
      cases hcn : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber with
      | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe c =>
        rw [hcn] at hlt
        have hc : c < m := by exact_mod_cast hlt
        exact_mod_cast (show c ≤ m - 1 by omega)
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    have hcolG : (SimpleGraph.fromRel D.Adj).Colorable (m - 1) := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) ?_⟩
      intro a b hab
      apply c.valid
      rcases hab with ⟨hne, h⟩
      exact ⟨fun h' => hne (congrArg Subtype.val h'), h⟩
    have hnat : m ≤ m - 1 := by exact_mod_cast le_trans hχ hcolG.chromaticNumber_le
    omega
  obtain ⟨U', -, hχ', hdeg'⟩ := ind_step Finset.univ hχ_univ
  exact ⟨U', hχ', hdeg'⟩

/-- In a part where the incoming degrees are large, either a suitable arc
exists or few colours suffice. The second centre needs q-a outgoing leaves. -/
lemma part {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (A : Finset V) (q a : ℕ) (aq : a ≤ q)
    (avoid : ∀ x ∈ A, ∀ y ∈ A, R x y →
      a+1 ≤ (univ.filter (R x)).card → (a < q → q ≤ (univ.filter (R y)).card) → False) :
    ∃ c : V → ℕ, (∀ x ∈ A, c x < 2*q + if a < q then 0 else 1) ∧
      ∀ x ∈ A, ∀ y ∈ A, R x y → c x ≠ c y := by
  classical
  by_cases lt : a < q
  · let B := A.filter (fun x => (univ.filter (R x)).card < q)
    have low : ∀ x ∈ B, (B.filter (fun y => x ≠ y ∧ R x y)).card ≤ q - 1 := by
      intro x hx
      have z := (mem_filter.mp hx).2
      have e : B.filter (fun y => x ≠ y ∧ R x y) ⊆ univ.filter (R x) := by
        intro y h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
      exact (card_le_card e).trans (by omega)
    obtain ⟨c,hc⟩ := coloring_on_of_outdeg_le R _ _ low
    refine ⟨fun x => if x ∈ B then (c x).val else 2*q-1,?_,?_⟩
    · intro x _
      have := (c x).isLt
      simp only [if_pos lt]
      split <;> omega
    intro x hx y hy r
    have xi := (c x).isLt
    have yi := (c y).isLt
    by_cases bx : x ∈ B <;> by_cases by' : y ∈ B
    · simp only [if_pos bx,if_pos by']
      exact fun he => hc x bx y by' ⟨by rintro rfl; exact asym x x r r,Or.inl r⟩ (Fin.ext he)
    · simp only [if_pos bx,if_neg by']
      omega
    · simp only [if_neg bx,if_pos by']
      omega
    · have h1 : q ≤ (univ.filter (R x)).card := le_of_not_gt (fun z => bx (mem_filter.mpr ⟨hx,z⟩))
      have h2 : q ≤ (univ.filter (R y)).card := le_of_not_gt (fun z => by' (mem_filter.mpr ⟨hy,z⟩))
      exact (avoid x hx y hy r (by omega) (fun _ => h2)).elim
  have low : ∀ x ∈ A, (A.filter (fun y => x ≠ y ∧ R x y)).card ≤ q := by
    intro x hx
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (A.filter (fun y => x ≠ y ∧ R x y)).card)
    have e : A.filter (fun y => x ≠ y ∧ R x y) ⊆ univ.filter (R x) := by
      intro y h'
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2.2⟩
    have := card_le_card e
    exact avoid x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2.2 (by omega) (fun t => (lt t).elim)
  obtain ⟨c,hc⟩ := coloring_on_of_outdeg_le R _ _ low
  refine ⟨fun x => (c x).val,fun x _ => by simpa [lt] using (c x).isLt,?_⟩
  intro x hx y hy r e
  exact hc x hx y hy ⟨by rintro rfl; exact asym x x r r,Or.inl r⟩ (Fin.ext e)


lemma closed_empty {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (H : Finset V) (r : ℕ)
    (out : ∀ x ∈ H, r+1 ≤ (univ.filter (R x)).card)
    (closed : ∀ x ∈ H, ∀ y, R x y → y ∈ H)
    (bounded : ∀ x ∈ H, ∀ y ∈ H, R x y → (univ.filter fun z => R z y).card ≤ r) :
    H = ∅ := by
  by_contra e
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have nout : ∀ x ∈ H, r+1 ≤ (H.filter (R x)).card := by
    intro x hx
    apply (out x hx).trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨closed x hx y (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  have nin : ∀ y ∈ H, (H.filter fun x => R x y).card ≤ r := by
    intro y hy
    by_cases h : (H.filter fun x => R x y).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hxx,rxy⟩ := mem_filter.mp hx
      exact (card_le_card (filter_subset_filter _ (subset_univ H))).trans (bounded x hxx y hy rxy)
    simp [not_nonempty_iff_eq_empty.mp h]
  have low : H.card * (r+1) ≤ ∑ x ∈ H, (H.filter (R x)).card := by
    simpa using card_nsmul_le_sum H (fun x => (H.filter (R x)).card) (r+1) nout
  have hi : ∑ y ∈ H, (H.filter fun x => R x y).card ≤ H.card*r := by
    simpa using sum_le_card_nsmul H (fun y => (H.filter fun x => R x y).card) r nin
  have counts : ∑ x ∈ H, (H.filter (R x)).card = ∑ y ∈ H, (H.filter fun x => R x y).card := by
    simp only [card_filter]
    exact sum_comm
  rw [counts] at low
  nlinarith


set_option maxHeartbeats 1500000 in
lemma arc {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (s q r a d : ℕ) (sq : q+r = s) (aq : a ≤ q) (dr : d ≤ r)
    (j : ℕ) (save1 : j = 0 ∨ (j = 1 ∧ a < q ∧ d < r))
    (chi : ((2*s+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*s+1-j ≤ ((fromRel R).neighborSet x).ncard) :
    let O (x : V) := (univ.filter (R x)).card
    let I (x : V) := (univ.filter fun z => R z x).card
    ∃ x y, R x y ∧
      ((s+1 ≤ I x + j ∧ s+1 ≤ I y + j ∧ a+1 ≤ O x ∧ (a < q → q ≤ O y)) ∨
       (s+1 ≤ O x ∧ s+1 ≤ O y ∧ d+1 ≤ I y ∧ (d < r → r ≤ I x)) ∨
       (a = q ∧ d = r ∧ s+1 ≤ O x ∧ s+1 ≤ I y)) := by
  classical
  intro O I
  by_contra no
  let H := univ.filter (fun x => s+1 ≤ O x)
  let L := univ.filter (fun x => x ∉ H)
  have lh : ∀ x, x ∈ L ↔ x ∉ H := by simp [L]
  have high : ∀ x ∈ H, s+1 ≤ O x := fun _ h => (mem_filter.mp h).2
  have low : ∀ x ∈ L, s+1 ≤ I x + j := by
    intro x hx
    have z : ¬s+1 ≤ O x := fun h => (lh x).mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h : ((fromRel R).neighborSet x).ncard ≤ O x + I x := by
      let S := univ.filter (R x) ∪ univ.filter (fun z => R z x)
      have e : (fromRel R).neighborSet x ⊆ (S : Set V) := by
        intro y hy
        have hxy : (fromRel R).Adj x y := hy
        simpa [S] using hxy.2
      exact (Set.ncard_le_ncard e).trans (by rw [Set.ncard_coe_finset]; exact card_union_le _ _)
    have := deg x
    omega
  have badL : ∀ x ∈ L, ∀ y ∈ L, R x y → a+1 ≤ O x → (a < q → q ≤ O y) → False :=
    fun x hx y hy e p t => no ⟨x,y,e,Or.inl ⟨low x hx,low y hy,p,t⟩⟩
  have badH : ∀ y ∈ H, ∀ x ∈ H, R x y → d+1 ≤ I y → (d < r → r ≤ I x) → False :=
    fun y hy x hx e p t => no ⟨x,y,e,Or.inr (Or.inl ⟨high x hx,high y hy,p,t⟩)⟩
  have save : a < q ∨ d < r ∨ H = ∅ := by
    by_cases h : a < q
    · exact Or.inl h
    by_cases dj : d < r
    · exact Or.inr (Or.inl dj)
    right; right
    apply closed_empty R H r
    · intro x hx
      exact le_trans (by omega) (high x hx)
    · intro x hx y e
      by_contra hy
      exact no ⟨x,y,e,Or.inr (Or.inr ⟨by omega,by omega,high x hx,by have := low y ((lh y).mpr hy); omega⟩)⟩
    · intro x hx y hy e
      by_contra! p
      exact badH y hy x hx e (le_trans (Nat.succ_le_succ dr) p) (fun v => (dj v).elim)
  obtain ⟨f,fb,fc⟩ := part R asym L q a aq badL
  obtain ⟨g,gb,gc⟩ := part (fun x y => R y x) (fun x y => asym y x) H r d dr badH
  let t := 2*q + if a < q then 0 else 1
  let c (x : V) := if x ∈ H then t + g x else f x
  have lt : ∀ x, c x < 2*s+1-j := by
    intro x
    unfold c t
    split
    · rename_i hx
      have z := gb x hx
      have ne : H ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,hx⟩
      have either : a < q ∨ d < r := save.imp_right (fun w => w.resolve_right ne)
      split_ifs at * <;> omega
    · rename_i hx
      have := fb x ((lh _).mpr hx)
      split_ifs at * <;> omega
  have valid : ∀ x y, R x y → c x ≠ c y := by
    intro x y e
    unfold c
    split <;> split
    · rename_i hx hy
      exact fun he => gc y hy x hx e (Nat.add_left_cancel he.symm)
    · rename_i hx hy
      have : f y < t := fb y ((lh _).mpr hy)
      omega
    · rename_i hx hy
      have : f x < t := fb x ((lh _).mpr hx)
      omega
    · rename_i hx hy
      exact fc x ((lh _).mpr hx) y ((lh _).mpr hy) e
  have color : (fromRel R).Colorable (2*s+1-j) := by
    refine ⟨Coloring.mk (fun v => ⟨c v,lt v⟩) ?_⟩
    intro x y h e
    rcases h.2 with z|z
    · exact valid x y z (congrArg Fin.val e)
    · exact valid y x z (congrArg Fin.val e.symm)
  have impossible : 2*s+2-j ≤ 2*s+1-j := by exact_mod_cast chi.trans color.chromaticNumber_le
  omega


lemma tier {L V : Type} [DecidableEq V] (F : L → Finset V)
    (O A S : Finset L) (_ao : A ⊆ O) (so : S ⊆ O) (ne : S.Nonempty)
    (first : ∀ i ∈ A, A.card ≤ (F i).card)
    (second : ∀ i ∈ O, i ∉ A → O.card ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card := by
  classical
  have sub (i : L) (hi : i ∈ S) : (F i).card ≤ (S.biUnion F).card :=
    card_le_card (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
  by_cases sa : S ⊆ A
  · obtain ⟨i,hi⟩ := ne
    exact (card_le_card sa).trans ((first i (sa hi)).trans (sub i hi))
  obtain ⟨i,hi,na⟩ := not_subset.mp sa
  exact (card_le_card so).trans ((second i (so hi) na).trans (sub i hi))

lemma large {L V : Type} [Fintype L] [DecidableEq V] (F : L → Finset V)
    {S : Finset L} {i : L} (hi : i ∈ S) (h : Fintype.card L ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card :=
  (card_le_univ _).trans (h.trans (card_le_card fun _ h' => mem_biUnion.mpr ⟨i,hi,h'⟩))

lemma remove {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]
    (x y : V) (h : ¬ P x) :
    (univ.filter P).card ≤ ((univ.filter P).erase x |>.erase y).card + 1 := by
  rw [erase_eq_of_notMem (show x ∉ univ.filter P by simp [h])]
  by_cases e : y ∈ univ.filter P
  · rw [card_erase_add_one e]
  rw [erase_eq_of_notMem e]
  omega


set_option maxHeartbeats 1400000 in
lemma matching {L V : Type} [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (O I A D : Finset L) (ao : A ⊆ O) (di : D ⊆ I) (parts : ∀ i, i ∈ I ↔ i ∉ O)
    (j : ℕ) (save1 : j = 0 ∨ (j = 1 ∧ A.card < O.card ∧ D.card < I.card))
    (chi : ((2*Fintype.card L+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*Fintype.card L+1-j ≤ ((fromRel R).neighborSet x).ncard) :
    ∃ (x y : V) (f : L → V), R x y ∧ Function.Injective f ∧
      ∀ i, f i ≠ x ∧ f i ≠ y ∧ (i ∈ A → R x (f i)) ∧ (i ∈ O → i ∉ A → R y (f i)) ∧
        (i ∈ D → R (f i) y) ∧ (i ∈ I → i ∉ D → R (f i) x) := by
  classical
  have split : O.card + I.card = Fintype.card L := by
    have e : I = Oᶜ := by ext i; simp [parts]
    rw [e,add_comm,card_compl_add_card]
  obtain ⟨x,y,r,cap⟩ := arc R asym _ _ _ _ _ split (card_le_card ao) (card_le_card di) j save1 chi deg
  dsimp only at cap
  let X := ((univ.filter (R x)).erase x).erase y
  let Y := ((univ.filter (R y)).erase y).erase x
  let U := ((univ.filter (fun z => R z x)).erase x).erase y
  let W := ((univ.filter (fun z => R z y)).erase y).erase x
  let F (i : L) := if i ∈ O then (if i ∈ A then X else Y) else (if i ∈ D then W else U)
  have nx : ¬R x x := fun e => asym x x e e
  have ny : ¬R y y := fun e => asym y y e e
  have yx := asym x y r
  have hx : (univ.filter (R x)).card ≤ X.card+1 := remove _ _ _ nx
  have hy : (univ.filter (R y)).card = Y.card := by simp [Y,ny,yx]
  have hu : (univ.filter (fun z => R z x)).card = U.card := by simp [U,nx,yx]
  have hw : (univ.filter (fun z => R z y)).card ≤ W.card+1 := remove _ _ _ ny
  have hall : ∀ S : Finset L, S.card ≤ (S.biUnion F).card := by
    intro S
    rcases S.eq_empty_or_nonempty with h|ne
    · simp [h]
    rcases cap with ⟨u,w,a,c⟩ | ⟨z,t,d,b⟩ | ⟨e,g,z,w⟩
    · by_cases so : S ⊆ O
      · apply tier F O A S ao so ne
        · intro i hi
          simp only [F,if_pos (ao hi),if_pos hi]
          omega
        · intro i hi no
          have lt := card_lt_card (show A ⊂ O from ⟨ao,fun h => no (h hi)⟩)
          have := c lt
          simp only [F,if_pos hi,if_neg no]
          omega
      obtain ⟨i,hi,ho⟩ := not_subset.mp so
      by_cases nd : i ∈ D
      · have fe : F i = W := by simp [F,ho,nd]
        have sub : W ⊆ S.biUnion F := by
          intro v hv
          exact mem_biUnion.mpr ⟨i,hi,by rwa [fe]⟩
        have le := card_le_card sub
        have un := card_le_univ S
        by_cases small : S.card ≤ W.card
        · exact small.trans le
        have full : S = univ := eq_univ_of_card S (by omega)
        have lt : A.card < O.card := by omega
        have ns : ¬O ⊆ A := fun bad => (not_le_of_gt lt) (card_le_card bad)
        obtain ⟨l,hl,nl⟩ := not_subset.mp ns
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by have := c lt; omega)
        have inc : v ∈ S.biUnion F := mem_biUnion.mpr
          ⟨l,by simp [full],by simpa [F,hl,nl] using hv⟩
        have exc : v ∉ W := by
          intro he
          exact asym y v (mem_filter.mp (mem_erase.mp (mem_erase.mp hv).2).2).2
            (mem_filter.mp (mem_erase.mp (mem_erase.mp he).2).2).2
        have bigger := card_lt_card (show W ⊂ S.biUnion F from ⟨sub,fun t => exc (t inc)⟩)
        omega
      apply large F hi
      simp only [F,if_neg ho,if_neg nd]
      omega
    · by_cases si : S ⊆ I
      · apply tier F I D S di si ne
        · intro i hi
          simp only [F,if_neg ((parts i).mp (di hi)),if_pos hi]
          omega
        · intro i hi no
          have lt := card_lt_card (show D ⊂ I from ⟨di,fun h => no (h hi)⟩)
          have := b lt
          simp only [F,if_neg ((parts i).mp hi),if_neg no]
          omega
      obtain ⟨i,hi,ii⟩ := not_subset.mp si
      have ho : i ∈ O := by by_contra h; exact ii ((parts _).mpr h)
      apply large F hi
      simp only [F,if_pos ho]
      split <;> omega
    · have eq1 : A = O := eq_of_subset_of_card_le ao e.ge
      have eq2 : D = I := eq_of_subset_of_card_le di g.ge
      obtain ⟨i,hi⟩ := ne
      apply large F hi
      by_cases ho : i ∈ O
      · simp only [F,eq1,if_pos ho]
        omega
      · simp only [F,eq2,if_neg ho,if_pos ((parts _).mpr ho)]
        omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨x,y,f,r,inj,?_⟩
  intro i
  have h := hf i
  have ia : i ∈ A → i ∈ O := fun p => ao p
  have id : i ∈ D → i ∈ I := fun p => di p
  have ip := parts i
  unfold F at h
  split_ifs at h <;> simp only [X,Y,U,W,mem_erase,mem_filter,mem_univ,true_and] at h <;> tauto


set_option maxHeartbeats 1300000 in
lemma core {k : ℕ} (_hk : 2 ≤ k) {V : Type} [Fintype V] (R : V → V → Prop)
    (asym : ∀ x y, R x y → ¬ R y x)
    (j : ℕ) (chi : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*k-2-j-1 ≤ ((fromRel R).neighborSet x).ncard)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (x y : Fin k) (xy : T.Adj x y)
    (save1 : j = 0 ∨ (j = 1 ∧ ∃ w z, T.Adj w x ∧ T.Adj y z))
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ∃ g : Fin k → V, Function.Injective g ∧ ∀ a b, T.Adj a b → R (g a) (g b) := by
  classical
  have ne : x ≠ y := by rintro rfl; exact tree.1 x x xy xy
  let L : Finset (Fin k) := (univ.erase x).erase y
  have size : Fintype.card ↥L + 2 = k := by
    have e := card_erase_add_one (show y ∈ (univ : Finset (Fin k)).erase x by simp [ne.symm])
    have e' := card_erase_add_one (mem_univ x)
    simp only [card_univ,Fintype.card_fin] at e'
    rw [Fintype.card_coe]
    unfold L
    omega
  have leaf : ∀ i : ↥L, i.val ≠ x ∧ i.val ≠ y := by
    intro i
    exact ⟨(mem_erase.mp (mem_erase.mp i.property).2).1,(mem_erase.mp i.property).1⟩
  have exclusive (i : ↥L) : ¬((T.Adj x i ∨ T.Adj i x) ∧ (T.Adj y i ∨ T.Adj i y)) := by
    rintro ⟨p,q⟩
    exact tree.2.isAcyclic.cliqueFree (show 3 ≤ 3 by decide) {x,y,i.val}
      (is3Clique_triple_iff.mpr ⟨⟨ne,Or.inl xy⟩,⟨(leaf i).1.symm,p⟩,⟨(leaf i).2.symm,q⟩⟩)
  let O := univ.filter (fun i : ↥L => T.Adj x i ∨ T.Adj y i)
  let I := Oᶜ
  let A := univ.filter (fun i : ↥L => T.Adj x i)
  let D := univ.filter (fun i : ↥L => T.Adj i y)
  have ao : A ⊆ O := by intro i h; simp [A] at h; simp [O,h]
  have di : D ⊆ I := by
    intro i h
    simp [D] at h
    have ex := exclusive i
    have rev := tree.1 _ _ h
    simp [I,O]
    tauto
  have bonus : j = 0 ∨ (j = 1 ∧ A.card < O.card ∧ D.card < I.card) := by
    rcases save1 with z | ⟨h,w,z,wx,yz⟩
    · exact Or.inl z
    have wy : w ≠ y := by rintro rfl; exact tree.1 _ _ xy wx
    have ww : w ≠ x := by rintro rfl; exact tree.1 _ _ wx wx
    have zx : z ≠ x := by rintro rfl; exact tree.1 _ _ xy yz
    have zz : z ≠ y := by rintro rfl; exact tree.1 _ _ yz yz
    let i : ↥L := ⟨z,by simp [L,zx,zz]⟩
    let l : ↥L := ⟨w,by simp [L,ww,wy]⟩
    have n1 := exclusive i
    have n2 := exclusive l
    change ¬ ((T.Adj x z ∨ T.Adj z x) ∧ (T.Adj y z ∨ T.Adj z y)) at n1
    change ¬ ((T.Adj x w ∨ T.Adj w x) ∧ (T.Adj y w ∨ T.Adj w y)) at n2
    have io : i ∈ O := by simp [O,i,yz]
    have ia : i ∉ A := by simp [A,i]; tauto
    have li : l ∈ I := by
      have := tree.1 _ _ wx
      simp [I,O,l]
      tauto
    have ld : l ∉ D := by simp [D,l]; tauto
    exact Or.inr ⟨h,card_lt_card ⟨ao,fun h => ia (h io)⟩,card_lt_card ⟨di,fun h => ld (h li)⟩⟩
  have ch : ((2*Fintype.card ↥L+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    rw [show 2*Fintype.card ↥L+2-j = 2*k-2-j by omega]
    exact chi
  have de : ∀ v, 2*Fintype.card ↥L+1-j ≤ ((fromRel R).neighborSet v).ncard := by
    rw [show 2*Fintype.card ↥L+1-j = 2*k-2-j-1 by omega]
    exact deg
  obtain ⟨u,v,f,e,inj,spec⟩ := matching R asym O I A D ao di (by simp [I]) j bonus ch de
  have uv : u ≠ v := by rintro rfl; exact asym u u e e
  have along (i : ↥L) : f i ≠ u ∧ f i ≠ v ∧ (T.Adj x i → R u (f i)) ∧
      (T.Adj y i → R v (f i)) ∧ (T.Adj i y → R (f i) v) ∧ (T.Adj i x → R (f i) u) := by
    have s := spec i
    simp only [I,O,A,D,mem_compl,mem_filter,mem_univ,true_and] at s
    have ex := exclusive i
    have rev := tree.1 i x
    tauto
  have inL (z : Fin k) (h : z ≠ x) (t : z ≠ y) : z ∈ L := by simp [L,h,t]
  let g (z : Fin k) := if h : z = x then u else if t : z = y then v else f ⟨z,inL z h t⟩
  have gx : g x = u := by simp [g]
  have gy : g y = v := by simp [g,ne.symm]
  have gl (i : ↥L) : g i = f i := by simp [g,(leaf i).1,(leaf i).2]
  have cases' (z : Fin k) : z = x ∨ z = y ∨ ∃ i : ↥L, z = i.val := by
    by_cases h : z = x
    · exact Or.inl h
    by_cases t : z = y
    · exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr ⟨⟨z,inL z h t⟩,rfl⟩)
  refine ⟨g,?_,?_⟩
  · intro a b eq
    rcases cases' a with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b with rfl|rfl|⟨j,rfl⟩ <;>
      simp only [gx,gy,gl] at eq
    · rfl
    · exact (uv eq).elim
    · exact ((along j).1 eq.symm).elim
    · exact (uv eq.symm).elim
    · rfl
    · exact ((along j).2.1 eq.symm).elim
    · exact ((along i).1 eq).elim
    · exact ((along i).2.1 eq).elim
    exact congrArg Subtype.val (inj eq)
  intro a b h
  rcases cases' a with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b with rfl|rfl|⟨j,rfl⟩ <;>
    simp only [gx,gy,gl]
  · exact (tree.1 _ _ h h).elim
  · exact e
  · exact (along j).2.2.1 h
  · exact (tree.1 _ _ xy h).elim
  · exact (tree.1 _ _ h h).elim
  · exact (along j).2.2.2.1 h
  · exact (along i).2.2.2.2.2 h
  · exact (along i).2.2.2.2.1 h
  have := cov _ _ h
  have hi := leaf i
  have hj := leaf j
  tauto


/-- Every orientation of a double star embeds at Burr's proposed bound. -/
theorem doubleStarSharp {k : ℕ} (hk : 2 ≤ k) {W : Type} [Fintype W]
    (D : Digraph W) (j : ℕ) (chi : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (x y : Fin k) (xy : T.Adj x y)
    (save1 : j = 0 ∨ (j = 1 ∧ ∃ w z, T.Adj w x ∧ T.Adj y z))
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨S,hs⟩ := exists_minDegree_subdigraph D (2*k-2-j) (by omega) chi
  let V := ↥S
  let A (x y : V) := D.Adj x.val y.val
  have hc : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := hs.1
  have hd : ∀ v, 2*k-2-j-1 ≤ ((fromRel A).neighborSet v).ncard := hs.2
  let i := Fintype.equivFin V
  let A' (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have oriented : ∀ u v, A' u v → ¬ A' v u := by
    intro u v hu hv
    exact (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : SimpleGraph.fromRel A' = SimpleGraph.fromRel A := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, A']
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun he => hne (i.injective he)) with hlt | hgt
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => hlt⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => hgt⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩

  obtain ⟨f,inj,hf⟩ := core hk A' oriented j (he.symm ▸ hc) (by rw [he]; exact hd) T tree x y xy save1 cov
  exact ⟨fun z => (f z).val,fun _ _ h => inj (Subtype.ext h),fun a b e => (hf a b e).1⟩


lemma continuation {V : Type} {G : SimpleGraph V} (con : G.Connected)
    (x y : V) (miss : ∃ a b, G.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y) :
    ∃ a b, G.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ (G.Adj x a ∨ G.Adj y a) := by
  obtain ⟨a,b,e,ax,ay,bx,by'⟩ := miss
  by_contra no
  let P (v : V) := v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v
  have step (u v : V) (pu : P u) (uv : G.Adj u v) : P v := by
    rcases pu with rfl|rfl|p
    · exact Or.inr (Or.inr (Or.inl uv))
    · exact Or.inr (Or.inr (Or.inr uv))
    by_contra h
    unfold P at h
    push Not at h
    rcases h with ⟨vx,vy,nx,ny⟩
    exact no ⟨u,v,uv,by rintro rfl; exact nx uv,by rintro rfl; exact ny uv,vx,vy,p⟩
  have move {u v : V} (w : G.Walk u v) : P u → P v := by
    induction w with
    | nil => exact id
    | cons h t ih => exact fun p => ih (step _ _ p h)
  obtain ⟨w⟩ := con x a
  exact no ⟨a,b,e,ax,ay,bx,by',((move w (Or.inl rfl)).resolve_left ax).resolve_left ay⟩

lemma four {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) :
    ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ w.length = 4 := by
  let p := Walk.cons ab (Walk.cons bc (Walk.cons cd (Walk.cons de Walk.nil)))
  refine ⟨a,e,p,?_,rfl⟩
  rw [tree.isAcyclic.isPath_iff_isChain]
  simp [p,List.isChain_cons_cons,ab.ne,bc.ne,cd.ne,ac,bd,ce]

lemma extend {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    (miss : ∀ u v, G.Adj u v → ∃ a b, G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) :
    ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ w.length = 4 := by
  obtain ⟨p,q,pq,pb,pc,qb,qc,h|h⟩ := continuation tree.connected b c (miss b c bc)
  · exact four tree cd.symm bc.symm h pq bd.symm pc.symm qb.symm
  exact four tree ab bc h pq ac pb.symm qc.symm

lemma alternative {k : ℕ} (hk : 2 ≤ k) (T : Digraph (Fin k)) (tree : IsOrientedTree T) :
    (∃ x y, T.Adj x y ∧ ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) ∨
    (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) := by
  let G := fromRel T.Adj
  by_cases h : ∃ x y, T.Adj x y ∧ ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y
  · exact Or.inl h
  right
  have miss : ∀ u v, G.Adj u v → ∃ a b, G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
    intro u v uv
    by_contra n
    push Not at n
    have e (a b) (ab : T.Adj a b) : G.Adj a b :=
      ⟨by rintro rfl; exact tree.1 _ _ ab ab,Or.inl ab⟩
    rcases uv.2 with z|z
    · exact h ⟨u,v,z,fun a b ab => by have := n a b (e a b ab); tauto⟩
    exact h ⟨v,u,z,fun a b ab => by have := n a b (e a b ab); tauto⟩
  have : Nontrivial (Fin k) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  let x : Fin k := ⟨0,by omega⟩
  obtain ⟨y,xy⟩ := tree.2.connected.preconnected.exists_adj_of_nontrivial x
  obtain ⟨a,b,e,ax,ay,bx,by',z|z⟩ := continuation tree.2.connected x y (miss x y xy)
  · exact extend tree.2 miss xy.symm z e ay.symm bx.symm
  exact extend tree.2 miss xy z e ax.symm by'.symm


/-- If the centre edge is the middle of a directed three-edge path, one colour can be saved. -/
theorem through {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((2*k-3 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (w x y z : Fin k) (wx : T.Adj w x) (xy : T.Adj x y) (yz : T.Adj y z)
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ContainsSubdigraph D T :=
  doubleStarSharp hk D 1 (by rwa [show 2*k-2-1 = 2*k-3 by omega]) T tree x y xy
    (Or.inr ⟨rfl,w,z,wx,yz⟩) cov

/-- Burr's conclusion for underlying trees of diameter at most three. -/
theorem short {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (no : ¬∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) :
    ContainsSubdigraph D T := by
  obtain ⟨x,y,e,h⟩ := (alternative hk T tree).resolve_right no
  exact doubleStarSharp hk D 0 chi T tree x y e (Or.inl rfl) h

theorem order_four {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((6 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin 4)) (tree : IsOrientedTree T) :
    ContainsSubdigraph D T := by
  apply short (by decide : 2 ≤ 4) D chi T tree
  rintro ⟨u,v,w,p,h⟩
  have := p.length_lt
  simp [h] at this

end TwoCentres

/-- Antidirected trees with an underlying path of four edges. -/
def H1 : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) →
      (∀ a b c, T.Adj a b → ¬ T.Adj b c) → ContainsSubdigraph D T

/-- Trees containing a directed path of two edges with an underlying path of four edges. -/
def H2 : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) →
      (∃ a b c, T.Adj a b ∧ T.Adj b c) → ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2.H2 := by
  intro h1 h2 k hk V _ D chi T tree
  by_cases path : ∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4
  · have k5 : 5 ≤ k := by
      obtain ⟨_,_,_,p,e⟩ := path
      have l := p.length_lt
      rw [e,Fintype.card_fin] at l
      exact l
    by_cases turn : ∃ a b c, T.Adj a b ∧ T.Adj b c
    · exact h2 k k5 V D chi T tree path turn
    exact h1 k k5 V D chi T tree path (fun a b c h h' => turn ⟨a,b,c,h,h'⟩)
  exact TwoCentres.short (by omega) D chi T tree path

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
