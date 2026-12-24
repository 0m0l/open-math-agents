import OMAReductions.R_max_minimal_dominating_sets_R1
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Step Proof `max-minimal-dominating-sets.R1.H1`

Proves `OMA.R_max_minimal_dominating_sets_R1.H1`: every simple graph `G` on `Fin n` with `n ≤ 5`
satisfies `count G ^ 6 ≤ 15 ^ n`.

- Since minimal dominating sets form an antichain in `Finset (Fin n)`, Sperner's theorem
  (`IsAntichain.sperner`) immediately bounds `count G ≤ n.choose (n / 2)`, settling `n ≤ 4`
  (`1^6 ≤ 1, 1^6 ≤ 15, 2^6 ≤ 225, 3^6 ≤ 3375, 6^6 ≤ 50625`).
- For `n = 5`, `9^6 = 531441 ≤ 759375 = 15^5`, so it suffices to show `count G ≤ 9`.
  If `count G ≥ 10`, the LYM inequality and local LYM force the family to be either all 10
  2-subsets (impossible: every vertex has degree ≥ 3, so by handshaking parity some vertex has
  degree 4 and forms a dominating singleton) or all 10 3-subsets (impossible: every vertex has
  degree ≥ 2, and non-domination of `{v, c}` and `{v, d}` forces `{a, c}` to dominate all 5
  vertices).
-/

open Finset OMA.S_max_minimal_dominating_sets
open scoped FinsetFamily

namespace MaxMdsR1H1

private theorem dominates_mono {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hS : Dominates G S) : Dominates G T := by
  intro v
  rcases hS v with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (hST hv)
  · exact Or.inr ⟨u, hST hu, hadj⟩

open Classical in
private theorem minimal_antichain {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsAntichain (· ⊆ ·) ((Finset.univ.filter (Minimal G) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A hA B hB hne hAB
  have hAmin : Minimal G A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hBmin : Minimal G B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩
  obtain ⟨v, hvB, hvA⟩ := Finset.exists_of_ssubset hss
  have hsub : A ⊆ B.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hAB hx⟩
  exact hBmin.2 v hvB (dominates_mono hsub hAmin.1)

private theorem count_le_choose_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    count G ≤ n.choose (n / 2) := by
  classical
  have h := (minimal_antichain G).sperner
  simpa [count] using h

private theorem swap_closed_all3 {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (hswap : ∀ T ∈ X, ∀ a ∈ T, ∀ b : Fin 5, b ∉ T → insert b (T.erase a) ∈ X)
    (hne : X.Nonempty) :
    X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  apply Finset.Subset.antisymm hXsub
  intro T' hT'
  have hT'card : T'.card = 3 := (Finset.mem_powersetCard.mp hT').2
  suffices hstep : ∀ d : ℕ, ∀ T ∈ X, (T' \ T).card = d → T' ∈ X by
    obtain ⟨T0, hT0⟩ := hne
    exact hstep (T' \ T0).card T0 hT0 rfl
  intro d
  induction d with
  | zero =>
    intro T hT h0
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hsub : T' ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : T' = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact heq ▸ hT
  | succ d ih =>
    intro T hT hd
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hne1 : (T' \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne1
    have hbT' : b ∈ T' := (Finset.mem_sdiff.mp hb).1
    have hbNT : b ∉ T := (Finset.mem_sdiff.mp hb).2
    have hne2 : (T \ T').Nonempty := by
      by_contra hempty
      have hsub : T ⊆ T' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
      have heq : T = T' := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hbNT (heq ▸ hbT')
    obtain ⟨a, ha⟩ := hne2
    have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
    have haNT' : a ∉ T' := (Finset.mem_sdiff.mp ha).2
    let T1 := insert b (T.erase a)
    have hT1 : T1 ∈ X := hswap T hT a haT b hbNT
    have hsdiff : T' \ T1 = (T' \ T).erase b := by
      ext x
      simp only [T1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxT', hxNT1⟩
        refine ⟨fun h => hxNT1 (Or.inl h), hxT', fun hxT => ?_⟩
        by_cases hxa : x = a
        · exact haNT' (hxa ▸ hxT')
        · exact hxNT1 (Or.inr ⟨hxa, hxT⟩)
      · rintro ⟨hxb, hxT', hxNT⟩
        refine ⟨hxT', ?_⟩
        rintro (rfl | ⟨_, hxT⟩)
        · exact hxb rfl
        · exact hxNT hxT
    have hcard1 : (T' \ T1).card = d := by
      rw [hsdiff, Finset.card_erase_of_mem hb, hd]
      omega
    exact ih T1 hT1 hcard1

private theorem shadow_eq_implies_empty_or_univ {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (heq : (∂ X).card = X.card) :
    X = ∅ ∨ X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  by_cases hne : X.Nonempty
  · right
    -- Every S ∈ ∂ X has at most 3 supersets in X, and average is 3, so all 3 supersets lie in X
    have hdegX : ∀ T ∈ X, (Finset.filter (fun S => S ⊆ T) (∂ X)).card = 3 := by
      intro T hT
      have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
      have hsub_eq : Finset.filter (fun S => S ⊆ T) (∂ X) = T.image (fun a => T.erase a) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_shadow_iff, Finset.mem_image]
        constructor
        · rintro ⟨⟨T', _, a', ha', rfl⟩, hsub⟩
          -- S has card 2 and S ⊆ T (card 3), so T \ S has card 1
          have hT'3 : T'.card = 3 := (Finset.mem_powersetCard.mp (hXsub ‹T' ∈ X›)).2
          have hSc : (T'.erase a').card = 2 := by rw [Finset.card_erase_of_mem ha', hT'3]
          have hdiff : (T \ T'.erase a').card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hT3, hSc]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
          have haT : a ∈ T := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
          have haNS : a ∉ T'.erase a' := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
          refine ⟨a, haT, ?_⟩
          ext x
          constructor
          · intro hx
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxT⟩
            by_contra hxNS
            have hxmem : x ∈ T \ T'.erase a' := Finset.mem_sdiff.mpr ⟨hxT, hxNS⟩
            rw [ha, Finset.mem_singleton] at hxmem
            exact hxa hxmem
          · intro hx
            exact Finset.mem_erase.mpr ⟨fun h => haNS (h ▸ hx), hsub hx⟩
        · rintro ⟨a, haT, rfl⟩
          exact ⟨⟨T, hT, a, haT, rfl⟩, Finset.erase_subset a T⟩
      rw [hsub_eq, Finset.card_image_of_injOn T.erase_injOn, hT3]
    have hdegS_le : ∀ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card ≤ 3 := by
      intro S hS
      rcases Finset.mem_shadow_iff.mp hS with ⟨T0, hT0, a0, ha0, rfl⟩
      have hT03 : T0.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT0)).2
      have hSc : (T0.erase a0).card = 2 := by rw [Finset.card_erase_of_mem ha0, hT03]
      have hsub : Finset.filter (fun T => T0.erase a0 ⊆ T) X ⊆
          (T0.erase a0)ᶜ.image (fun b => insert b (T0.erase a0)) := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTX, hST⟩
        have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hTX)).2
        have hdiff : (T \ T0.erase a0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hST, hT3, hSc]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hdiff
        have hbT : b ∈ T := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
        have hbNS : b ∉ T0.erase a0 := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).2
        refine Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr hbNS, ?_⟩
        ext x
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact hbT
          · exact hST hx
        · intro hxT
          by_cases hxS : x ∈ T0.erase a0
          · exact Or.inr hxS
          · left
            have : x ∈ T \ T0.erase a0 := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
            rwa [hb, Finset.mem_singleton] at this
      have hcompl_card : (T0.erase a0)ᶜ.card = 3 := by
        have hsum := Finset.card_add_card_compl (T0.erase a0)
        simp only [Fintype.card_fin] at hsum
        omega
      calc
        (Finset.filter (fun T => T0.erase a0 ⊆ T) X).card
            ≤ ((T0.erase a0)ᶜ.image (fun b => insert b (T0.erase a0))).card := Finset.card_le_card hsub
        _ ≤ (T0.erase a0)ᶜ.card := Finset.card_image_le
        _ = 3 := hcompl_card
    have hsum_eq : ∑ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card =
        ∑ T ∈ X, (Finset.filter (fun S => S ⊆ T) (∂ X)).card := by
      simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := (· ⊆ ·)) (s := ∂ X) (t := X)
    have hsum3 : ∑ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card = ∑ _S ∈ ∂ X, 3 := by
      rw [hsum_eq, Finset.sum_congr rfl hdegX, Finset.sum_const, Finset.sum_const, heq]
    have hdegS_eq : ∀ S ∈ ∂ X, (Finset.filter (fun T => S ⊆ T) X).card = 3 := by
      intro S hS
      by_contra hne3
      have hlt : (Finset.filter (fun T => S ⊆ T) X).card < 3 :=
        lt_of_le_of_ne (hdegS_le S hS) hne3
      have hsum_lt : ∑ S' ∈ ∂ X, (Finset.filter (fun T => S' ⊆ T) X).card < ∑ _S' ∈ ∂ X, 3 :=
        Finset.sum_lt_sum hdegS_le ⟨S, hS, hlt⟩
      omega
    refine swap_closed_all3 hXsub ?_ hne
    intro T hT a ha b hbNT
    have hSmem : T.erase a ∈ ∂ X := Finset.mem_shadow_iff.mpr ⟨T, hT, a, ha, rfl⟩
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT)).2
    have hSc : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hT3]
    have hcompl_card : (T.erase a)ᶜ.card = 3 := by
      have hsum := Finset.card_add_card_compl (T.erase a)
      simp only [Fintype.card_fin] at hsum
      omega
    have himg_card : ((T.erase a)ᶜ.image (fun c => insert c (T.erase a))).card = 3 := by
      rw [Finset.card_image_of_injOn, hcompl_card]
      intro c1 hc1 c2 hc2 heq_ins
      dsimp only at heq_ins
      have hc1' : c1 ∉ T.erase a := Finset.mem_compl.mp (Finset.mem_coe.mp hc1)
      have hc1_in : c1 ∈ insert c2 (T.erase a) := heq_ins ▸ Finset.mem_insert_self c1 _
      rcases Finset.mem_insert.mp hc1_in with rfl | hmem
      · rfl
      · exact absurd hmem hc1'
    have hsub : Finset.filter (fun T' => T.erase a ⊆ T') X ⊆
        (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) := by
      intro T' hT'
      rcases Finset.mem_filter.mp hT' with ⟨hT'X, hST'⟩
      have hT'3 : T'.card = 3 := (Finset.mem_powersetCard.mp (hXsub hT'X)).2
      have hdiff : (T' \ T.erase a).card = 1 := by
        rw [Finset.card_sdiff_of_subset hST', hT'3, hSc]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
      have hcT' : c ∈ T' := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
      have hcNS : c ∉ T.erase a := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).2
      refine Finset.mem_image.mpr ⟨c, Finset.mem_compl.mpr hcNS, ?_⟩
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hcT'
        · exact hST' hx
      · intro hxT'
        by_cases hxS : x ∈ T.erase a
        · exact Or.inr hxS
        · left
          have : x ∈ T' \ T.erase a := Finset.mem_sdiff.mpr ⟨hxT', hxS⟩
          rwa [hc, Finset.mem_singleton] at this
    have heq_set : Finset.filter (fun T' => T.erase a ⊆ T') X =
        (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hdegS_eq _ hSmem])
    have hb_in : insert b (T.erase a) ∈ (T.erase a)ᶜ.image (fun c => insert c (T.erase a)) :=
      Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr (fun h => hbNT (Finset.mem_of_mem_erase h)), rfl⟩
    rw [← heq_set] at hb_in
    exact (Finset.mem_filter.mp hb_in).1
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

private theorem not_all_pairs_minimal (G : SimpleGraph (Fin 5)) :
    ¬ (∀ S : Finset (Fin 5), S.card = 2 → Minimal G S) := by
  classical
  intro hall
  -- Every vertex has degree ≥ 3 (at most 1 non-neighbor)
  have hdeg3 : ∀ x : Fin 5, 3 ≤ G.degree x := by
    intro x
    have hnon : (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card := by omega
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hge2
      have hdom := (hall P hPcard).1 x
      rcases hdom with hxP | ⟨u, huP, hadj⟩
      · exact (Finset.mem_filter.mp (hPsub hxP)).2.1 rfl
      · exact (Finset.mem_filter.mp (hPsub huP)).2.2 hadj.symm
    have hpart : (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card +
        (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card + 1 = 5 := by
      have h1 : Finset.univ.filter (fun y : Fin 5 => G.Adj x y) ∪
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hyx : y = x
        · simp [hyx]
        · by_cases hadj : G.Adj x y <;> simp [hyx, hadj]
      have hd1 : Disjoint (Finset.univ.filter (fun y : Fin 5 => G.Adj x y))
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hadj : G.Adj x y := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_union.mp hy2 with h2 | h3
        · exact (Finset.mem_filter.mp h2).2.2 hadj
        · rw [Finset.mem_singleton] at h3
          exact G.loopless.irrefl x (h3 ▸ hadj)
      have hd2 : Disjoint (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)) {x} := by
        rw [Finset.disjoint_right]
        intro y hy1 hy2
        rw [Finset.mem_singleton] at hy1
        exact (Finset.mem_filter.mp hy2).2.1 hy1
      have hcard := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hdeg_eq : G.degree x = (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborSet]
    omega
  -- By handshaking parity, ∑ G.degree x is even, so cannot all be 3 (sum 15); some v has deg ≥ 4
  have hex4 : ∃ v : Fin 5, 4 ≤ G.degree v := by
    by_contra hno4
    push Not at hno4
    have hall3 : ∀ x : Fin 5, G.degree x = 3 := fun x => by
      have := hdeg3 x
      have := hno4 x
      omega
    have hsum : ∑ x : Fin 5, G.degree x = 15 := by
      simp [hall3]
    have heven := G.sum_degrees_eq_twice_card_edges
    omega
  obtain ⟨v, hv4⟩ := hex4
  -- v is universal: {v} dominates G
  have hv_dom : Dominates G {v} := by
    intro w
    by_cases hwv : w = v
    · left; exact Finset.mem_singleton.mpr hwv
    · right
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
      have heq_nb : G.neighborFinset v = Finset.univ.erase v := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        exact hv4
      have hw_in : w ∈ G.neighborFinset v := by
        rw [heq_nb]
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
      exact ⟨v, Finset.mem_singleton_self v, (G.mem_neighborFinset v w).mp hw_in⟩
  -- Pick any w ≠ v; {v, w} is minimal of card 2, contradicting Dominates G {v}
  have hexw : ∃ w : Fin 5, w ≠ v := by
    by_cases hv0 : v = 0
    · exact ⟨1, by rw [hv0]; decide⟩
    · exact ⟨0, Ne.symm hv0⟩
  obtain ⟨w, hwv⟩ := hexw
  have hpair : ({v, w} : Finset (Fin 5)).card = 2 := Finset.card_pair (Ne.symm hwv)
  have hmin := (hall {v, w} hpair).2 w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have herase : ({v, w} : Finset (Fin 5)).erase w = {v} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxw, rfl | rfl⟩
      · rfl
      · exact absurd rfl hxw
    · rintro rfl
      exact ⟨Ne.symm hwv, Or.inl rfl⟩
  rw [herase] at hmin
  exact hmin hv_dom

private theorem not_all_triples_minimal (G : SimpleGraph (Fin 5)) :
    ¬ (∀ S : Finset (Fin 5), S.card = 3 → Minimal G S) := by
  classical
  intro hall
  -- No 2-subset dominates G
  have hno2 : ∀ S : Finset (Fin 5), S.card = 2 → ¬ Dominates G S := by
    intro S hS2 hdom
    have hcompl : Sᶜ.Nonempty := by
      have hsum := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at hsum
      exact Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hcompl
    have hrNS : r ∉ S := Finset.mem_compl.mp hr
    have hcard3 : (insert r S).card = 3 := by
      rw [Finset.card_insert_of_notMem hrNS, hS2]
    have hmin := (hall (insert r S) hcard3).2 r (Finset.mem_insert_self r S)
    rw [Finset.erase_insert hrNS] at hmin
    exact hmin hdom
  -- Every vertex has degree ≥ 2 (at most 2 non-neighbors)
  have hdeg2 : ∀ x : Fin 5, 2 ≤ (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card := by
    intro x
    have hnon : (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
      rcases (hall T hTcard).1 x with hxT | ⟨u, huT, hadj⟩
      · exact (Finset.mem_filter.mp (hTsub hxT)).2.1 rfl
      · exact (Finset.mem_filter.mp (hTsub huT)).2.2 hadj.symm
    have hpart : (Finset.univ.filter (fun y : Fin 5 => G.Adj x y)).card +
        (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)).card + 1 = 5 := by
      have h1 : Finset.univ.filter (fun y : Fin 5 => G.Adj x y) ∪
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hyx : y = x
        · simp [hyx]
        · by_cases hadj : G.Adj x y <;> simp [hyx, hadj]
      have hd1 : Disjoint (Finset.univ.filter (fun y : Fin 5 => G.Adj x y))
          (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y) ∪ {x}) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hadj : G.Adj x y := (Finset.mem_filter.mp hy1).2
        rcases Finset.mem_union.mp hy2 with h2 | h3
        · exact (Finset.mem_filter.mp h2).2.2 hadj
        · rw [Finset.mem_singleton] at h3
          exact G.loopless.irrefl x (h3 ▸ hadj)
      have hd2 : Disjoint (Finset.univ.filter (fun y : Fin 5 => y ≠ x ∧ ¬ G.Adj x y)) {x} := by
        rw [Finset.disjoint_right]
        intro y hy1 hy2
        rw [Finset.mem_singleton] at hy1
        exact (Finset.mem_filter.mp hy2).2.1 hy1
      have hcard := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    omega
  -- Pick v = 0 and two distinct neighbors a, b of 0
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq (hdeg2 0)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPcard
  have h0a : G.Adj 0 a := (Finset.mem_filter.mp (hPsub (Finset.mem_insert_self a {b}))).2
  have h0b : G.Adj 0 b := (Finset.mem_filter.mp (hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
  have ha0 : a ≠ 0 := h0a.ne.symm
  have hb0 : b ≠ 0 := h0b.ne.symm
  let Z : Finset (Fin 5) := ({0, a, b} : Finset (Fin 5))ᶜ
  have h0ab_card : ({0, a, b} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp [ha0.symm, hb0.symm]
  have hZcard : Z.card = 2 := by
    have hsum := Finset.card_add_card_compl ({0, a, b} : Finset (Fin 5))
    simp only [Fintype.card_fin] at hsum
    change ({0, a, b} : Finset (Fin 5))ᶜ.card = 2
    omega
  obtain ⟨c, d, hcd, hZeq⟩ := Finset.card_eq_two.mp hZcard
  have hc_inZ : c ∈ Z := hZeq.symm ▸ Finset.mem_insert_self c {d}
  have hd_inZ : d ∈ Z := hZeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have hc_not : c ∉ ({0, a, b} : Finset (Fin 5)) := Finset.mem_compl.mp hc_inZ
  have hd_not : d ∉ ({0, a, b} : Finset (Fin 5)) := Finset.mem_compl.mp hd_inZ
  have hc0 : c ≠ 0 := fun h => hc_not (by simp [h])
  have hca : c ≠ a := fun h => hc_not (by simp [h])
  have hcb : c ≠ b := fun h => hc_not (by simp [h])
  have hd0 : d ≠ 0 := fun h => hd_not (by simp [h])
  have hda : d ≠ a := fun h => hd_not (by simp [h])
  have hdb : d ≠ b := fun h => hd_not (by simp [h])
  have hall5 : ∀ x : Fin 5, x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hx : x ∈ ({0, a, b} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto
    · have hxZ : x ∈ Z := Finset.mem_compl.mpr hx
      rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hxZ
      rcases hxZ with rfl | rfl <;> tauto
  -- Neither {0, c} nor {0, d} dominates G
  have hn0d_ncd : ¬ G.Adj 0 d ∧ ¬ G.Adj c d := by
    have hnd := hno2 {0, c} (Finset.card_pair hc0.symm)
    unfold Dominates at hnd
    push Not at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have hxd : x = d := by
      rcases hall5 x with hx | hx | hx | hx | hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_self 0 {c}) hx1
      · rw [hx] at hx2; exact absurd h0a (hx2 0 (Finset.mem_insert_self 0 {c}))
      · rw [hx] at hx2; exact absurd h0b (hx2 0 (Finset.mem_insert_self 0 {c}))
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) hx1
      · exact hx
    rw [hxd] at hx2
    exact ⟨hx2 0 (Finset.mem_insert_self 0 {c}),
      hx2 c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
  have hn0c : ¬ G.Adj 0 c := by
    have hnd := hno2 {0, d} (Finset.card_pair hd0.symm)
    unfold Dominates at hnd
    push Not at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have hxc : x = c := by
      rcases hall5 x with hx | hx | hx | hx | hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_self 0 {d}) hx1
      · rw [hx] at hx2; exact absurd h0a (hx2 0 (Finset.mem_insert_self 0 {d}))
      · rw [hx] at hx2; exact absurd h0b (hx2 0 (Finset.mem_insert_self 0 {d}))
      · exact hx
      · rw [hx] at hx1; exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)) hx1
    rw [hxc] at hx2
    exact hx2 0 (Finset.mem_insert_self 0 {d})
  -- Since deg(c) ≥ 2 and c is non-adjacent to 0, c, d, c must be adjacent to both a and b
  have hcadj : G.Adj c a ∧ G.Adj c b := by
    have hsub : Finset.univ.filter (fun y : Fin 5 => G.Adj c y) ⊆ {a, b} := by
      intro y hy
      have hadj : G.Adj c y := (Finset.mem_filter.mp hy).2
      rcases hall5 y with hy0 | hya | hyb | hyc | hyd
      · rw [hy0] at hadj; exact absurd hadj.symm hn0c
      · rw [hya]; exact Finset.mem_insert_self a {b}
      · rw [hyb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · rw [hyc] at hadj; exact absurd hadj (G.loopless.irrefl c)
      · rw [hyd] at hadj; exact absurd hadj hn0d_ncd.2
    have heq_nb : Finset.univ.filter (fun y : Fin 5 => G.Adj c y) = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hdeg2 c)
    exact ⟨(Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_self a {b})).2,
      (Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2⟩
  -- Symmetrically, d must be adjacent to both a and b
  have hdadj : G.Adj d a := by
    have hsub : Finset.univ.filter (fun y : Fin 5 => G.Adj d y) ⊆ {a, b} := by
      intro y hy
      have hadj : G.Adj d y := (Finset.mem_filter.mp hy).2
      rcases hall5 y with hy0 | hya | hyb | hyc | hyd
      · rw [hy0] at hadj; exact absurd hadj.symm hn0d_ncd.1
      · rw [hya]; exact Finset.mem_insert_self a {b}
      · rw [hyb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · rw [hyc] at hadj; exact absurd hadj.symm hn0d_ncd.2
      · rw [hyd] at hadj; exact absurd hadj (G.loopless.irrefl d)
    have heq_nb : Finset.univ.filter (fun y : Fin 5 => G.Adj d y) = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hdeg2 d)
    exact (Finset.mem_filter.mp (heq_nb ▸ Finset.mem_insert_self a {b})).2
  -- Now {a, c} dominates every vertex of Fin 5!
  apply hno2 {a, c} (Finset.card_pair hca.symm)
  intro x
  rcases hall5 x with hx | hx | hx | hx | hx
  · rw [hx]; exact Or.inr ⟨a, Finset.mem_insert_self a {c}, h0a.symm⟩
  · rw [hx]; exact Or.inl (Finset.mem_insert_self a {c})
  · rw [hx]; exact Or.inr ⟨c, Finset.mem_insert_of_mem (Finset.mem_singleton_self c), hcadj.2⟩
  · rw [hx]; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  · rw [hx]; exact Or.inr ⟨a, Finset.mem_insert_self a {c}, hdadj.symm⟩

private theorem count_le_nine (G : SimpleGraph (Fin 5)) : count G ≤ 9 := by
  classical
  by_contra hgt
  have hge10 : 10 ≤ count G := by omega
  let A : Finset (Finset (Fin 5)) := Finset.univ.filter (Minimal G)
  have hanti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 5))) := minimal_antichain G
  have hlym : ∑ r ∈ Finset.range 6, ((A # r).card : ℚ) / ((5 : ℕ).choose r : ℚ) ≤ 1 := by
    simpa [Fintype.card_fin] using
      Finset.lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (𝕜 := ℚ) hanti
  have hsum_card : A.card = ∑ r ∈ Finset.range 6, (A # r).card := by
    have hbi := Finset.card_biUnion (s := Finset.range 6) (t := fun r => A # r) (by
      intro i _ j _ hij
      change Disjoint (A # i) (A # j)
      rw [Finset.disjoint_left]
      intro S h1 h2
      have c1 := (Finset.mem_slice.mp h1).2
      have c2 := (Finset.mem_slice.mp h2).2
      omega)
    have hunion : (Finset.range 6).biUnion (fun r => A # r) = A := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_slice]
      constructor
      · rintro ⟨_, _, hS, _⟩; exact hS
      · intro hS
        have hle : S.card ≤ 5 := by simpa using S.card_le_univ
        exact ⟨S.card, by omega, hS, rfl⟩
    conv_lhs => rw [← hunion]
    exact hbi
  -- Expand both sums for r = 0..5
  have hlym10 : 10 * (A # 0).card + 2 * (A # 1).card + (A # 2).card + (A # 3).card +
      2 * (A # 4).card + 10 * (A # 5).card ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlym
    have hch : (5 : ℕ).choose 0 = 1 ∧ (5 : ℕ).choose 1 = 5 ∧ (5 : ℕ).choose 2 = 10 ∧
        (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 ∧ (5 : ℕ).choose 5 = 1 := by decide
    rcases hch with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
    rw [hc0, hc1, hc2, hc3, hc4, hc5] at hlym
    have hq : (10 * ((A # 0).card : ℚ) + 2 * ((A # 1).card : ℚ) + ((A # 2).card : ℚ) +
        ((A # 3).card : ℚ) + 2 * ((A # 4).card : ℚ) + 10 * ((A # 5).card : ℚ)) ≤ 10 := by
      linarith
    exact_mod_cast hq
  have hsum_exp : A.card = (A # 0).card + (A # 1).card + (A # 2).card + (A # 3).card +
      (A # 4).card + (A # 5).card := by
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hsum_card
  have hA10 : 10 ≤ A.card := hge10
  have h23 : (A # 2).card + (A # 3).card = 10 := by omega
  -- Local LYM at r = 3: (A # 3).card ≤ (∂ (A # 3)).card
  have hloc : (A # 3).card ≤ (∂ (A # 3)).card := by
    have hsized : ((A # 3 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))).Sized 3 :=
      Finset.sized_slice
    have hmul := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hsized
    simp only [Fintype.card_fin] at hmul
    omega
  -- Disjointness of A # 2 and ∂ (A # 3) inside powersetCard 2 univ (card 10)
  have hdisj : Disjoint (A # 2) (∂ (A # 3)) := by
    rw [Finset.disjoint_left]
    intro S hS2 hSsh
    rcases Finset.mem_slice.mp hS2 with ⟨hSA, _⟩
    rcases Finset.mem_shadow_iff.mp hSsh with ⟨T, hT3, a, haT, rfl⟩
    have hTA : T ∈ A := (Finset.mem_slice.mp hT3).1
    refine hanti (Finset.mem_coe.mpr hSA) (Finset.mem_coe.mpr hTA) ?_ (Finset.erase_subset a T)
    intro heq
    exact Finset.notMem_erase a T (heq.symm ▸ haT)
  have hunion_sub : (A # 2) ∪ ∂ (A # 3) ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
    refine Finset.union_subset ?_ ?_
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    · intro S hS
      rcases Finset.mem_shadow_iff.mp hS with ⟨T, hT, a, ha, rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem ha, (Finset.mem_slice.mp hT).2]
  have hcard10 : (powersetCard 2 (Finset.univ : Finset (Fin 5))).card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hle10 : (A # 2).card + (∂ (A # 3)).card ≤ 10 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hcard10]
    exact Finset.card_le_card hunion_sub
  have hsh_eq : (∂ (A # 3)).card = (A # 3).card := by omega
  have hXsub : A # 3 ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
    intro T hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_slice.mp hT).2⟩
  rcases shadow_eq_implies_empty_or_univ hXsub hsh_eq with hX0 | hXall
  · -- A # 3 = ∅, so (A # 2).card = 10 -> all pairs minimal
    have h2card : (A # 2).card = 10 := by rw [hX0, Finset.card_empty] at h23; omega
    have h2sub : A # 2 ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
      intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    have h2eq : A # 2 = powersetCard 2 (Finset.univ : Finset (Fin 5)) :=
      Finset.eq_of_subset_of_card_le h2sub (by rw [hcard10, h2card])
    apply not_all_pairs_minimal G
    intro S hS2
    have hSin : S ∈ A # 2 := by
      rw [h2eq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS2⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2
  · -- A # 3 = powersetCard 3 univ -> all triples minimal
    apply not_all_triples_minimal G
    intro S hS3
    have hSin : S ∈ A # 3 := by
      rw [hXall]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS3⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2

end MaxMdsR1H1

theorem OMA.solution : OMA.R_max_minimal_dominating_sets_R1.H1 := by
  intro n hn G
  have hle : count G ≤ n.choose (n / 2) := MaxMdsR1H1.count_le_choose_half G
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · have h : count G ≤ 9 := MaxMdsR1H1.count_le_nine G
    exact le_trans (Nat.pow_le_pow_left h 6) (by decide)
