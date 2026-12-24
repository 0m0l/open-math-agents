import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proofs of `H2` and `H3` for `Erdos101.erdos_101.R1.H2.R3.H2.R2`
Four-coloring rainbow averaging (`≤ 256×`) and 4-tuple component pigeonhole + core peeling.
Credit: @DPS0340
-/

namespace ScratchR1H2R3H2R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (((S ×ˢ S : Finset (ℝ² × ℝ²)).finite_toSet).image
    (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]))
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, -⟩
  exact ⟨(p, q), by simpa using ⟨hp, hq⟩, rfl⟩

private lemma four_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem h2 :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∃ V0 V1 V2 V3 : Finset ℝ²,
        V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
        Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
        ∃ A : Finset (AffineSubspace ℝ ℝ²),
          (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 256 * A.card ∧
          ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (V0.filter (fun p => p ∈ L)).card = 1 ∧
            (V1.filter (fun p => p ∈ L)).card = 1 ∧
            (V2.filter (fun p => p ∈ L)).card = 1 ∧
            (V3.filter (fun p => p ∈ L)).card = 1 := by
  intro S _
  let All := (four_lines_finite S).toFinset
  have hAll_card : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = All.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  let Col := S → Fin 4
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 4) : Finset ℝ² :=
    (S.attach.filter (fun x => c x = k)).image Subtype.val
  have hcls_mem : ∀ c k x, x ∈ cls c k ↔ ∃ hx : x ∈ S, c ⟨x, hx⟩ = k := by
    intro c k x
    simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, hcy, hyx⟩ => hyx ▸ ⟨hy, hcy⟩, fun ⟨hx, hcx⟩ => ⟨⟨x, hx⟩, hcx, rfl⟩⟩
  let wit : ∀ L ∈ All, Fin 4 ↪ S := fun L hL => by
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hL
    have hcard : (S.filter (fun p => p ∈ L)).card = 4 := four_card hL4
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq hcard
    refine ⟨fun i => ⟨(e.symm i).1, (Finset.mem_filter.mp (e.symm i).2).1⟩, ?_⟩
    intro i j hij
    exact e.symm.injective (Subtype.ext (congrArg (fun x : S => (x : ℝ²)) hij))
  have hwit_on : ∀ (L : AffineSubspace ℝ ℝ²) (hL : L ∈ All) (i : Fin 4),
      ((wit L hL i : S) : ℝ²) ∈ L := by
    intro L hL i
    dsimp only [wit]
    exact (Finset.mem_filter.mp (((S.filter (fun p => p ∈ L)).equivFinOfCardEq _).symm i).2).2
  let goodLine (c : Col) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ All, ∀ i : Fin 4, c (wit L hL i) = i
  have hper_L : ∀ L ∈ All,
      Fintype.card Col ≤ 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
    intro L hL
    let w := wit L hL
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 4, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 4, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 4, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact w.injective (Classical.choose_spec h)
    let encode : Col → Col × (Fin 4 → Fin 4) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 4, w i = x
      · obtain ⟨i, rfl⟩ := hx; exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodLine c L)) ×ˢ (Finset.univ : Finset (Fin 4 → Fin 4)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hpainted c⟩, Finset.mem_univ _⟩
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h44 : Fintype.card (Fin 4 → Fin 4) = 256 := by
      rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h44] at hle
    linarith
  have hsum_le : Fintype.card Col * All.card ≤
      256 * ∑ c : Col, (All.filter (goodLine c)).card := by
    calc Fintype.card Col * All.card
        = ∑ _L ∈ All, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ L ∈ All, 256 * (Finset.univ.filter (fun c : Col => goodLine c L)).card :=
          Finset.sum_le_sum fun L hL => hper_L L hL
      _ = 256 * ∑ L ∈ All, (Finset.univ.filter (fun c : Col => goodLine c L)).card := by
          rw [Finset.mul_sum]
      _ = 256 * ∑ c : Col, (All.filter (goodLine c)).card := by
          congr 1; simp only [Finset.card_filter]; exact Finset.sum_comm
  have hex : ∃ c : Col, All.card ≤ 256 * (All.filter (goodLine c)).card := by
    by_contra hall
    push Not at hall
    have hlt : 256 * ∑ c : Col, (All.filter (goodLine c)).card < Fintype.card Col * All.card := by
      calc 256 * ∑ c : Col, (All.filter (goodLine c)).card
          = ∑ c : Col, 256 * (All.filter (goodLine c)).card := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), All.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * All.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hcls_sub : ∀ k, cls c k ⊆ S := by
    intro k x hx; exact (hcls_mem c k x).mp hx |>.1
  have hcls_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hx1, h1⟩ := (hcls_mem c i x).mp hxi
    obtain ⟨_, h2⟩ := (hcls_mem c j x).mp hxj
    exact hij (h1.symm.trans h2)
  refine ⟨cls c 0, cls c 1, cls c 2, cls c 3,
    hcls_sub 0, hcls_sub 1, hcls_sub 2, hcls_sub 3,
    hcls_disj 0 1 (by decide), hcls_disj 0 2 (by decide), hcls_disj 0 3 (by decide),
    hcls_disj 1 2 (by decide), hcls_disj 1 3 (by decide), hcls_disj 2 3 (by decide),
    All.filter (goodLine c), ?_, ?_⟩
  · rw [hAll_card]; exact hc
  · intro L hL
    obtain ⟨hLAll, _, hgood⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hLAll
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := four_card hL4
    have himg_eq : Finset.univ.image (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) =
        S.filter (fun p => p ∈ L) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(wit L hLAll i).2, hwit_on L hLAll i⟩
      · have hinj : Function.Injective (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) :=
          Subtype.val_injective.comp (wit L hLAll).injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4]
    have hcls_one : ∀ k : Fin 4, ((cls c k).filter (fun p => p ∈ L)).card = 1 := by
      intro k
      have heq : (cls c k).filter (fun p => p ∈ L) = {((wit L hLAll k : S) : ℝ²)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpcls, hpL⟩
          obtain ⟨hpS, hcp⟩ := (hcls_mem c k p).mp hpcls
          have hpimg : p ∈ Finset.univ.image (fun i : Fin 4 => ((wit L hLAll i : S) : ℝ²)) := by
            rw [himg_eq]; exact Finset.mem_filter.mpr ⟨hpS, hpL⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpimg
          have hi : i = k := (hgood i).symm.trans hcp
          subst hi; rfl
        · rintro rfl
          exact ⟨(hcls_mem c k _).mpr ⟨(wit L hLAll k).2, hgood k⟩, hwit_on L hLAll k⟩
      rw [heq, Finset.card_singleton]
    exact ⟨hL4, hcls_one 0, hcls_one 1, hcls_one 2, hcls_one 3⟩

end ScratchR1H2R3H2R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2.H2 := ScratchR1H2R3H2R2.h2
