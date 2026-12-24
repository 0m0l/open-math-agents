import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1
import Mathlib.Data.Nat.Choose.Basic

/-!
Decompose the seventeen-point convex hexagon theorem for realizable rank-three
signotopes with nine-subset pentagons into two modular components:
1. The abstract rank-three signotope Erdos-Szekeres cup-cap theorem.
2. The saturated seventeen-point signotope hexagon problem after radial fan
   normalization, apex five-cup and six-cap elimination, and eleven-subset
   cup-cap saturation.

Unlike the first reduction, this file proves the full bidirectional radial fan
normalization, preserves the nine-subset pentagon invariant across the slope
relabelling, resolves five-cups off the apex and six-caps directly into convex
hexagons, and applies the abstract cup-cap theorem to every eleven-element
non-apex subset.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R2

open Finset

private theorem separated (u v w z : Bool)
    (h : (u = v ∧ v = w) ∨ (u = v ∧ w = z) ∨ (v = w ∧ w = z)) :
    (u = v ∧ w = z) ↔ (((u.xor v).xor w).xor z = false) := by
  revert h
  cases u <;> cases v <;> cases w <;> cases z <;> decide

private lemma parity_iff_product_pos (a b c d : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (((decide (0 < a)).xor (decide (0 < b))).xor (decide (0 < c))).xor
        (decide (0 < d)) = false ↔ 0 < a * b * c * d := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
    rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    rcases lt_or_gt_of_ne hc with hc' | hc' <;>
    rcases lt_or_gt_of_ne hd with hd' | hd' <;>
    simp_all [mul_pos_iff, mul_neg_iff, lt_asymm]

private lemma packet_of_signotope {A B C D : Prop} [Decidable A] [Decidable B]
    [Decidable C] [Decidable D]
    (h : ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ C)) ∧ ((B ↔ D) → (B ↔ C))) :
    (decide A = decide B ∧ decide B = decide C) ∨
    (decide A = decide B ∧ decide C = decide D) ∨
    (decide B = decide C ∧ decide C = decide D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

private lemma prop_of_sorted4 {α : Type*} [LinearOrder α] (S : Finset α)
    (P : α → α → α → α → Prop)
    (h12 : ∀ a b c d, P b a c d ↔ P a b c d)
    (h23 : ∀ a b c d, P a c b d ↔ P a b c d)
    (h34 : ∀ a b c d, P a b d c ↔ P a b c d)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d → P a b c d)
    (a b c d : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : P a b c d := by
  have last (a b c : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a < b) (bc : b < c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
      P a b c d := by
    rcases lt_or_gt_of_ne cd with cd | dc
    · exact hs a ha b hb c hc d hd ab bc cd
    rw [← h34]
    rcases lt_or_gt_of_ne bd with bd | db
    · exact hs a ha b hb d hd c hc ab bd dc
    rw [← h23]
    rcases lt_or_gt_of_ne ad with ad | da
    · exact hs a ha d hd b hb c hc ad db bc
    rw [← h12]
    exact hs d hd a ha b hb c hc da ab bc
  have third (a b : α) (ha : a ∈ S) (hb : b ∈ S) (ab : a < b)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : P a b c d := by
    rcases lt_or_gt_of_ne bc with bc | cb
    · exact last a b c ha hb hc ab bc ad bd hcd
    rw [← h23]
    rcases lt_or_gt_of_ne ac with ac | ca
    · exact last a c b ha hc hb ac cb ad hcd bd
    rw [← h12]
    exact last c a b hc ha hb ca ab hcd ad bd
  rcases lt_or_gt_of_ne hab with ab | ba
  · exact third a b ha hb ab hac had hbc hbd
  rw [← h12]
  exact third b a hb ha ba hbc hbd hac had

private lemma radial_fan_normalize (col : Fin 17 → Fin 17 → Fin 17 → Bool)
    (hreal : ∃ x y : Fin 17 → ℤ, StrictMono x ∧
      ∀ a b c, a < b → b < c →
        let D := (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
        D ≠ 0 ∧ col a b c = decide (0 < D)) :
    let packet (o : Fin 17 → Fin 17 → Fin 17 → Bool) : Prop :=
      ∀ a b c d, a < b → b < c → c < d →
        (o a b c = o a b d ∧ o a b d = o a c d) ∨
        (o a b c = o a b d ∧ o a c d = o b c d) ∨
        (o a b d = o a c d ∧ o a c d = o b c d)
    let allEven (o : Fin 17 → Fin 17 → Fin 17 → Bool) (T : Finset (Fin 17)) : Prop :=
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        (((o a b c).xor (o a b d)).xor (o a c d)).xor (o b c d) = false
    ∃ g : Fin 17 → Fin 17 → Fin 17 → Bool, ∃ π : Equiv.Perm (Fin 17),
      packet g ∧
      (∀ b c, 0 < b → b < c → g 0 b c = true) ∧
      (∀ S : Finset (Fin 17), allEven g S ↔ allEven col (S.map π.toEmbedding)) := by
  obtain ⟨x, y, hmono, hdet⟩ := hreal
  let D : Fin 17 → Fin 17 → Fin 17 → ℤ := fun a b c =>
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  let ori : Fin 17 → Fin 17 → Fin 17 → Bool := fun a b c => decide (0 < D a b c)
  have hD_swap12 : ∀ a b c, D b a c = -D a b c := fun a b c => by dsimp [D]; ring
  have hD_swap23 : ∀ a b c, D a c b = -D a b c := fun a b c => by dsimp [D]; ring
  have hD_ne : ∀ a b c : Fin 17, a ≠ b → a ≠ c → b ≠ c → D a b c ≠ 0 := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hab with hab' | hba
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · exact (hdet a b c hab' hbc').1
      · rcases lt_or_gt_of_ne hac with hac' | hca
        · rw [hD_swap23]
          exact neg_ne_zero.mpr (hdet a c b hac' hcb).1
        · rw [hD_swap23, hD_swap12, neg_neg]
          exact (hdet c a b hca hab').1
    · rcases lt_or_gt_of_ne hac with hac' | hca
      · rw [hD_swap12]
        exact neg_ne_zero.mpr (hdet b a c hba hac').1
      · rcases lt_or_gt_of_ne hbc with hbc' | hcb
        · rw [hD_swap12, hD_swap23, neg_neg]
          exact (hdet b c a hbc' hca).1
        · rw [hD_swap12, hD_swap23, neg_neg, hD_swap12]
          exact neg_ne_zero.mpr (hdet c b a hcb hba).1
  have hori_eq_col : ∀ a b c, a < b → b < c → col a b c = ori a b c := fun a b c hab hbc =>
    (hdet a b c hab hbc).2
  let S0 : Finset (Fin 17) := (Finset.univ : Finset (Fin 17)).erase 0
  have hS0_card : S0.card = 16 := by decide
  let slope : Fin 17 → ℚ := fun i => ((y i - y 0 : ℤ) : ℚ) / ((x i - x 0 : ℤ) : ℚ)
  have hdx_pos : ∀ i : Fin 17, i ≠ 0 → (0 : ℚ) < ((x i - x 0 : ℤ) : ℚ) := by
    intro i hi
    have h0i : (0 : Fin 17) < i := Fin.pos_of_ne_zero hi
    have hlt : x 0 < x i := hmono h0i
    exact_mod_cast sub_pos.mpr hlt
  have hslope_inj : Set.InjOn slope (S0 : Set (Fin 17)) := by
    intro i hi j hj heq
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    by_contra hij
    have hdxi := hdx_pos i hi0
    have hdxj := hdx_pos j hj0
    dsimp [slope] at heq
    rw [div_eq_div_iff hdxi.ne' hdxj.ne'] at heq
    have hD0 : (D 0 i j : ℚ) = 0 := by
      dsimp [D]
      push_cast at heq ⊢
      linarith
    exact hD_ne 0 i j hi0.symm hj0.symm hij (by exact_mod_cast hD0)
  let K : Finset ℚ := S0.image slope
  have hK_card : K.card = 16 := by
    rw [Finset.card_image_of_injOn hslope_inj, hS0_card]
  let eK : Fin 16 ≃o K := K.orderIsoOfFin hK_card
  have hpre : ∀ k : Fin 16, ∃ i ∈ S0, slope i = (eK k).1 := fun k =>
    Finset.mem_image.mp (eK k).2
  choose p hp_mem hp_slope using hpre
  have hp_ne0 : ∀ k : Fin 16, p k ≠ 0 := fun k => (Finset.mem_erase.mp (hp_mem k)).1
  have hp_mono : StrictMono (fun k : Fin 16 => slope (p k)) := by
    intro k1 k2 hlt
    dsimp only
    rw [hp_slope k1, hp_slope k2]
    exact eK.strictMono hlt
  have hp_inj : Function.Injective p := fun k1 k2 h =>
    hp_mono.injective (congrArg slope h)
  let piFun : Fin 17 → Fin 17 := fun i =>
    if h : i.val = 0 then 0 else p ⟨i.val - 1, by have := i.isLt; omega⟩
  have hpi_inj : Function.Injective piFun := by
    intro i j hij
    dsimp [piFun] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (hp_ne0 _)
    · exact absurd hij (hp_ne0 _)
    · have hsub := hp_inj hij
      have hval := congrArg Fin.val hsub
      dsimp only at hval
      exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin 17) :=
    Equiv.ofBijective piFun (Finite.injective_iff_bijective.mp hpi_inj)
  have hπ0 : π 0 = 0 := by
    change piFun 0 = 0
    simp [piFun]
  have hπ_ne0 : ∀ i : Fin 17, 0 < i → π i ≠ 0 := by
    intro i hi
    have hi0 : i.val ≠ 0 := fun hv => (Fin.pos_iff_ne_zero.mp hi) (Fin.ext hv)
    change piFun i ≠ 0
    dsimp [piFun]
    rw [if_neg hi0]
    exact hp_ne0 _
  have hπ_slope : ∀ i j : Fin 17, 0 < i → i < j → slope (π i) < slope (π j) := by
    intro i j hi hij
    have hi0 : i.val ≠ 0 := fun hv => (Fin.pos_iff_ne_zero.mp hi) (Fin.ext hv)
    have hj0 : j.val ≠ 0 := fun hv => (Fin.pos_iff_ne_zero.mp (hi.trans hij)) (Fin.ext hv)
    change slope (piFun i) < slope (piFun j)
    simp only [piFun, hi0, hj0, ↓reduceDIte]
    exact hp_mono (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))
  let g : Fin 17 → Fin 17 → Fin 17 → Bool := fun a b c => ori (π a) (π b) (π c)
  have hapex : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true := by
    intro b c hb hbc
    have hlt := hπ_slope b c hb hbc
    have hdb := hdx_pos (π b) (hπ_ne0 b hb)
    have hdc := hdx_pos (π c) (hπ_ne0 c (hb.trans hbc))
    dsimp [slope] at hlt
    rw [div_lt_div_iff₀ hdb hdc] at hlt
    have hDpos : (0 : ℚ) < (D 0 (π b) (π c) : ℚ) := by
      dsimp [D]
      push_cast at hlt ⊢
      linarith
    have hDposZ : 0 < D 0 (π b) (π c) := by exact_mod_cast hDpos
    change decide (0 < D (π 0) (π b) (π c)) = true
    rw [hπ0]
    simp [hDposZ]
  refine ⟨g, π, ?_, hapex, ?_⟩
  · intro a b c d hab hbc hcd
    by_cases ha0 : a = 0
    · subst ha0
      left
      rw [hapex b c hab hbc, hapex b d hab (hbc.trans hcd), hapex c d (hab.trans hbc) hcd]
      exact ⟨rfl, rfl⟩
    · have ha_pos : 0 < a := Fin.pos_of_ne_zero ha0
      have hb_pos : 0 < b := ha_pos.trans hab
      have hc_pos : 0 < c := hb_pos.trans hbc
      have hd_pos : 0 < d := hc_pos.trans hcd
      let X : Fin 17 → ℝ := fun i =>
        ((y (π i) - y 0 : ℤ) : ℝ) / ((x (π i) - x 0 : ℤ) : ℝ)
      let Y : Fin 17 → ℝ := fun i => 1 / ((x (π i) - x 0 : ℤ) : ℝ)
      let DXY : Fin 17 → Fin 17 → Fin 17 → ℝ := fun u v w =>
        (X v - X u) * (Y w - Y u) - (Y v - Y u) * (X w - X u)
      have hX_lt : ∀ u v : Fin 17, 0 < u → u < v → X u < X v := by
        intro u v hu huv
        have hlt := hπ_slope u v hu huv
        have hltR : (slope (π u) : ℝ) < (slope (π v) : ℝ) := by exact_mod_cast hlt
        simpa [X, slope] using hltR
      have hDXY_iff : ∀ u v w : Fin 17, 0 < u → 0 < v → 0 < w →
          (0 < DXY u v w ↔ 0 < D (π u) (π v) (π w)) := by
        intro u v w hu hv hw
        have hdu : (0 : ℝ) < ((x (π u) - x 0 : ℤ) : ℝ) := by
          exact_mod_cast hdx_pos (π u) (hπ_ne0 u hu)
        have hdv : (0 : ℝ) < ((x (π v) - x 0 : ℤ) : ℝ) := by
          exact_mod_cast hdx_pos (π v) (hπ_ne0 v hv)
        have hdw : (0 : ℝ) < ((x (π w) - x 0 : ℤ) : ℝ) := by
          exact_mod_cast hdx_pos (π w) (hπ_ne0 w hw)
        have hprod_pos : (0 : ℝ) <
            ((x (π u) - x 0 : ℤ) : ℝ) * ((x (π v) - x 0 : ℤ) : ℝ) *
              ((x (π w) - x 0 : ℤ) : ℝ) := by positivity
        have hid : DXY u v w =
            (D (π u) (π v) (π w) : ℝ) /
              (((x (π u) - x 0 : ℤ) : ℝ) * ((x (π v) - x 0 : ℤ) : ℝ) *
                ((x (π w) - x 0 : ℤ) : ℝ)) := by
          dsimp [DXY, X, Y, D]
          field_simp [hdu.ne', hdv.ne', hdw.ne']
          push_cast
          ring
        rw [hid, div_pos_iff_of_pos_right hprod_pos]
        exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      have hsig := E107Signs.signotope X Y DXY (fun _ _ _ => rfl) a b c d
        (hX_lt a b ha_pos hab) (hX_lt b c hb_pos hbc) (hX_lt c d hc_pos hcd)
      dsimp only at hsig
      rw [hDXY_iff a b c ha_pos hb_pos hc_pos, hDXY_iff a b d ha_pos hb_pos hd_pos,
        hDXY_iff a c d ha_pos hc_pos hd_pos, hDXY_iff b c d hb_pos hc_pos hd_pos] at hsig
      exact packet_of_signotope hsig
  · intro S
    let Q (u v w z : Fin 17) : Prop :=
      0 < D u v w * D u v z * D u w z * D v w z
    have hq12 (u v w z) : Q v u w z ↔ Q u v w z := by
      dsimp [Q]
      rw [hD_swap12 u v w, hD_swap12 u v z]
      ring_nf
    have hq23 (u v w z) : Q u w v z ↔ Q u v w z := by
      dsimp [Q]
      rw [hD_swap23 u v w, hD_swap12 v w z]
      ring_nf
    have hq34 (u v w z) : Q u v z w ↔ Q u v w z := by
      dsimp [Q]
      rw [hD_swap23 u w z, hD_swap23 v w z]
      ring_nf
    have hq (u v w z : Fin 17) (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
        (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) :
        (((ori u v w).xor (ori u v z)).xor (ori u w z)).xor (ori v w z) = false ↔ Q u v w z := by
      apply parity_iff_product_pos
      all_goals apply hD_ne <;> assumption
    constructor
    · intro hS a ha b hb c hc d hd hab hbc hcd
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
      change π a' < π b' at hab
      change π b' < π c' at hbc
      change π c' < π d' at hcd
      change (((col (π a') (π b') (π c')).xor (col (π a') (π b') (π d'))).xor
        (col (π a') (π c') (π d'))).xor (col (π b') (π c') (π d')) = false
      rw [hori_eq_col _ _ _ hab hbc, hori_eq_col _ _ _ hab (hbc.trans hcd),
        hori_eq_col _ _ _ (hab.trans hbc) hcd, hori_eq_col _ _ _ hbc hcd]
      have hsorted : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
          u < v → v < w → w < z → Q (π u) (π v) (π w) (π z) := by
        intro u hu v hv w hw z hz uv vw wz
        refine (hq (π u) (π v) (π w) (π z)
          (π.injective.ne uv.ne) (π.injective.ne (uv.trans vw).ne)
          (π.injective.ne (uv.trans (vw.trans wz)).ne)
          (π.injective.ne vw.ne) (π.injective.ne (vw.trans wz).ne)
          (π.injective.ne wz.ne)).mp (hS u hu v hv w hw z hz uv vw wz)
      have ab' := mt (congrArg π) hab.ne
      have ac' := mt (congrArg π) (hab.trans hbc).ne
      have ad' := mt (congrArg π) (hab.trans (hbc.trans hcd)).ne
      have bc' := mt (congrArg π) hbc.ne
      have bd' := mt (congrArg π) (hbc.trans hcd).ne
      have cd' := mt (congrArg π) hcd.ne
      exact (hq (π a') (π b') (π c') (π d') hab.ne (hab.trans hbc).ne
        (hab.trans (hbc.trans hcd)).ne hbc.ne (hbc.trans hcd).ne hcd.ne).mpr
        (prop_of_sorted4 S (fun u v w z => Q (π u) (π v) (π w) (π z))
          (fun u v w z => hq12 (π u) (π v) (π w) (π z))
          (fun u v w z => hq23 (π u) (π v) (π w) (π z))
          (fun u v w z => hq34 (π u) (π v) (π w) (π z))
          hsorted a' b' c' d' ha' hb' hc' hd' ab' ac' ad' bc' bd' cd')
    · intro hS' a ha b hb c hc d hd hab hbc hcd
      have hsorted : ∀ u ∈ S.map π.toEmbedding, ∀ v ∈ S.map π.toEmbedding,
          ∀ w ∈ S.map π.toEmbedding, ∀ z ∈ S.map π.toEmbedding,
          u < v → v < w → w < z → Q u v w z := by
        intro u hu v hv w hw z hz uv vw wz
        have hev := hS' u hu v hv w hw z hz uv vw wz
        rw [hori_eq_col _ _ _ uv vw, hori_eq_col _ _ _ uv (vw.trans wz),
          hori_eq_col _ _ _ (uv.trans vw) wz, hori_eq_col _ _ _ vw wz] at hev
        exact (hq u v w z uv.ne (uv.trans vw).ne (uv.trans (vw.trans wz)).ne
          vw.ne (vw.trans wz).ne wz.ne).mp hev
      have hπab : π a ≠ π b := π.injective.ne hab.ne
      have hπac : π a ≠ π c := π.injective.ne (hab.trans hbc).ne
      have hπad : π a ≠ π d := π.injective.ne (hab.trans (hbc.trans hcd)).ne
      have hπbc : π b ≠ π c := π.injective.ne hbc.ne
      have hπbd : π b ≠ π d := π.injective.ne (hbc.trans hcd).ne
      have hπcd : π c ≠ π d := π.injective.ne hcd.ne
      exact (hq (π a) (π b) (π c) (π d) hπab hπac hπad hπbc hπbd hπcd).mpr
        (prop_of_sorted4 (S.map π.toEmbedding) Q hq12 hq23 hq34 hsorted
          (π a) (π b) (π c) (π d)
          (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb)
          (Finset.mem_map_of_mem _ hc) (Finset.mem_map_of_mem _ hd)
          hπab hπac hπad hπbc hπbd hπcd)

private lemma hexagon_of_five_cup (g : Fin 17 → Fin 17 → Fin 17 → Bool)
    (hapex : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true)
    (U : Finset (Fin 17)) (hUsub : U ⊆ (Finset.univ : Finset (Fin 17)).erase 0)
    (hUcard : U.card = 5)
    (hUcup : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false := by
  have h0not : (0 : Fin 17) ∉ U := fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl
  refine ⟨insert 0 U, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem h0not, hUcard]
  · intro a ha b hb c hc d hd hab hbc hcd
    rcases Finset.mem_insert.mp ha with rfl | haU
    · have hbU : b ∈ U := (Finset.mem_insert.mp hb).resolve_left (ne_of_gt hab)
      have hcU : c ∈ U := (Finset.mem_insert.mp hc).resolve_left (ne_of_gt (hab.trans hbc))
      have hdU : d ∈ U :=
        (Finset.mem_insert.mp hd).resolve_left (ne_of_gt (hab.trans (hbc.trans hcd)))
      rw [hapex b c hab hbc, hapex b d hab (hbc.trans hcd),
        hapex c d (hab.trans hbc) hcd, hUcup b hbU c hcU d hdU hbc hcd]
      rfl
    · have ha0 : a ≠ 0 := (Finset.mem_erase.mp (hUsub haU)).1
      have ha_pos : (0 : Fin 17) < a := Fin.pos_of_ne_zero ha0
      have hbU : b ∈ U := (Finset.mem_insert.mp hb).resolve_left (ne_of_gt (ha_pos.trans hab))
      have hcU : c ∈ U :=
        (Finset.mem_insert.mp hc).resolve_left (ne_of_gt (ha_pos.trans (hab.trans hbc)))
      have hdU : d ∈ U :=
        (Finset.mem_insert.mp hd).resolve_left
          (ne_of_gt (ha_pos.trans (hab.trans (hbc.trans hcd))))
      rw [hUcup a haU b hbU c hcU hab hbc, hUcup a haU b hbU d hdU hab (hbc.trans hcd),
        hUcup a haU c hcU d hdU (hab.trans hbc) hcd, hUcup b hbU c hcU d hdU hbc hcd]
      rfl

private lemma hexagon_of_six_cap (g : Fin 17 → Fin 17 → Fin 17 → Bool)
    (V : Finset (Fin 17)) (hVcard : V.card = 6)
    (hVcap : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → g a b c = false) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false := by
  refine ⟨V, hVcard, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd
  rw [hVcap a ha b hb c hc hab hbc, hVcap a ha b hb d hd hab (hbc.trans hcd),
    hVcap a ha c hc d hd (hab.trans hbc) hcd, hVcap b hb c hc d hd hbc hcd]
  rfl

/-- Every rank-three signotope of critical binomial size contains a homogeneous cup or cap. -/
def H1 : Prop :=
  ∀ r s : ℕ,
    let N := (r + s).choose r + 1
    ∀ h : Fin N → Fin N → Fin N → Bool,
      (∀ a b c d : Fin N, a < b → b < c → c < d →
        (h a b c = h a b d ∧ h a b d = h a c d) ∨
        (h a b c = h a b d ∧ h a c d = h b c d) ∨
        (h a b d = h a c d ∧ h a c d = h b c d)) →
      (∃ C : Finset (Fin N), C.card = r + 2 ∧
        ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → h a b c = true) ∨
      (∃ D : Finset (Fin N), D.card = s + 2 ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → h a b c = false)

/-- Every normalized rank-three signotope on seventeen elements that is five-cup-free
off the apex, six-cap-free, nine-subset pentagon-rich, and eleven-subset saturated with
four-caps and four-cup-or-five-caps contains a six-element even-parity subset. -/
def H2 : Prop :=
  let C := Fin 17 → Fin 17 → Fin 17 → Bool
  let packet (g : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let even (g : C) (a b c d : Fin 17) : Prop :=
    (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false
  let allEven (g : C) (T : Finset (Fin 17)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d → even g a b c d
  let homo (g : C) (v : Bool) (T : Finset (Fin 17)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → g a b c = v
  ∀ g : C,
    packet g →
    (∀ b c, 0 < b → b < c → g 0 b c = true) →
    (∀ S : Finset (Fin 17), S.card = 9 → ∃ T ⊆ S, T.card = 5 ∧ allEven g T) →
    (¬ ∃ U ⊆ (Finset.univ : Finset (Fin 17)).erase 0, U.card = 5 ∧ homo g true U) →
    (¬ ∃ V : Finset (Fin 17), V.card = 6 ∧ homo g false V) →
    (∀ W ⊆ (Finset.univ : Finset (Fin 17)).erase 0, W.card = 11 →
      ∃ D ⊆ W, D.card = 4 ∧ homo g false D) →
    (∀ W ⊆ (Finset.univ : Finset (Fin 17)).erase 0, W.card = 11 →
      (∃ U ⊆ W, U.card = 4 ∧ homo g true U) ∨ (∃ D ⊆ W, D.card = 5 ∧ homo g false D)) →
    ∃ S : Finset (Fin 17), S.card = 6 ∧ allEven g S

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H2 := by
  intro hCupCap hHex col polygon hmono hreal hnine
  obtain ⟨g, π, hgPacket, hgApex, hTransfer⟩ := radial_fan_normalize col hreal
  have hFinish : ∀ S : Finset (Fin 17), S.card = 6 →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false) →
      ∃ T : Finset (Fin 17), T.card = 6 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
          col a b c = col a b d ∧ col a c d = col b c d := by
    intro S hScard hSeven
    refine ⟨S.map π.toEmbedding, by simpa using hScard, ?_⟩
    intro a ha b hb c hc d hd hab hbc hcd
    exact (separated _ _ _ _ (hmono a b c d hab hbc hcd)).2
      ((hTransfer S).mp hSeven a ha b hb c hc d hd hab hbc hcd)
  by_cases h5cup : ∃ U ⊆ (Finset.univ : Finset (Fin 17)).erase 0, U.card = 5 ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true
  · obtain ⟨U, hUsub, hUcard, hUcup⟩ := h5cup
    obtain ⟨S, hScard, hSeven⟩ := hexagon_of_five_cup g hgApex U hUsub hUcard hUcup
    exact hFinish S hScard hSeven
  by_cases h6cap : ∃ V : Finset (Fin 17), V.card = 6 ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → g a b c = false
  · obtain ⟨V, hVcard, hVcap⟩ := h6cap
    obtain ⟨S, hScard, hSeven⟩ := hexagon_of_six_cap g V hVcard hVcap
    exact hFinish S hScard hSeven
  have hgNine : ∀ S : Finset (Fin 17), S.card = 9 →
      ∃ T ⊆ S, T.card = 5 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
          (((g a b c).xor (g a b d)).xor (g a c d)).xor (g b c d) = false := by
    intro S hScard
    obtain ⟨T', hT'sub, hT'card, hT'poly⟩ := hnine (S.map π.toEmbedding) (by simpa using hScard)
    have hT'even : ∀ a ∈ T', ∀ b ∈ T', ∀ c ∈ T', ∀ d ∈ T', a < b → b < c → c < d →
        (((col a b c).xor (col a b d)).xor (col a c d)).xor (col b c d) = false := by
      intro a ha b hb c hc d hd hab hbc hcd
      exact (separated _ _ _ _ (hmono a b c d hab hbc hcd)).1 (hT'poly a ha b hb c hc d hd hab hbc hcd)
    let T : Finset (Fin 17) := T'.map π.symm.toEmbedding
    have hTsub : T ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (hT'sub hy)
      have : π.symm y = z := by
        rw [← hzy]
        exact π.symm_apply_apply z
      simpa [this] using hz
    have hTmap : T.map π.toEmbedding = T' := by
      ext y
      simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩
    refine ⟨T, hTsub, by simpa [T] using hT'card, ?_⟩
    exact (hTransfer T).mpr (by simpa [hTmap] using hT'even)
  have hSub11 : ∀ (r s : ℕ) (heq : (r + s).choose r + 1 = 11)
      (W : Finset (Fin 17)), W.card = 11 →
      (∃ U ⊆ W, U.card = r + 2 ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) ∨
      (∃ D ⊆ W, D.card = s + 2 ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → g a b c = false) := by
    intro r s heq W hWcard
    let e : Fin ((r + s).choose r + 1) ↪o Fin 17 :=
      W.orderEmbOfFin (hWcard.trans heq.symm)
    let h : Fin ((r + s).choose r + 1) → Fin ((r + s).choose r + 1) →
        Fin ((r + s).choose r + 1) → Bool := fun a b c => g (e a) (e b) (e c)
    have hhPacket : ∀ a b c d, a < b → b < c → c < d →
        (h a b c = h a b d ∧ h a b d = h a c d) ∨
        (h a b c = h a b d ∧ h a c d = h b c d) ∨
        (h a b d = h a c d ∧ h a c d = h b c d) := fun a b c d hab hbc hcd =>
      hgPacket (e a) (e b) (e c) (e d)
        (e.strictMono hab) (e.strictMono hbc) (e.strictMono hcd)
    rcases hCupCap r s h hhPacket with ⟨C, hCcard, hC⟩ | ⟨D, hDcard, hD⟩
    · left
      refine ⟨C.map e.toEmbedding, ?_, by simpa using hCcard, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem W (hWcard.trans heq.symm) i
      · intro a ha b hb c hc hab hbc
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
        exact hC a' ha' b' hb' c' hc'
          (e.strictMono.lt_iff_lt.mp hab) (e.strictMono.lt_iff_lt.mp hbc)
    · right
      refine ⟨D.map e.toEmbedding, ?_, by simpa using hDcard, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem W (hWcard.trans heq.symm) i
      · intro a ha b hb c hc hab hbc
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
        exact hD a' ha' b' hb' c' hc'
          (e.strictMono.lt_iff_lt.mp hab) (e.strictMono.lt_iff_lt.mp hbc)
  have hSat4cap : ∀ W ⊆ (Finset.univ : Finset (Fin 17)).erase 0, W.card = 11 →
      ∃ D ⊆ W, D.card = 4 ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → g a b c = false := by
    intro W hWsub hWcard
    rcases hSub11 3 2 (by decide) W hWcard with ⟨U, hUsub, hUcard, hU⟩ | hD
    · exact absurd ⟨U, hUsub.trans hWsub, hUcard, hU⟩ h5cup
    · exact hD
  have hSat4cup5cap : ∀ W ⊆ (Finset.univ : Finset (Fin 17)).erase 0, W.card = 11 →
      (∃ U ⊆ W, U.card = 4 ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a b c = true) ∨
      (∃ D ⊆ W, D.card = 5 ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → g a b c = false) := by
    intro W _ hWcard
    exact hSub11 2 3 (by decide) W hWcard
  obtain ⟨S, hScard, hSeven⟩ := hHex g hgPacket hgApex hgNine h5cup h6cap hSat4cap hSat4cup5cap
  exact hFinish S hScard hSeven

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R2
