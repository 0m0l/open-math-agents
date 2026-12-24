import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2.H2
-- Credit: @ordinarybob

/-!
# Seven hyperbola parameters and the high-fan case of Erdős 827

The normalized circumradius formula and the similarity back to the given curve
come from OMA.DenseTwoRed. Subgoal H1 replaces the former nine-parameter
selection with seven. This reduces the hyperbola threshold from 33 to 25 and
the fan incidence coefficient from 28 to 20. Subgoal H2 is the resulting
count of fan four-cycles in a 37-point counterexample.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2_H2_R1
open Finset EuclideanGeometry Erdos827 OMA.DenseMany OMA.DenseTwoRed
open scoped Classical

/-- Select five of seven increasing parameters whose ten triangle scores are distinct. -/
def H1 : Prop := ∀ (v : Fin 7 → ℝ), StrictMono v → 1 ≤ v 0 →
  ∃ J : Fin 5 → Fin 7, StrictMono J ∧
    let w (i : Fin 5) := v (J i)
    let score (a b c : Fin 5) := (w a * w b + 1) * (w b * w c + 1) * (w c * w a + 1) /
      (w a * w b * w c)
    ∀ i j k u s t : Fin 5, i < j → j < k → u < s → s < t → score i j k = score u s t →
      i = u ∧ j = s ∧ k = t

/-- Under the deficit and pair constraints, rule out a second centre's worth of fan four-cycles
when the hyperbola and incidence bounds from the seven-parameter selection apply. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let Def := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let S := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let P := ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
    OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card
  Def ≤ 12700 →
  32427540 + 2252 * Def ≤ 112 * S →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 24) →
  (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card) ≤ 20 * P →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  (¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) → P ≤ 153

lemma xy_one_rainbow_twenty_five (seven : H1) (S : Finset ℝ²) (hcard : 25 ≤ S.card)
    (hxy : ∀ p ∈ S, p 0 * p 1 = 1) :
    ∃ Y ⊆ S, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let U := S.image (fun p : ℝ² => p 0 ^ 2)
  have hfib (u : ℝ) : (S.filter fun p => p 0 ^ 2 = u).card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hlt
    obtain ⟨haS, ha2⟩ := mem_filter.mp ha
    obtain ⟨hbS, hb2⟩ := mem_filter.mp hb
    obtain ⟨hcS, hc2⟩ := mem_filter.mp hc
    have hxy_eq {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (h0 : p 0 = q 0) : p = q := by
      have h1 : p 1 = q 1 := by
        rw [eq_inv_of_mul_eq_one_right (hxy p hp), eq_inv_of_mul_eq_one_right (hxy q hq), h0]
      exact ext2 h0 h1
    have hsq1 : a 0 = b 0 ∨ a 0 = -b 0 := sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hb2.symm)
    have hsq2 : a 0 = c 0 ∨ a 0 = -c 0 := sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hc2.symm)
    rcases hsq1 with h1 | h1
    · exact hab (hxy_eq haS hbS h1)
    · rcases hsq2 with h2 | h2
      · exact hac (hxy_eq haS hcS h2)
      · exact hbc (hxy_eq hbS hcS (by linarith))
  have hUcard : 13 ≤ U.card := by
    have hsum := card_eq_sum_card_fiberwise (f := fun p : ℝ² => p 0 ^ 2) (s := S) (t := U)
      (fun p hp => mem_image_of_mem _ hp)
    have hle : ∑ u ∈ U, (S.filter fun p => p 0 ^ 2 = u).card ≤ ∑ _u ∈ U, 2 :=
      sum_le_sum fun u _ => hfib u
    rw [sum_const, smul_eq_mul] at hle
    omega
  have hUpos : ∀ u ∈ U, 0 < u := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hp0 : p 0 ≠ 0 := fun h => by have := hxy p hp; rw [h, zero_mul] at this; norm_num at this
    exact sq_pos_of_ne_zero hp0
  let Uge := U.filter (fun u => 1 ≤ u)
  let Ule := U.filter (fun u => u ≤ 1)
  have hcov : U ⊆ Uge ∪ Ule := fun u hu => by
    rw [mem_union, mem_filter, mem_filter]
    rcases le_total 1 u with h | h
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  have hge_or_le : 7 ≤ Uge.card ∨ 7 ≤ Ule.card := by
    have := (card_le_card hcov).trans (card_union_le Uge Ule)
    omega
  have hbuild : ∃ (V : Finset ℝ) (inv : Bool) (pick : ℝ → ℝ²),
      7 ≤ V.card ∧ (∀ v ∈ V, 1 ≤ v) ∧ (∀ v ∈ V, pick v ∈ S) ∧
      ∀ v ∈ V, if inv then (pick v 0 ^ 2)⁻¹ = v else pick v 0 ^ 2 = v := by
    rcases hge_or_le with hge | hle
    · have hex : ∀ v ∈ Uge, ∃ p ∈ S, p 0 ^ 2 = v := fun v hv =>
        mem_image.mp (mem_filter.mp hv).1
      choose! pick hpickS hpickEq using hex
      exact ⟨Uge, false, pick, hge, fun v hv => (mem_filter.mp hv).2, hpickS, fun v hv => hpickEq v hv⟩
    · let V := Ule.image (·⁻¹)
      have hVcard : V.card = Ule.card := card_image_of_injOn fun a _ b _ h => inv_injective h
      have hex : ∀ v ∈ V, ∃ p ∈ S, (p 0 ^ 2)⁻¹ = v := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        obtain ⟨p, hpS, hpu⟩ := mem_image.mp (mem_filter.mp hu).1
        exact ⟨p, hpS, by rw [hpu]⟩
      choose! pick hpickS hpickEq using hex
      refine ⟨V, true, pick, by omega, ?_, hpickS, fun v hv => hpickEq v hv⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact (one_le_inv₀ (hUpos u (mem_filter.mp hu).1)).mpr (mem_filter.mp hu).2
  obtain ⟨V, inv, pick, hVcard, hV1, hpickS, hpickEq⟩ := hbuild
  let L := V.sort (· ≤ ·)
  have hLlen : 7 ≤ L.length := by rw [length_sort]; exact hVcard
  have hLnodup : L.Nodup := sort_nodup V (· ≤ ·)
  have hLsorted : L.Pairwise (· ≤ ·) := pairwise_sort V (· ≤ ·)
  let v : Fin 7 → ℝ := fun i => L[i.val]'(by omega)
  have hv_mem (i : Fin 7) : v i ∈ V := (mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hv_mono : StrictMono v := by
    intro i j hij
    have hle := List.pairwise_iff_getElem.mp hLsorted i.val j.val (by omega) (by omega) hij
    have hne : L[i.val]'(by omega) ≠ L[j.val]'(by omega) := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnodup).mp heq
      exact ne_of_lt hij (Fin.ext this)
    exact lt_of_le_of_ne hle hne
  obtain ⟨J, hJ, separated⟩ := seven v hv_mono (hV1 _ (hv_mem 0))
  let w (i : Fin 5) : ℝ := v (J i)
  have hw_mem (i : Fin 5) : w i ∈ V := hv_mem _
  have hw_mono : StrictMono w := hv_mono.comp hJ
  have hk := separated
  let pts : Fin 5 → ℝ² := fun i => pick (w i)
  have hpts_inj : Function.Injective pts := by
    intro i j heq
    have hwi := hpickEq (w i) (hw_mem i)
    have hwj := hpickEq (w j) (hw_mem j)
    have hweq : w i = w j := by
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwi hwj
      · rw [← hwi, ← hwj, show pick (w i) = pick (w j) from heq]
      · rw [← hwi, ← hwj, show pick (w i) = pick (w j) from heq]
    exact hw_mono.injective hweq
  let Y := (univ : Finset (Fin 5)).image pts
  have hYsub : Y ⊆ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hpickS (w i) (hw_mem i)
  have hYcard : Y.card = 5 := by
    rw [card_image_of_injective _ hpts_inj, card_fin]
  have hrad : ∀ i j l : Fin 5, i < j → j < l →
      OnCircleOfRadius {pts i, pts j, pts l}
        (Real.sqrt ((w i * w j + 1) * (w j * w l + 1) * (w l * w i + 1) / (4 * w i * w j * w l))) := by
    intro i j l hij hjl
    have h1 := onCircle_xy_one (hxy _ (hpickS _ (hw_mem i)))
      (hxy _ (hpickS _ (hw_mem j))) (hxy _ (hpickS _ (hw_mem l)))
    have hei := hpickEq (w i) (hw_mem i)
    have hej := hpickEq (w j) (hw_mem j)
    have hel := hpickEq (w l) (hw_mem l)
    have hwi0 : w i ≠ 0 := by linarith [hV1 (w i) (hw_mem i)]
    have hwj0 : w j ≠ 0 := by linarith [hV1 (w j) (hw_mem j)]
    have hwl0 : w l ≠ 0 := by linarith [hV1 (w l) (hw_mem l)]
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] at hei hej hel
    · simpa only [pts, hei, hej, hel] using h1
    · have hpi : pts i 0 ^ 2 = (w i)⁻¹ := inv_eq_iff_eq_inv.mp hei
      have hpj : pts j 0 ^ 2 = (w j)⁻¹ := inv_eq_iff_eq_inv.mp hej
      have hpl : pts l 0 ^ 2 = (w l)⁻¹ := inv_eq_iff_eq_inv.mp hel
      have heq_arg :
          ((pts i 0 ^ 2 * pts j 0 ^ 2 + 1) * (pts j 0 ^ 2 * pts l 0 ^ 2 + 1) *
            (pts l 0 ^ 2 * pts i 0 ^ 2 + 1)) / (4 * pts i 0 ^ 2 * pts j 0 ^ 2 * pts l 0 ^ 2) =
          (w i * w j + 1) * (w j * w l + 1) * (w l * w i + 1) / (4 * w i * w j * w l) := by
        rw [hpi, hpj, hpl]
        field_simp
        ring
      have h1' : OnCircleOfRadius {pts i, pts j, pts l}
          (Real.sqrt (((pts i 0 ^ 2 * pts j 0 ^ 2 + 1) * (pts j 0 ^ 2 * pts l 0 ^ 2 + 1) *
            (pts l 0 ^ 2 * pts i 0 ^ 2 + 1)) / (4 * pts i 0 ^ 2 * pts j 0 ^ 2 * pts l 0 ^ 2))) := h1
      rwa [heq_arg] at h1'
  have rad_uniq : ∀ {T : Finset ℝ²}, T.card = 3 → ∀ {r s : ℝ},
      OnCircleOfRadius T r → OnCircleOfRadius T s → r = s := by
    intro T hT r s hr hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
    obtain ⟨o1, ho1⟩ := hr
    obtain ⟨o2, ho2⟩ := hs
    by_cases he : o1 = o2
    · exact (ho1 a (by simp)).symm.trans (he ▸ ho2 a (by simp))
    · exfalso
      have h2 := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) he hab
        (ho1 a (by simp)) (ho1 b (by simp)) (ho1 c (by simp))
        (ho2 a (by simp)) (ho2 b (by simp)) (ho2 c (by simp))
      rcases h2 with h | h
      · exact hac h.symm
      · exact hbc h.symm
  refine ⟨Y, hYsub, hYcard, ?_⟩
  intro T hTY U hUY hT3 hU3 hTU r hTr hUr
  have extract (A : Finset ℝ²) (hAY : A ⊆ Y) (hA3 : A.card = 3) :
      ∃ i j l : Fin 5, i < j ∧ j < l ∧ A = {pts i, pts j, pts l} := by
    let I := (univ : Finset (Fin 5)).filter fun i => pts i ∈ A
    have hIimg : I.image pts = A := by
      ext p; simp only [mem_image, mem_filter, mem_univ, true_and, I]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hAY hp)
        exact ⟨i, hp, rfl⟩
    have hIcard : I.card = 3 := by
      rw [← card_image_of_injective I hpts_inj, hIimg, hA3]
    let LI := I.sort (· ≤ ·)
    have hLIlen : LI.length = 3 := by rw [length_sort, hIcard]
    have hLInodup : LI.Nodup := sort_nodup I (· ≤ ·)
    have hLIsorted : LI.Pairwise (· ≤ ·) := pairwise_sort I (· ≤ ·)
    let i := LI[0]'(by omega)
    let j := LI[1]'(by omega)
    let l := LI[2]'(by omega)
    have hij : i < j := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLIsorted 0 1 (by omega) (by omega) (by omega))
      (fun h => by have := (List.Nodup.getElem_inj_iff hLInodup).mp h; omega)
    have hjl : j < l := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLIsorted 1 2 (by omega) (by omega) (by omega))
      (fun h => by have := (List.Nodup.getElem_inj_iff hLInodup).mp h; omega)
    refine ⟨i, j, l, hij, hjl, ?_⟩
    have hIeq : I = {i, j, l} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        have hxL : x ∈ LI := (mem_sort (r := (· ≤ ·))).mpr hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxL
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [i, j, l]
      · rw [hIcard, card_insert_of_notMem (by simp [ne_of_lt hij, ne_of_lt (hij.trans hjl)]),
          card_pair (ne_of_lt hjl)]
    rw [← hIimg, hIeq, image_insert, image_insert, image_singleton]
  obtain ⟨i1, j1, l1, hij1, hjl1, rfl⟩ := extract T hTY hT3
  obtain ⟨i2, j2, l2, hij2, hjl2, rfl⟩ := extract U hUY hU3
  have hr1 := rad_uniq hT3 hTr (hrad i1 j1 l1 hij1 hjl1)
  have hr2 := rad_uniq hU3 hUr (hrad i2 j2 l2 hij2 hjl2)
  have hsqrt_eq :
      Real.sqrt ((w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1)) =
      Real.sqrt ((w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2)) :=
    hr1.symm.trans hr2
  have hpos1 : 0 ≤ (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1) := by
    have : 0 < w i1 := by linarith [hV1 (w i1) (hw_mem i1)]
    have : 0 < w j1 := by linarith [hV1 (w j1) (hw_mem j1)]
    have : 0 < w l1 := by linarith [hV1 (w l1) (hw_mem l1)]
    positivity
  have hpos2 : 0 ≤ (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2) := by
    have : 0 < w i2 := by linarith [hV1 (w i2) (hw_mem i2)]
    have : 0 < w j2 := by linarith [hV1 (w j2) (hw_mem j2)]
    have : 0 < w l2 := by linarith [hV1 (w l2) (hw_mem l2)]
    positivity
  have hdiv4 := (Real.sqrt_inj hpos1 hpos2).mp hsqrt_eq
  have hFeq :
      (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (w i1 * w j1 * w l1) =
      (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (w i2 * w j2 * w l2) := by
    have hmul := congrArg (4 * ·) hdiv4
    have h41 : 4 * ((w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (4 * w i1 * w j1 * w l1)) =
        (w i1 * w j1 + 1) * (w j1 * w l1 + 1) * (w l1 * w i1 + 1) / (w i1 * w j1 * w l1) := by
      have : w i1 ≠ 0 := by linarith [hV1 (w i1) (hw_mem i1)]
      have : w j1 ≠ 0 := by linarith [hV1 (w j1) (hw_mem j1)]
      have : w l1 ≠ 0 := by linarith [hV1 (w l1) (hw_mem l1)]
      field_simp
    have h42 : 4 * ((w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (4 * w i2 * w j2 * w l2)) =
        (w i2 * w j2 + 1) * (w j2 * w l2 + 1) * (w l2 * w i2 + 1) / (w i2 * w j2 * w l2) := by
      have : w i2 ≠ 0 := by linarith [hV1 (w i2) (hw_mem i2)]
      have : w j2 ≠ 0 := by linarith [hV1 (w j2) (hw_mem j2)]
      have : w l2 ≠ 0 := by linarith [hV1 (w l2) (hw_mem l2)]
      field_simp
    rw [← h41, ← h42, hmul]
  obtain ⟨rfl, rfl, rfl⟩ := hk i1 j1 l1 i2 j2 l2 hij1 hjl1 hij2 hjl2 hFeq
  exact hTU rfl

theorem rect_hyperbola_rainbow_twenty_five (seven : H1) (X : Finset ℝ²) (hgp : InGeneralPosition (X : Set ℝ²))
    (c : ℝ²) (α β γ : ℝ) (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hbig : 25 ≤ (X.filter fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
      2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let S := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hrho_pos : 0 < Real.sqrt (α ^ 2 + β ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 ≤ α ^ 2 + β ^ 2 := by positivity
    exact lt_of_le_of_ne this hab.symm
  let ρ := Real.sqrt (α ^ 2 + β ^ 2)
  have hrho0 : ρ ≠ 0 := ne_of_gt hrho_pos
  have hrho_sq : ρ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hbeta_le : |β| ≤ ρ := by
    have h1 : |β| ^ 2 ≤ ρ ^ 2 := by rw [sq_abs, hrho_sq]; nlinarith
    exact le_of_sq_le_sq h1 (le_of_lt hrho_pos)
  have h1p : 0 ≤ (1 + β / ρ) / 2 := by
    have : -1 ≤ β / ρ := by
      rw [le_div_iff₀ hrho_pos]; linarith [(abs_le.mp hbeta_le).1]
    linarith
  have h1m : 0 ≤ (1 - β / ρ) / 2 := by
    have : β / ρ ≤ 1 := by
      rw [div_le_iff₀ hrho_pos]; linarith [(abs_le.mp hbeta_le).2]
    linarith
  let c0 : ℝ := Real.sqrt ((1 + β / ρ) / 2)
  let s0 : ℝ := (if 0 ≤ α then 1 else -1) * Real.sqrt ((1 - β / ρ) / 2)
  have hc0s0 : c0 ^ 2 + s0 ^ 2 = 1 := by
    have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    dsimp only [c0, s0]
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
    ring
  have hc0m : c0 ^ 2 - s0 ^ 2 = β / ρ := by
    have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    dsimp only [c0, s0]
    rw [mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
    ring
  have h2cs : 2 * c0 * s0 = α / ρ := by
    have hsq : (2 * c0 * s0) ^ 2 = (α / ρ) ^ 2 := by
      have hsgn : (if 0 ≤ α then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      have hprod : (c0 * s0) ^ 2 = ((1 + β / ρ) / 2) * ((1 - β / ρ) / 2) := by
        dsimp only [c0, s0]
        rw [mul_pow, mul_pow, hsgn, one_mul, Real.sq_sqrt h1p, Real.sq_sqrt h1m]
      calc (2 * c0 * s0) ^ 2 = 4 * (c0 * s0) ^ 2 := by ring
        _ = 4 * (((1 + β / ρ) / 2) * ((1 - β / ρ) / 2)) := by rw [hprod]
        _ = 1 - (β / ρ) ^ 2 := by ring
        _ = (ρ ^ 2 - β ^ 2) / ρ ^ 2 := by field_simp
        _ = (α / ρ) ^ 2 := by field_simp; rw [hrho_sq]; ring
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hc0_nn : 0 ≤ c0 := Real.sqrt_nonneg _
    have hsqrt_nn : 0 ≤ Real.sqrt ((1 - β / ρ) / 2) := Real.sqrt_nonneg _
    by_cases ha : 0 ≤ α
    · have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; rw [if_pos ha, one_mul]; exact hsqrt_nn
      have h1 : 0 ≤ 2 * c0 * s0 := by positivity
      have h2 : 0 ≤ α / ρ := by positivity
      rcases hcases with h | h
      · exact h
      · linarith
    · push Not at ha
      have hs0_np : s0 ≤ 0 := by dsimp only [s0]; rw [if_neg (not_le.mpr ha)]; linarith
      have h1 : 2 * c0 * s0 ≤ 0 := by nlinarith
      have h2 : α / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (le_of_lt hrho_pos)
      rcases hcases with h | h
      · exact h
      · linarith
  have hrot_id (x : ℝ²) :
      2 * ρ * ((c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))) =
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) := by
    have hα : α = ρ * (2 * c0 * s0) := by rw [h2cs]; field_simp
    have hβ : β = ρ * (c0 ^ 2 - s0 ^ 2) := by rw [hc0m]; field_simp
    rw [hα, hβ]
    ring
  by_cases hγ : γ = 0
  · exfalso
    have hsub : S ⊆
        (X.filter fun x => c0 * x 0 + (-s0) * x 1 = c0 * c 0 - s0 * c 1) ∪
        (X.filter fun x => s0 * x 0 + c0 * x 1 = s0 * c 0 + c0 * c 1) := by
      intro x hx
      obtain ⟨hxX, hxEq⟩ := mem_filter.mp hx
      have hprod0 : (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
          (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) = 0 := by
        have h1 := hrot_id x
        rw [hxEq, hγ] at h1
        have h2ρ : 2 * ρ ≠ 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left h2ρ
      rw [mem_union, mem_filter, mem_filter]
      rcases mul_eq_zero.mp hprod0 with hu | hv
      · exact Or.inl ⟨hxX, by linarith⟩
      · exact Or.inr ⟨hxX, by linarith⟩
    have hL1 := line_card_le_two X hgp.1 c0 (-s0) (c0 * c 0 - s0 * c 1) (by nlinarith)
    have hL2 := line_card_le_two X hgp.1 s0 c0 (s0 * c 0 + c0 * c 1) (by nlinarith)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    change 25 ≤ S.card at hbig
    omega
  let lam : ℝ := Real.sqrt (2 * ρ / |γ|)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 2 * ρ / |γ| := Real.sq_sqrt (by positivity)
  let σ : ℝ := if 0 < γ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  let T : ℝ² → ℝ² := fun x =>
    !₂[lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)),
       σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))]
  have hT_dist (x y : ℝ²) : dist (T x) (T y) = lam * dist x y := by
    have hsq : dist (T x) (T y) ^ 2 = (lam * dist x y) ^ 2 := by
      rw [mul_pow, dist_sq, dist_sq]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) -
              lam * (c0 * (y 0 - c 0) - s0 * (y 1 - c 1))) ^ 2 +
             (σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) -
              σ * lam * (s0 * (y 0 - c 0) + c0 * (y 1 - c 1))) ^ 2 =
             lam ^ 2 * ((c0 ^ 2 + σ ^ 2 * s0 ^ 2) * (x 0 - y 0) ^ 2 +
                        (s0 ^ 2 + σ ^ 2 * c0 ^ 2) * (x 1 - y 1) ^ 2 +
                        2 * c0 * s0 * (σ ^ 2 - 1) * (x 0 - y 0) * (x 1 - y 1)) := by ring
      rw [this, hσ_sq]
      linear_combination (lam ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) * hc0s0
    have h1 := Real.sqrt_sq (dist_nonneg (x := T x) (y := T y))
    have h2 := Real.sqrt_sq (mul_nonneg (le_of_lt hlam_pos) (dist_nonneg (x := x) (y := y)))
    rw [← h1, ← h2, hsq]
  have hT_inj : Function.Injective T := fun x y h => by
    have h0 : dist (T x) (T y) = 0 := by rw [h, dist_self]
    rw [hT_dist] at h0
    exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hlam_pos))
  have hT_xy (x : ℝ²) (hx : x ∈ S) : T x 0 * T x 1 = 1 := by
    have hxEq := (mem_filter.mp hx).2
    have hrot := hrot_id x
    rw [hxEq] at hrot
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
        (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)) = γ / (2 * ρ) := by
      rw [eq_div_iff (by linarith : 2 * ρ ≠ 0)]
      linarith
    calc lam * (c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
          (σ * lam * (s0 * (x 0 - c 0) + c0 * (x 1 - c 1)))
        = σ * lam ^ 2 * ((c0 * (x 0 - c 0) - s0 * (x 1 - c 1)) *
            (s0 * (x 0 - c 0) + c0 * (x 1 - c 1))) := by ring
      _ = σ * (2 * ρ / |γ|) * (γ / (2 * ρ)) := by rw [hlam_sq, hprod]
      _ = σ * γ / |γ| := by
          have : |γ| ≠ 0 := abs_ne_zero.mpr hγ
          field_simp
      _ = 1 := by
          dsimp only [σ]
          split_ifs with hpos
          · rw [abs_of_pos hpos, one_mul, div_self (ne_of_gt hpos)]
          · have hneg : γ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hγ
            rw [abs_of_neg hneg]; field_simp
  let S' := S.image T
  have hS'card : 25 ≤ S'.card := by
    rw [card_image_of_injective S hT_inj]; exact hbig
  have hS'xy : ∀ p ∈ S', p 0 * p 1 = 1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact hT_xy x hx
  obtain ⟨Y', hY'sub, hY'card, hY'dist⟩ := xy_one_rainbow_twenty_five seven S' hS'card hS'xy
  let Y := S.filter fun x => T x ∈ Y'
  have hYimg : Y.image T = Y' := by
    ext p; simp only [mem_image, mem_filter, Y]
    constructor
    · rintro ⟨x, ⟨_, hxY'⟩, rfl⟩; exact hxY'
    · intro hp
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp (hY'sub hp)
      exact ⟨x, ⟨hxS, hp⟩, rfl⟩
  have hYsub : Y ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have hYcard : Y.card = 5 := by
    rw [← card_image_of_injective Y hT_inj, hYimg, hY'card]
  refine ⟨Y, hYsub, hYcard, ?_⟩
  intro A hAY B hBY hA3 hB3 hAB r hAr hBr
  apply hAB
  have hA'sub : A.image T ⊆ Y' := by rw [← hYimg]; exact image_subset_image hAY
  have hB'sub : B.image T ⊆ Y' := by rw [← hYimg]; exact image_subset_image hBY
  have hA'3 : (A.image T).card = 3 := by rw [card_image_of_injective A hT_inj, hA3]
  have hB'3 : (B.image T).card = 3 := by rw [card_image_of_injective B hT_inj, hB3]
  have push_circ {C : Finset ℝ²} (hCr : OnCircleOfRadius C r) :
      OnCircleOfRadius (C.image T) (lam * r) := by
    obtain ⟨o, ho⟩ := hCr
    refine ⟨T o, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    rw [hT_dist, ho x hx]
  have hEqImg : A.image T = B.image T := by
    by_contra hne
    exact hY'dist (A.image T) hA'sub (B.image T) hB'sub hA'3 hB'3 hne (lam * r)
      (push_circ hAr) (push_circ hBr)
  ext x
  constructor <;> intro hx
  · have : T x ∈ B.image T := hEqImg ▸ mem_image_of_mem T hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    exact hT_inj hyx ▸ hy
  · have : T x ∈ A.image T := hEqImg.symm ▸ mem_image_of_mem T hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp this
    exact hT_inj hyx ▸ hy

lemma fan_incidences_bounded (apexLimit : ℕ) (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (hhyp : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ (apexLimit + 4)) :
    ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card ≤
    apexLimit * ((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r)).card := by
  let isFan (a : ℝ²) (Q : Finset ℝ²) : Prop :=
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r
  let Pset := (X.powersetCard 4).filter fun Q => ∃ a ∈ X, a ∉ Q ∧ isFan a Q
  have hlhs : (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (isFan a)).card) =
      ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card := by
    have step' (a : ℝ²) (ha : a ∈ X) : (((X.erase a).powersetCard 4).filter (isFan a)).card =
        (Pset.filter fun Q => a ∉ Q ∧ isFan a Q).card := by
      congr 1; ext Q
      simp only [mem_filter, mem_powersetCard, Pset]
      constructor
      · rintro ⟨⟨hsub, h4⟩, hf⟩
        have haQ : a ∉ Q := fun h => notMem_erase a X (hsub h)
        have hQX : Q ⊆ X := hsub.trans (erase_subset a X)
        exact ⟨⟨⟨hQX, h4⟩, ⟨a, ha, haQ, hf⟩⟩, haQ, hf⟩
      · rintro ⟨⟨⟨hQX, h4⟩, _⟩, haQ, hf⟩
        exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun e => haQ (e ▸ hx), hQX hx⟩, h4⟩, hf⟩
    rw [sum_congr rfl step', exchange X Pset (fun a Q => a ∉ Q ∧ isFan a Q)]
  rw [hlhs]
  calc ∑ Q ∈ Pset, (X.filter fun a => a ∉ Q ∧ isFan a Q).card
      ≤ ∑ _Q ∈ Pset, apexLimit := sum_le_sum fun Q hQ => ?_
    _ = apexLimit * Pset.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨hQ4, a₀, ha₀X, ha₀Q, r₀, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hb₁ : b₁ ∈ X := hQX (hQe ▸ by simp)
  have hb₂ : b₂ ∈ X := hQX (hQe ▸ by simp)
  have hb₃ : b₃ ∈ X := hQX (hQe ▸ by simp)
  have hb₄ : b₄ ∈ X := hQX (hQe ▸ by simp)
  have ha01 : a₀ ≠ b₁ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha02 : a₀ ≠ b₂ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha03 : a₀ ≠ b₃ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha04 : a₀ ≠ b₄ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have hpara0 := (apex_geom gp.2 ha₀X hb₁ hb₂ hb₃ hb₄ ha01 ha02 ha03 ha04
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  let M : ℝ² := b₁ + b₂ + b₃ + b₄
  let c : ℝ² := (1 / 4 : ℝ) • M
  have hc0 : c 0 = M 0 / 4 := by simp [c]; ring
  have hc1 : c 1 = M 1 / 4 := by simp [c]; ring
  let sx (x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
  let sy (x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
  let α : ℝ := sy b₂ - sy b₁
  let β : ℝ := -(sx b₂ - sx b₁)
  let γ : ℝ := α * ((b₁ 0 - c 0) ^ 2 - (b₁ 1 - c 1) ^ 2) + 2 * β * (b₁ 0 - c 0) * (b₁ 1 - c 1)
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith only [h0]
    have hβ : β = 0 := by nlinarith only [h0]
    have hsx : sx b₁ = sx b₂ := by dsimp only [β] at hβ; linarith only [hβ]
    have hsy : sy b₁ = sy b₂ := by dsimp only [α] at hα; linarith only [hα]
    rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact d12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
    · have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
      have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
      simp only [PiLp.add_apply] at hp0 hp1
      have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
      have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
      exact d23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
  let H := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hH_iff (x : ℝ²) :
      (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ) ↔
      ((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x) = 0) := by
    have heq : 16 * (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) - γ) =
        -((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x)) := by
      dsimp only [α, β, γ, sx, sy]
      rw [hc0, hc1]; ring
    constructor <;> intro h <;> linarith only [heq, h]
  have hsq13 : sx b₃ = sx b₁ ∧ sy b₃ = sy b₁ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₃ 0 - M 0 = -(4 * b₁ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₃ 1 - M 1 = -(4 * b₁ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hsq24 : sx b₄ = sx b₂ ∧ sy b₄ = sy b₂ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₄ 0 - M 0 = -(4 * b₂ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₄ 1 - M 1 = -(4 * b₂ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hQH : Q ⊆ H := by
    intro x hx
    refine mem_filter.mpr ⟨hQX hx, (hH_iff x).mpr ?_⟩
    rw [hQe] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · ring
    · ring
    · rw [hsq13.1, hsq13.2]; ring
    · rw [hsq24.1, hsq24.2]; ring
  have hAH : (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := by
    intro a ha
    obtain ⟨haX, haQ, r, c₁, c₂, c₃, c₄, hQce, k12, k23, k34, k41⟩ := mem_filter.mp ha
    obtain ⟨e12, e13, e14, e23, e24, e34⟩ := distinct4 (hQce ▸ hQc)
    have hc1' : c₁ ∈ X := hQX (hQce ▸ by simp)
    have hc2' : c₂ ∈ X := hQX (hQce ▸ by simp)
    have hc3' : c₃ ∈ X := hQX (hQce ▸ by simp)
    have hc4' : c₄ ∈ X := hQX (hQce ▸ by simp)
    have ac1 : a ≠ c₁ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac2 : a ≠ c₂ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac3 : a ≠ c₃ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac4 : a ≠ c₄ := fun e => haQ (hQce ▸ e ▸ by simp)
    have hgeom := apex_geom gp.2 haX hc1' hc2' hc3' hc4' ac1 ac2 ac3 ac4
      ⟨e12, e13, e14, e23, e24, e34⟩ k12 k23 k34 k41
    have hMeq : c₁ + c₂ + c₃ + c₄ = M := by
      have hsumQ (x₁ x₂ x₃ x₄ : ℝ²) (h : Q = {x₁, x₂, x₃, x₄})
          (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄) :
          ∑ x ∈ Q, x = x₁ + x₂ + x₃ + x₄ := by
        rw [h, sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
          sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
          sum_pair hd.2.2.2.2.2]; abel
      rw [← hsumQ c₁ c₂ c₃ c₄ hQce ⟨e12, e13, e14, e23, e24, e34⟩,
        hsumQ b₁ b₂ b₃ b₄ hQe ⟨d12, d13, d14, d23, d24, d34⟩]
    have hcol_c : (sx c₁ - sx a) * (sy c₂ - sy a) - (sy c₁ - sy a) * (sx c₂ - sx a) = 0 := by
      dsimp only [sx, sy]; rw [← hMeq]; exact hgeom.2
    have hsq_mem (x : ℝ²) (hx : x ∈ Q) :
        (sx x = sx b₁ ∧ sy x = sy b₁) ∨ (sx x = sx b₂ ∧ sy x = sy b₂) := by
      rw [hQe] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hsq13
      · exact Or.inr hsq24
    have hne_sq : ¬ (sx c₁ = sx c₂ ∧ sy c₁ = sy c₂) := by
      rintro ⟨hsx, hsy⟩
      rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact e12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
      · have hp0 := congrArg (fun z : ℝ² => z 0) hgeom.1
        have hp1 := congrArg (fun z : ℝ² => z 1) hgeom.1
        simp only [PiLp.add_apply] at hp0 hp1
        have hM0 : M 0 = c₁ 0 + c₂ 0 + c₃ 0 + c₄ 0 := by rw [← hMeq]; simp only [PiLp.add_apply]
        have hM1 : M 1 = c₁ 1 + c₂ 1 + c₃ 1 + c₄ 1 := by rw [← hMeq]; simp only [PiLp.add_apply]
        exact e23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
    refine mem_filter.mpr ⟨haX, (hH_iff a).mpr ?_⟩
    rcases hsq_mem c₁ (hQce ▸ by simp) with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
      rcases hsq_mem c₂ (hQce ▸ by simp) with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
    · rw [h1x, h1y, h2x, h2y] at hcol_c; exact hcol_c
    · rw [h1x, h1y, h2x, h2y] at hcol_c; linarith only [hcol_c]
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
  have hdisj : Disjoint Q (X.filter fun a => a ∉ Q ∧ isFan a Q) := by
    rw [disjoint_left]
    intro x hxQ hxF
    exact (mem_filter.mp hxF).2.1 hxQ
  have hunion : Q ∪ (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := union_subset hQH hAH
  have hcard_le := card_le_card hunion
  rw [card_union_of_disjoint hdisj, hQc] at hcard_le
  have hBound := hhyp c α β γ hab
  change H.card ≤ (apexLimit + 4) at hBound
  omega

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2.H2 := by
  intro seven low X size gp Def S P defBound pairBound many _ hull two
  by_contra no
  have cap : ∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
      (X.filter fun x => α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
          2 * β * (x 0 - c 0) * (x 1 - c 1) = γ).card ≤ 24 := by
    intro c α β γ nonzero
    by_contra! manyOnCurve
    exact no (rect_hyperbola_rainbow_twenty_five seven X gp c α β γ nonzero (by omega))
  have few := low X size gp defBound pairBound cap (fan_incidences_bounded 20 X gp cap) hull two no
  omega

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2_H2_R1
