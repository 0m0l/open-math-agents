import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3

/-! Shared-vertex bound `37 * (35/2) * 630 = 407925` for `Erdos827` (`n_5 ≤ 37`). -/

open Erdos827 EuclideanGeometry Finset
open scoped Classical

private lemma rad_eq {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr
  obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
      (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact False.elim ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h]))

private lemma no_three {X E : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    (hEX : E ⊆ X) (hE : E.card = 2) {x y z : ℝ²}
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have ne_c {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r) (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw; simp only [mem_coe, mem_insert] at hw
      rcases hw with rfl | rfl | hw; exacts [huX, hvX, hEX hw]
    · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]),
        card_insert_of_notMem hv, hE]
    · exact ⟨c, r, fun w hw => by
        simp only [mem_coe, mem_insert] at hw
        rcases hw with rfl | hw
        · exact huc _ (mem_insert_self ..)
        · exact hvc w (mem_insert.mpr hw)⟩
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun h => ne_c hxX hyX hx hy hxy hc (h ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hE
  obtain h | h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact ne_c hxX hzX hx hz hxz hc (h ▸ he)
  · exact ne_c hyX hzX hy hz hyz hd (h ▸ he)

private lemma exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact mem_sphere.mp (hcs hp')

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.H1 := by
  intro X hX hGP
  obtain ⟨hNT, hNF⟩ := hGP
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := fun T hT h3 => by
    have h := exists_radius hNT hT h3
    simpa [c, dif_pos h] using h.choose_spec
  have hc_eq : ∀ T ⊆ X, T.card = 3 → ∀ {r}, OnCircleOfRadius T r → c T = r :=
    fun T hT h3 {r} hr => rad_eq h3 (hc T hT h3) hr
  let goodPairs (a : ℝ²) : Finset (Finset (Finset ℝ²)) :=
    (((X.erase a).powersetCard 2).powersetCard 2).filter
      (fun P => ∃ r : ℝ, ∀ B ∈ P, OnCircleOfRadius (insert a B) r)
  have hgood_le : ∀ a ∈ X, (goodPairs a).card ≤ 11025 := fun a haX => by
    let E := (X.erase a).powersetCard 2
    have hEa : (X.erase a).card = 36 := by rw [card_erase_of_mem haX, hX]
    have hEcard : E.card = 630 := by rw [card_powersetCard, hEa]; decide
    let fiber (r : ℝ) := E.filter (fun B => c (insert a B) = r)
    let R := E.image (fun B => c (insert a B))
    have hfiber_le : ∀ r : ℝ, (fiber r).card ≤ 36 := fun r => by
      let F := fiber r
      have h2F : 2 * F.card = ∑ b ∈ X.erase a, (F.filter (fun B => b ∈ B)).card := by
        calc 2 * F.card = ∑ _B ∈ F, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = ∑ B ∈ F, ∑ b ∈ X.erase a, (if b ∈ B then 1 else 0) := by
            refine sum_congr rfl fun B hB => ?_
            obtain ⟨hBX, hB2⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
            rw [sum_boole, Nat.cast_id]
            have heq : (X.erase a).filter (fun b => b ∈ B) = B := by
              ext b; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hb => hBX hb
            rw [heq, hB2]
          _ = ∑ b ∈ X.erase a, ∑ B ∈ F, (if b ∈ B then 1 else 0) := sum_comm
          _ = ∑ b ∈ X.erase a, (F.filter (fun B => b ∈ B)).card := by
            refine sum_congr rfl fun b _ => ?_; rw [sum_boole, Nat.cast_id]
      have hdeg : ∀ b ∈ X.erase a, (F.filter (fun B => b ∈ B)).card ≤ 2 := fun b hbXa => by
        have hbX : b ∈ X := erase_subset a X hbXa
        have hba : b ≠ a := (mem_erase.mp hbXa).1
        let S := (X \ {a, b}).filter (fun z => OnCircleOfRadius (insert z {a, b}) r)
        have hS_le : S.card ≤ 2 := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
          rw [mem_filter, mem_sdiff] at hx hy hz
          exact no_three hNF (insert_subset haX (singleton_subset_iff.mpr hbX)) (card_pair hba.symm)
            hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2 hxy hxz hyz hx.2 hy.2 hz.2
        have hsub : F.filter (fun B => b ∈ B) ⊆ S.image (fun z => {b, z}) := by
          intro B hB
          obtain ⟨hBF, hbB⟩ := mem_filter.mp hB
          obtain ⟨hBE, hcr⟩ := mem_filter.mp hBF
          obtain ⟨hBX, hB2⟩ := mem_powersetCard.mp hBE
          have hBa : a ∉ B := fun h => notMem_erase a X (hBX h)
          have hB_er : (B.erase b).card = 1 := by rw [card_erase_of_mem hbB, hB2]
          obtain ⟨z, hz⟩ := card_eq_one.mp hB_er
          have hzB : z ∈ B := erase_subset b B (hz.symm ▸ mem_singleton_self z)
          have hzb : z ≠ b := (mem_erase.mp (hz.symm ▸ mem_singleton_self z)).1
          have hzX : z ∈ X := erase_subset a X (hBX hzB)
          have hza : z ≠ a := (mem_erase.mp (hBX hzB)).1
          have hB_eq : {b, z} = B := by rw [← hz, insert_erase hbB]
          have h_ins_eq : insert z {a, b} = insert a B := by
            rw [← hB_eq]; ext w; simp only [mem_insert, mem_singleton]; tauto
          have hon : OnCircleOfRadius (insert z {a, b}) r := by
            rw [h_ins_eq, ← hcr]
            exact hc (insert a B) (insert_subset haX (hBX.trans (erase_subset ..)))
              (by rw [card_insert_of_notMem hBa, hB2])
          exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzX, by simp [hza, hzb]⟩, hon⟩, hB_eq⟩
        exact (card_le_card hsub).trans (card_image_le.trans hS_le)
      have hle72 : 2 * F.card ≤ 72 := by
        rw [h2F]
        calc ∑ b ∈ X.erase a, (F.filter (fun B => b ∈ B)).card
            ≤ ∑ _b ∈ X.erase a, 2 := sum_le_sum hdeg
          _ = 72 := by rw [sum_const, smul_eq_mul, hEa]
      change 2 * (fiber r).card ≤ 72 at hle72
      omega
    have hcov : goodPairs a ⊆ R.biUnion (fun r => (fiber r).powersetCard 2) := by
      intro P hP
      obtain ⟨hPE, r, hr⟩ := mem_filter.mp hP
      obtain ⟨hPs, hP2⟩ := mem_powersetCard.mp hPE
      obtain ⟨B0, hB0⟩ := card_pos.mp (by omega : 0 < P.card)
      have hB0E : B0 ∈ E := hPs hB0
      obtain ⟨hB0X, hB02⟩ := mem_powersetCard.mp hB0E
      have hB0a : a ∉ B0 := fun h => notMem_erase a X (hB0X h)
      have hr_eq : c (insert a B0) = r :=
        hc_eq _ (insert_subset haX (hB0X.trans (erase_subset ..)))
          (by rw [card_insert_of_notMem hB0a, hB02]) (hr B0 hB0)
      refine mem_biUnion.mpr ⟨c (insert a B0), mem_image_of_mem _ hB0E, mem_powersetCard.mpr ⟨?_, hP2⟩⟩
      intro B hBP
      have hBE : B ∈ E := hPs hBP
      obtain ⟨hBX, hB2⟩ := mem_powersetCard.mp hBE
      have hBa : a ∉ B := fun h => notMem_erase a X (hBX h)
      have hB_eq : c (insert a B) = c (insert a B0) := by
        rw [hr_eq]
        exact hc_eq _ (insert_subset haX (hBX.trans (erase_subset ..)))
          (by rw [card_insert_of_notMem hBa, hB2]) (hr B hBP)
      exact mem_filter.mpr ⟨hBE, hB_eq⟩
    have hsum_fib : ∑ r ∈ R, (fiber r).card = E.card :=
      (card_eq_sum_card_fiberwise (f := fun B => c (insert a B)) (s := E) (t := R)
        (fun B hB => mem_image_of_mem _ hB)).symm
    have hchoose_le : ∀ m : ℕ, m ≤ 36 → 2 * Nat.choose m 2 ≤ 35 * m := fun m hm => by
      rw [Nat.choose_two_right]
      have h1 : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := Nat.mul_div_le _ 2
      have h2 : m * (m - 1) ≤ m * 35 := Nat.mul_le_mul_left m (by omega)
      omega
    have h2g : 2 * (goodPairs a).card ≤ 22050 := by
      calc 2 * (goodPairs a).card
          ≤ 2 * (R.biUnion (fun r => (fiber r).powersetCard 2)).card :=
            Nat.mul_le_mul_left 2 (card_le_card hcov)
        _ ≤ 2 * ∑ r ∈ R, ((fiber r).powersetCard 2).card :=
            Nat.mul_le_mul_left 2 card_biUnion_le
        _ = ∑ r ∈ R, 2 * Nat.choose (fiber r).card 2 := by
            rw [mul_sum]; refine sum_congr rfl fun r _ => by rw [card_powersetCard]
        _ ≤ ∑ r ∈ R, 35 * (fiber r).card := sum_le_sum fun r _ => hchoose_le _ (hfiber_le r)
        _ = 35 * ∑ r ∈ R, (fiber r).card := by rw [← mul_sum]
        _ = 22050 := by rw [hsum_fib, hEcard]
    omega
  let cover : Finset (Finset ℝ²) :=
    X.biUnion (fun a => (goodPairs a).image (fun P => insert a (P.biUnion id)))
  have hsub_cov : (X.powersetCard 5).filter (fun Y =>
      ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 1 ∧ ∃ r : ℝ,
          OnCircleOfRadius T r ∧ OnCircleOfRadius T' r) ⊆ cover := by
    intro Y hY
    obtain ⟨hY5X, T, hTY, T', hT'Y, hne, hinter, r, hrT, hrT'⟩ := mem_filter.mp hY
    obtain ⟨hYX, hY5⟩ := mem_powersetCard.mp hY5X
    obtain ⟨hTYs, hT3⟩ := mem_powersetCard.mp hTY
    obtain ⟨hT'Ys, hT'3⟩ := mem_powersetCard.mp hT'Y
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hinter
    obtain ⟨haT, haT'⟩ := mem_inter.mp (ha_eq.symm ▸ mem_singleton_self a)
    have haX : a ∈ X := hYX (hTYs haT)
    let B1 := T.erase a
    let B2 := T'.erase a
    have hB1X : B1 ⊆ X.erase a := erase_subset_erase a (hTYs.trans hYX)
    have hB2X : B2 ⊆ X.erase a := erase_subset_erase a (hT'Ys.trans hYX)
    have hB1c : B1.card = 2 := by rw [card_erase_of_mem haT, hT3]
    have hB2c : B2.card = 2 := by rw [card_erase_of_mem haT', hT'3]
    have hB12 : B1 ≠ B2 := fun h => hne (by
      rw [← insert_erase haT, ← insert_erase haT']
      exact congrArg (insert a) h)
    have hB1E : B1 ∈ (X.erase a).powersetCard 2 := mem_powersetCard.mpr ⟨hB1X, hB1c⟩
    have hB2E : B2 ∈ (X.erase a).powersetCard 2 := mem_powersetCard.mpr ⟨hB2X, hB2c⟩
    let P : Finset (Finset ℝ²) := {B1, B2}
    have hP_good : P ∈ goodPairs a := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hB1E (singleton_subset_iff.mpr hB2E),
        card_pair hB12⟩, r, fun B hB => ?_⟩
      simp only [P, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · rwa [insert_erase haT]
      · rwa [insert_erase haT']
    have hY_eq : insert a (P.biUnion id) = Y := by
      have hP_bi : P.biUnion id = B1 ∪ B2 := by ext x; simp [P]
      have hTT' : insert a (B1 ∪ B2) = T ∪ T' := by
        rw [← insert_erase haT, ← insert_erase haT']
        ext x; simp only [mem_insert, mem_union]; tauto
      have hcard_u : (T ∪ T').card = 5 := by
        have := card_union_add_card_inter T T'
        omega
      rw [hP_bi, hTT']
      exact eq_of_subset_of_card_le (union_subset hTYs hT'Ys) (by omega)
    exact mem_biUnion.mpr ⟨a, haX, mem_image.mpr ⟨P, hP_good, hY_eq⟩⟩
  calc ((X.powersetCard 5).filter (fun Y =>
        ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
          T ≠ T' ∧ (T ∩ T').card = 1 ∧ ∃ r : ℝ,
            OnCircleOfRadius T r ∧ OnCircleOfRadius T' r)).card
      ≤ cover.card := card_le_card hsub_cov
    _ ≤ ∑ a ∈ X, ((goodPairs a).image (fun P => insert a (P.biUnion id))).card := card_biUnion_le
    _ ≤ ∑ a ∈ X, (goodPairs a).card := sum_le_sum fun _ _ => card_image_le
    _ ≤ ∑ _a ∈ X, 11025 := sum_le_sum hgood_le
    _ = 407925 := by rw [sum_const, smul_eq_mul, hX]
