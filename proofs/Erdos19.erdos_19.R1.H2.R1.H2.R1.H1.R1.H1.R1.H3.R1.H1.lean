import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max


namespace E19Half

open Finset

noncomputable def neighbors {α : Type*} [DecidableEq α]
    (T : Finset α) (r : α → α → Prop) (S : Finset α) : Finset α := by
  classical
  exact T.filter fun b => ∃ a ∈ S, r a b

lemma decompose {α : Type*} [DecidableEq α] (T W : Finset α)
    (r : α → α → Prop) (sym : ∀ a b, r a b → r b a)
    (wsub : W ⊆ T) (wind : ∀ a ∈ W, ∀ b ∈ W, ¬ r a b) :
    ∃ S U : Finset α, S ⊆ T ∧ U ⊆ T ∧ Disjoint S U ∧
      (∀ a ∈ S, ∀ b ∈ S ∪ U, ¬ r a b) ∧
      (∃ e : U ≃ U, ∀ a : U, r a.val (e a).val) ∧
      T.card + W.card ≤ 2 * S.card + U.card + (neighbors T r W).card := by
  classical
  let N := neighbors T r
  let ind (S : Finset α) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ r a b
  let C := T.powerset.filter ind
  have hC : C.Nonempty := ⟨∅, by simp [C, ind]⟩
  obtain ⟨S, hSC, hmax⟩ := C.exists_max_image (fun S => (S.card : ℤ) - (N S).card) hC
  have hS : S ⊆ T := mem_powerset.mp (mem_filter.mp hSC).1
  have hind : ind S := (mem_filter.mp hSC).2
  have hopt (A : Finset α) (hA : A ⊆ T) (hAi : ind A) :
      (A.card : ℤ) - (N A).card ≤ (S.card : ℤ) - (N S).card :=
    hmax A (mem_filter.mpr ⟨mem_powerset.mpr hA, hAi⟩)
  let U := T \ (S ∪ N S)
  have hU : U ⊆ T := sdiff_subset
  have uS {a} (ha : a ∈ U) : a ∉ S := by
    exact fun h => (mem_sdiff.mp ha).2 (mem_union_left _ h)
  have uN {a} (ha : a ∈ U) : a ∉ N S := by
    exact fun h => (mem_sdiff.mp ha).2 (mem_union_right _ h)
  have noSU {a b} (ha : a ∈ S) (hb : b ∈ U) : ¬ r a b := by
    intro hab
    exact uN hb (mem_filter.mpr ⟨hU hb, a, ha, hab⟩)
  have hSU : Disjoint S U := disjoint_left.mpr fun a ha hu => uS hu ha
  have hSN : Disjoint S (N S) := by
    apply disjoint_left.mpr
    intro a ha hn
    obtain ⟨_, b, hb, hba⟩ := mem_filter.mp hn
    exact hind b hb a ha hba
  have hNS : N S ⊆ T := filter_subset _ _
  have hpartition : S.card + (N S).card + U.card = T.card := by
    have hc := card_sdiff_add_card_eq_card (show S ∪ N S ⊆ T from union_subset hS hNS)
    rw [card_union_of_disjoint hSN] at hc
    change U.card + (S.card + (N S).card) = T.card at hc
    omega
  have hall (X : Finset α) (hX : X ⊆ U) : X.card ≤ (neighbors U r X).card := by
    by_contra hbad
    let NX := neighbors U r X
    let Y := X \ NX
    let NY := neighbors U r Y
    have hYX : Y ⊆ X := sdiff_subset
    have hYU : Y ⊆ U := hYX.trans hX
    have hNYsub : NY ⊆ NX \ X := by
      intro b hb
      obtain ⟨hbU, a, haY, hab⟩ := mem_filter.mp hb
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hbU, a, hYX haY, hab⟩, ?_⟩
      intro hbX
      have haNX : a ∈ NX := mem_filter.mpr ⟨hYU haY, b, hbX, sym a b hab⟩
      exact (mem_sdiff.mp haY).2 haNX
    have hNYcard := card_le_card hNYsub
    have hXsplit := card_sdiff_add_card_inter X NX
    have hNXsplit := card_sdiff_add_card_inter NX X
    rw [inter_comm NX X] at hNXsplit
    have hgap : NY.card < Y.card := by
      change ¬ X.card ≤ NX.card at hbad
      change Y.card + (X ∩ NX).card = X.card at hXsplit
      omega
    have hSY : Disjoint S Y := disjoint_of_subset_right hYU hSU
    have hSind : ind (S ∪ Y) := by
      intro a ha b hb hab
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hind a ha b hb hab
      · exact noSU ha (hYU hb) hab
      · exact noSU hb (hYU ha) (sym a b hab)
      · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hYU hb, a, hYX ha, hab⟩)
    have hNunion : N (S ∪ Y) ⊆ N S ∪ NY := by
      intro b hb
      obtain ⟨hbT, a, ha, hab⟩ := mem_filter.mp hb
      rcases mem_union.mp ha with ha | ha
      · exact mem_union_left _ (mem_filter.mpr ⟨hbT, a, ha, hab⟩)
      · by_cases hbN : b ∈ N S
        · exact mem_union_left _ hbN
        · apply mem_union_right
          apply mem_filter.mpr
          refine ⟨mem_sdiff.mpr ⟨hbT, ?_⟩, a, ha, hab⟩
          intro hbSN
          rcases mem_union.mp hbSN with hbS | hbN'
          · exact noSU hbS (hYU ha) (sym a b hab)
          · exact hbN hbN'
    have hc : (N (S ∪ Y)).card ≤ (N S).card + NY.card :=
      (card_le_card hNunion).trans (card_union_le _ _)
    have hopt' := hopt (S ∪ Y) (union_subset hS (hYU.trans hU)) hSind
    rw [card_union_of_disjoint hSY] at hopt'
    push_cast at hopt'
    omega
  let t (a : U) : Finset U := univ.filter fun b => r a.val b.val
  have hall' (X : Finset U) : X.card ≤ (X.biUnion t).card := by
    let X' := X.image Subtype.val
    have hX' : X' ⊆ U := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact b.property
    have heq : (X.biUnion t).image Subtype.val = neighbors U r X' := by
      ext b
      simp only [mem_image, mem_biUnion, t, mem_filter, mem_univ, true_and,
        neighbors, X']
      constructor
      · rintro ⟨c, ⟨a, ha, hac⟩, rfl⟩
        exact ⟨c.property, a.val, ⟨a, ha, rfl⟩, hac⟩
      · rintro ⟨hb, a, ⟨c, hc, rfl⟩, hab⟩
        exact ⟨⟨b, hb⟩, ⟨c, hc, hab⟩, rfl⟩
    have h := hall X' hX'
    rw [← heq, card_image_of_injective _ Subtype.coe_injective] at h
    simpa [X', card_image_of_injective _ Subtype.coe_injective] using h
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall'
  let e : U ≃ U := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
  refine ⟨S, U, hS, hU, hSU, ?_, ⟨e, ?_⟩, ?_⟩
  · intro a ha b hb
    rcases mem_union.mp hb with hb | hb
    · exact hind a ha b hb
    · exact noSU ha hb
  · intro a
    exact (mem_filter.mp (hf a)).2
  · have hh := hopt W wsub wind
    dsimp [N] at hh hpartition ⊢
    omega

end E19Half


open Finset

namespace E19Fractional

set_option maxHeartbeats 1000000 in
lemma incidence_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (R : X → Y → Prop)
    [DecidableRel R] (c : ℕ)
    (hnonempty : ∀ y, ∃ x, R x y)
    (hdeg : ∀ x, (univ.filter (R x)).card ≤ c * Fintype.card X)
    (hpair : ∀ x y, ¬ R x y →
      (univ.filter (R x)).card ≤ c * (univ.filter (fun z => R z y)).card) :
    Fintype.card Y ≤ c * Fintype.card X := by
  by_contra hnot
  have hlarge : c * Fintype.card X < Fintype.card Y := by omega
  let p : ℝ := Fintype.card X
  let q : ℝ := Fintype.card Y
  let dx (x : X) : ℝ := (univ.filter (R x)).card
  let ey (y : Y) : ℝ := (univ.filter (fun x => R x y)).card
  let ax (x : X) : ℝ := q - dx x
  let byy (y : Y) : ℝ := p - ey y
  have hqpos : 0 < q := by
    have hh : 0 < Fintype.card Y := lt_of_le_of_lt (Nat.zero_le _) hlarge
    dsimp [q]
    exact_mod_cast hh
  have hepos (y : Y) : 0 < ey y := by
    dsimp [ey]
    exact_mod_cast Finset.card_pos.mpr (by
      obtain ⟨x, hx⟩ := hnonempty y
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
  have hacard (x : X) : ax x = ((univ.filter (fun y => ¬ R x y)).card : ℝ) := by
    have h : dx x + ((univ.filter (fun y => ¬ R x y)).card : ℝ) = q := by
      dsimp [dx, q]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := R x)
    dsimp [ax]
    linarith
  have hbcard (y : Y) : byy y = ((univ.filter (fun x => ¬ R x y)).card : ℝ) := by
    have h : ey y + ((univ.filter (fun x => ¬ R x y)).card : ℝ) = p := by
      dsimp [ey, p]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => R x y)
    dsimp [byy]
    linarith
  have hapos (x : X) : 0 < ax x := by
    dsimp [ax, q, dx]
    exact sub_pos.mpr (by exact_mod_cast lt_of_le_of_lt (hdeg x) hlarge)
  have hbnonneg (y : Y) : 0 ≤ byy y := by rw [hbcard]; positivity
  have hbpos (x : X) (y : Y) (hxy : ¬ R x y) : 0 < byy y := by
    rw [hbcard]
    exact_mod_cast Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩
  have hcp : (c : ℝ) * p < q := by dsimp [p, q]; exact_mod_cast hlarge
  have hxy (x : X) (y : Y) (h : ¬ R x y) : q * byy y < p * ax x := by
    have hd : dx x ≤ (c : ℝ) * ey y := by dsimp [dx, ey]; exact_mod_cast hpair x y h
    have hpnonneg : 0 ≤ p := by dsimp [p]; positivity
    have hm := mul_le_mul_of_nonneg_left hd hpnonneg
    have hl := mul_lt_mul_of_pos_right hcp (hepos y)
    dsimp [byy, ax]
    nlinarith
  have hfrac (x : X) (y : Y) (h : ¬ R x y) :
      q / ax x < p / byy y := by
    apply (div_lt_div_iff₀ (hapos x) (hbpos x y h)).mpr
    exact hxy x y h
  have hsumx (x : X) :
      ∑ y : Y, (if ¬ R x y then q / ax x else 0) = q := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← hacard]
    field_simp [ne_of_gt (hapos x)]
  have hsumy (y : Y) :
      ∑ x : X, (if ¬ R x y then p / byy y else 0) ≤ p := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← hbcard]
    by_cases hb : byy y = 0
    · simp [hb, p]
    · have : byy y * (p / byy y) = p := by field_simp [hb]
      exact le_of_eq this
  have hX : Nonempty X := by
    have hY : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y⟩ := hY
    obtain ⟨x, hx⟩ := hnonempty y
    exact ⟨x⟩
  obtain ⟨x₀⟩ := hX
  have hmiss : ∃ y, ¬ R x₀ y := by
    have hc : 0 < (univ.filter (fun y => ¬ R x₀ y)).card := by
      have hh := hapos x₀
      rw [hacard] at hh
      exact_mod_cast hh
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hc
    exact ⟨y, (mem_filter.mp hy).2⟩
  obtain ⟨y₀, hxy₀⟩ := hmiss
  have hlt :
      (∑ x : X, ∑ y : Y, (if ¬ R x y then q / ax x else 0)) <
      (∑ x : X, ∑ y : Y, (if ¬ R x y then p / byy y else 0)) := by
    apply Finset.sum_lt_sum
    · intro x hx
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : ¬ R x y
      · simpa only [if_pos h] using (hfrac x y h).le
      · simp only [if_neg h, le_refl]
    · refine ⟨x₀, mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro y hy
        by_cases h : ¬ R x₀ y
        · simpa only [if_pos h] using (hfrac x₀ y h).le
        · simp only [if_neg h, le_refl]
      · exact ⟨y₀, mem_univ _, by simpa only [if_pos hxy₀] using hfrac x₀ y₀ hxy₀⟩
  have hle :
      (∑ x : X, ∑ y : Y, (if ¬ R x y then p / byy y else 0)) ≤ q * p := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _y : Y, p := Finset.sum_le_sum (fun y _ => hsumy y)
      _ = q * p := by simp [q]
  have heq :
      (∑ x : X, ∑ y : Y, (if ¬ R x y then q / ax x else 0)) = p * q := by
    simp only [hsumx]
    simp [p]
  rw [heq] at hlt
  nlinarith

end E19Fractional


open Finset

namespace E19Fractional

lemma star_injection {n : ℕ} (H : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (V : Finset (Fin n)) (hx : x ∉ V)
    (hit : ∀ A ∈ H, x ∈ A → (A ∩ V).Nonempty) :
    (H.filter (fun A => x ∈ A)).card ≤ V.card := by
  classical
  let F := H.filter (fun A => x ∈ A)
  have hh (A : F) : ∃ y, y ∈ A.val ∧ y ∈ V := by
    obtain ⟨y, hy⟩ := hit A.val (mem_filter.mp A.property).1 (mem_filter.mp A.property).2
    exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
  let f : F → V := fun A => ⟨(hh A).choose, (hh A).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro A B hab
    apply Subtype.ext
    by_contra hne
    have hcard := linear A.val (mem_filter.mp A.property).1 B.val (mem_filter.mp B.property).1 hne
    have hyA : (f A).val ∈ A.val := (hh A).choose_spec.1
    have hyB : (f A).val ∈ B.val := by rw [hab]; exact (hh B).choose_spec.1
    have hyx : (f A).val ≠ x := by intro h; exact hx (h ▸ (f A).property)
    have hy : (f A).val ∈ A.val ∩ B.val := mem_inter.mpr ⟨hyA, hyB⟩
    have hxx : x ∈ A.val ∩ B.val := mem_inter.mpr ⟨(mem_filter.mp A.property).2, (mem_filter.mp B.property).2⟩
    exact hyx (Finset.card_le_one.mp hcard _ hy _ hxx)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe] using hc

lemma star_bound {n : ℕ} (H : Finset (Finset (Fin n)))
    (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) : (H.filter (fun A => x ∈ A)).card ≤ n := by
  classical
  have hx : x ∉ (univ : Finset (Fin n)).erase x := by simp
  have h := star_injection H linear x (univ.erase x) hx (by
    intro A hA hxA
    have hcard : 0 < (A.erase x).card := by
      rw [card_erase_of_mem hxA]
      have := size A hA
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hcard
    exact ⟨y, mem_inter.mpr ⟨mem_of_mem_erase hy, by simpa using (mem_erase.mp hy).1⟩⟩)
  have hc : ((univ : Finset (Fin n)).erase x).card ≤ n := by
    simpa using Finset.card_le_univ ((univ : Finset (Fin n)).erase x)
  exact h.trans hc

lemma triangle_hit {n : ℕ} (H : Finset (Finset (Fin n)))
    (tri : ¬ ∃ T ⊆ H, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    {A B C : Finset (Fin n)} (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H)
    (hAB : A ≠ B) (dAB : Disjoint A B) (hCneA : C ≠ A) (hCneB : C ≠ B) :
    (C ∩ (A ∪ B)).Nonempty := by
  classical
  by_contra h
  have hd : Disjoint C (A ∪ B) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have dCA : Disjoint C A := hd.mono_right subset_union_left
  have dCB : Disjoint C B := hd.mono_right subset_union_right
  apply tri
  refine ⟨{A, B, C}, ?_, ?_, ?_⟩
  · intro Z hZ
    simp only [mem_insert, mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hAB, hCneA.symm]), card_pair hCneB.symm]
  · intro D hD E hE hDE
    simp only [mem_insert, mem_singleton] at hD hE
    rcases hD with rfl | rfl | rfl <;> rcases hE with rfl | rfl | rfl
    · exact (hDE rfl).elim
    · exact dAB
    · exact dCA.symm
    · exact dAB.symm
    · exact (hDE rfl).elim
    · exact dCB.symm
    · exact dCA
    · exact dCB
    · exact (hDE rfl).elim


def slotUnion {n : ℕ} (S U : Finset (Finset (Fin n))) (e : U ≃ U) :
    (S × Fin 2) ⊕ U → Finset (Fin n)
  | Sum.inl A => A.1.val
  | Sum.inr A => A.val ∪ (e A).val

set_option maxHeartbeats 1000000 in
lemma slot_row_count {n : ℕ} (S U : Finset (Finset (Fin n)))
    (hSU : Disjoint S U) (e : U ≃ U)
    (hdis : ∀ A, Disjoint A.val (e A).val) (x : Fin n) :
    (univ.filter (fun y : (S × Fin 2) ⊕ U => x ∈ slotUnion S U e y)).card =
      2 * ((S ∪ U).filter (fun A => x ∈ A)).card := by
  classical
  have hpair (A : U) :
      (if x ∈ A.val ∪ (e A).val then 1 else 0) =
        (if x ∈ A.val then 1 else 0) + (if x ∈ (e A).val then 1 else 0) := by
    by_cases ha : x ∈ A.val <;> by_cases hb : x ∈ (e A).val
    · exact False.elim (Finset.disjoint_left.mp (hdis A) ha hb)
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ A : S, ∑ _i : Fin 2, (if x ∈ A.val then 1 else 0)) +
    (∑ A : U, (if x ∈ A.val ∪ (e A).val then 1 else 0)) = _
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, e.sum_comp (fun A => if x ∈ A.val then 1 else 0)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hs : (∑ A : S, (if x ∈ A.val then 1 else 0)) =
      ∑ A ∈ S, (if x ∈ A then 1 else 0) :=
    Finset.sum_coe_sort S (fun A => if x ∈ A then 1 else 0)
  have hu : (∑ A : U, (if x ∈ A.val then 1 else 0)) =
      ∑ A ∈ U, (if x ∈ A then 1 else 0) :=
    Finset.sum_coe_sort U (fun A => if x ∈ A then 1 else 0)
  rw [hs, hu, Finset.card_filter, Finset.sum_union hSU]
  omega

end E19Fractional

namespace E19Fractional

open Finset

set_option maxHeartbeats 1000000 in
lemma slot_bound {n : ℕ} (S U : Finset (Finset (Fin n)))
    (hSU : Disjoint S U) (e : U ≃ U)
    (hdis : ∀ A, Disjoint A.val (e A).val)
    (size : ∀ A ∈ S ∪ U, 2 ≤ A.card)
    (linear : ∀ A ∈ S ∪ U, ∀ B ∈ S ∪ U, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ T ⊆ S ∪ U, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (meet : ∀ A ∈ S, ∀ B ∈ S ∪ U, ¬ Disjoint A B) :
    2 * S.card + U.card ≤ 2 * n := by
  classical
  have ne (A : Finset (Fin n)) (hA : A ∈ S ∪ U) : A.Nonempty := by
    apply Finset.card_pos.mp
    have hh := size A hA
    omega
  have hne (y : (S × Fin 2) ⊕ U) : ∃ x, x ∈ slotUnion S U e y := by
    cases y with
    | inl A => exact ne A.1.val (mem_union_left U A.1.property)
    | inr A =>
      obtain ⟨x, hx⟩ := ne A.val (mem_union_right S A.property)
      exact ⟨x, mem_union_left _ hx⟩
  have hdeg (x : Fin n) :
      (univ.filter (fun y => x ∈ slotUnion S U e y)).card ≤
        2 * Fintype.card (Fin n) := by
    rw [slot_row_count S U hSU e hdis, Fintype.card_fin]
    exact Nat.mul_le_mul_left 2 (star_bound (S ∪ U) size linear x)
  have hpair (x : Fin n) (y : (S × Fin 2) ⊕ U) (hxy : x ∉ slotUnion S U e y) :
      (univ.filter (fun z => x ∈ slotUnion S U e z)).card ≤
        2 * (univ.filter (fun z => z ∈ slotUnion S U e y)).card := by
    rw [slot_row_count S U hSU e hdis, filter_mem_eq_inter, univ_inter]
    apply Nat.mul_le_mul_left 2
    apply star_injection (S ∪ U) linear x (slotUnion S U e y) hxy
    intro B hB hxB
    cases y with
    | inl A =>
      exact Finset.not_disjoint_iff_nonempty_inter.mp
        (fun h => meet A.1.val A.1.property B hB h.symm)
    | inr A =>
      have hAB : A.val ≠ (e A).val := by
        intro heq
        obtain ⟨z, hz⟩ := ne A.val (mem_union_right S A.property)
        exact Finset.disjoint_left.mp (hdis A) hz (heq ▸ hz)
      have hBA : B ≠ A.val := by
        intro heq
        exact hxy (mem_union_left _ (heq ▸ hxB))
      have hBeA : B ≠ (e A).val := by
        intro heq
        exact hxy (mem_union_right _ (heq ▸ hxB))
      exact triangle_hit (S ∪ U) tri (mem_union_right S A.property)
        (mem_union_right S (e A).property) hB hAB (hdis A) hBA hBeA
  have hh := incidence_bound (fun (x : Fin n) (y : (S × Fin 2) ⊕ U) =>
    x ∈ slotUnion S U e y) 2 hne hdeg hpair
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Nat.mul_comm S.card 2] using hh

end E19Fractional
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  classical
  intro n K W size linear tri sub meet
  obtain ⟨S, U, hS, hU, hSU, hmeet, ⟨e, he⟩, hcard⟩ :=
    E19Half.decompose K W (fun A B => Disjoint A B)
      (fun A B h => h.symm) sub meet
  have hsub : S ∪ U ⊆ K := Finset.union_subset hS hU
  have hbound := E19Fractional.slot_bound S U hSU e he
    (fun A hA => size A (hsub hA))
    (fun A hA B hB hne => linear A (hsub hA) B (hsub hB) hne)
    (fun ⟨T, hT, hc, hd⟩ => tri ⟨T, hT.trans hsub, hc, hd⟩) hmeet
  have hn : E19Half.neighbors K (fun A B => Disjoint A B) W =
      (K.filter fun A => ∃ B ∈ W, Disjoint B A) := by
    ext A
    simp [E19Half.neighbors]
  rw [hn] at hcard
  omega
