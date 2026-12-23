import OMAStatements.S_mo_114646
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction mo-114646.R3.

/-!
# Reduction mo-114646.R3: Star vs. Hilton–Milner regime for intersecting triangulations

Credit: @bigdegenenergy

We decompose the Kalai–Meagher Erdős–Ko–Rado conjecture for triangulations of a convex `n`-gon
into:
- `H1`: the star (trivially intersecting) case for all `n ≥ 4`, where every triangulation in the
  family contains a fixed diagonal `d`;
- `H2`: the Hilton–Milner regime of maximal non-trivial intersecting families (no single diagonal
  common to every member) for `n ≥ 7`.

To combine `H1` and `H2` into the full theorem for all `n ≥ 4`, we prove:
1. A minimal-span vertex-compression bound showing every pairwise non-crossing set of diagonals of
   an `n`-gon has size at most `n - 3`.
2. Every intersecting family of triangulations of a quadrilateral (`n = 4`) or pentagon (`n = 5`)
   is a star, hence covered by `H1`.
3. Every non-trivial intersecting family of triangulations of a hexagon (`n = 6`) has size at most
   `4 < 5 = C_3`: it contains an empty-intersection triple `A, B, C` whose pairwise intersections
   form a central triangulation `{x, y, z}` such that `A, B, C` are its three single-diagonal flips
   and every member of the family lies in `{{x, y, z}, A, B, C}` or `{{a, b, c}, A, B, C}` (with
   `{x, y, z}` and `{a, b, c}` disjoint).
4. For `n ≥ 7`, every intersecting family extends to a maximal intersecting family `M`; either `M`
   is a star (handled by `H1`) or `M` lies in the maximal Hilton–Milner regime `H2`.
-/

namespace OMA.R_mo_114646_R3

open OMA.S_mo_114646
open Finset

/-- Star (trivially intersecting) bound: every family of triangulations of a convex `n`-gon
(`n ≥ 4`) sharing a common diagonal has cardinality at most `C_{n-3}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) →
    S.card ≤ catalan (n - 3)

/-- Hilton–Milner regime for `n ≥ 7`: every maximal intersecting family of triangulations of a
convex `n`-gon (`n ≥ 7`) with no common diagonal has cardinality at most `C_{n-3}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∀ T ∈ S, ∀ T' ∈ S, (T ∩ T').Nonempty) →
    (∀ T : Finset (ℕ × ℕ), IsTriangulation n T →
      (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S) →
    (¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) →
    S.card ≤ catalan (n - 3)

section

private lemma cross_symm {d e : ℕ × ℕ} (h : Cross d e) : Cross e d := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Every pairwise non-crossing set of diagonals of a convex `n`-gon has cardinality at most
`n - 3`, proved by compressing the interior vertices of a minimal-span diagonal. -/
private lemma noncrossing_card_le (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨⟨a, b⟩, habT, hmin⟩ := exists_min_image T (fun d => d.2 - d.1) hne
      have hab : IsDiagonal n (a, b) := hD (a, b) habT
      let k : ℕ := b - a - 1
      have hk : 1 ≤ k ∧ n - k < n ∧ 3 ≤ n - k := by
        simp only [IsDiagonal, k] at hab ⊢
        omega
      let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
      let φ : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      let E := T.erase (a, b)
      have hout : ∀ d ∈ E, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        rintro ⟨x, y⟩ hd
        have hd_ne : (x, y) ≠ (a, b) := ne_of_mem_erase hd
        have hdT : (x, y) ∈ T := mem_of_mem_erase hd
        have hdiag := hD (x, y) hdT
        have hnc := hC (a, b) habT (x, y) hdT
        have hspan : b - a ≤ y - x := hmin (x, y) hdT
        simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at hab hdiag hnc hd_ne hspan ⊢
        omega
      have hinj : Set.InjOn φ E := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        simp only [φ, g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
        split_ifs at heq <;> omega
      have hφD : ∀ d ∈ E.image φ, IsDiagonal (n - k) d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := mem_image.mp hd
        have ho := hout (x, y) hxyE
        have hne_ab : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
        have hdiag := hD (x, y) (mem_of_mem_erase hxyE)
        simp only [IsDiagonal, φ, g, k, ne_eq, Prod.mk.injEq] at hab hdiag hne_ab ho ⊢
        split_ifs <;> omega
      have hφC : ∀ d ∈ E.image φ, ∀ e ∈ E.image φ, ¬ Cross d e := by
        intro d hd e he hcr
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        have hnc := hC (x1, y1) (mem_of_mem_erase h1) (x2, y2) (mem_of_mem_erase h2)
        apply hnc
        have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
            g u < g v → u < v := by
          intro u v hu hv hlt
          dsimp only [g, k] at hlt
          split_ifs at hlt <;> omega
        rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
            mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
        · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
            mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
      have hcard_img : (E.image φ).card ≤ (n - k) - 3 := ih (n - k) hk.2.1 (E.image φ) hφD hφC
      have hcard_eq : (E.image φ).card = E.card := card_image_of_injOn hinj
      have herase : E.card + 1 = T.card := card_erase_add_one habT
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Every intersecting family of triangulations of a 4-gon has a common diagonal. -/
private lemma four_has_common {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 4 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T := by
  by_cases hne : S.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    obtain ⟨d, rfl⟩ := card_eq_one.mp (hS T₀ hT₀).1
    refine ⟨d, fun T hT => ?_⟩
    obtain ⟨x, hx⟩ := hinter {d} hT₀ T hT
    obtain ⟨hxd, hxT⟩ := mem_inter.mp hx
    rwa [mem_singleton.mp hxd] at hxT
  · exact ⟨(0, 0), fun _ hT => False.elim (hne ⟨_, hT⟩)⟩

/-- Every intersecting family of triangulations of a 5-gon has a common diagonal. -/
private lemma five_has_common {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 5 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T := by
  by_cases hne : S.Nonempty
  · by_contra! hnone
    obtain ⟨A, hA⟩ := hne
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hS A hA).1
    obtain ⟨B, hB, haB⟩ := hnone a
    obtain ⟨C, hC, hbC⟩ := hnone b
    have hbB : b ∈ B := by
      obtain ⟨x, hx⟩ := hinter {a, b} hA B hB
      obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxb
      · exact False.elim (haB hxB)
      · rwa [mem_singleton.mp hxb] at hxB
    have haC : a ∈ C := by
      obtain ⟨x, hx⟩ := hinter {a, b} hA C hC
      obtain ⟨hxA, hxC⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxb
      · exact hxC
      · rw [mem_singleton.mp hxb] at hxC
        exact False.elim (hbC hxC)
    obtain ⟨c, hc⟩ := hinter B hB C hC
    obtain ⟨hcB, hcC⟩ := mem_inter.mp hc
    have hac : a ≠ c := fun h => haB (h ▸ hcB)
    have hbc : b ≠ c := fun h => hbC (h ▸ hcC)
    have hcard : ({a, b, c} : Finset (ℕ × ℕ)).card ≤ 5 - 3 := by
      apply noncrossing_card_le
      · intro d hd
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with hd | hd | hd <;> subst d
        · exact (hS C hC).2.1 a haC
        · exact (hS B hB).2.1 b hbB
        · exact (hS B hB).2.1 c hcB
      · intro d hd e he
        simp only [mem_insert, mem_singleton] at hd he
        have haA : a ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
        have hbA : b ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
        rcases hd with hd | hd | hd <;> rcases he with he | he | he <;> subst d <;> subst e
        · exact (hS _ hA).2.2 a haA a haA
        · exact (hS _ hA).2.2 a haA b hbA
        · exact (hS C hC).2.2 a haC c hcC
        · exact (hS _ hA).2.2 b hbA a haA
        · exact (hS _ hA).2.2 b hbA b hbA
        · exact (hS B hB).2.2 b hbB c hcB
        · exact (hS C hC).2.2 c hcC a haC
        · exact (hS B hB).2.2 c hcB b hbB
        · exact (hS B hB).2.2 c hcB c hcB
    simp [card_insert_of_notMem, hab, hac, hbc] at hcard
  · exact ⟨(0, 0), fun _ hT => False.elim (hne ⟨_, hT⟩)⟩

/-- Four distinct diagonals of a 6-gon cannot be pairwise non-crossing. -/
private lemma no_four_noncrossing {a b c d : ℕ × ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : IsDiagonal 6 a) (hb : IsDiagonal 6 b) (hc : IsDiagonal 6 c) (hd : IsDiagonal 6 d)
    (h12 : ¬ Cross a b) (h13 : ¬ Cross a c) (h14 : ¬ Cross a d)
    (h23 : ¬ Cross b c) (h24 : ¬ Cross b d) (h34 : ¬ Cross c d) : False := by
  have hle : ({a, b, c, d} : Finset (ℕ × ℕ)).card ≤ 6 - 3 := by
    apply noncrossing_card_le
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · intro u hu v hv hcr
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact h12 (by simp [Cross] at hcr)
      · exact h12 hcr
      · exact h13 hcr
      · exact h14 hcr
      · exact h12 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
      · exact h23 hcr
      · exact h24 hcr
      · exact h13 (cross_symm hcr)
      · exact h23 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
      · exact h34 hcr
      · exact h14 (cross_symm hcr)
      · exact h24 (cross_symm hcr)
      · exact h34 (cross_symm hcr)
      · exact h12 (by simp [Cross] at hcr)
  simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] at hle

/-- In a 6-gon, any three pairwise-crossing diagonals must be the three main diameters
`(0, 3)`, `(1, 4)`, `(2, 5)`. -/
private lemma six_cross_triple {x a d : ℕ × ℕ}
    (hx : IsDiagonal 6 x) (ha : IsDiagonal 6 a) (hd : IsDiagonal 6 d)
    (hxa : Cross x a) (hxd : Cross x d) (had : Cross a d) :
    (x = (0, 3) ∨ a = (0, 3) ∨ d = (0, 3)) ∧
    (x = (1, 4) ∨ a = (1, 4) ∨ d = (1, 4)) ∧
    (x = (2, 5) ∨ a = (2, 5) ∨ d = (2, 5)) := by
  rcases x with ⟨x1, x2⟩
  rcases a with ⟨a1, a2⟩
  rcases d with ⟨d1, d2⟩
  simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at *
  omega

/-- Every diagonal of a 6-gon outside `{(0, 3), (1, 4), (2, 5)}` crosses one of the three main
diameters. -/
private lemma six_diag_hits_diam {y : ℕ × ℕ} (hy : IsDiagonal 6 y)
    (h0 : y ≠ (0, 3)) (h1 : y ≠ (1, 4)) (h2 : y ≠ (2, 5)) :
    Cross y (0, 3) ∨ Cross y (1, 4) ∨ Cross y (2, 5) := by
  rcases y with ⟨y1, y2⟩
  simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at *
  omega

private lemma third_of_card_three {T : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (hc : T.card = 3) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    ∃ w : ℕ × ℕ, w ≠ u ∧ w ≠ v ∧ T = {u, v, w} := by
  have hv' : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have h1 : ((T.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem hv', card_erase_of_mem hu, hc]
  obtain ⟨w, hw⟩ := card_eq_one.mp h1
  have hmem : w ∈ (T.erase u).erase v := by rw [hw]; simp
  obtain ⟨hwv, hwu'⟩ := mem_erase.mp hmem
  obtain ⟨hwu, hwT⟩ := mem_erase.mp hwu'
  refine ⟨w, hwu, hwv, ?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    by_cases hzu : z = u
    · simp [hzu]
    · by_cases hzv : z = v
      · simp [hzv]
      · have hzE : z ∈ (T.erase u).erase v := mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, hz⟩⟩
        rw [hw, mem_singleton] at hzE
        simp [hzE]
  · simp [card_insert_of_notMem, huv, hwu.symm, hwv.symm, hc]

/-- Two non-crossing diagonals `{y, z}` of a 6-gon extend to at most two triangulations: if
`{x, y, z}` is non-crossing and `A` is a triangulation containing `{y, z}` with `x ∉ A`, then
every triangulation `T` containing `{y, z}` equals `{x, y, z}` or `A`. -/
private lemma six_pair_unique {x y z : ℕ × ℕ} {A T : Finset (ℕ × ℕ)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : IsDiagonal 6 x) (hy : IsDiagonal 6 y) (hz : IsDiagonal 6 z)
    (hcxy : ¬ Cross x y) (hcxz : ¬ Cross x z) (hcyz : ¬ Cross y z)
    (hA : IsTriangulation 6 A) (hyA : y ∈ A) (hzA : z ∈ A) (hxA : x ∉ A)
    (hT : IsTriangulation 6 T) (hyT : y ∈ T) (hzT : z ∈ T) :
    T = {x, y, z} ∨ T = A := by
  obtain ⟨a, hay, haz, hAeq⟩ := third_of_card_three hA.1 hyA hzA hyz
  obtain ⟨d, hdy, hdz, hTeq⟩ := third_of_card_three hT.1 hyT hzT hyz
  have haA : a ∈ A := by rw [hAeq]; simp
  have hdT : d ∈ T := by rw [hTeq]; simp
  have hax : a ≠ x := fun h => hxA (h ▸ haA)
  by_cases hdx : d = x
  · left
    rw [hTeq, hdx]
    ext w
    simp [or_comm, or_left_comm]
  · by_cases hda : d = a
    · right
      rw [hTeq, hda, hAeq]
    · exfalso
      have haD : IsDiagonal 6 a := hA.2.1 a haA
      have hdD : IsDiagonal 6 d := hT.2.1 d hdT
      have hya : ¬ Cross y a := hA.2.2 y hyA a haA
      have hza : ¬ Cross z a := hA.2.2 z hzA a haA
      have hyd : ¬ Cross y d := hT.2.2 y hyT d hdT
      have hzd : ¬ Cross z d := hT.2.2 z hzT d hdT
      have hxa : Cross x a := by
        by_contra hnc
        exact no_four_noncrossing hxy hxz hax.symm hyz hay.symm haz.symm
          hx hy hz haD hcxy hcxz hnc hcyz hya hza
      have hxd : Cross x d := by
        by_contra hnc
        exact no_four_noncrossing hxy hxz (Ne.symm hdx) hyz hdy.symm hdz.symm
          hx hy hz hdD hcxy hcxz hnc hcyz hyd hzd
      have had : Cross a d := by
        by_contra hnc
        exact no_four_noncrossing hay haz (Ne.symm hda) hyz hdy.symm hdz.symm
          haD hy hz hdD (fun h => hya (cross_symm h)) (fun h => hza (cross_symm h))
          hnc hcyz hyd hzd
      obtain ⟨h0, h1, h2⟩ := six_cross_triple hx haD hdD hxa hxd had
      have hy0 : y ≠ (0, 3) := by
        rcases h0 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      have hy1 : y ≠ (1, 4) := by
        rcases h1 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      have hy2 : y ≠ (2, 5) := by
        rcases h2 with h | h | h
        · exact h ▸ hxy.symm
        · exact h ▸ hay.symm
        · exact h ▸ hdy.symm
      rcases six_diag_hits_diam hy hy0 hy1 hy2 with hcr | hcr | hcr
      · rcases h0 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)
      · rcases h1 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)
      · rcases h2 with h | h | h
        · exact hcxy (cross_symm (h ▸ hcr))
        · exact hya (h ▸ hcr)
        · exact hyd (h ▸ hcr)

/-- Helly property for non-trivial intersecting families of 6-gon triangulations: there exist three
members `A, B, C ∈ S` with empty common intersection. -/
private lemma six_empty_triple {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 6 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (hnonstar : ¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ∩ B ∩ C = ∅ := by
  have hne : S.Nonempty := by
    by_contra hemp
    exact hnonstar ⟨(0, 0), fun _ hT => False.elim (hemp ⟨_, hT⟩)⟩
  have havoid : ∀ d : ℕ × ℕ, ∃ U ∈ S, d ∉ U := by
    intro d
    by_contra! hall
    exact hnonstar ⟨d, hall⟩
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨d1, d2, d3, h12, h13, h23, hT₀eq⟩ := card_eq_three.mp (hS T₀ hT₀).1
  obtain ⟨U1, hU1, hd1⟩ := havoid d1
  obtain ⟨U2, hU2, hd2⟩ := havoid d2
  obtain ⟨U3, hU3, hd3⟩ := havoid d3
  by_cases he12 : T₀ ∩ U1 ∩ U2 = ∅
  · exact ⟨T₀, hT₀, U1, hU1, U2, hU2, he12⟩
  · by_cases he13 : T₀ ∩ U1 ∩ U3 = ∅
    · exact ⟨T₀, hT₀, U1, hU1, U3, hU3, he13⟩
    · by_cases he23 : T₀ ∩ U2 ∩ U3 = ∅
      · exact ⟨T₀, hT₀, U2, hU2, U3, hU3, he23⟩
      · refine ⟨U1, hU1, U2, hU2, U3, hU3, ?_⟩
        obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr he12
        obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr he13
        obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr he23
        have hd3_in : d3 ∈ U1 ∧ d3 ∈ U2 := by
          obtain ⟨hu01, hu2⟩ := mem_inter.mp hu
          obtain ⟨hu0, hu1⟩ := mem_inter.mp hu01
          rw [hT₀eq] at hu0
          simp only [mem_insert, mem_singleton] at hu0
          rcases hu0 with hu0 | hu0 | hu0 <;> subst u
          · exact False.elim (hd1 hu1)
          · exact False.elim (hd2 hu2)
          · exact ⟨hu1, hu2⟩
        have hd2_in : d2 ∈ U1 ∧ d2 ∈ U3 := by
          obtain ⟨hv01, hv3⟩ := mem_inter.mp hv
          obtain ⟨hv0, hv1⟩ := mem_inter.mp hv01
          rw [hT₀eq] at hv0
          simp only [mem_insert, mem_singleton] at hv0
          rcases hv0 with hv0 | hv0 | hv0 <;> subst v
          · exact False.elim (hd1 hv1)
          · exact ⟨hv1, hv3⟩
          · exact False.elim (hd3 hv3)
        have hd1_in : d1 ∈ U2 ∧ d1 ∈ U3 := by
          obtain ⟨hq02, hq3⟩ := mem_inter.mp hq
          obtain ⟨hq0, hq2⟩ := mem_inter.mp hq02
          rw [hT₀eq] at hq0
          simp only [mem_insert, mem_singleton] at hq0
          rcases hq0 with hq0 | hq0 | hq0 <;> subst q
          · exact ⟨hq2, hq3⟩
          · exact False.elim (hd2 hq2)
          · exact False.elim (hd3 hq3)
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw12, hw3⟩ := mem_inter.mp hw
        obtain ⟨hw1, hw2⟩ := mem_inter.mp hw12
        have hwd1 : d1 ≠ w := fun h => hd1 (h ▸ hw1)
        have hwd2 : d2 ≠ w := fun h => hd2 (h ▸ hw2)
        have hwd3 : d3 ≠ w := fun h => hd3 (h ▸ hw3)
        have hd10 : d1 ∈ T₀ := by rw [hT₀eq]; simp
        have hd20 : d2 ∈ T₀ := by rw [hT₀eq]; simp
        have hd30 : d3 ∈ T₀ := by rw [hT₀eq]; simp
        exact no_four_noncrossing h12 h13 hwd1 h23 hwd2 hwd3
          ((hS T₀ hT₀).2.1 d1 hd10) ((hS T₀ hT₀).2.1 d2 hd20)
          ((hS T₀ hT₀).2.1 d3 hd30) ((hS U1 hU1).2.1 w hw1)
          ((hS T₀ hT₀).2.2 d1 hd10 d2 hd20) ((hS T₀ hT₀).2.2 d1 hd10 d3 hd30)
          ((hS U2 hU2).2.2 d1 hd1_in.1 w hw2) ((hS T₀ hT₀).2.2 d2 hd20 d3 hd30)
          ((hS U1 hU1).2.2 d2 hd2_in.1 w hw1) ((hS U1 hU1).2.2 d3 hd3_in.1 w hw1)

/-- Every non-trivial intersecting family of triangulations of a 6-gon has size at most `4 ≤ C_3`. -/
private lemma six_nontrivial_bound {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 6 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty)
    (hnonstar : ¬ ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T) :
    S.card ≤ catalan (6 - 3) := by
  obtain ⟨A, hA, B, hB, C, hC, hemp⟩ := six_empty_triple hS hinter hnonstar
  obtain ⟨z, hzAB⟩ := hinter A hA B hB
  obtain ⟨x, hxBC⟩ := hinter B hB C hC
  obtain ⟨y, hyAC⟩ := hinter A hA C hC
  obtain ⟨hzA, hzB⟩ := mem_inter.mp hzAB
  obtain ⟨hxB, hxC⟩ := mem_inter.mp hxBC
  obtain ⟨hyA, hyC⟩ := mem_inter.mp hyAC
  have hxA : x ∉ A := fun h =>
    eq_empty_iff_forall_notMem.mp hemp x (mem_inter.mpr ⟨mem_inter.mpr ⟨h, hxB⟩, hxC⟩)
  have hyB : y ∉ B := fun h =>
    eq_empty_iff_forall_notMem.mp hemp y (mem_inter.mpr ⟨mem_inter.mpr ⟨hyA, h⟩, hyC⟩)
  have hzC : z ∉ C := fun h =>
    eq_empty_iff_forall_notMem.mp hemp z (mem_inter.mpr ⟨mem_inter.mpr ⟨hzA, hzB⟩, h⟩)
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hxz : x ≠ z := fun h => hzC (h ▸ hxC)
  have hyz : y ≠ z := fun h => hzC (h ▸ hyC)
  have hxD : IsDiagonal 6 x := (hS B hB).2.1 x hxB
  have hyD : IsDiagonal 6 y := (hS A hA).2.1 y hyA
  have hzD : IsDiagonal 6 z := (hS A hA).2.1 z hzA
  have hcxy : ¬ Cross x y := (hS C hC).2.2 x hxC y hyC
  have hcxz : ¬ Cross x z := (hS B hB).2.2 x hxB z hzB
  have hcyz : ¬ Cross y z := (hS A hA).2.2 y hyA z hzA
  obtain ⟨a, hay, haz, hAeq⟩ := third_of_card_three (hS A hA).1 hyA hzA hyz
  obtain ⟨b, hbx, hbz, hBeq⟩ := third_of_card_three (hS B hB).1 hxB hzB hxz
  obtain ⟨c, hcx, hcy, hCeq⟩ := third_of_card_three (hS C hC).1 hxC hyC hxy
  have haA : a ∈ A := by rw [hAeq]; simp
  have hbB : b ∈ B := by rw [hBeq]; simp
  have hcC : c ∈ C := by rw [hCeq]; simp
  have hax : a ≠ x := fun h => hxA (h ▸ haA)
  have hby : b ≠ y := fun h => hyB (h ▸ hbB)
  have hcz : c ≠ z := fun h => hzC (h ▸ hcC)
  have hcr_xa : Cross x a := by
    by_contra hnc
    exact no_four_noncrossing hxy hxz hax.symm hyz hay.symm haz.symm
      hxD hyD hzD ((hS A hA).2.1 a haA) hcxy hcxz hnc hcyz
      ((hS A hA).2.2 y hyA a haA) ((hS A hA).2.2 z hzA a haA)
  have hcr_yb : Cross y b := by
    by_contra hnc
    exact no_four_noncrossing hxy.symm hyz hby.symm hxz hbx.symm hbz.symm
      hyD hxD hzD ((hS B hB).2.1 b hbB) (fun h => hcxy (cross_symm h)) hcyz hnc hcxz
      ((hS B hB).2.2 x hxB b hbB) ((hS B hB).2.2 z hzB b hbB)
  have hcr_zc : Cross z c := by
    by_contra hnc
    exact no_four_noncrossing hxz.symm hyz.symm hcz.symm hxy hcx.symm hcy.symm
      hzD hxD hyD ((hS C hC).2.1 c hcC) (fun h => hcxz (cross_symm h))
      (fun h => hcyz (cross_symm h)) hnc hcxy
      ((hS C hC).2.2 x hxC c hcC) ((hS C hC).2.2 y hyC c hcC)
  have hab_ne : a ≠ b := fun h => (hS B hB).2.2 x hxB b hbB (h ▸ hcr_xa)
  have hbc_ne : b ≠ c := fun h => (hS C hC).2.2 y hyC c hcC (h ▸ hcr_yb)
  have hac_ne : a ≠ c := fun h => (hS C hC).2.2 x hxC c hcC (h ▸ hcr_xa)
  let Tstar : Finset (ℕ × ℕ) := {x, y, z}
  let Tdual : Finset (ℕ × ℕ) := {a, b, c}
  have hclassify : ∀ T ∈ S, T ∈ ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))) ∨ T = Tdual := by
    intro T hT
    have hTT := hS T hT
    by_cases hyzT : y ∈ T ∧ z ∈ T
    · rcases six_pair_unique hxy hxz hyz hxD hyD hzD hcxy hcxz hcyz
          (hS A hA) hyA hzA hxA hTT hyzT.1 hyzT.2 with rfl | rfl
      · left; simp [Tstar]
      · left; simp
    · by_cases hxzT : x ∈ T ∧ z ∈ T
      · rcases six_pair_unique hxy.symm hyz hxz hyD hxD hzD
            (fun h => hcxy (cross_symm h)) hcyz hcxz
            (hS B hB) hxB hzB hyB hTT hxzT.1 hxzT.2 with heq | rfl
        · left
          have hset : ({y, x, z} : Finset (ℕ × ℕ)) = Tstar := by
            ext w; simp [Tstar, or_left_comm]
          rw [heq, hset]; simp
        · left; simp
      · by_cases hxyT : x ∈ T ∧ y ∈ T
        · rcases six_pair_unique hxz.symm hyz.symm hxy hzD hxD hyD
              (fun h => hcxz (cross_symm h)) (fun h => hcyz (cross_symm h)) hcxy
              (hS C hC) hxC hyC hzC hTT hxyT.1 hxyT.2 with heq | rfl
          · left
            have hset : ({z, x, y} : Finset (ℕ × ℕ)) = Tstar := by
              ext w; simp [Tstar, or_comm, or_left_comm]
            rw [heq, hset]; simp
          · left; simp
        · right
          have hitA : y ∉ T → z ∉ T → a ∈ T := by
            intro hy0 hz0
            obtain ⟨u, hu⟩ := hinter T hT A hA
            obtain ⟨huT, huA⟩ := mem_inter.mp hu
            rw [hAeq] at huA
            simp only [mem_insert, mem_singleton] at huA
            rcases huA with rfl | rfl | rfl
            · exact False.elim (hy0 huT)
            · exact False.elim (hz0 huT)
            · exact huT
          have hitB : x ∉ T → z ∉ T → b ∈ T := by
            intro hx0 hz0
            obtain ⟨u, hu⟩ := hinter T hT B hB
            obtain ⟨huT, huB⟩ := mem_inter.mp hu
            rw [hBeq] at huB
            simp only [mem_insert, mem_singleton] at huB
            rcases huB with rfl | rfl | rfl
            · exact False.elim (hx0 huT)
            · exact False.elim (hz0 huT)
            · exact huT
          have hitC : x ∉ T → y ∉ T → c ∈ T := by
            intro hx0 hy0
            obtain ⟨u, hu⟩ := hinter T hT C hC
            obtain ⟨huT, huC⟩ := mem_inter.mp hu
            rw [hCeq] at huC
            simp only [mem_insert, mem_singleton] at huC
            rcases huC with rfl | rfl | rfl
            · exact False.elim (hx0 huT)
            · exact False.elim (hy0 huT)
            · exact huT
          have hnone_xyz : x ∉ T ∧ y ∉ T ∧ z ∉ T := by
            by_cases hx0 : x ∈ T
            · have hy0 : y ∉ T := fun hy0 => hxyT ⟨hx0, hy0⟩
              have hz0 : z ∉ T := fun hz0 => hxzT ⟨hx0, hz0⟩
              have haT : a ∈ T := hitA hy0 hz0
              exact False.elim (hTT.2.2 x hx0 a haT hcr_xa)
            · by_cases hy0 : y ∈ T
              · have hz0 : z ∉ T := fun hz0 => hyzT ⟨hy0, hz0⟩
                have hbT : b ∈ T := hitB hx0 hz0
                exact False.elim (hTT.2.2 y hy0 b hbT hcr_yb)
              · by_cases hz0 : z ∈ T
                · have hcT : c ∈ T := hitC hx0 hy0
                  exact False.elim (hTT.2.2 z hz0 c hcT hcr_zc)
                · exact ⟨hx0, hy0, hz0⟩
          have haT : a ∈ T := hitA hnone_xyz.2.1 hnone_xyz.2.2
          have hbT : b ∈ T := hitB hnone_xyz.1 hnone_xyz.2.2
          have hcT : c ∈ T := hitC hnone_xyz.1 hnone_xyz.2.1
          symm
          apply eq_of_subset_of_card_le
          · intro u hu
            simp only [Tdual, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · simp [Tdual, card_insert_of_notMem, hab_ne, hac_ne, hbc_ne, hTT.1]
  have hnot_both : ¬ (Tstar ∈ S ∧ Tdual ∈ S) := by
    rintro ⟨hs1, hs2⟩
    obtain ⟨u, hu⟩ := hinter Tstar hs1 Tdual hs2
    obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
    simp only [Tstar, Tdual, mem_insert, mem_singleton] at hu1 hu2
    rcases hu2 with rfl | rfl | rfl
    · rcases hu1 with h | h | h
      · exact hax h
      · exact hay h
      · exact haz h
    · rcases hu1 with h | h | h
      · exact hbx h
      · exact hby h
      · exact hbz h
    · rcases hu1 with h | h | h
      · exact hcx h
      · exact hcy h
      · exact hcz h
  have hcard4 : S.card ≤ 4 := by
    by_cases hdS : Tdual ∈ S
    · have hsS : Tstar ∉ S := fun hs => hnot_both ⟨hs, hdS⟩
      have hsub : S ⊆ ({Tdual, A, B, C} : Finset (Finset (ℕ × ℕ))) := by
        intro T hT
        rcases hclassify T hT with h4 | rfl
        · simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact False.elim (hsS hT)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · simp
      refine (card_le_card hsub).trans ?_
      calc
        ({Tdual, A, B, C} : Finset (Finset (ℕ × ℕ))).card ≤ ({A, B, C} : Finset _).card + 1 :=
          card_insert_le _ _
        _ ≤ ({B, C} : Finset _).card + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ ({C} : Finset _).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ = 4 := by simp
    · have hsub : S ⊆ ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))) := by
        intro T hT
        rcases hclassify T hT with h4 | rfl
        · exact h4
        · exact False.elim (hdS hT)
      refine (card_le_card hsub).trans ?_
      calc
        ({Tstar, A, B, C} : Finset (Finset (ℕ × ℕ))).card ≤ ({A, B, C} : Finset _).card + 1 :=
          card_insert_le _ _
        _ ≤ ({B, C} : Finset _).card + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ ≤ ({C} : Finset _).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
        _ = 4 := by simp
  have hc3 : (3 + 1) * catalan 3 = Nat.centralBinom 3 := succ_mul_catalan_eq_centralBinom 3
  have hcb3 : Nat.centralBinom 3 = 20 := by decide
  rw [show 6 - 3 = 3 by omega]
  omega

/-- Every intersecting family of triangulations of an `n`-gon (`n ≥ 4`) extends to a maximal
intersecting family. -/
private lemma extend_to_maximal {n : ℕ} (hn : 4 ≤ n) {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation n T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ M : Finset (Finset (ℕ × ℕ)), S ⊆ M ∧
      (∀ T ∈ M, IsTriangulation n T) ∧
      (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty) ∧
      (∀ T : Finset (ℕ × ℕ), IsTriangulation n T →
        (∀ U ∈ M, (T ∩ U).Nonempty) → T ∈ M) := by
  classical
  let U0 := ((range n) ×ˢ (range n)).powerset
  have hmemU0 : ∀ T : Finset (ℕ × ℕ), IsTriangulation n T → T ∈ U0 := by
    intro T hT
    apply mem_powerset.mpr
    intro d hd
    have hdiag := hT.2.1 d hd
    exact mem_product.mpr ⟨mem_range.mpr (hdiag.1.trans hdiag.2.1), mem_range.mpr hdiag.2.1⟩
  let F := U0.powerset.filter (fun M =>
    S ⊆ M ∧ (∀ T ∈ M, IsTriangulation n T) ∧ (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty))
  have hSF : S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (fun T hT => hmemU0 T (hS T hT)), Subset.rfl, hS, hinter⟩
  obtain ⟨M, hMF, hmax⟩ := exists_max_image F card ⟨S, hSF⟩
  obtain ⟨hMU0, hSM, hM, hMM⟩ := mem_filter.mp hMF
  refine ⟨M, hSM, hM, hMM, ?_⟩
  intro T hT hTM
  by_contra hnot
  have hself : (T ∩ T).Nonempty := by
    rw [inter_self]
    exact card_pos.mp (by have := hT.1; omega)
  have hins : insert T M ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hmemU0 T hT, mem_powerset.mp hMU0⟩),
      hSM.trans (subset_insert _ _), ?_, ?_⟩
    · intro U hU
      rcases mem_insert.mp hU with rfl | hUM
      · exact hT
      · exact hM U hUM
    · intro U hU V hV
      rcases mem_insert.mp hU with rfl | hUM
      · rcases mem_insert.mp hV with rfl | hVM
        · exact hself
        · exact hTM V hVM
      · rcases mem_insert.mp hV with rfl | hVM
        · rw [inter_comm]
          exact hTM U hUM
        · exact hMM U hUM V hVM
  have hle := hmax (insert T M) hins
  rw [card_insert_of_notMem hnot] at hle
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_114646.main := by
  intro h1 h2 n hn S hS hinter
  by_cases hn7 : 7 ≤ n
  · obtain ⟨M, hSM, hM, hMM, hmax⟩ := extend_to_maximal hn hS hinter
    apply (card_le_card hSM).trans
    by_cases hstar : ∃ d : ℕ × ℕ, ∀ T ∈ M, d ∈ T
    · exact h1 n hn M hM hstar
    · exact h2 n hn7 M hM hMM hmax hstar
  · have hn_small : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn_small with rfl | rfl | rfl
    · exact h1 4 (by omega) S hS (four_has_common hS hinter)
    · exact h1 5 (by omega) S hS (five_has_common hS hinter)
    · by_cases hstar : ∃ d : ℕ × ℕ, ∀ T ∈ S, d ∈ T
      · exact h1 6 (by omega) S hS hstar
      · exact six_nontrivial_bound hS hinter hstar

end OMA.R_mo_114646_R3

-- Adapted from proofs/mo-114646.R3.H1.lean.
namespace Child0

/-!
# Proof of mo-114646.R3.H1: Star bound for intersecting families of triangulations

Credit: @bigdegenenergy

We prove `OMA.R_mo_114646_R3.H1`: every family `S` of triangulations of a convex `n`-gon (`n ≥ 4`)
sharing a common diagonal `d` has cardinality at most `catalan (n - 3)`.

The proof has three self-contained parts:
1. **Catalan log-convexity** (`q4`): for `a, b ≥ 1`, `catalan a * catalan b ≤ catalan (a + b - 1)`,
   derived from `(k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k`.
2. **Upper bound on all triangulations** (`q10`): any family of triangulations
   of a convex `n`-gon (`n ≥ 2`) has size at most `catalan (n - 2)`, proved by strong induction
   decomposing each triangulation at the q5 `v ∈ {1, …, n - 2}` of the triangle on edge `(0, n - 1)`.
3. **Diagonal splitting**: any triangulation containing `d = (a, b)` splits injectively into
   sub-triangulations of a `(b - a + 1)`-gon and an `(n - (b - a) + 1)`-gon, giving
   `S.card ≤ catalan (m₁ - 2) * catalan (m₂ - 2) ≤ catalan (n - 3)`.
-/

section

open OMA.S_mo_114646
open Finset

private lemma q0 (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨⟨a, b⟩, habT, hmin⟩ := exists_min_image T (fun d => d.2 - d.1) hne
      have hab : IsDiagonal n (a, b) := hD (a, b) habT
      let k : ℕ := b - a - 1
      have hk : 1 ≤ k ∧ n - k < n ∧ 3 ≤ n - k := by
        simp only [IsDiagonal, k] at hab ⊢
        omega
      let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
      let φ : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      let E := T.erase (a, b)
      have hout : ∀ d ∈ E, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        rintro ⟨x, y⟩ hd
        have hd_ne : (x, y) ≠ (a, b) := ne_of_mem_erase hd
        have hdT : (x, y) ∈ T := mem_of_mem_erase hd
        have hdiag := hD (x, y) hdT
        have hnc := hC (a, b) habT (x, y) hdT
        have hspan : b - a ≤ y - x := hmin (x, y) hdT
        simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at hab hdiag hnc hd_ne hspan ⊢
        omega
      have hinj : Set.InjOn φ E := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        simp only [φ, g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
        split_ifs at heq <;> omega
      have hφD : ∀ d ∈ E.image φ, IsDiagonal (n - k) d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := mem_image.mp hd
        have ho := hout (x, y) hxyE
        have hne_ab : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
        have hdiag := hD (x, y) (mem_of_mem_erase hxyE)
        simp only [IsDiagonal, φ, g, k, ne_eq, Prod.mk.injEq] at hab hdiag hne_ab ho ⊢
        split_ifs <;> omega
      have hφC : ∀ d ∈ E.image φ, ∀ e ∈ E.image φ, ¬ Cross d e := by
        intro d hd e he hcr
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        have hnc := hC (x1, y1) (mem_of_mem_erase h1) (x2, y2) (mem_of_mem_erase h2)
        apply hnc
        have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
            g u < g v → u < v := by
          intro u v hu hv hlt
          dsimp only [g, k] at hlt
          split_ifs at hlt <;> omega
        rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
            mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
        · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
            mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
      have hcard_img : (E.image φ).card ≤ (n - k) - 3 := ih (n - k) hk.2.1 (E.image φ) hφD hφC
      have hcard_eq : (E.image φ).card = E.card := card_image_of_injOn hinj
      have herase : E.card + 1 = T.card := card_erase_add_one habT
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma q1 (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have h3 := Nat.succ_mul_centralBinom_succ k
  have h4 : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc (k + 1) * ((k + 2) * catalan (k + 1))
        = (k + 1) * (k + 1).centralBinom := by rw [← h1]
      _ = 2 * (2 * k + 1) * k.centralBinom := h3
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← h2]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h4

private lemma q2 {k m : ℕ} (hkm : k ≤ m) :
    catalan (k + 1) * catalan m ≤ catalan k * catalan (m + 1) := by
  have hk := q1 k
  have hm := q1 m
  have hpos : 0 < (k + 2) * (m + 2) := by positivity
  suffices h : catalan (k + 1) * catalan m * ((k + 2) * (m + 2)) ≤
      catalan k * catalan (m + 1) * ((k + 2) * (m + 2)) from
    Nat.le_of_mul_le_mul_right h hpos
  have h1 : catalan (k + 1) * catalan m * ((k + 2) * (m + 2)) =
      (2 * (2 * k + 1) * (m + 2)) * (catalan k * catalan m) := by
    calc catalan (k + 1) * catalan m * ((k + 2) * (m + 2))
        = ((k + 2) * catalan (k + 1)) * catalan m * (m + 2) := by ring
      _ = (2 * (2 * k + 1) * catalan k) * catalan m * (m + 2) := by rw [hk]
      _ = (2 * (2 * k + 1) * (m + 2)) * (catalan k * catalan m) := by ring
  have h2 : catalan k * catalan (m + 1) * ((k + 2) * (m + 2)) =
      (2 * (2 * m + 1) * (k + 2)) * (catalan k * catalan m) := by
    calc catalan k * catalan (m + 1) * ((k + 2) * (m + 2))
        = catalan k * ((m + 2) * catalan (m + 1)) * (k + 2) := by ring
      _ = catalan k * (2 * (2 * m + 1) * catalan m) * (k + 2) := by rw [hm]
      _ = (2 * (2 * m + 1) * (k + 2)) * (catalan k * catalan m) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by nlinarith)

private lemma q3 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  induction a generalizing b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [catalan_one]
    | succ j =>
      calc catalan (j + 1 + 1) * catalan b
          ≤ catalan (j + 1) * catalan (b + 1) := q2 (by omega)
        _ ≤ catalan (j + 1 + (b + 1) - 1) := ih (by omega) (by omega)
        _ = catalan (j + 1 + 1 + b - 1) := by congr 1; omega

private lemma q4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  rcases le_total a b with hab | hba
  · exact q3 ha hab
  · rw [mul_comm, add_comm]
    exact q3 hb hba

private def q5 (n : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (insert 1 ((range (n - 1)).filter (fun w => (0, w) ∈ T))).max' (insert_nonempty _ _)

private lemma q6 {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T) :
    1 ≤ q5 n T ∧ q5 n T ≤ n - 2 ∧
    (q5 n T = 1 ∨ (0, q5 n T) ∈ T) ∧
    (q5 n T = n - 2 ∨ (q5 n T, n - 1) ∈ T) ∧
    (∀ e ∈ T, e.2 ≤ q5 n T ∨ q5 n T ≤ e.1) := by
  let A := insert 1 ((range (n - 1)).filter (fun w => (0, w) ∈ T))
  have hne : A.Nonempty := insert_nonempty _ _
  have hv_mem : q5 n T ∈ A := max'_mem A hne
  have hv_ge : 1 ≤ q5 n T := le_max' A 1 (mem_insert_self _ _)
  have hv_or : q5 n T = 1 ∨ (0, q5 n T) ∈ T := by
    rcases mem_insert.mp hv_mem with h1 | hf
    · exact Or.inl h1
    · exact Or.inr (mem_filter.mp hf).2
  have hv_le : q5 n T ≤ n - 2 := by
    rcases hv_or with h1 | hmem
    · omega
    · have hdiag := hT.2.1 (0, q5 n T) hmem
      simp only [IsDiagonal, true_and] at hdiag
      omega
  have hzero_le : ∀ w : ℕ, (0, w) ∈ T → w ≤ q5 n T := by
    intro w hw
    have hdiag := hT.2.1 (0, w) hw
    simp only [IsDiagonal, true_and] at hdiag
    have hwA : w ∈ A := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩)
    exact le_max' A w hwA
  have hno_straddle : ∀ e ∈ T, e.2 ≤ q5 n T ∨ q5 n T ≤ e.1 := by
    rintro ⟨x, y⟩ he
    have hdiag := hT.2.1 (x, y) he
    simp only [IsDiagonal] at hdiag
    by_contra h
    push Not at h
    rcases hv_or with hv1 | hvT
    · have hx0 : x = 0 := by omega
      subst hx0
      have := hzero_le y he
      omega
    · by_cases hx0 : x = 0
      · subst hx0
        have := hzero_le y he
        omega
      · have hcr : Cross (0, q5 n T) (x, y) := Or.inl ⟨by omega, h.2, h.1⟩
        exact hT.2.2 (0, q5 n T) hvT (x, y) he hcr
  have hright : q5 n T = n - 2 ∨ (q5 n T, n - 1) ∈ T := by
    by_contra h
    push Not at h
    obtain ⟨hne2, hnotmem⟩ := h
    have hdiag_vn : IsDiagonal n (q5 n T, n - 1) := by
      simp only [IsDiagonal]
      omega
    have hcard_ins : (insert (q5 n T, n - 1) T).card = n - 2 := by
      rw [card_insert_of_notMem hnotmem, hT.1]
      omega
    have hcross_some : ∃ e ∈ T, Cross (q5 n T, n - 1) e := by
      by_contra! hnc
      have hle : (insert (q5 n T, n - 1) T).card ≤ n - 3 := by
        apply q0
        · intro d hd
          rcases mem_insert.mp hd with rfl | hdT
          · exact hdiag_vn
          · exact hT.2.1 d hdT
        · intro d hd e he
          rcases mem_insert.mp hd with rfl | hdT
          · rcases mem_insert.mp he with rfl | heT
            · simp [Cross]
            · exact hnc e heT
          · rcases mem_insert.mp he with rfl | heT
            · intro hcr
              rcases hcr with h1 | h1
              · exact hnc d hdT (Or.inr h1)
              · exact hnc d hdT (Or.inl h1)
            · exact hT.2.2 d hdT e heT
      omega
    obtain ⟨⟨x, y⟩, heT, hcr⟩ := hcross_some
    have hdiag_e := hT.2.1 (x, y) heT
    have hstr := hno_straddle (x, y) heT
    simp only [IsDiagonal, Cross] at hdiag_e hcr
    omega
  exact ⟨hv_ge, hv_le, hv_or, hright, hno_straddle⟩

private def q7 (v : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun e => e.2 ≤ v ∧ e ≠ (0, v))

private def q8 (n v : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (T.filter (fun e => v ≤ e.1 ∧ e ≠ (v, n - 1))).image (fun e => (e.1 - v, e.2 - v))

private lemma q9 {n v : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) (hv : q5 n T = v) :
    IsTriangulation (v + 1) (q7 v T) ∧
    IsTriangulation (n - v) (q8 n v T) ∧
    T = (if v = 1 then ∅ else {(0, v)}) ∪
        (if v = n - 2 then ∅ else {(v, n - 1)}) ∪
        q7 v T ∪
        (q8 n v T).image (fun e => (e.1 + v, e.2 + v)) := by
  have hp := q6 hn hT
  rw [hv] at hp
  obtain ⟨hv1, hvn2, hLedge, hRedge, hno⟩ := hp
  let EL := q7 v T
  let ER := T.filter (fun e => v ≤ e.1 ∧ e ≠ (v, n - 1))
  let IL : Finset (ℕ × ℕ) := if v = 1 then ∅ else {(0, v)}
  let IR : Finset (ℕ × ℕ) := if v = n - 2 then ∅ else {(v, n - 1)}
  have hEL_D : ∀ d ∈ EL, IsDiagonal (v + 1) d := by
    rintro ⟨x, y⟩ hd
    obtain ⟨hdT, hle, hne⟩ := mem_filter.mp hd
    have hdiag := hT.2.1 (x, y) hdT
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hdiag hne ⊢
    omega
  have hEL_C : ∀ d ∈ EL, ∀ e ∈ EL, ¬ Cross d e := by
    intro d hd e he
    exact hT.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
  have hEL_le : EL.card ≤ (v + 1) - 3 := q0 (v + 1) EL hEL_D hEL_C
  have hshift_inj : Set.InjOn (fun e : ℕ × ℕ => (e.1 - v, e.2 - v)) ER := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have h1' := mem_filter.mp h1
    have h2' := mem_filter.mp h2
    have hd1 := hT.2.1 (x1, y1) h1'.1
    have hd2 := hT.2.1 (x2, y2) h2'.1
    simp only [IsDiagonal, Prod.mk.injEq] at hd1 hd2 heq ⊢
    omega
  have hR_D : ∀ d ∈ q8 n v T, IsDiagonal (n - v) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hxyT, hge, hne⟩ := mem_filter.mp hxy
    have hdiag := hT.2.1 (x, y) hxyT
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hdiag hne ⊢
    omega
  have hR_C : ∀ d ∈ q8 n v T, ∀ e ∈ q8 n v T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have h1' := mem_filter.mp h1
    have h2' := mem_filter.mp h2
    have hd1 := hT.2.1 (x1, y1) h1'.1
    have hd2 := hT.2.1 (x2, y2) h2'.1
    apply hT.2.2 (x1, y1) h1'.1 (x2, y2) h2'.1
    simp only [IsDiagonal, Cross] at hd1 hd2 hcr ⊢
    omega
  have hR_le : (q8 n v T).card ≤ (n - v) - 3 :=
    q0 (n - v) (q8 n v T) hR_D hR_C
  have hR_card_eq : (q8 n v T).card = ER.card := card_image_of_injOn hshift_inj
  have hER_roundtrip : (q8 n v T).image (fun e => (e.1 + v, e.2 + v)) = ER := by
    ext ⟨x, y⟩
    simp only [q8, mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨x', y'⟩, hxy', hab⟩, hxy⟩
      have hx' := mem_filter.mp hxy'
      have hd' := hT.2.1 (x', y') hx'.1
      simp only [IsDiagonal, Prod.mk.injEq] at hd' hab hxy
      have : (x', y') = (x, y) := by ext <;> omega
      rwa [← this]
    · intro hxy
      have hx := mem_filter.mp hxy
      have hd := hT.2.1 (x, y) hx.1
      simp only [IsDiagonal] at hd
      refine ⟨(x - v, y - v), ⟨(x, y), hxy, rfl⟩, ?_⟩
      ext <;> omega
  have hIL_sub : IL ⊆ T := by
    intro d hd
    dsimp only [IL] at hd
    split_ifs at hd with h1
    · simp at hd
    · rw [mem_singleton.mp hd]
      exact hLedge.resolve_left h1
  have hIR_sub : IR ⊆ T := by
    intro d hd
    dsimp only [IR] at hd
    split_ifs at hd with h2
    · simp at hd
    · rw [mem_singleton.mp hd]
      exact hRedge.resolve_left h2
  have hunion : T = IL ∪ IR ∪ EL ∪ ER := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hdiag := hT.2.1 (x, y) hxy
      simp only [IsDiagonal] at hdiag
      rcases hno (x, y) hxy with hle | hge
      · by_cases heq : (x, y) = (0, v)
        · have hvne1 : v ≠ 1 := by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            omega
          simp [IL, hvne1, heq]
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxy, hle, heq⟩))
      · by_cases heq : (x, y) = (v, n - 1)
        · have hvnen2 : v ≠ n - 2 := by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            omega
          simp [IR, hvnen2, heq]
        · exact mem_union_right _ (mem_filter.mpr ⟨hxy, hge, heq⟩)
    · intro hxy
      rcases mem_union.mp hxy with h1 | hER
      · rcases mem_union.mp h1 with h2 | hEL
        · rcases mem_union.mp h2 with hIL | hIR
          · exact hIL_sub hIL
          · exact hIR_sub hIR
        · exact (mem_filter.mp hEL).1
      · exact (mem_filter.mp hER).1
  have hcard_le_sum : T.card ≤ IL.card + IR.card + EL.card + ER.card := by
    rw [hunion]
    calc (IL ∪ IR ∪ EL ∪ ER).card
        ≤ (IL ∪ IR ∪ EL).card + ER.card := card_union_le _ _
      _ ≤ (IL ∪ IR).card + EL.card + ER.card := by gcongr; exact card_union_le _ _
      _ ≤ IL.card + IR.card + EL.card + ER.card := by gcongr; exact card_union_le _ _
  have hIL_card : IL.card = if v = 1 then 0 else 1 := by
    dsimp only [IL]; split_ifs <;> simp
  have hIR_card : IR.card = if v = n - 2 then 0 else 1 := by
    dsimp only [IR]; split_ifs <;> simp
  have hEL_eq : EL.card = (v + 1) - 3 := by
    have := hT.1
    split_ifs at hIL_card hIR_card <;> omega
  have hR_eq : (q8 n v T).card = (n - v) - 3 := by
    have := hT.1
    split_ifs at hIL_card hIR_card <;> omega
  refine ⟨⟨hEL_eq, hEL_D, hEL_C⟩, ⟨hR_eq, hR_D, hR_C⟩, ?_⟩
  rw [hER_roundtrip]
  exact hunion

private lemma q10 (n : ℕ) (hn : 2 ≤ n)
    (S : Finset (Finset (ℕ × ℕ))) (hS : ∀ T ∈ S, IsTriangulation n T) :
    S.card ≤ catalan (n - 2) := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hn4 : 4 ≤ n
    · have hmaps : ∀ T ∈ S, q5 n T - 1 ∈ range (n - 2) := by
        intro T hT
        have hp := q6 hn4 (hS T hT)
        exact mem_range.mpr (by omega)
      have hcard_sum : S.card = ∑ i ∈ range (n - 2), (S.filter (fun T => q5 n T - 1 = i)).card :=
        card_eq_sum_card_fiberwise hmaps
      have hcat : catalan (n - 2) = ∑ i ∈ range (n - 2), catalan i * catalan (n - 3 - i) := by
        have hsucc := catalan_succ (n - 3)
        rw [show n - 3 + 1 = n - 2 by omega] at hsucc
        rw [hsucc, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - 3 - i)),
          show (n - 3).succ = n - 2 by omega]
      rw [hcard_sum, hcat]
      apply sum_le_sum
      intro i hi
      have hi_lt : i < n - 2 := mem_range.mp hi
      let v : ℕ := i + 1
      let Sv := S.filter (fun T => q5 n T - 1 = i)
      let SL := Sv.image (q7 v)
      let SR := Sv.image (q8 n v)
      have hv_eq : ∀ T ∈ Sv, q5 n T = v := by
        intro T hT
        obtain ⟨hTS, hfi⟩ := mem_filter.mp hT
        have hp := q6 hn4 (hS T hTS)
        omega
      have hSL_tri : ∀ T' ∈ SL, IsTriangulation (v + 1) T' := by
        intro T' hT'
        obtain ⟨T, hTSv, rfl⟩ := mem_image.mp hT'
        exact (q9 hn4 (hS T (mem_filter.mp hTSv).1) (hv_eq T hTSv)).1
      have hSR_tri : ∀ T' ∈ SR, IsTriangulation (n - v) T' := by
        intro T' hT'
        obtain ⟨T, hTSv, rfl⟩ := mem_image.mp hT'
        exact (q9 hn4 (hS T (mem_filter.mp hTSv).1) (hv_eq T hTSv)).2.1
      have hinj : Set.InjOn (fun T => (q7 v T, q8 n v T)) Sv := by
        intro T1 h1 T2 h2 heq
        obtain ⟨hL, hR⟩ := Prod.mk.inj heq
        have hr1 := (q9 hn4 (hS T1 (mem_filter.mp h1).1) (hv_eq T1 h1)).2.2
        have hr2 := (q9 hn4 (hS T2 (mem_filter.mp h2).1) (hv_eq T2 h2)).2.2
        rw [hr1, hr2, hL, hR]
      have hsub : Sv.image (fun T => (q7 v T, q8 n v T)) ⊆ SL ×ˢ SR := by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
      have hSL_le : SL.card ≤ catalan i := by
        have := ih (v + 1) (by omega) (by omega) SL hSL_tri
        rwa [show v + 1 - 2 = i by omega] at this
      have hSR_le : SR.card ≤ catalan (n - 3 - i) := by
        have := ih (n - v) (by omega) (by omega) SR hSR_tri
        rwa [show n - v - 2 = n - 3 - i by omega] at this
      calc Sv.card
          = (Sv.image (fun T => (q7 v T, q8 n v T))).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (SL ×ˢ SR).card := card_le_card hsub
        _ = SL.card * SR.card := card_product SL SR
        _ ≤ catalan i * catalan (n - 3 - i) := Nat.mul_le_mul hSL_le hSR_le
    · have hsub : S ⊆ {∅} := by
        intro T hT
        have hc : T.card = 0 := by
          have := (hS T hT).1
          omega
        exact mem_singleton.mpr (card_eq_zero.mp hc)
      have h1 : S.card ≤ 1 := by
        calc S.card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := card_le_card hsub
          _ = 1 := by simp
      have hn23 : n = 2 ∨ n = 3 := by omega
      rcases hn23 with rfl | rfl
      · simpa [catalan_zero] using h1
      · simpa [catalan_one] using h1

private def q11 (a b : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((T.erase (a, b)).filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)).image (fun e => (e.1 - a, e.2 - a))

private def q12 (a b : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  let k := b - a - 1
  let g := fun z => if z ≤ a then z else z - k
  ((T.erase (a, b)).filter (fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b))).image (fun e => (g e.1, g e.2))

private lemma q13 {n a b : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) (habT : (a, b) ∈ T) :
    IsTriangulation (b - a + 1) (q11 a b T) ∧
    IsTriangulation (n - (b - a - 1)) (q12 a b T) ∧
    T = insert (a, b)
      ((q11 a b T).image (fun e => (e.1 + a, e.2 + a)) ∪
       (q12 a b T).image (fun e =>
         (if e.1 ≤ a then e.1 else e.1 + (b - a - 1),
          if e.2 ≤ a then e.2 else e.2 + (b - a - 1)))) := by
  have hab : IsDiagonal n (a, b) := hT.2.1 (a, b) habT
  let k : ℕ := b - a - 1
  let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
  let ginv : ℕ → ℕ := fun z => if z ≤ a then z else z + k
  let E := T.erase (a, b)
  let E1 := E.filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)
  let E2 := E.filter (fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b))
  have hE2_out : ∀ e ∈ E2, (e.1 ≤ a ∨ b ≤ e.1) ∧ (e.2 ≤ a ∨ b ≤ e.2) := by
    rintro ⟨x, y⟩ he
    obtain ⟨heE, hnot⟩ := mem_filter.mp he
    have heT : (x, y) ∈ T := mem_of_mem_erase heE
    have hdiag := hT.2.1 (x, y) heT
    have hnc := hT.2.2 (a, b) habT (x, y) heT
    simp only [IsDiagonal, Cross] at hab hdiag hnc ⊢
    omega
  have h1_inj : Set.InjOn (fun e : ℕ × ℕ => (e.1 - a, e.2 - a)) E1 := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    have hd1 := hT.2.1 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
    have hd2 := hT.2.1 (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    simp only [IsDiagonal, Prod.mk.injEq] at hd1 hd2 heq ⊢
    omega
  have h2_inj : Set.InjOn (fun e : ℕ × ℕ => (g e.1, g e.2)) E2 := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have ho1 := hE2_out (x1, y1) h1
    have ho2 := hE2_out (x2, y2) h2
    simp only [g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
    split_ifs at heq <;> omega
  have h1_D : ∀ d ∈ q11 a b T, IsDiagonal (b - a + 1) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hxyE, hin⟩ := mem_filter.mp hxy
    have hne : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
    have hdiag := hT.2.1 (x, y) (mem_of_mem_erase hxyE)
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hab hdiag hne hin ⊢
    omega
  have h1_C : ∀ d ∈ q11 a b T, ∀ e ∈ q11 a b T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    have hd1 := hT.2.1 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
    have hd2 := hT.2.1 (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    apply hT.2.2 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
      (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    simp only [IsDiagonal, Cross] at hd1 hd2 hcr ⊢
    omega
  have h2_D : ∀ d ∈ q12 a b T, IsDiagonal (n - k) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    have ho := hE2_out (x, y) hxy
    have hxyE := (mem_filter.mp hxy).1
    have hne : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
    have hdiag := hT.2.1 (x, y) (mem_of_mem_erase hxyE)
    simp only [IsDiagonal, k, ne_eq, Prod.mk.injEq] at hab hdiag hne ho ⊢
    split_ifs <;> omega
  have h2_C : ∀ d ∈ q12 a b T, ∀ e ∈ q12 a b T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have ho1 := hE2_out (x1, y1) h1
    have ho2 := hE2_out (x2, y2) h2
    apply hT.2.2 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
      (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
        g u < g v → u < v := by
      intro u v hu hv hlt
      dsimp only [g, k] at hlt
      split_ifs at hlt <;> omega
    rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
        mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
    · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
        mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
  have h1_le : (q11 a b T).card ≤ (b - a + 1) - 3 :=
    q0 (b - a + 1) (q11 a b T) h1_D h1_C
  have h2_le : (q12 a b T).card ≤ (n - k) - 3 :=
    q0 (n - k) (q12 a b T) h2_D h2_C
  have h1_card : (q11 a b T).card = E1.card := card_image_of_injOn h1_inj
  have h2_card : (q12 a b T).card = E2.card := card_image_of_injOn h2_inj
  have hE_sum : E1.card + E2.card = E.card :=
    card_filter_add_card_filter_not (fun e : ℕ × ℕ => a ≤ e.1 ∧ e.2 ≤ b)
  have hE_card : E.card + 1 = T.card := card_erase_add_one habT
  have h1_eq : (q11 a b T).card = (b - a + 1) - 3 := by
    have := hT.1
    simp only [IsDiagonal] at hab ⊢
    omega
  have h2_eq : (q12 a b T).card = (n - k) - 3 := by
    have := hT.1
    simp only [IsDiagonal, k] at hab ⊢
    omega
  have hrt1 : (q11 a b T).image (fun e => (e.1 + a, e.2 + a)) = E1 := by
    ext ⟨x, y⟩
    simp only [q11, mem_image]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨x', y'⟩, hxy', huv⟩, hxy⟩
      have h' := (mem_filter.mp hxy').2
      have hd' := hT.2.1 (x', y') (mem_of_mem_erase (mem_filter.mp hxy').1)
      simp only [IsDiagonal, Prod.mk.injEq] at hd' huv hxy
      have : (x', y') = (x, y) := by ext <;> omega
      rwa [← this]
    · intro hxy
      have h' := (mem_filter.mp hxy).2
      have hd := hT.2.1 (x, y) (mem_of_mem_erase (mem_filter.mp hxy).1)
      simp only [IsDiagonal] at hd
      refine ⟨(x - a, y - a), ⟨(x, y), hxy, rfl⟩, ?_⟩
      ext <;> omega
  have hrt2 : (q12 a b T).image (fun e => (ginv e.1, ginv e.2)) = E2 := by
    ext ⟨x, y⟩
    simp only [q12, mem_image]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨x', y'⟩, hxy', huv⟩, hxy⟩
      have ho := hE2_out (x', y') hxy'
      simp only [ginv, k, Prod.mk.injEq] at ho huv hxy
      have : (x', y') = (x, y) := by
        ext <;> (split_ifs at huv hxy <;> omega)
      rwa [← this]
    · intro hxy
      have ho := hE2_out (x, y) hxy
      refine ⟨(g x, g y), ⟨(x, y), hxy, rfl⟩, ?_⟩
      simp only [ginv, g, k]
      ext <;> (split_ifs <;> omega)
  refine ⟨⟨h1_eq, h1_D, h1_C⟩, ⟨h2_eq, h2_D, h2_C⟩, ?_⟩
  change T = insert (a, b) ((q11 a b T).image (fun e => (e.1 + a, e.2 + a)) ∪
    (q12 a b T).image (fun e => (ginv e.1, ginv e.2)))
  rw [hrt1, hrt2]
  have hE_union : E1 ∪ E2 = E :=
    filter_union_filter_not_eq (p := fun e : ℕ × ℕ => a ≤ e.1 ∧ e.2 ≤ b) E
  rw [hE_union, insert_erase habT]

end

theorem result : OMA.R_mo_114646_R3.H1 := by
  intro n hn S hS ⟨⟨a, b⟩, hd⟩
  open OMA.S_mo_114646 Finset in
  by_cases hne : S.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have hab : IsDiagonal n (a, b) := (hS T₀ hT₀).2.1 (a, b) (hd T₀ hT₀)
    let m1 : ℕ := b - a + 1
    let m2 : ℕ := n - (b - a - 1)
    have hm : 3 ≤ m1 ∧ 3 ≤ m2 ∧ (m1 - 2) + (m2 - 2) - 1 = n - 3 := by
      simp only [IsDiagonal, m1, m2] at hab ⊢
      omega
    let S1 := S.image (q11 a b)
    let S2 := S.image (q12 a b)
    have hS1 : ∀ T' ∈ S1, IsTriangulation m1 T' := by
      intro T' hT'
      obtain ⟨T, hTS, rfl⟩ := mem_image.mp hT'
      exact (q13 (hS T hTS) (hd T hTS)).1
    have hS2 : ∀ T' ∈ S2, IsTriangulation m2 T' := by
      intro T' hT'
      obtain ⟨T, hTS, rfl⟩ := mem_image.mp hT'
      exact (q13 (hS T hTS) (hd T hTS)).2.1
    have hinj : Set.InjOn (fun T => (q11 a b T, q12 a b T)) S := by
      intro T1 h1 T2 h2 heq
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj heq
      have hr1 := (q13 (hS T1 h1) (hd T1 h1)).2.2
      have hr2 := (q13 (hS T2 h2) (hd T2 h2)).2.2
      rw [hr1, hr2, h1eq, h2eq]
    have hsub : S.image (fun T => (q11 a b T, q12 a b T)) ⊆ S1 ×ˢ S2 := by
      intro p hp
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
    calc S.card
        = (S.image (fun T => (q11 a b T, q12 a b T))).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (S1 ×ˢ S2).card := card_le_card hsub
      _ = S1.card * S2.card := card_product S1 S2
      _ ≤ catalan (m1 - 2) * catalan (m2 - 2) :=
          Nat.mul_le_mul (q10 m1 (by omega) S1 hS1)
            (q10 m2 (by omega) S2 hS2)
      _ ≤ catalan ((m1 - 2) + (m2 - 2) - 1) := q4 (by omega) (by omega)
      _ = catalan (n - 3) := by rw [hm.2.2]
  · simp [not_nonempty_iff_eq_empty.mp hne]

end Child0

-- Adapted from proofs/mo-114646.R3.H2.lean.
namespace Child1

-- Step mo-114646.R3.H2: hypothesis H2 of reduction mo-114646.R3
-- Credit: @damred

/-!
# Intersecting triangulations: the sharp Catalan bound

Source: Gil Kalai and Karen Meagher's problem,
https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations

For n ≥ 7 we prove the bound directly, without needing the extra maximality
and non-star hypotheses. The small polygons and the reduction to this step
were handled in the merged reduction R3. All counting and extremal lemmas
used below are proved in this file.

The main combinatorial argument builds on the December 14, 2026 desk notes
by @mariebks (triang_comp and audit_ears) on the parent problem, including
the private-member argument, short-chord promotions, cavity counts,
walk bounds, and long-chord product induction. The compression of adjacent
ears comes from Leader and Tan, arXiv:2610.39116, Lemma 8. We supply a
different elementary proof of the disjoint-ear product estimate, using
finite differences and the first two factorial moments instead of invoking
a general weighted intersection theorem. Geometry lemmas adapted from
the merged reductions are individually identified below.

Guide:

* Encode a triangulation by its exact interior ear trace and its exterior
  chords relative to a cut. Maximality of the exterior chord count makes
  the classes disjoint even when the cut is removed.
* A walk cone computes the sizes of these classes. In particular the
  unrestricted and cut-containing populations have the same nonnegative
  basis coefficients with the walk length changed by two.
* Delete a shortest non-ear witness. If it is short, use a finite lottery
  with local transfers of deficits. For longer witnesses, induct on a
  stronger product estimate for two cross-intersecting families.
* With only ears left, compress a boundary pair of adjacent ears whenever
  possible. For disjoint ears, large pivotal populations would force a
  second moment exceeding the count of simultaneous ear pairs. Finally
  use the proper-subset estimate to remove each ear of the complete cycle
  in turn. The smaller cycles use sharper estimates on maximal traces.

All finite computations here use kernel reduction.
-/

open Finset OMA.S_mo_114646
open scoped BigOperators Classical

namespace TriangEKR

noncomputable section

/-! ### Triangulations and the maximal noncrossing size -/

section

abbrev D := ℕ × ℕ
abbrev Tr := Finset D
abbrev Fam := Finset Tr

def tr (n : ℕ) : Fam :=
  (((range n) ×ˢ (range n)).powerset).filter (IsTriangulation n)

@[simp] lemma mem_tr {T : Tr} {n : ℕ} : T ∈ tr n ↔ IsTriangulation n T := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
  intro d hd
  obtain ⟨hlt, hlt', -⟩ := h.2.1 d hd
  exact mem_product.mpr ⟨mem_range.mpr (hlt.trans hlt'), mem_range.mpr hlt'⟩

def fibre (n : ℕ) (A : Tr) : Fam := {T ∈ tr n | A ⊆ T}

@[simp] lemma mem_fibre {n : ℕ} {A T : Tr} :
    T ∈ fibre n A ↔ IsTriangulation n T ∧ A ⊆ T := by simp [fibre]

-- Adapted from @bigdegenenergy's merged reduction mo-114646.R3.
lemma cross_symm {d e : ℕ × ℕ} (h : Cross d e) : Cross e d := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Every pairwise non-crossing set of diagonals of a convex `n`-gon has cardinality at most
`n - 3`, proved by compressing the interior vertices of a minimal-span diagonal. -/
lemma noncrossing_card_le (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨⟨a, b⟩, habT, hmin⟩ := exists_min_image T (fun d => d.2 - d.1) hne
      have hab : IsDiagonal n (a, b) := hD (a, b) habT
      let k : ℕ := b - a - 1
      have hk : 1 ≤ k ∧ n - k < n ∧ 3 ≤ n - k := by
        simp only [IsDiagonal, k] at hab ⊢
        omega
      let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
      let φ : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      let E := T.erase (a, b)
      have hout : ∀ d ∈ E, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        rintro ⟨x, y⟩ hd
        have hd_ne : (x, y) ≠ (a, b) := ne_of_mem_erase hd
        have hdT : (x, y) ∈ T := mem_of_mem_erase hd
        have hdiag := hD (x, y) hdT
        have hnc := hC (a, b) habT (x, y) hdT
        have hspan : b - a ≤ y - x := hmin (x, y) hdT
        simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at hab hdiag hnc hd_ne hspan ⊢
        omega
      have hinj : Set.InjOn φ E := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        simp only [φ, g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
        split_ifs at heq <;> omega
      have hφD : ∀ d ∈ E.image φ, IsDiagonal (n - k) d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := mem_image.mp hd
        have ho := hout (x, y) hxyE
        have hne_ab : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
        have hdiag := hD (x, y) (mem_of_mem_erase hxyE)
        simp only [IsDiagonal, φ, g, k, ne_eq, Prod.mk.injEq] at hab hdiag hne_ab ho ⊢
        split_ifs <;> omega
      have hφC : ∀ d ∈ E.image φ, ∀ e ∈ E.image φ, ¬ Cross d e := by
        intro d hd e he hcr
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        have hnc := hC (x1, y1) (mem_of_mem_erase h1) (x2, y2) (mem_of_mem_erase h2)
        apply hnc
        have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
            g u < g v → u < v := by
          intro u v hu hv hlt
          dsimp only [g, k] at hlt
          split_ifs at hlt <;> omega
        rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
            mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
        · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
            mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
      have hcard_img : (E.image φ).card ≤ (n - k) - 3 := ih (n - k) hk.2.1 (E.image φ) hφD hφC
      have hcard_eq : (E.image φ).card = E.card := card_image_of_injOn hinj
      have herase : E.card + 1 = T.card := card_erase_add_one habT
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

end

/-! ### Deletion and insertion of an ear -/

section

section

def ear (n i : ℕ) : D :=
  if i = 0 then (1, n-1) else if i+1 = n then (0, n-2) else (i-1, i+1)

def delV (i j : ℕ) : ℕ := if j < i then j else j-1

def insV (i j : ℕ) : ℕ := if j < i then j else j+1

def down (i : ℕ) (d : D) : D := (delV i d.1, delV i d.2)

def up (i : ℕ) (d : D) : D := (insV i d.1, insV i d.2)

def avoids (i : ℕ) (d : D) : Prop := d.1 ≠ i ∧ d.2 ≠ i

variable {n i : ℕ} {d e : D}

lemma ear_diag (hn : 4 ≤ n) (hi : i < n) : IsDiagonal n (ear n i) := by
  unfold ear
  split_ifs <;> simp only [IsDiagonal] <;> omega

lemma cross_ear (hn : 4 ≤ n) (hi : i < n) (hd : IsDiagonal n d) :
    ¬ Cross (ear n i) d ↔ avoids i d := by
  unfold ear
  unfold IsDiagonal at hd
  split_ifs <;> simp only [Cross, avoids] <;> omega

lemma up_down (hd : avoids i d) : up i (down i d) = d := by
  rcases d with ⟨x,y⟩
  simp only [avoids, up, down, delV, insV, Prod.mk.injEq] at hd ⊢
  split_ifs <;> omega

@[simp] lemma down_up (i : ℕ) (d : D) : down i (up i d) = d := by
  rcases d with ⟨x,y⟩
  simp only [up, down, delV, insV, Prod.mk.injEq]
  split_ifs <;> omega

lemma up_avoids (i : ℕ) (d : D) : avoids i (up i d) := by
  simp only [avoids, up, insV]
  split_ifs <;> omega

lemma up_inj (i : ℕ) : Function.Injective (up i) := Function.LeftInverse.injective (down_up i)

lemma up_cross : Cross (up i d) (up i e) ↔ Cross d e := by
  have ord : ∀ x y, insV i x < insV i y ↔ x < y := by
    intro x y; unfold insV; split_ifs <;> omega
  simp only [Cross, up, ord]

set_option maxHeartbeats 900000 in
lemma up_diag (hn : 4 ≤ n) (hi : i < n) (hd : IsDiagonal (n-1) d) :
    IsDiagonal n (up i d) ∧ up i d ≠ ear n i := by
  rcases d with ⟨x,y⟩
  unfold ear
  simp only [IsDiagonal, up, insV] at hd ⊢
  obtain ⟨h1,h2,h3,h4⟩ := hd
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> (refine ⟨⟨?_,?_,?_,?_⟩,?_⟩) <;> try omega
  all_goals simp

set_option maxHeartbeats 900000 in
lemma down_diag (hn : 4 ≤ n) (hi : i < n) (hd : IsDiagonal n d)
    (ha : avoids i d) (hne : d ≠ ear n i) : IsDiagonal (n-1) (down i d) := by
  rcases d with ⟨x,y⟩
  unfold ear at hne
  simp only [IsDiagonal, down, delV, avoids] at hd ha ⊢
  split_ifs at hne ⊢ <;> simp only [ne_eq, Prod.mk.injEq] at hne <;> omega

lemma down_cross (hd : avoids i d) (he : avoids i e) :
    Cross (down i d) (down i e) ↔ Cross d e := by
  rw [← up_cross (i := i), up_down hd, up_down he]

lemma down_inj (hd : avoids i d) (he : avoids i e) (h : down i d = down i e) : d = e :=
  (up_down hd).symm.trans ((congrArg (up i) h).trans (up_down he))

end

section

variable {n i : ℕ} {A T U : Tr}

def liftT (n i : ℕ) (U : Tr) : Tr := insert (ear n i) (U.image (up i))

set_option maxHeartbeats 900000 in
lemma lift_tri (hn : 4 ≤ n) (hi : i < n) (hU : IsTriangulation (n-1) U) :
    IsTriangulation n (liftT n i U) := by
  have hnot : ear n i ∉ U.image (up i) := by
    intro h
    obtain ⟨d,hdx,he⟩ := mem_image.mp h
    exact (up_diag hn hi (hU.2.1 d hdx)).2 he
  have hx : ∀ d ∈ U.image (up i), ¬ Cross (ear n i) d := by
    intro d hd
    obtain ⟨d, hdx, rfl⟩ := mem_image.mp hd
    exact (cross_ear hn hi (up_diag hn hi (hU.2.1 d hdx)).1).mpr (up_avoids i d)
  refine ⟨?_, ?_, ?_⟩
  · rw [liftT, card_insert_of_notMem hnot, card_image_of_injective _ (up_inj i), hU.1]
    omega
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ear_diag hn hi
    obtain ⟨d, hdx, rfl⟩ := mem_image.mp hd
    exact (up_diag hn hi (hU.2.1 _ hdx)).1
  · intro d hd e he
    rcases mem_insert.mp hd with rfl | hd <;> rcases mem_insert.mp he with rfl | he
    · simp [Cross]
    · exact hx e he
    · exact fun h => hx d hd (cross_symm h)
    obtain ⟨d, hdx, rfl⟩ := mem_image.mp hd
    obtain ⟨e, hex, rfl⟩ := mem_image.mp he
    exact fun h => hU.2.2 d hdx e hex (up_cross.mp h)

set_option maxHeartbeats 900000 in
lemma lower_tri (hn : 4 ≤ n) (hi : i < n) (hT : IsTriangulation n T) (he : ear n i ∈ T) :
    ∃ U, IsTriangulation (n-1) U ∧ liftT n i U = T := by
  have ha : ∀ d ∈ T, avoids i d := fun d hd =>
    (cross_ear hn hi (hT.2.1 d hd)).mp (hT.2.2 _ he d hd)
  have hm : ∀ d ∈ T.erase (ear n i), avoids i d := fun d hd => ha d (mem_of_mem_erase hd)
  refine ⟨(T.erase (ear n i)).image (down i), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [card_image_of_injOn (show Set.InjOn (down i) (↑(T.erase (ear n i))) from
        fun d hd e he' => down_inj (hm _ hd) (hm _ he')), card_erase_of_mem he, hT.1]
    omega
  · intro d hd
    obtain ⟨e, he', rfl⟩ := mem_image.mp hd
    exact down_diag hn hi (hT.2.1 _ (mem_of_mem_erase he')) (hm _ he') (ne_of_mem_erase he')
  · intro d hd e he'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he'
    exact fun h => hT.2.2 _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
      ((down_cross (hm _ hx) (hm _ hy)).mp h)
  · rw [liftT, image_image]
    have h : (T.erase (ear n i)).image (up i ∘ down i) = (T.erase (ear n i)).image id :=
      image_congr fun d hd => up_down (hm d hd)
    rw [h, image_id, insert_erase he]

set_option maxHeartbeats 900000 in
lemma lift_mem (hn : 4 ≤ n) (hi : i < n) (_hU : IsTriangulation (n-1) U)
    {d : D} (hd : IsDiagonal (n-1) d) : up i d ∈ liftT n i U ↔ d ∈ U := by
  rw [liftT, mem_insert, or_iff_right (up_diag hn hi hd).2]
  refine ⟨?_, mem_image_of_mem _⟩
  intro h
  obtain ⟨x,hx,hxd⟩ := mem_image.mp h
  exact (up_inj i hxd) ▸ hx

set_option maxHeartbeats 900000 in
lemma lift_inj (hn : 4 ≤ n) (hi : i < n) :
    Set.InjOn (liftT n i) (↑(tr (n-1))) := by
  intro U hu V hv h
  have hU := mem_tr.mp hu
  have hV := mem_tr.mp hv
  ext d
  by_cases hd : IsDiagonal (n-1) d
  · rw [← lift_mem hn hi hU hd, ← lift_mem hn hi hV hd, h]
  · exact iff_of_false (fun hu' => hd (hU.2.1 d hu')) (fun hv' => hd (hV.2.1 d hv'))

set_option maxHeartbeats 900000 in
lemma fibre_delete (hn : 4 ≤ n) (hi : i < n)
    (ha : ∀ d ∈ A, avoids i d ∧ d ≠ ear n i) :
    (fibre n (insert (ear n i) A)).card = (fibre (n-1) (A.image (down i))).card := by
  have eq : fibre n (insert (ear n i) A) =
      (fibre (n-1) (A.image (down i))).image (liftT n i) := by
    ext T
    constructor
    · intro h
      obtain ⟨hT, hh⟩ := mem_fibre.mp h
      obtain ⟨he,hA⟩ := insert_subset_iff.mp hh
      obtain ⟨U, hU, rfl⟩ := lower_tri hn hi hT he
      refine mem_image.mpr ⟨U, mem_fibre.mpr ⟨hU, ?_⟩, rfl⟩
      intro d hd
      obtain ⟨d, hdx, rfl⟩ := mem_image.mp hd
      have hd' := hA hdx
      obtain ⟨v,hv,hvd⟩ := mem_image.mp ((mem_insert.mp hd').resolve_left (ha _ hdx).2)
      rwa [← hvd, down_up]
    · intro h
      obtain ⟨U, hu,rfl⟩ := mem_image.mp h
      obtain ⟨hU,hA⟩ := mem_fibre.mp hu
      refine mem_fibre.mpr ⟨lift_tri hn hi hU, insert_subset_iff.mpr ⟨mem_insert_self .., ?_⟩⟩
      intro d hd
      exact mem_insert_of_mem (mem_image.mpr ⟨_, hA (mem_image_of_mem _ hd), up_down (ha _ hd).1⟩)
  rw [eq, card_image_of_injOn]
  exact (lift_inj hn hi).mono fun U hu => mem_tr.mpr (mem_fibre.mp hu).1

end

section

def isEar (n : ℕ) (d : D) : Prop :=
  IsDiagonal n d ∧ (d.1 + 2 = d.2 ∨ d.2 + 2 = n + d.1)

def clean (n : ℕ) (A : Tr) : Prop :=
  (∀ d ∈ A, isEar n d) ∧ ∀ d ∈ A, ∀ e ∈ A, ¬ Cross d e

variable {n i j : ℕ} {A : Tr} {d : D}

lemma isEar_ear (hn : 4 ≤ n) (hi : i < n) : isEar n (ear n i) := by
  refine ⟨ear_diag hn hi, ?_⟩
  unfold ear; split_ifs <;> dsimp <;> omega

set_option maxHeartbeats 900000 in
lemma ear_index (hn : 4 ≤ n) (hd : isEar n d) : ∃ i < n, d = ear n i := by
  rcases d with ⟨x,y⟩
  simp only [isEar, IsDiagonal] at hd
  by_cases hy : y = x+2
  · exact ⟨x+1, by omega, by rw [ear, if_neg (by omega),if_neg (by omega)]; subst y; rfl⟩
  by_cases hx : x = 0
  · exact ⟨n-1, by omega, by unfold ear; split_ifs <;> simp only [Prod.mk.injEq] <;> omega⟩
  exact ⟨0, by omega, by simp only [ear, ↓reduceIte, Prod.mk.injEq]; omega⟩

lemma ear_inj (hn : 5 ≤ n) (hi : i < n) (hj : j < n) (h : ear n i = ear n j) : i = j := by
  unfold ear at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma pair_ear (hn : 4 ≤ n) (hi : i < n) (hj : j < n) :
    ¬ Cross (ear n i) (ear n j) ↔
    (i+1 ≠ j ∧ j+1 ≠ i ∧ ¬(i=0 ∧ j+1=n) ∧ ¬(j=0 ∧ i+1=n)) := by
  rw [cross_ear hn hi (ear_diag hn hj)]
  unfold ear; split_ifs <;> simp only [avoids] <;> omega

set_option maxHeartbeats 900000 in
lemma down_isEar (hn : 4 ≤ n) (hi : i < n) (hd : isEar n d)
    (ha : avoids i d) (hne : d ≠ ear n i) : isEar (n-1) (down i d) := by
  refine ⟨down_diag hn hi hd.1 ha hne, ?_⟩
  rcases d with ⟨x,y⟩
  unfold ear at hne
  simp only [isEar, IsDiagonal, down, delV, avoids] at hd ha ⊢
  split_ifs at hne ⊢ <;> simp only [ne_eq, Prod.mk.injEq] at hne <;> omega

lemma clean_le (h : clean n A) : A.card ≤ n-3 :=
  noncrossing_card_le _ _ (fun d hd => (h.1 d hd).1) h.2

set_option maxHeartbeats 900000 in
lemma clean_fibre (hn : 3 ≤ n) (h : clean n A) :
    (fibre n A).card = (tr (n-A.card)).card := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hA : A.Nonempty
    · have hn4 : 4 ≤ n := by have := clean_le h; have := card_pos.mpr hA; omega
      obtain ⟨d, hd⟩ := hA
      obtain ⟨i, hi, rfl⟩ := ear_index hn4 (h.1 _ hd)
      let B := A.erase (ear n i)
      have ha : ∀ e ∈ B, avoids i e ∧ e ≠ ear n i := by
        intro e he
        have heA : e ∈ A := mem_of_mem_erase he
        exact ⟨(cross_ear hn4 hi (h.1 _ heA).1).mp (h.2 _ hd _ heA), ne_of_mem_erase he⟩
      have hc : clean (n-1) (B.image (down i)) := by
        constructor
        · intro e he
          obtain ⟨e, hex,rfl⟩ := mem_image.mp he
          exact down_isEar hn4 hi (h.1 _ (mem_of_mem_erase hex)) (ha _ hex).1 (ha _ hex).2
        · intro e he f hf
          obtain ⟨e, hex,rfl⟩ := mem_image.mp he
          obtain ⟨f, hfx,rfl⟩ := mem_image.mp hf
          exact fun h' => h.2 _ (mem_of_mem_erase hex) _ (mem_of_mem_erase hfx)
            ((down_cross (ha _ hex).1 (ha _ hfx).1).mp h')
      have heq : n - 1 - (B.image (down i)).card = n - A.card := by
        rw [card_image_of_injOn (show Set.InjOn (down i) (↑B) from
          fun _ he _ hf => down_inj (ha _ he).1 (ha _ hf).1)]
        have : B.card + 1 = A.card := card_erase_add_one hd
        omega
      have eq := fibre_delete hn4 hi ha
      rw [show insert (ear n i) B = A from insert_erase hd] at eq
      rw [eq, ih (n-1) (by omega) (by omega) hc, heq]
    · simp [not_nonempty_iff_eq_empty.mp hA, fibre]

end

end

/-! ### Ballot numbers and a short-walk comparison -/

section

def walk : ℕ → ℕ → ℤ
  | 0,h => if h = 0 then 1 else 0
  | m+1,0 => walk m 1
  | m+1,h+1 => walk m h + walk m (h+2)

set_option maxHeartbeats 900000 in
lemma walk_far {m h : ℕ} (hm : m < h) : walk m h = 0 := by
  induction m generalizing h with
  | zero => simp [walk, hm.ne']
  | succ m ih =>
    cases h with
    | zero => omega
    | succ h => rw [walk, ih (by omega), ih (by omega), add_zero]

lemma walk_edge (h : ℕ) : walk h h = 1 := by
  induction h with
  | zero => simp [walk]
  | succ h ih => rw [walk, ih, walk_far (by omega), add_zero]

set_option maxHeartbeats 900000 in
lemma ballot (m h s : ℕ) (he : m = h + 2*s) :
    walk m h = (m.choose (h+s) : ℤ) - m.choose (h+s+1) := by
  induction m generalizing h s with
  | zero =>
    have hh : h = 0 := by omega
    have hs : s = 0 := by omega
    subst h s
    decide
  | succ m ih =>
    cases s with
    | zero =>
      simp only [mul_zero, add_zero] at he ⊢
      subst h
      simp [walk_edge]
    | succ s =>
      cases h with
      | zero =>
        have hs : m = 2*s+1 := by omega
        rw [walk, ih 1 s (by omega), zero_add, add_comm 1 s, Nat.choose_succ_succ,
          Nat.choose_succ_succ, show m.choose (s+1) = m.choose s by
            exact Nat.choose_symm_of_eq_add (by omega)]
        push_cast
        ring
      | succ h =>
        rw [walk, ih h (s+1) (by omega), ih (h+2) s (by omega),
          show h+1+(s+1) = (h+s+1)+1 by omega, Nat.choose_succ_succ,
          Nat.choose_succ_succ, show h+(s+1) = h+s+1 by omega,
          show h+2+s = h+s+1+1 by omega]
        push_cast
        ring

set_option maxHeartbeats 900000 in
lemma walk_catalan (s : ℕ) : walk (2*s) 0 = catalan s := by
  rw [ballot _ 0 s (by omega), zero_add]
  have h1 := Nat.choose_succ_right_eq (2*s) s
  rw [show 2*s-s=s by omega] at h1
  have h2 : (s+1)*catalan s = (2*s).choose s := succ_mul_catalan_eq_centralBinom s
  have h3 : (s+1)*((2*s).choose (s+1)+catalan s) = (s+1)*(2*s).choose s := by
    rw [mul_add, h2, mul_comm (s+1) ((2*s).choose _), h1]; ring
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) h3
  omega

set_option maxHeartbeats 900000 in
lemma walk_lift {p q a : ℕ} (h : ∀ j, (p : ℤ)*walk a j ≤ q*walk (a+2) j)
    {N : ℕ} (ha : a ≤ N) (j : ℕ) : (p : ℤ)*walk N j ≤ q*walk (N+2) j := by
  induction N, ha using Nat.le_induction generalizing j with
  | base => exact h j
  | succ n _ ih =>
    cases j with
    | zero => rw [walk, show n.succ+2=n+2+1 by omega, walk]; exact ih _
    | succ j =>
      rw [walk, show n.succ+2=n+2+1 by omega, walk, mul_add, mul_add]
      exact add_le_add (ih _) (ih _)

set_option maxHeartbeats 900000 in
lemma walk3 {N : ℕ} (h : 7 ≤ N) (j : ℕ) : 3*walk N j ≤ walk (N+2) j := by
  have hp : ∀ j, (3:ℤ)*walk 7 j ≤ (1:ℕ)*walk (7+2) j := by
    intro j
    by_cases hj : j < 10
    · exact (show ∀ i : Fin 10, 3*walk 7 i.val ≤ (1:ℤ)*walk 9 i.val by decide +kernel) ⟨j,hj⟩
    rw [walk_far (show 7 < j by omega), walk_far (show 7+2 < j by omega)]
    simp
  simpa using walk_lift (p:=3) (q:=1) hp h j

set_option maxHeartbeats 900000 in
lemma walk14 {N : ℕ} (h : 5 ≤ N) (j : ℕ) : 14*walk N j ≤ 5*walk (N+2) j := by
  have hp : ∀ j, (14:ℤ)*walk 5 j ≤ (5:ℕ)*walk (5+2) j := by
    intro j
    by_cases hj : j < 10
    · exact (show ∀ i : Fin 10, 14*walk 5 i.val ≤ (5:ℤ)*walk 7 i.val by decide +kernel) ⟨j,hj⟩
    rw [walk_far (show 5 < j by omega), walk_far (show 5+2 < j by omega)]
    simp
  simpa using walk_lift (p:=14) (q:=5) hp h j

set_option maxHeartbeats 900000 in
lemma walk5 {N : ℕ} (h : 3 ≤ N) (j : ℕ) : 5*walk N j ≤ 2*walk (N+2) j := by
  have hp : ∀ j, (5:ℤ)*walk 3 j ≤ (2:ℕ)*walk (3+2) j := by
    intro j
    by_cases hj : j < 10
    · exact (show ∀ i : Fin 10, 5*walk 3 i.val ≤ (2:ℤ)*walk 5 i.val by decide +kernel) ⟨j,hj⟩
    rw [walk_far (show 3 < j by omega), walk_far (show 3+2 < j by omega)]
    simp
  simpa using walk_lift (p:=5) (q:=2) hp h j

end

/-! ### The nonnegative walk cone and exact trace recurrence -/

section

section

abbrev Seq := ℕ → ℤ

def U : ℕ → Seq → Seq
  | 0,f => f
  | 1,f => fun n => f (n+1)
  | h+2,f => fun n => U (h+1) f (n+1) - U h f n

def basis (j : ℕ) : Seq := fun n => walk n j

inductive Good : Seq → Prop
  | zero : Good (fun _ => 0)
  | one (j : ℕ) : Good (basis j)
  | add {f g : Seq} (hf : Good f) (hg : Good g) : Good (fun n => f n + g n)

set_option maxHeartbeats 900000 in
lemma U_one (h : ℕ) : U h (basis 0) = basis h := by
  induction h using Nat.twoStepInduction with
  | zero => rfl
  | one => funext n; simp only [U,basis,walk]
  | more h ih ih' =>
    funext n
    rw [U, ih, ih']
    simp only [basis,walk]
    omega

set_option maxHeartbeats 900000 in
lemma U_walk (h j n : ℕ) : U h (basis (j+1)) (n+1) =
    U h (basis j) n + U h (basis (j+2)) n := by
  induction h using Nat.twoStepInduction generalizing n with
  | zero => simp only [U,basis,walk]
  | one => simp only [U,basis,walk]
  | more h ih ih' =>
    simp only [U, ih, ih']
    ring

lemma U_walk0 (h n : ℕ) : U h (basis 0) (n+1) = U h (basis 1) n := by
  induction h using Nat.twoStepInduction generalizing n with
  | zero => simp only [U,basis,walk]
  | one => simp only [U,basis,walk]
  | more h ih ih' => simp only [U, ih, ih']

set_option maxHeartbeats 900000 in
lemma U_next (h j n : ℕ) : U (h+1) (basis (j+1)) n =
    basis (h+j+2) n + U h (basis j) n := by
  induction h generalizing j n with
  | zero =>
    simp only [U,basis,walk,zero_add]
    omega
  | succ h ih =>
    simp only [U]
    rw [ih, show h.succ+j+2 = h+j+2+1 by omega]
    cases j with
    | zero =>
      rw [← U_walk0 h n, U_one,U_one]
      simp only [basis,walk,add_zero]
      ring
    | succ j =>
      rw [U_walk h j, ih j n]
      have hwalk : basis (h+(j+1)+2) (n+1) =
          basis (h+j+2) n + basis (h+(j+1)+2+1) n := by
        rw [show h+(j+1)+2=h+j+2+1 by omega]
        simp only [basis, walk]
      rw [hwalk]; ring

set_option maxHeartbeats 900000 in
lemma U_plus (h : ℕ) (f g : Seq) (n : ℕ) :
    U h (fun m => f m + g m) n = U h f n + U h g n := by
  induction h using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one => rfl
  | more h ih ih' =>
    simp only [U,ih,ih']
    ring

lemma U_zero (h : ℕ) (n : ℕ) : U h (fun _ => 0) n = 0 := by
  induction h using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one => rfl
  | more h ih ih' => simp only [U,ih,ih',sub_zero]

set_option maxHeartbeats 900000 in
lemma U_basis_good (h j : ℕ) : Good (U h (basis j)) := by
  induction h generalizing j with
  | zero => exact Good.one j
  | succ h ih =>
    cases j with
    | zero => rw [U_one]; exact Good.one _
    | succ j =>
      rw [show U (h+1) (basis (j+1)) =
        (fun n => basis (h+j+2) n + U h (basis j) n) from funext (U_next h j)]
      exact Good.add (Good.one _) (ih j)

lemma Good.U_good {f : Seq} (hf : Good f) (h : ℕ) : Good (U h f) := by
  induction hf with
  | zero => rw [funext (U_zero h)]; exact Good.zero
  | one j => exact U_basis_good h j
  | @add f g hf hg h1 h2 => rw [funext (U_plus h f g)]; exact Good.add h1 h2

set_option maxHeartbeats 900000 in
lemma Good.ineq {f : Seq} (hf : Good f) {p q : ℤ} {N : ℕ}
    (hw : ∀ j, p*walk N j ≤ q*walk (N+2) j) : p*f N ≤ q*f (N+2) := by
  induction hf with
  | zero => simp
  | one j => exact hw j
  | add _ _ ih ih' => rw [mul_add,mul_add]; exact add_le_add ih ih'

end

section

abbrev flag (X : Finset ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∈ X

def prof (X : Finset ℕ) : ℕ → Seq
  | 0 => basis 0
  | 1 => U 1 (basis 0)
  | m+2 => if flag X (m+1) then
      if flag X m then fun _ => 0 else prof X m
    else if flag X m then fun n => prof X (m+1) (n+1)
    else fun n => prof X (m+1) (n+1) - prof X m n

set_option maxHeartbeats 900000 in
lemma prof_rep (X : Finset ℕ) (m : ℕ) : Good (prof X m) ∧ Good (prof X (m+1)) ∧
    (¬ flag X m → ∃ h f, Good f ∧ prof X (m+1) = U (h+1) f ∧ prof X m = U h f) := by
  induction m with
  | zero =>
    exact ⟨Good.one 0, (Good.one 0).U_good 1, fun _ => ⟨0, basis 0, Good.one 0, rfl, rfl⟩⟩
  | succ m ih =>
    obtain ⟨hm, hn, hr⟩ := ih
    refine ⟨hn, ?_⟩
    by_cases hx : flag X (m+1)
    · refine ⟨?_, fun h => (h hx).elim⟩
      rw [prof, if_pos hx]
      split
      · exact Good.zero
      · exact hm
    by_cases hy : flag X m
    · rw [prof, if_neg hx, if_pos hy]
      exact ⟨hn.U_good 1, fun _ => ⟨0, _, hn, rfl, rfl⟩⟩
    obtain ⟨h, f, hf, h1,h0⟩ := hr hy
    rw [prof, if_neg hx, if_neg hy, h1, h0]
    exact ⟨hf.U_good (h+2), fun _ => ⟨h+1, f, hf, rfl, rfl⟩⟩

set_option maxHeartbeats 900000 in
lemma prof_empty (m : ℕ) : prof ∅ m = basis m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => exact U_one 1
  | more m ih ih' =>
    funext n
    simp only [prof,flag,notMem_empty, and_false, if_false, ih, ih', basis, walk]
    omega

end

section

def traceOn (n m : ℕ) (X : Finset ℕ) (T : Tr) : Prop :=
  ∀ i, 0 < i → i < m → (ear n i ∈ T ↔ i ∈ X)

def cyl (n : ℕ) (A : Tr) (m : ℕ) (X : Finset ℕ) : Fam :=
  (fibre n A).filter (traceOn n m X)

@[simp] lemma mem_cyl {n m : ℕ} {A T : Tr} {X : Finset ℕ} :
    T ∈ cyl n A m X ↔ IsTriangulation n T ∧ A ⊆ T ∧ traceOn n m X T := by
  simp only [cyl, mem_filter, mem_fibre, and_assoc]

def room (n : ℕ) (A : Tr) (m : ℕ) : Prop :=
  clean n A ∧ m < n ∧ m+2*A.card ≤ 2*(n-2) ∧
    ∀ i, 0 < i → i < m → ear n i ∉ A ∧ ∀ e ∈ A, ¬ Cross (ear n i) e

variable {n m : ℕ} {A T : Tr} {X : Finset ℕ}

lemma room.shrink (hr : room n A (m+2)) : room n A (m+1) :=
  ⟨hr.1, Nat.lt_of_succ_lt hr.2.1, by have := hr.2.2.1; omega,
    fun i hi hj => hr.2.2.2 i hi (Nat.lt_succ_of_lt hj)⟩

set_option maxHeartbeats 900000 in
lemma room.extend (hr : room n A (m+2)) (hn : 4 ≤ n) :
    room n (insert (ear n (m+1)) A) m := by
  have hh := hr.2.1
  obtain ⟨hnot,hx⟩ := hr.2.2.2 (m+1) (by omega) (by omega)
  refine ⟨⟨?_,?_⟩,by omega,?_,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact isEar_ear hn (by omega)
    · exact hr.1.1 d hd
  · intro d hd e he
    rcases mem_insert.mp hd with rfl|hd <;> rcases mem_insert.mp he with rfl|he
    · simp [Cross]
    · exact hx _ he
    · exact fun h => hx _ hd (cross_symm h)
    · exact hr.1.2 _ hd _ he
  · rw [card_insert_of_notMem hnot]
    have := hr.2.2.1
    omega
  · intro i hi him
    obtain ⟨hiA,hiC⟩ := hr.2.2.2 i hi (by omega)
    constructor
    · intro h
      rcases mem_insert.mp h with h|h
      · have hh' := ear_inj (by omega) (show i < n by omega)
            (show m+1 < n by omega) h
        omega
      · exact hiA h
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact (pair_ear hn (by omega) (by omega)).mpr (by omega)
      · exact hiC _ he

lemma trace_prev (h : traceOn n (m+1) X T) : traceOn n m X T :=
  fun i hi hj => h i hi (Nat.lt_succ_of_lt hj)

set_option maxHeartbeats 900000 in
lemma trace_extend (h : traceOn n m X T) (h' : 0 < m → (ear n m ∈ T ↔ m ∈ X)) :
    traceOn n (m+1) X T := by
  intro i hi hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
  · exact h i hi hlt
  · exact h' hi

set_option maxHeartbeats 900000 in
lemma prior_absent (hn : 4 ≤ n) (hm : m+2 < n) (hT : IsTriangulation n T)
    (he : ear n (m+1) ∈ T) (_h : 0 < m) : ear n m ∉ T := by
  intro hd
  have hh := (pair_ear hn (show m < n by omega) (show m+1 < n by omega)).mp
    (hT.2.2 _ hd _ he)
  exact hh.1 rfl

def hits (n : ℕ) (A : Tr) (m : ℕ) (X : Finset ℕ) : Fam :=
  {T ∈ cyl n A (m+1) X | ear n (m+1) ∈ T}

set_option maxHeartbeats 900000 in
lemma hits_eq (hn : 4 ≤ n) (hm : m+2 < n) :
    hits n A m X = if flag X m then ∅ else cyl n (insert (ear n (m+1)) A) m X := by
  ext T
  by_cases hx : flag X m
  · rw [if_pos hx]
    simp only [hits, mem_filter, mem_cyl, notMem_empty, iff_false]
    rintro ⟨⟨hT, _,h⟩,he⟩
    exact prior_absent hn hm hT he hx.1 ((h m hx.1 (by omega)).mpr hx.2)
  rw [if_neg hx]
  simp only [hits, mem_filter, mem_cyl, insert_subset_iff]
  refine ⟨fun ⟨⟨hT,ha,h⟩,he⟩ => ⟨hT,⟨he,ha⟩,trace_prev h⟩, ?_⟩
  rintro ⟨hT,⟨he,ha⟩,h⟩
  exact ⟨⟨hT,ha,trace_extend h fun hi => iff_of_false (prior_absent hn hm hT he hi)
    (fun hx' => hx ⟨hi,hx'⟩)⟩,he⟩

set_option maxHeartbeats 900000 in
lemma cyl_step :
    (cyl n A (m+2) X).card = if flag X (m+1) then (hits n A m X).card else
      (cyl n A (m+1) X).card - (hits n A m X).card := by
  by_cases hx : flag X (m+1)
  · rw [if_pos hx]
    apply congrArg card
    ext T
    simp only [hits,mem_filter,mem_cyl]
    exact ⟨fun ⟨ht,ha,h⟩ => ⟨⟨ht,ha,trace_prev h⟩, (h _ hx.1 (by omega)).mpr hx.2⟩,
      fun ⟨⟨ht, ha,h⟩,he⟩ => ⟨ht, ha,trace_extend h fun _ => iff_of_true he hx.2⟩⟩
  rw [if_neg hx, ← card_sdiff_of_subset (show hits n A m X ⊆ cyl n A (m+1) X from filter_subset _ _)]
  apply congrArg card
  ext T
  rw [mem_sdiff, hits, mem_filter]
  constructor
  · intro h
    obtain ⟨ht,ha,hh⟩ := mem_cyl.mp h
    exact ⟨mem_cyl.mpr ⟨ht,ha,trace_prev hh⟩,
      fun he => hx ⟨by omega,(hh (m+1) (by omega) (by omega)).mp he.2⟩⟩
  · rintro ⟨h,he⟩
    obtain ⟨ht,ha,hh⟩ := mem_cyl.mp h
    exact mem_cyl.mpr ⟨ht,ha,trace_extend hh fun i =>
      iff_of_false (fun h' => he ⟨h,h'⟩) (fun h' => hx ⟨i,h'⟩)⟩

end

end

/-! ### Counting the full polygon and the trace cylinders -/

section

section

def silent (X : Finset ℕ) (m : ℕ) : Prop := ∀ j < m, ¬ flag X j

lemma silent_succ (X : Finset ℕ) (m : ℕ) :
    silent X (m+1) ↔ silent X m ∧ ¬ flag X m := by
  unfold silent
  simp only [Nat.forall_lt_succ_right]

def err (n : ℕ) (A : Tr) (m : ℕ) (X : Finset ℕ) : ℤ :=
  if A = ∅ ∧ silent X m then ((tr n).card : ℤ) - catalan (n-2) else 0

def known (n : ℕ) : Prop := ∀ a, 3 ≤ a → a < n → (tr a).card = catalan (a-2)

variable {n m : ℕ} {A : Tr} {X : Finset ℕ}

set_option maxHeartbeats 900000 in
lemma cyl_base (hn : 4 ≤ n) (hc : known n) (hr : room n A m) (h : m ≤ 1) :
    ((cyl n A m X).card : ℤ) = prof X m (2*(n-2)-2*A.card-m) + err n A m X := by
  have he : cyl n A m X = fibre n A := by
    ext T
    simp only [mem_cyl,mem_fibre]
    rw [and_iff_left (show traceOn n m X T from fun i hi hj => by omega)]
  have h1 := clean_le hr.1
  have hp : prof X m (2*(n-2)-2*A.card-m) = catalan (n-A.card-2) := by
    rw [← walk_catalan]
    rcases show m=0 ∨ m=1 by omega with rfl|rfl
    · simp only [prof,basis]; congr 1; omega
    · simp only [prof,U,basis]; congr 1; omega
  rw [he, clean_fibre (by omega) hr.1,hp,err]
  by_cases ha : A = ∅
  · have hs : silent X m := by
      intro j hj hh
      have := hh.1
      omega
    simp [ha,hs]
  rw [if_neg (fun hx => ha hx.1), add_zero, hc (n-A.card) (by omega)
    (by have : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ha); omega)]

set_option maxHeartbeats 900000 in
lemma cyl_card (hn : 4 ≤ n) (hc : known n) (hr : room n A m) :
    ((cyl n A m X).card : ℤ) = prof X m (2*(n-2)-2*A.card-m) + err n A m X := by
  induction m using Nat.twoStepInduction generalizing A with
  | zero => exact cyl_base hn hc hr (by omega)
  | one => exact cyl_base hn hc hr (by omega)
  | more m ih ih' =>
    have hbound := hr.2.2.1
    have hnext : 2*(n-2)-2*A.card-(m+1)=2*(n-2)-2*A.card-(m+2)+1 := by omega
    have hh : ((hits n A m X).card : ℤ) =
        if flag X m then 0 else prof X m (2*(n-2)-2*A.card-(m+2)) := by
      rw [hits_eq hn hr.2.1]
      by_cases hx : flag X m
      · simp only [if_pos hx, card_empty, Nat.cast_zero]
      rw [if_neg hx, if_neg hx, ih (hr.extend hn), err, if_neg (by simp), add_zero,
        card_insert_of_notMem (hr.2.2.2 (m+1) (by omega) (by omega)).1]
      congr 1; omega
    have hs : (hits n A m X).card ≤ (cyl n A (m+1) X).card :=
      card_le_card (filter_subset _ _)
    rw [cyl_step]
    by_cases hx : flag X (m+1)
    · rw [if_pos hx, hh,prof, if_pos hx,err,if_neg (show ¬(A=∅ ∧ silent X (m+2)) from fun he => he.2 (m+1) (by omega) hx),add_zero]
      split_ifs <;> rfl
    · rw [if_neg hx, Nat.cast_sub hs, ih' hr.shrink, hnext,hh,prof, if_neg hx]
      have he : err n A (m+2) X = err n A (m+1) X := by simp [err,silent_succ,hx]
      rw [he]
      split_ifs <;> simp only <;> ring

end

section

set_option maxHeartbeats 900000 in
lemma triang_ear {n : ℕ} (hn : 4 ≤ n) {T : Tr} (ht : IsTriangulation n T) :
    ∃ i, 0 < i ∧ i < n-1 ∧ ear n i ∈ T := by
  have hp : T.Nonempty := card_pos.mp (by rw [ht.1]; omega)
  obtain ⟨⟨x,y⟩, hx, hmin⟩ := exists_min_image T (fun d => d.2-d.1) hp
  have hd := ht.2.1 _ hx
  simp only [IsDiagonal] at hd
  have he : ear n (x+1) = (x,x+2) := by rw [ear, if_neg (by omega), if_neg (by omega)]; rfl
  refine ⟨x+1, by omega, by omega, ?_⟩
  by_contra h
  have hxy : x+2 < y := by
    by_contra! h'
    have : ear n (x+1) = (x,y) := by rw [he,show x+2=y by omega]
    exact h (this.symm ▸ hx)
  have hxT : ∀ d ∈ T, ¬ Cross (ear n (x+1)) d := by
    rintro ⟨u,v⟩ hu hh
    have h1 := hmin _ hu
    have h2 := ht.2.2 _ hx _ hu
    have h3 := ht.2.1 _ hu
    rw [he] at hh
    simp only [Cross,IsDiagonal] at h1 h2 h3 hh
    omega
  have hb : (insert (ear n (x+1)) T).card ≤ n-3 := by
    apply noncrossing_card_le
    · intro d h'
      rcases mem_insert.mp h' with rfl|h'
      · exact ear_diag hn (by omega)
      exact ht.2.1 _ h'
    intro d hd' e he'
    rcases mem_insert.mp hd' with rfl|hd' <;> rcases mem_insert.mp he' with rfl|he'
    · simp [Cross]
    · exact hxT _ he'
    · exact fun hh => hxT _ hd' (cross_symm hh)
    exact ht.2.2 _ hd' _ he'
  rw [card_insert_of_notMem h,ht.1] at hb
  omega

lemma empty_room {n m : ℕ} (hn : 4 ≤ n) (hm : m < n) : room n ∅ m :=
  ⟨by simp [clean],hm, by simp; omega,by simp⟩

set_option maxHeartbeats 900000 in
lemma tr_card (n : ℕ) (hn : 3 ≤ n) : (tr n).card = catalan (n-2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : 4 ≤ n
    · have hc : known n := fun a ha ha' => ih a ha' ha
      have hz : cyl n ∅ (n-1) ∅ = ∅ := by
        apply eq_empty_of_forall_notMem
        intro T ht
        obtain ⟨hT, _, hx⟩ := mem_cyl.mp ht
        obtain ⟨i,hi,hi',he⟩ := triang_ear hn4 hT
        exact notMem_empty _ ((hx i hi hi').mp he)
      have h := cyl_card (X := ∅) hn4 hc (empty_room hn4 (show n-1<n by omega))
      rw [hz, card_empty, prof_empty, basis, walk_far (by simp; omega),
        err,if_pos (by simp [silent,flag])] at h
      omega
    have h3 : n = 3 := by omega
    subst n
    have ht : tr 3 = {∅} := by
      ext T
      rw [mem_tr,mem_singleton]
      refine ⟨fun h => card_eq_zero.mp h.1, ?_⟩
      rintro rfl
      simp [IsTriangulation]
    rw [ht,card_singleton]; exact catalan_one.symm

lemma exact_cyl {n m : ℕ} (hn : 4 ≤ n) (hm : m < n) (X : Finset ℕ) :
    ((cyl n ∅ m X).card : ℤ) = prof X m (2*(n-2)-m) := by
  have hh := cyl_card (X := X) hn (fun a ha _ => tr_card a ha) (empty_room hn hm)
  simpa [err, tr_card n (by omega)] using hh

lemma clean_count {n : ℕ} {A : Tr} (hn : 3 ≤ n) (hc : clean n A) :
    (fibre n A).card = catalan (n-2-A.card) := by
  have := clean_le hc
  rw [clean_fibre hn hc, tr_card _ (by omega), show n-A.card-2=n-2-A.card by omega]

end

end

/-! ### Projecting the exterior triangulation -/

section

def extD (n k : ℕ) (d : D) : Prop :=
  IsDiagonal n d ∧ ((d.1 = 0 ∧ k < d.2) ∨ k ≤ d.1)

def proj (n k : ℕ) (d : D) : D :=
  if d.1 = 0 then (d.2-k,n-k) else (d.1-k,d.2-k)

def exterior (n k : ℕ) (T : Tr) : Tr := T.filter (extD n k)

structure Outer (n k : ℕ) (E : Tr) : Prop where
  diag : ∀ d ∈ E, extD n k d
  nc : ∀ d ∈ E, ∀ e ∈ E, ¬ Cross d e
  size : E.card = n-k-2

variable {n k : ℕ} {d e : D} {T E F : Tr}

lemma proj_diag (hk : 2 ≤ k) (hd : extD n k d) :
    IsDiagonal (n-k+1) (proj n k d) := by
  unfold proj
  simp only [extD,IsDiagonal] at hd
  split <;> simp only [IsDiagonal] <;> omega

lemma proj_cross (hk : 2 ≤ k) (hd : extD n k d) (he : extD n k e)
    (h : Cross (proj n k d) (proj n k e)) : Cross d e := by
  simp only [extD,IsDiagonal,Cross,proj] at hd he h ⊢
  split_ifs at h <;> dsimp only at h <;> omega

set_option maxHeartbeats 900000 in
lemma proj_inj (hk : 2 ≤ k) (hd : extD n k d) (he : extD n k e)
    (h : proj n k d = proj n k e) : d = e := by
  apply Prod.ext
  all_goals
    simp only [extD,IsDiagonal,proj] at hd he h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

set_option maxHeartbeats 900000 in
lemma ext_bound (hk : 2 ≤ k) (hD : ∀ d ∈ E, extD n k d)
    (hC : ∀ d ∈ E, ∀ e ∈ E, ¬ Cross d e) : E.card ≤ n-k-2 := by
  have h : (E.image (proj n k)).card ≤ (n-k+1)-3 := by
    apply noncrossing_card_le
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact proj_diag hk (hD _ hx)
    · intro d hd e he h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact hC _ hx _ hy (proj_cross hk (hD _ hx) (hD _ hy) h)
  rw [card_image_of_injOn (show Set.InjOn (proj n k) (↑E) from
    fun _ hx _ hy => proj_inj hk (hD _ hx) (hD _ hy))] at h
  omega

set_option maxHeartbeats 900000 in
lemma Outer.triang (hk : 2 ≤ k) (hE : Outer n k E) :
    IsTriangulation (n-k+1) (E.image (proj n k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injOn (show Set.InjOn (proj n k) (↑E) from
      fun _ hx _ hy => proj_inj hk (hE.diag _ hx) (hE.diag _ hy)),hE.size]
    omega
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact proj_diag hk (hE.diag _ hx)
  intro d hd e he h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  exact hE.nc _ hx _ hy (proj_cross hk (hE.diag _ hx) (hE.diag _ hy) h)

set_option maxHeartbeats 900000 in
lemma Outer.unique (hk : 2 ≤ k) (hE : Outer n k E) (hT : IsTriangulation n T)
    (h : E ⊆ T) : E = exterior n k T := by
  have hle : (exterior n k T).card ≤ n-k-2 :=
    ext_bound hk (fun _ hd => (mem_filter.mp hd).2)
      (fun _ hd _ he => hT.2.2 _ (mem_filter.mp hd).1 _ (mem_filter.mp he).1)
  exact eq_of_subset_of_card_le (fun d hd => mem_filter.mpr ⟨h hd,hE.diag _ hd⟩)
    (hle.trans hE.size.ge)

set_option maxHeartbeats 900000 in
lemma outer_of (hk : 2 ≤ k) (hn : k+2 ≤ n) (hT : IsTriangulation n T)
    (hd : (0,k) ∈ T) : Outer n k (exterior n k T) := by
  have hD : ∀ e ∈ exterior n k T, extD n k e := fun _ he => (mem_filter.mp he).2
  have hC : ∀ e ∈ exterior n k T, ∀ f ∈ exterior n k T, ¬ Cross e f :=
    fun _ he _ hf => hT.2.2 _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1
  refine ⟨hD,hC,le_antisymm (ext_bound hk hD hC) ?_⟩
  let J := T.filter (IsDiagonal (k+1))
  have hj : J.card ≤ k+1-3 :=
    noncrossing_card_le _ _ (fun _ he => (mem_filter.mp he).2)
      (fun _ he _ hf => hT.2.2 _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1)
  have hsub : T.erase (0,k) ⊆ J ∪ exterior n k T := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hne,ht⟩ := mem_erase.mp hxy
    have h1 := hT.2.1 _ ht
    have h2 := hT.2.2 _ hd _ ht
    simp only [J,exterior,mem_union,mem_filter,ht,true_and]
    simp only [extD,IsDiagonal,Cross,ne_eq,Prod.mk.injEq] at h1 h2 hne ⊢
    omega
  have hb := (card_le_card hsub).trans (card_union_le J _)
  rw [card_erase_of_mem hd,hT.1] at hb
  omega

set_option maxHeartbeats 900000 in
lemma Outer.has_ear (hk : 2 ≤ k) (hn : k+3 ≤ n) (hE : Outer n k E) :
    ∃ i, k < i ∧ i < n ∧ ear n i ∈ E := by
  obtain ⟨j,hj,hj',hjE⟩ := triang_ear (by omega) (hE.triang hk)
  obtain ⟨d,hd,he⟩ := mem_image.mp hjE
  refine ⟨k+j,by omega,by omega,?_⟩
  have hx := hE.diag d hd
  have hd' : d = ear n (k+j) := by
    rcases d with ⟨x,y⟩
    simp only [extD,IsDiagonal,ear,proj] at hx he ⊢
    split_ifs at he ⊢ <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  rwa [← hd']

end

/-! ### Cavity sizes by stripping exterior ears -/

section

variable {n k i : ℕ} {A T E : Tr}

set_option maxHeartbeats 900000 in
lemma trace_lift (hk : 3 ≤ k) (hn : k+2 ≤ n) (hi : k < i) (hi' : i < n)
    (hT : IsTriangulation (n-1) T) (X : Finset ℕ) :
    traceOn n k X (liftT n i T) ↔ traceOn (n-1) k X T := by
  have he : ∀ j, 0 < j → j < k →
      (ear n j ∈ liftT n i T ↔ ear (n-1) j ∈ T) := by
    intro j hj hj'
    have eq : ear n j = up i (ear (n-1) j) := by
      simp only [ear, if_neg (show j ≠ 0 by omega),if_neg (show j+1 ≠ n by omega),
        if_neg (show j+1 ≠ n-1 by omega),up,insV, if_pos (show j-1 < i by omega),
        if_pos (show j+1 < i by omega)]
    rw [eq]
    exact lift_mem (by omega) hi' hT (ear_diag (by omega) (by omega))
  exact ⟨fun h j hj hj' => (he j hj hj').symm.trans (h j hj hj'),
    fun h j hj hj' => (he j hj hj').trans (h j hj hj')⟩

set_option maxHeartbeats 900000 in
lemma cyl_delete (hk : 3 ≤ k) (hn' : k+2 ≤ n) (hi' : k < i) (hi : i < n)
    (ha : ∀ d ∈ A, avoids i d ∧ d ≠ ear n i) (X : Finset ℕ) :
    (cyl n (insert (ear n i) A) k X).card = (cyl (n-1) (A.image (down i)) k X).card := by
  have hn : 4 ≤ n := by omega
  have eq : cyl n (insert (ear n i) A) k X =
      (cyl (n-1) (A.image (down i)) k X).image (liftT n i) := by
    ext T
    constructor
    · intro h
      obtain ⟨hT, hh,hx⟩ := mem_cyl.mp h
      obtain ⟨he,hA⟩ := insert_subset_iff.mp hh
      obtain ⟨T', hU, rfl⟩ := lower_tri hn hi hT he
      refine mem_image.mpr ⟨T', mem_cyl.mpr ⟨hU, ?_, (trace_lift hk hn' hi' hi hU X).mp hx⟩, rfl⟩
      intro d hd
      obtain ⟨d, hdx, rfl⟩ := mem_image.mp hd
      have hd' := hA hdx
      obtain ⟨v,hv,hvd⟩ := mem_image.mp ((mem_insert.mp hd').resolve_left (ha _ hdx).2)
      rwa [← hvd, down_up]
    · intro h
      obtain ⟨T', hu,rfl⟩ := mem_image.mp h
      obtain ⟨hU,hA,hx⟩ := mem_cyl.mp hu
      refine mem_cyl.mpr ⟨lift_tri hn hi hU, insert_subset_iff.mpr ⟨mem_insert_self .., ?_⟩,
        (trace_lift hk hn' hi' hi hU X).mpr hx⟩
      intro d hd
      exact mem_insert_of_mem (mem_image.mpr ⟨_, hA (mem_image_of_mem _ hd), up_down (ha _ hd).1⟩)
  rw [eq, card_image_of_injOn]
  exact (lift_inj hn hi).mono fun T' hu => mem_tr.mpr (mem_cyl.mp hu).1

set_option maxHeartbeats 900000 in
lemma outer_down (hk : 3 ≤ k) (hn : k+3 ≤ n) (hE : Outer n k E)
    (hi : k < i) (hi' : i < n) (he : ear n i ∈ E) :
    Outer (n-1) k ((E.erase (ear n i)).image (down i)) := by
  let F := E.erase (ear n i)
  have ha : ∀ d ∈ F, avoids i d := by
    intro d hd
    have hd' := mem_of_mem_erase hd
    exact (cross_ear (by omega) hi' (hE.diag _ hd').1).mp (hE.nc _ he _ hd')
  refine ⟨?_,?_,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨h1,h2⟩ := hE.diag _ (mem_of_mem_erase hx)
    refine ⟨down_diag (by omega) hi' h1 (ha _ hx) (ne_of_mem_erase hx),?_⟩
    have h3 := ha _ hx
    simp only [down,delV,avoids] at h3 ⊢
    split_ifs <;> omega
  · intro d hd e he'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
    exact fun h => hE.nc _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
      ((down_cross (ha _ hx) (ha _ hy)).mp h)
  · rw [card_image_of_injOn (show Set.InjOn (down i) (↑F) from
        fun _ hx _ hy => down_inj (ha _ hx) (ha _ hy)),card_erase_of_mem he,hE.size]
    omega

set_option maxHeartbeats 900000 in
lemma slice_counts (hk : 3 ≤ k) (hn : k+2 ≤ n) (hE : Outer n k E) (X : Finset ℕ) :
    ((cyl n E k X).card : ℤ) = prof X k k ∧
    ((cyl n (insert (0,k) E) k X).card : ℤ) = prof X k (k-2) := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hn' : k+3 ≤ n
    · obtain ⟨j,hj,hj',he⟩ := hE.has_ear (by omega) hn'
      let F := E.erase (ear n j)
      have ha : ∀ d ∈ F, avoids j d ∧ d ≠ ear n j := fun d hd =>
        ⟨(cross_ear (by omega) hj' (hE.diag _ (mem_of_mem_erase hd)).1).mp
          (hE.nc _ he _ (mem_of_mem_erase hd)),ne_of_mem_erase hd⟩
      have hb : ∀ d ∈ insert (0,k) F, avoids j d ∧ d ≠ ear n j := by
        intro d hd
        rcases mem_insert.mp hd with rfl|hd
        · unfold ear; split_ifs <;> simp only [avoids,ne_eq,Prod.mk.injEq] <;> omega
        exact ha _ hd
      have h1 := cyl_delete hk hn hj hj' ha X
      have h2 := cyl_delete hk hn hj hj' hb X
      have hF : insert (ear n j) F = E := insert_erase he
      rw [hF] at h1
      rw [insert_comm,hF,image_insert,show down j (0,k) = (0,k) by
        simp [down,delV,hj, show 0 < j by omega]] at h2
      rw [h1,h2]
      exact ih (n-1) (by omega) (by omega) (outer_down hk hn' hE hj hj' he)
    have he : E = ∅ := card_eq_zero.mp (by rw [hE.size];omega)
    subst E
    have heq : ear n (n-1) = (0,k) := by
      rw [ear,if_neg (by omega),if_pos (by omega),show n-2=k by omega]
    have h := cyl_delete (A:=∅) hk hn (show k<n-1 by omega) (by omega) (by simp) X
    rw [heq,image_empty] at h
    rw [h, exact_cyl (by omega) (by omega), exact_cyl (by omega) (by omega)]
    constructor <;> congr 1 <;> omega

end

/-! ### Saturated families, private members, and class signatures -/

section

section

def touch (W T V : Tr) : Prop := ∃ d ∈ W, d ∈ T ∧ d ∈ V

def mix (W : Tr) (F G : Fam) : Prop := ∀ T ∈ F, ∀ V ∈ G, touch W T V

def sat (n : ℕ) (W : Tr) (F G : Fam) : Prop :=
  ∀ T ∈ tr n, (∀ V ∈ G, touch W T V) → T ∈ F

structure Pair (n : ℕ) (W : Tr) (F G : Fam) : Prop where
  left : F ⊆ tr n
  right : G ⊆ tr n
  hit : mix W F G
  full : sat n W F G
  full' : sat n W G F

def C (n : ℕ) : ℤ := catalan (n-3)

def strong (n : ℕ) (W : Tr) : Prop :=
  ∀ F G : Fam, F ⊆ tr n → G ⊆ tr n → mix W F G → (F.card : ℤ) * G.card ≤ C n * C n

def single (n : ℕ) (W : Tr) : Prop :=
  ∀ F : Fam, F ⊆ tr n → mix W F F → (F.card : ℤ) ≤ C n

variable {n : ℕ} {d e : D} {W V T Z : Tr} {F G : Fam}

lemma touch.flip (h : touch W T V) : touch W V T := by
  obtain ⟨d,hd,hT,hV⟩ := h
  exact ⟨d,hd,hV,hT⟩

lemma touch.erase (h : touch W T V) (hd : d ∉ T) : touch (W.erase d) T V := by
  obtain ⟨e,he,hT,hV⟩ := h
  exact ⟨e,mem_erase.mpr ⟨by rintro rfl;contradiction, he⟩,hT,hV⟩

lemma mix.flip (h : mix W F G) : mix W G F := fun V hv T ht => (h T ht V hv).flip

lemma Pair.flip (h : Pair n W F G) : Pair n W G F :=
  ⟨h.right,h.left,h.hit.flip,h.full',h.full⟩

lemma strong.single (hs : strong n W) : single n W := by
  intro F hF h
  have hb := hs _ _ hF hF h
  have hc : 0 ≤ C n := by unfold C; omega
  nlinarith

set_option maxHeartbeats 900000 in
lemma sat_pair (hf : F ⊆ tr n) (hg : G ⊆ tr n) (hm : mix W F G) :
    ∃ F' G', F ⊆ F' ∧ G ⊆ G' ∧ Pair n W F' G' := by
  let G' := {V ∈ tr n | ∀ T ∈ F, touch W V T}
  let F' := {T ∈ tr n | ∀ V ∈ G', touch W T V}
  have hG : G ⊆ G' := fun V hv => mem_filter.mpr ⟨hg hv,hm.flip V hv⟩
  have hF : F ⊆ F' := fun T ht => mem_filter.mpr
    ⟨hf ht,fun V hv => ((mem_filter.mp hv).2 T ht).flip⟩
  exact ⟨F',G',hF,hG,filter_subset _ _,filter_subset _ _,
    fun _ ht => (mem_filter.mp ht).2,fun _ ht hh => mem_filter.mpr ⟨ht,hh⟩,
    fun _ hv hh => mem_filter.mpr ⟨hv,fun _ ht => hh _ (hF ht)⟩⟩

set_option maxHeartbeats 900000 in
lemma sat_single (hf : F ⊆ tr n) (hm : mix W F F) (hp : ∀ T ∈ tr n, touch W T T) :
    ∃ F', F ⊆ F' ∧ Pair n W F' F' := by
  let S := {G ∈ (tr n).powerset | F ⊆ G ∧ mix W G G}
  have hF : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hf,Subset.rfl,hm⟩
  obtain ⟨G,hg,hmax⟩ := exists_max_image S card ⟨F,hF⟩
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hg
  have h4 := mem_powerset.mp h1
  suffices hs : sat n W G G from ⟨G,h2,h4,h4,h3,hs,hs⟩
  intro T ht hh
  by_contra hnot
  have hi : insert T G ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨ht,h4⟩),
      h2.trans (subset_insert ..),?_⟩
    intro U hu V hv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact hp _ ht
    · exact hh _ hv'
    · exact (hh _ hu').flip
    · exact h3 _ hu' _ hv'
  have := hmax _ hi
  rw [card_insert_of_notMem hnot] at this
  omega

set_option maxHeartbeats 900000 in
lemma strong_inductive (h : ∀ F G, Pair n W F G → G.card ≤ F.card →
    C n * C n < (F.card : ℤ) * G.card → False) : strong n W := by
  intro F G hF hG hm
  obtain ⟨F',G',hf,hg,hp⟩ := sat_pair hF hG hm
  have hprod : (F.card : ℤ)*G.card ≤ (F'.card : ℤ)*G'.card := by
    exact_mod_cast Nat.mul_le_mul (card_le_card hf) (card_le_card hg)
  apply hprod.trans
  rcases le_total G'.card F'.card with hle|hle
  · exact le_of_not_gt (h _ _ hp hle)
  rw [mul_comm (F'.card : ℤ)]
  exact le_of_not_gt (h _ _ hp.flip hle)

lemma large_left (hle : G.card ≤ F.card)
    (h : C n*C n < (F.card : ℤ)*G.card) : C n < (F.card : ℤ) := by
  have hh : (G.card : ℤ) ≤ F.card := by omega
  nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ F.card by omega)]

def keep (W : Tr) (d : D) (F G : Fam) : Fam :=
  {T ∈ F | ∀ V ∈ G, touch (W.erase d) T V}

def lost (W : Tr) (d : D) (F G : Fam) : Fam := F \ keep W d F G

@[simp] lemma mem_keep : T ∈ keep W d F G ↔ T ∈ F ∧ ∀ V ∈ G, touch (W.erase d) T V :=
  mem_filter

lemma keep_sub (W : Tr) (d : D) (F G : Fam) : keep W d F G ⊆ F := filter_subset _ _

lemma lost_sub (W : Tr) (d : D) (F G : Fam) : lost W d F G ⊆ F := sdiff_subset

lemma loss_part (W : Tr) (d : D) (F G : Fam) :
    ((keep W d F G).card : ℤ) + (lost W d F G).card = F.card := by
  rw [lost,card_sdiff_of_subset (keep_sub ..)]
  have := card_le_card (keep_sub W d F G)
  omega

set_option maxHeartbeats 900000 in
lemma private_mate (hm : mix W F G) (h : T ∈ lost W d F G) :
    d ∈ T ∧ ∃ V ∈ G, d ∈ V ∧ ¬ touch (W.erase d) T V := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp h
  have hnot : ¬ ∀ V ∈ G, touch (W.erase d) T V :=
    fun h' => hn (mem_keep.mpr ⟨ht,h'⟩)
  push Not at hnot
  obtain ⟨V,hv,hx⟩ := hnot
  have hh := hm _ ht _ hv
  exact ⟨Classical.byContradiction fun hd => hx (hh.erase hd), V,hv,
    Classical.byContradiction fun hd => hx (hh.flip.erase hd).flip,hx⟩

end

section

abbrev Sig := Tr × Finset ℕ

def mid (n k : ℕ) (T : Tr) : Finset ℕ :=
  {i ∈ Ico 1 k | ear n i ∈ T}

def code (n k : ℕ) (T : Tr) : Sig := (exterior n k T,mid n k T)

def marked (n k : ℕ) (W : Tr) (F G : Fam) : Finset Sig :=
  (lost W (0,k) F G).image (code n k)

def cells (n k : ℕ) (s : Sig) : Fam := cyl n s.1 k s.2

def valid (n k : ℕ) (s : Sig) : Prop := Outer n k s.1 ∧ s.2 ⊆ Ico 1 k

structure Short (n k : ℕ) (W : Tr) : Prop where
  low : 3 ≤ k
  high : k+2 ≤ n
  small : ∀ e ∈ W, isEar n e ∨ k ≤ e.2-e.1

variable {n k : ℕ} {T V W Z : Tr} {s r : Sig} {d : D} {F G : Fam}

lemma code_trace (n k : ℕ) (T : Tr) : traceOn n k (mid n k T) T := by
  intro i hi hi'
  simp only [mid,mem_filter,mem_Ico, show 1 ≤ i by omega, hi', and_self,true_and]

set_option maxHeartbeats 900000 in
lemma mem_cells (hk : 3 ≤ k) (hs : valid n k s) :
    T ∈ cells n k s ↔ IsTriangulation n T ∧ code n k T = s := by
  rw [cells,mem_cyl]
  constructor
  · rintro ⟨hT,hE,hX⟩
    refine ⟨hT,Prod.ext ((hs.1.unique (by omega) hT hE).symm) ?_⟩
    change mid n k T = s.2
    ext i
    rw [mid,mem_filter]
    refine ⟨fun ⟨hi,he⟩ => (hX _ (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).mp he,
      fun hi => ⟨hs.2 hi, (hX _ (mem_Ico.mp (hs.2 hi)).1 (mem_Ico.mp (hs.2 hi)).2).mpr hi⟩⟩
  · rintro ⟨hT,rfl⟩
    exact ⟨hT,filter_subset _ _,code_trace n k T⟩

set_option maxHeartbeats 900000 in
lemma valid_marked (hs : s ∈ marked n k W F G) (hp : Pair n W F G)
    (hw : Short n k W) : valid n k s := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
  have ht := mem_tr.mp (hp.left (lost_sub _ _ _ _ hT))
  exact ⟨outer_of (show 2 ≤ k from le_trans (by decide) hw.low) hw.high ht (private_mate hp.hit hT).1,
    filter_subset _ _⟩

set_option maxHeartbeats 900000 in
lemma Short.classify (hw : Short n k W) (ht : IsTriangulation n T)
    (hd : (0,k) ∈ T) (he : d ∈ W.erase (0,k)) (hx : d ∈ T) :
    extD n k d ∨ ∃ i ∈ Ico 1 k, d = ear n i := by
  rcases d with ⟨x,y⟩
  obtain ⟨hne,he'⟩ := mem_erase.mp he
  have hD := ht.2.1 _ hx
  by_cases hy : k < y
  · refine Or.inl ⟨hD, ?_⟩
    have hcross := ht.2.2 _ hd _ hx
    simp only [Cross] at hcross
    dsimp
    omega
  have hh := hw.high
  have hL : y = x+2 := by
    have := hw.small _ he'
    simp only [isEar,IsDiagonal,ne_eq,Prod.mk.injEq] at this hne hD
    omega
  refine Or.inr ⟨x+1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [ear,if_neg (by omega),if_neg (by omega)]
  subst y
  rfl

set_option maxHeartbeats 900000 in
lemma code_preserve (hw : Short n k W) (ht : IsTriangulation n T)
    (hd : (0,k) ∈ T) (he : d ∈ W.erase (0,k)) (hx : d ∈ T)
    (hc : code n k T = code n k Z) : d ∈ Z := by
  rcases hw.classify ht hd he hx with h|⟨i,hi,rfl⟩
  · have h' : d ∈ (code n k T).1 := mem_filter.mpr ⟨hx,h⟩
    rw [hc] at h'
    exact (mem_filter.mp h').1
  have h' : i ∈ (code n k T).2 := mem_filter.mpr ⟨hi,hx⟩
  rw [hc] at h'
  exact (mem_filter.mp h').2

lemma code_touch (hw : Short n k W) (ht : IsTriangulation n T)
    (hd : (0,k) ∈ T) (hc : code n k T = code n k Z) (hx : touch (W.erase (0,k)) T V) :
    touch (W.erase (0,k)) Z V := by
  obtain ⟨e,he,hE,hV⟩ := hx
  exact ⟨e,he,code_preserve hw ht hd he hE hc,hV⟩

set_option maxHeartbeats 900000 in
lemma code_miss (hw : Short n k W) (hv : IsTriangulation n V)
    (hd : (0,k) ∈ V) (hc : code n k T = code n k Z) (hx : ¬ touch (W.erase (0,k)) T V) :
    ¬ touch (W.erase (0,k)) Z V := by
  rintro ⟨e,he,hz,hv'⟩
  apply hx
  refine ⟨e,he,?_,hv'⟩
  rcases hw.classify hv hd he hv' with h|⟨i,hi,rfl⟩
  · have h' : e ∈ (code n k Z).1 := mem_filter.mpr ⟨hz,h⟩
    rw [← hc] at h'
    exact (mem_filter.mp h').1
  have h' : i ∈ (code n k Z).2 := mem_filter.mpr ⟨hi,hz⟩
  rw [← hc] at h'
  exact (mem_filter.mp h').2

end

end

/-! ### Expanding classes and forcing large losses -/

section

section

def copies (n k : ℕ) (P : Finset Sig) : Fam :=
  {T ∈ tr n | code n k T ∈ P}

def enlarged (n k : ℕ) (W : Tr) (F G : Fam) (P : Finset Sig) : Fam :=
  keep W (0,k) F G ∪ copies n k P

def wt (k : ℕ) (s : Sig) : ℤ := prof s.2 k k

def cost (k : ℕ) (s : Sig) : ℤ := prof s.2 k (k-2)

variable {n k : ℕ} {T V W Z : Tr} {s : Sig} {F G : Fam} {P : Finset Sig}

set_option maxHeartbeats 900000 in
lemma copies_size (hw : Short n k W) (hp : Pair n W F G) (hs : P ⊆ marked n k W F G) :
    ((copies n k P).card : ℤ) = ∑ a ∈ P, wt k a := by
  rw [card_eq_sum_card_fiberwise (s:=copies n k P) (f:=code n k) (t:=P) (fun _ h => (mem_filter.mp h).2),
    Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  have hc := valid_marked (hs ha) hp hw
  have heq : {T ∈ copies n k P | code n k T = a} = cells n k a := by
    ext Y
    rw [mem_cells hw.low hc]
    simp only [copies,mem_filter,mem_tr]
    exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩, fun ⟨h,h'⟩ => ⟨⟨h,h'.symm ▸ ha⟩,h'⟩⟩
  rw [heq]
  exact (slice_counts hw.low hw.high hc.1 a.2).1

set_option maxHeartbeats 900000 in
lemma loss_cover (hw : Short n k W) (hp : Pair n W F G) :
    ((lost W (0,k) F G).card : ℤ) ≤ ∑ a ∈ marked n k W F G, cost k a := by
  rw [card_eq_sum_card_image (code n k), Nat.cast_sum]
  apply sum_le_sum
  intro a ha
  have hc := valid_marked (show a ∈ marked n k W F G from ha) hp hw
  have hh : {T ∈ lost W (0,k) F G | code n k T = a} ⊆ cyl n (insert (0,k) a.1) k a.2 := by
    intro Y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    obtain ⟨ht,hA,hX⟩ := mem_cyl.mp ((mem_cells hw.low hc).mpr
      ⟨mem_tr.mp (hp.left (lost_sub _ _ _ _ h)),h'⟩)
    exact mem_cyl.mpr ⟨ht,insert_subset_iff.mpr ⟨(private_mate hp.hit h).1,hA⟩,hX⟩
  rw [cost,← (slice_counts hw.low hw.high hc.1 a.2).2]
  exact_mod_cast card_le_card hh

lemma enlarged_sub (hp : Pair n W F G) (P : Finset Sig) (k : ℕ) :
    enlarged n k W F G P ⊆ tr n :=
  union_subset ((keep_sub ..).trans hp.left) (filter_subset _ _)

set_option maxHeartbeats 900000 in
lemma enlarged_size (hw : Short n k W) (hp : Pair n W F G) (hs : P ⊆ marked n k W F G) :
    ((enlarged n k W F G P).card : ℤ) =
      ((keep W (0,k) F G).card : ℤ) + ∑ a ∈ P, wt k a := by
  have hdis : Disjoint (keep W (0,k) F G) (copies n k P) := by
    apply disjoint_left.mpr
    intro Z hz hz'
    obtain ⟨Y,hy,he⟩ := mem_image.mp (hs (mem_filter.mp hz').2)
    obtain ⟨_,V,hv,hd,hx⟩ := private_mate hp.hit hy
    exact code_miss hw (mem_tr.mp (hp.right hv)) hd he hx ((mem_keep.mp hz).2 V hv)
  rw [enlarged, card_union_of_disjoint hdis,Nat.cast_add,copies_size hw hp hs]

set_option maxHeartbeats 900000 in
lemma enlarged_hit (hw : Short n k W) (hp : Pair n W F G) (hs : P ⊆ marked n k W F G) :
    mix (W.erase (0,k)) (enlarged n k W F G P) (keep W (0,k) G F) := by
  intro Z hz V hv
  rcases mem_union.mp hz with h|h
  · exact (mem_keep.mp h).2 V (keep_sub _ _ _ _ hv)
  obtain ⟨Y,hy,he⟩ := mem_image.mp (hs (mem_filter.mp h).2)
  have hy' := lost_sub _ _ _ _ hy
  exact code_touch hw (mem_tr.mp (hp.left hy')) (private_mate hp.hit hy).1 he
    ((mem_keep.mp hv).2 _ hy').flip

set_option maxHeartbeats 900000 in
lemma all_enlarged (hw : Short n k W) (hp : Pair n W F G)
    (hi : strong n (W.erase (0,k))) :
    (((keep W (0,k) F G).card : ℤ) + ∑ a ∈ marked n k W F G, wt k a) *
       (keep W (0,k) G F).card ≤ C n * C n := by
  rw [← enlarged_size hw hp Subset.rfl]
  exact hi _ _ (enlarged_sub hp _ _) ((keep_sub ..).trans hp.right)
    (enlarged_hit hw hp Subset.rfl)

set_option maxHeartbeats 900000 in
lemma chosen_enlarged (hw : Short n k W) (hp : Pair n W F F)
    (hi : single n (W.erase (0,k))) (hs : P ⊆ marked n k W F F)
    (hm : mix (W.erase (0,k)) (copies n k P) (copies n k P)) :
    ((keep W (0,k) F F).card : ℤ) + ∑ a ∈ P, wt k a ≤ C n := by
  rw [← enlarged_size hw hp hs]
  have hh := enlarged_hit hw hp hs
  apply hi _ (enlarged_sub hp P k)
  intro T ht V hv
  by_cases h : V ∈ keep W (0,k) F F
  · exact hh _ ht _ h
  by_cases h' : T ∈ keep W (0,k) F F
  · exact (hh _ hv _ h').flip
  exact hm _ ((mem_union.mp ht).resolve_left h') _ ((mem_union.mp hv).resolve_left h)

end

section

def gain (n : ℕ) (W : Tr) (d : D) (F G : Fam) (p q : ℤ) : Prop :=
  (q * (F.card : ℤ) + p * (lost W d F G).card) * (keep W d G F).card ≤ q * (C n*C n)

variable {n k : ℕ} {d : D} {W : Tr} {F G : Fam} {p q t u : ℤ}

set_option maxHeartbeats 900000 in
lemma push_gain (hw : Short n k W) (hp : Pair n W F G) (hi : strong n (W.erase (0,k)))
    (hq : 0 < q) (hb : (p+q)*(lost W (0,k) F G).card ≤
        q * ∑ a ∈ marked n k W F G, wt k a) :
    gain n W (0,k) F G p q := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (all_enlarged hw hp hi) hq.le)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← loss_part W (0,k) F G]
  linarith

set_option maxHeartbeats 900000 in
lemma term_gain (hw : Short n k W) (hp : Pair n W F G) (hi : strong n (W.erase (0,k)))
    (hp0 : 0 < p) (hq : 0 < q)
    (hb : ∀ a ∈ marked n k W F G, (p+q)*cost k a ≤ q*wt k a) :
    gain n W (0,k) F G p q := by
  apply push_gain hw hp hi hq
  refine le_trans (mul_le_mul_of_nonneg_left (loss_cover hw hp) (by omega : 0 ≤ p+q)) ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum hb

set_option maxHeartbeats 900000 in
lemma force_loss (h : C n * C n < (F.card : ℤ)*G.card)
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (hu : 0 < u)
    (hf : gain n W d F G p q) (hg : gain n W d G F t u) :
    (p*t-q*u)*(F.card : ℤ) < p*(t+u)*(lost W d F G).card := by
  have h1 := lt_of_le_of_lt hf (mul_lt_mul_of_pos_left h hq)
  have h2 := lt_of_le_of_lt hg (mul_lt_mul_of_pos_left h hu)
  let l : ℤ := (lost W d F G).card
  let m : ℤ := (lost W d G F).card
  have hl : (0:ℤ) ≤ l := by unfold l; positivity
  have hm : (0:ℤ) ≤ m := by unfold m; positivity
  rw [show ((keep W d F G).card : ℤ) = F.card-l by
    unfold l; have := loss_part W d F G; omega] at h2
  rw [show ((keep W d G F).card : ℤ) = G.card-m by
    unfold m; have := loss_part W d G F; omega] at h1
  change (q*F.card+p*l)*(G.card-m)<q*(F.card*G.card) at h1
  change (u*G.card+t*m)*(F.card-l)<u*(F.card*G.card) at h2
  have h3 : p*l*G.card < m*(q*F.card+p*l) := by linarith only [h1]
  have h4 : t*m*(F.card-l) < u*G.card*l := by linarith only [h2]
  have hl' : 0 ≤ (F.card : ℤ)-l := by unfold l; have := loss_part W d F G; omega
  have hm1 := mul_le_mul_of_nonneg_right h3.le (mul_nonneg ht.le hl')
  have hpos : 0 < q*(F.card : ℤ)+p*l := by
    by_contra! hle
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hm hle).trans
      (show (0:ℤ) ≤ p*l*G.card by positivity))) h3
  have hm2 := mul_lt_mul_of_pos_right h4 hpos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ l*(G.card : ℤ) by positivity)
  change l*G.card*((p*t-q*u)*(F.card : ℤ)) < l*G.card*(p*(t+u)*l)
  linarith only [hm1,hm2]

lemma prof_ratio3 (hk : 9 ≤ k) (s : Sig) : 3*cost k s ≤ wt k s := by
  have h := (prof_rep s.2 k).1.ineq (p:=3) (q:=1) (N:=k-2) (by
    intro j; simpa using walk3 (show 7 ≤ k-2 by omega) j)
  rw [show k-2+2=k by omega, one_mul] at h
  exact h

lemma prof_ratio14 (hk : 7 ≤ k) (s : Sig) : 14*cost k s ≤ 5*wt k s := by
  have h := (prof_rep s.2 k).1.ineq (p:=14) (q:=5) (N:=k-2) (walk14 (by omega))
  rw [show k-2+2=k by omega] at h
  exact h

lemma prof_ratio5 (hk : 5 ≤ k) (s : Sig) : 5*cost k s ≤ 2*wt k s := by
  have h := (prof_rep s.2 k).1.ineq (p:=5) (q:=2) (N:=k-2) (walk5 (by omega))
  rw [show k-2+2=k by omega] at h
  exact h

end

end

/-! ### Catalan estimates and capacity of the cut -/

section

section

abbrev cat (s : ℕ) : ℤ := (catalan s : ℤ)

set_option maxHeartbeats 900000 in
lemma cat_step (s : ℕ) : ((s : ℤ)+2)*cat (s+1) = (4*(s : ℤ)+2)*cat s := by
  have h := Nat.succ_mul_centralBinom_succ s
  rw [← succ_mul_catalan_eq_centralBinom,← succ_mul_catalan_eq_centralBinom] at h
  have h' : (s+1)*((s+2)*catalan (s+1)) = (s+1)*((4*s+2)*catalan s) := by
    linarith only [h]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) h'

set_option maxHeartbeats 900000 in
lemma cat_pos (s : ℕ) : 0 < cat s := by
  induction s with
  | zero => simp [cat]
  | succ s ih =>
    by_contra! h
    have hp : 0 < (4*(s : ℤ)+2)*cat s := by positivity
    rw [← cat_step] at hp
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)) hp

set_option maxHeartbeats 900000 in
lemma cat_continue {a b : ℤ} {i j : ℕ} (ha : 0 ≤ a) (hij : i ≤ j)
    (h : a*cat i ≤ b*cat j) : a*cat (i+1) ≤ b*cat (j+1) := by
  have h1 : (4*(i : ℤ)+2)*(j+2) ≤ (4*(j : ℤ)+2)*(i+2) := by
    have : (i:ℤ) ≤ j := by omega
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℤ)+2)*(j+2) by positivity)
  calc
    _ = ((4*(i : ℤ)+2)*(j+2))*(a*cat i) := by
      linear_combination a*((j:ℤ)+2)*cat_step i
    _ ≤ ((4*(j : ℤ)+2)*(i+2))*(b*cat j) :=
      mul_le_mul h1 h (mul_nonneg ha (cat_pos i).le) (by positivity)
    _ = _ := by linear_combination -b*((i:ℤ)+2)*cat_step j

lemma cat_ratio {a b : ℤ} {i j : ℕ} (ha : 0 ≤ a) (hij : i ≤ j)
    (h : a*cat i ≤ b*cat j) (s : ℕ) : a*cat (i+s) ≤ b*cat (j+s) := by
  induction s with
  | zero => exact h
  | succ s ih => exact cat_continue ha (Nat.add_le_add_right hij s) ih

lemma cat5 : cat 5 = 42 := by unfold cat; rw [catalan_eq_centralBinom_div]; decide +kernel
lemma cat9 : cat 9 = 4862 := by unfold cat; rw [catalan_eq_centralBinom_div]; decide +kernel

set_option maxHeartbeats 900000 in
lemma product_cap {a b : ℕ} (ha : 5 ≤ a) (hb : 5 ≤ b) :
    35*cat a*cat b ≤ 13*cat (a+b-1) := by
  have base : 35*cat 5*cat 5 ≤ 13*cat 9 := by rw [cat5,cat9]; decide
  have hi := cat_ratio (by rw [cat5];decide) (by omega) base (a-5)
  rw [show 5+(a-5)=a by omega, show 9+(a-5)=a+4 by omega] at hi
  have hx : 35*cat a*cat 5 ≤ 13*cat (a+4) := by linarith only [hi]
  have hy := cat_ratio (mul_nonneg (by decide) (cat_pos _).le) (by omega) hx (b-5)
  rwa [show 5+(b-5)=b by omega,show a+4+(b-5)=a+b-1 by omega] at hy

end

section

variable {n k : ℕ} {E W : Tr} {F G : Fam}

set_option maxHeartbeats 900000 in
lemma outer_bound (hk : 3 ≤ k) (hn : k+2 ≤ n) (A : Fam)
    (hA : ∀ B ∈ A, Outer n k B) : A.card ≤ catalan (n-k-1) := by
  let f := fun B : Tr => B.image (proj n k)
  have hs : A.image f ⊆ tr (n-k+1) := by
    intro T ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    exact mem_tr.mpr ((hA _ hb).triang (by omega))
  have hle : ∀ B ∈ A, ∀ D ∈ A, f B = f D → B ⊆ D := by
    intro B hb D hd h d h'
    have hx : proj n k d ∈ f D := h ▸ (show proj n k d ∈ f B from mem_image_of_mem _ h')
    obtain ⟨e,he,heq⟩ := mem_image.mp hx
    rw [← proj_inj (by omega) ((hA _ hd).diag _ he) ((hA _ hb).diag _ h') heq]
    exact he
  have h := card_le_card hs
  rw [card_image_of_injOn (show Set.InjOn f (↑A) from fun B hb D hd he =>
        Subset.antisymm (hle _ hb _ hd he) (hle _ hd _ hb he.symm)),
    tr_card _ (by omega),show n-k+1-2=n-k-1 by omega] at h
  exact h

set_option maxHeartbeats 900000 in
lemma outer_inner_count (hk : 3 ≤ k) (hn : k+2 ≤ n) (hE : Outer n k E) :
    (fibre n (insert (0,k) E)).card = catalan (k-1) := by
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hn' : k+3 ≤ n
    · obtain ⟨j,hj,hj',he⟩ := hE.has_ear (by omega) hn'
      let B := E.erase (ear n j)
      have hb : ∀ d ∈ insert (0,k) B, avoids j d ∧ d ≠ ear n j := by
        intro d hd
        rcases mem_insert.mp hd with rfl|hd
        · unfold ear; split_ifs <;> simp only [avoids,ne_eq,Prod.mk.injEq] <;> omega
        exact ⟨(cross_ear (by omega) hj' (hE.diag _ (mem_of_mem_erase hd)).1).mp
          (hE.nc _ he _ (mem_of_mem_erase hd)),ne_of_mem_erase hd⟩
      have h := fibre_delete (by omega) hj' hb
      have hB : insert (ear n j) B = E := insert_erase he
      rw [insert_comm,hB,image_insert,show down j (0,k) = (0,k) by
        simp [down,delV,hj, show 0 < j by omega]] at h
      rw [h]
      exact ih (n-1) (by omega) (by omega) (outer_down hk hn' hE hj hj' he)
    have he : E = ∅ := card_eq_zero.mp (by rw [hE.size];omega)
    subst E
    have heq : ear n (n-1) = (0,k) := by
      rw [ear,if_neg (by omega),if_pos (by omega),show n-2=k by omega]
    rw [← heq, fibre_delete (by omega) (by omega) (by simp), image_empty]
    simp only [fibre,empty_subset,filter_true]
    rw [tr_card _ (by omega),show n-1-2=k-1 by omega]

set_option maxHeartbeats 900000 in
lemma cap_loss (hw : Short n k W) (hp : Pair n W F G) :
    ((lost W (0,k) F G).card : ℤ) ≤ cat (k-1) * cat (n-k-1) := by
  let B := lost W (0,k) F G
  let A := B.image (exterior n k)
  have hk := hw.low
  have hn := hw.high
  have hA : ∀ D ∈ A, Outer n k D := by
    intro D hd
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hd
    exact outer_of (by omega) hn (mem_tr.mp (hp.left (lost_sub _ _ _ _ hy)))
      (private_mate hp.hit hy).1
  suffices B.card ≤ catalan (k-1) * catalan (n-k-1) by exact_mod_cast this
  rw [card_eq_sum_card_image (exterior n k) B]
  refine le_trans (b := ∑ _ ∈ A, catalan (k-1)) (sum_le_sum ?_) ?_
  · intro D hd
    rw [← outer_inner_count hk hn (hA _ hd)]
    apply card_le_card
    intro T ht
    obtain ⟨hy,rfl⟩ := mem_filter.mp ht
    exact mem_fibre.mpr ⟨mem_tr.mp (hp.left (lost_sub _ _ _ _ hy)),insert_subset_iff.mpr
      ⟨(private_mate hp.hit hy).1, filter_subset _ _⟩⟩
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (outer_bound hk hn A hA)

set_option maxHeartbeats 900000 in
lemma cap_scaled (hw : Short n k W) (hp : Pair n W F G)
    (hk : 6 ≤ k) (hn : 2*k ≤ n) :
    35*((lost W (0,k) F G).card : ℤ) ≤ 13*C n := by
  have h := product_cap (show 5 ≤ k-1 by omega) (show 5 ≤ n-k-1 by omega)
  rw [show k-1+(n-k-1)-1=n-3 by omega] at h
  change _ ≤ 13*cat (n-3)
  linarith only [h, cap_loss hw hp]

end

end

/-! ### Exceptional traces and the long-chord step -/

section

def alt : Finset ℕ := {1,3,5}

lemma table6 (X : Finset ℕ) (h : X ⊆ Ico 1 6) :
    14*prof X 6 4 ≤ 5*prof X 6 6 + if X = alt then 3 else 0 := by
  exact (show ∀ Y ∈ (Ico 1 6 : Finset ℕ).powerset,
      14*prof Y 6 4 ≤ 5*prof Y 6 6 + if Y = alt then 3 else 0 by decide +kernel) X
    (mem_powerset.mpr h)

variable {n k : ℕ} {W : Tr} {F G : Fam}

set_option maxHeartbeats 900000 in
lemma exception_total (hw : Short n 6 W) (hp : Pair n W F G) :
    14*((lost W (0,6) F G).card : ℤ) ≤ 5*(∑ a ∈ marked n 6 W F G, wt 6 a)
      + 3 * cat (n-6-1) := by
  let P := marked n 6 W F G
  let B := P.filter (fun s => s.2 = alt)
  have hinj : Set.InjOn Prod.fst (↑B : Set Sig) := fun x hx y hy h =>
    Prod.ext h (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
  have hB : B.card ≤ catalan (n-6-1) := by
    rw [← card_image_of_injOn hinj]
    apply outer_bound (by decide) hw.high
    intro E he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact (valid_marked (mem_filter.mp hs).1 hp hw).1
  have h1 : 14*(∑ a ∈ P, cost 6 a) ≤ 5*(∑ a ∈ P, wt 6 a) +
      ∑ a ∈ P, (if a.2 = alt then (3:ℤ) else 0) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun a ha => table6 a.2 (valid_marked ha hp hw).2)
  have h2 : (∑ a ∈ P, (if a.2 = alt then (3:ℤ) else 0)) = 3*(B.card : ℤ) := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
  rw [h2] at h1
  have h3 : (B.card : ℤ) ≤ cat (n-6-1) := by exact_mod_cast hB
  change _ ≤ 5*(∑ a ∈ P, wt 6 a) + _
  have hh : ((lost W (0,6) F G).card : ℤ) ≤ ∑ a ∈ P, cost 6 a := loss_cover hw hp
  linarith only [hh,h1,h3]

set_option maxHeartbeats 900000 in
lemma long_reduce (hw : Short n k W) (hk : 6 ≤ k) (hn : 2*k ≤ n)
    (hi : strong n (W.erase (0,k))) : strong n W := by
  apply strong_inductive
  intro F G hp hle h
  have hlarge := large_left hle h
  have hcap := cap_scaled hw hp hk hn
  have hC : 0 ≤ C n := (cat_pos _).le
  by_cases h7 : 7 ≤ k
  · have hf : gain n W (0,k) F G 9 5 :=
      term_gain hw hp hi (by decide) (by decide) (fun s _ => prof_ratio14 h7 s)
    have hg : gain n W (0,k) G F 9 5 :=
      term_gain hw hp.flip hi (by decide) (by decide) (fun s _ => prof_ratio14 h7 s)
    have hl := force_loss h (by decide) (by decide) (by decide) (by decide) hf hg
    omega
  have heq : k=6 := by omega
  subst k
  have hf : gain n W (0,6) F G 3 2 :=
    term_gain hw hp hi (by decide) (by decide) (fun s _ => prof_ratio5 (by decide) s)
  have hg : gain n W (0,6) G F 3 2 :=
    term_gain hw hp.flip hi (by decide) (by decide) (fun s _ => prof_ratio5 (by decide) s)
  have hl := force_loss h (by decide) (by decide) (by decide) (by decide) hf hg
  have hD := product_cap (show 5 ≤ 5 by decide) (show 5 ≤ n-6-1 by omega)
  rw [cat5,show 5+(n-6-1)-1=n-3 by omega] at hD
  change 35*42*cat (n-6-1) ≤ 13*C n at hD
  have hf' : gain n W (0,6) F G 7 4 := by
    apply push_gain hw hp hi (by decide)
    have := exception_total hw hp
    omega
  have := force_loss h (by decide) (by decide) (by decide) (by decide) hf' hg
  omega

end

/-! ### Compatible ticket choices for short chords -/

section

def earsIn (n : ℕ) (W : Tr) : Prop := ∀ i < n, ear n i ∈ W

def selected (P : Finset Sig) (i j h : ℕ) (s : Sig) : Prop :=
  i ∈ s.2 ∨ (0 < j ∧ s.2 = {j} ∧ (s.1,({j,h} : Finset ℕ)) ∉ P)

structure Ticket (k i j h : ℕ) : Prop where
  pick : 0 < i ∧ i < k
  extra : 0 < j → j < k ∧ 0 < h ∧ h < k ∧ (i+1=h ∨ h+1=i) ∧
    0 < prof {j,h} k (k-2)

variable {n k i j h : ℕ} {W T V : Tr} {F : Fam}

set_option maxHeartbeats 900000 in
lemma inner_ear (hw : Short n k W) (hw' : earsIn n W) (hi : 0 < i) (hi' : i < k) :
    ear n i ∈ W.erase (0,k) := by
  have hh := hw.high
  refine mem_erase.mpr ⟨?_,hw' _ (by omega)⟩
  have := hw.low
  rw [ear,if_neg (by omega),if_neg (by omega)]
  simp only [ne_eq,Prod.mk.injEq]
  omega

lemma inner_share (hw : Short n k W) (hw' : earsIn n W)
    (ht : i ∈ mid n k T) (hv : i ∈ mid n k V) : touch (W.erase (0,k)) T V := by
  obtain ⟨hi,he⟩ := mem_filter.mp ht
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  exact ⟨ear n i,inner_ear hw hw' h1 h2,he,(mem_filter.mp hv).2⟩

set_option maxHeartbeats 900000 in
lemma private_extension (hw : Short n k W) (hp : Pair n W F F)
    (ht : T ∈ lost W (0,k) F F)
    (hx : mid n k T = {j}) (h0 : 0 < j) (h1 : j < k) (h2 : 0 < h) (h3 : h < k)
    (h4 : 0 < prof {j,h} k (k-2))
    (h5 : (exterior n k T, ({j,h} : Finset ℕ)) ∉ marked n k W F F) :
    ∃ Y ∈ keep W (0,k) F F, exterior n k Y = exterior n k T ∧ mid n k Y = {j,h} := by
  have hT := lost_sub _ _ _ _ ht
  have hT' := mem_tr.mp (hp.left hT)
  have hd := (private_mate hp.hit ht).1
  let E := exterior n k T
  have hE : Outer n k E := outer_of (le_trans (by decide) hw.low) hw.high hT' hd
  have hpos := (slice_counts hw.low hw.high hE {j,h}).2
  have hn : (cyl n (insert (0,k) E) k {j,h}).Nonempty := card_pos.mp (by omega)
  obtain ⟨Y,hY⟩ := hn
  obtain ⟨hy,he,htr⟩ := mem_cyl.mp hY
  obtain ⟨hD,hE'⟩ := insert_subset_iff.mp he
  have hmid : mid n k Y = {j,h} := by
    ext a
    simp only [mid, mem_filter]
    constructor
    · rintro ⟨ha,haY⟩
      exact (htr a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2).mp haY
    intro ha
    have hai : a ∈ Ico 1 k := by
      simp only [mem_insert,mem_singleton,mem_Ico] at ha ⊢
      omega
    exact ⟨hai,(htr a (mem_Ico.mp hai).1 (mem_Ico.mp hai).2).mpr ha⟩
  have hext : exterior n k Y = E := (hE.unique (le_trans (by decide) hw.low) hy hE').symm
  have hyF : Y ∈ F := by
    apply hp.full Y (mem_tr.mpr hy)
    intro Z hz
    obtain ⟨d,hwD,htD,hzD⟩ := hp.hit _ hT _ hz
    refine ⟨d,hwD,?_,hzD⟩
    by_cases hde : d=(0,k)
    · rwa [hde]
    rcases hw.classify hT' hd (mem_erase.mpr ⟨hde,hwD⟩) htD with h|⟨a,ha,rfl⟩
    · exact hE' (mem_filter.mpr ⟨htD,h⟩)
    have hh : a ∈ mid n k T := mem_filter.mpr ⟨ha, htD⟩
    have hm : a ∈ mid n k Y := by rw [hmid]; rw [hx] at hh; simp [mem_singleton.mp hh]
    exact (mem_filter.mp hm).2
  refine ⟨Y, ?_, hext,hmid⟩
  by_contra hbad
  have hyl : Y ∈ lost W (0,k) F F := mem_sdiff.mpr ⟨hyF,hbad⟩
  exact h5 (mem_image.mpr ⟨Y,hyl,Prod.ext hext hmid⟩)

set_option maxHeartbeats 900000 in
lemma extra_contact (hw : Short n k W) (hp : Pair n W F F) (hk : Ticket k i j h)
    (ht : T ∈ lost W (0,k) F F) (hv : V ∈ lost W (0,k) F F)
    (hi : i ∈ mid n k V) (hj : 0 < j) (hx : mid n k T = {j})
    (h5 : (exterior n k T, ({j,h} : Finset ℕ)) ∉ marked n k W F F) :
    touch (W.erase (0,k)) T V := by
  obtain ⟨h1,h2,h3,h4,hb⟩ := hk.extra hj
  obtain ⟨Y,hy,hE,hX⟩ := private_extension hw hp ht hx hj h1 h2 h3 hb h5
  have hV := lost_sub _ _ _ _ hv
  have hV' := mem_tr.mp (hp.left hV)
  obtain ⟨d,hd,hyD,hvD⟩ := (mem_keep.mp hy).2 V hV
  refine ⟨d,hd,?_,hvD⟩
  rcases hw.classify hV' (private_mate hp.hit hv).1 hd hvD with he|⟨a,ha,rfl⟩
  · have h : d ∈ exterior n k Y := mem_filter.mpr ⟨hyD,he⟩
    rw [hE] at h
    exact (mem_filter.mp h).1
  have h : a ∈ mid n k Y := mem_filter.mpr ⟨ha,hyD⟩
  rw [hX,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · have hh : a ∈ mid n k T := by simp [hx]
    exact (mem_filter.mp hh).2
  have hl := hw.low
  have hu := hw.high
  have hh := hk.pick
  have hn := (pair_ear (by omega) (show i<n by omega) (show a<n by omega)).mp
    (hV'.2.2 _ (mem_filter.mp hi).2 _ hvD)
  omega

end

/-! ### The finite promotion budgets -/

section

section

def takeWt (k : ℕ) (P : Finset Sig) (i j h : ℕ) (s : Sig) : ℤ :=
  if selected P i j h s then wt k s else 0

def credit (P : Finset Sig) (j h : ℕ) (s : Sig) : ℤ :=
  (if s.2 = {j,h} then 1 else 0) - (if s.2 = {j} ∧ (s.1,({j,h} : Finset ℕ)) ∈ P then 1 else 0)

variable {n k i j h : ℕ} {W T V : Tr} {F : Fam} {P : Finset Sig}

set_option maxHeartbeats 900000 in
lemma credit_sum (P : Finset Sig) (j h : ℕ) : 0 ≤ ∑ s ∈ P, credit P j h s := by
  let A := {s ∈ P | s.2 = {j} ∧ (s.1,({j,h} : Finset ℕ)) ∈ P}
  let B := {s ∈ P | s.2 = {j,h}}
  have hle : A.card ≤ B.card := by
    refine card_le_card_of_injOn (fun s => (s.1,({j,h} : Finset ℕ))) ?_ ?_
    · intro s hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).2.2,rfl⟩
    intro s hs t ht he
    exact Prod.ext (Prod.mk.inj he).1
      ((mem_filter.mp hs).2.1.trans (mem_filter.mp ht).2.1.symm)
  unfold credit
  rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one,sub_nonneg]
  exact_mod_cast hle

set_option maxHeartbeats 900000 in
lemma ticket_meet (hw : Short n k W) (he : earsIn n W) (hp : Pair n W F F)
    (hk : Ticket k i j h) (ht : T ∈ lost W (0,k) F F) (hv : V ∈ lost W (0,k) F F)
    (hts : selected (marked n k W F F) i j h (code n k T))
    (hvs : selected (marked n k W F F) i j h (code n k V)) :
    touch (W.erase (0,k)) T V := by
  change i ∈ mid n k T ∨ _ at hts
  change i ∈ mid n k V ∨ _ at hvs
  rcases hts with hi|⟨hj,hT,hX⟩ <;> rcases hvs with hi'|⟨hj',hV,hY⟩
  · exact inner_share hw he hi hi'
  · exact (extra_contact hw hp hk hv ht hi hj' hV hY).flip
  · exact extra_contact hw hp hk ht hv hi' hj hT hX
  · exact inner_share (i:=j) hw he (show j ∈ (code n k T).2 by simp [hT])
      (show j ∈ (code n k V).2 by simp [hV])

set_option maxHeartbeats 900000 in
lemma ticket_bound (hw : Short n k W) (he : earsIn n W) (hp : Pair n W F F)
    (hi : single n (W.erase (0,k))) (hk : Ticket k i j h) :
    ∑ s ∈ marked n k W F F, takeWt k (marked n k W F F) i j h s ≤
      C n - (keep W (0,k) F F).card := by
  let P := marked n k W F F
  let Q := P.filter (selected P i j h)
  unfold takeWt
  rw [← sum_filter,le_sub_iff_add_le,add_comm]
  apply chosen_enlarged hw hp hi (show Q ⊆ marked n k W F F from filter_subset _ _)
  intro Y hy Z hz
  obtain ⟨a,ha⟩ := mem_filter.mp (mem_filter.mp hy).2
  obtain ⟨b,hb⟩ := mem_filter.mp (mem_filter.mp hz).2
  obtain ⟨T,ht,hT⟩ := mem_image.mp a
  obtain ⟨V,hv,hV⟩ := mem_image.mp b
  rw [← hT] at ha
  rw [← hV] at hb
  have hhit := ticket_meet hw he hp hk ht hv ha hb
  have ht' := mem_tr.mp (hp.left (lost_sub _ _ _ _ ht))
  have hv' := mem_tr.mp (hp.left (lost_sub _ _ _ _ hv))
  have hhit' := code_touch hw ht' (private_mate hp.hit ht).1 hT hhit
  exact (code_touch hw hv' (private_mate hp.hit hv).1 hV hhit'.flip).flip

end

section

def prize (k : ℕ) (X : Finset ℕ) (i j _h : ℕ) (b : Bool) : ℤ :=
  if i ∈ X ∨ (0 < j ∧ X = {j} ∧ b ≠ true) then prof X k k else 0

def fee (X : Finset ℕ) (j h : ℕ) (b : Bool) : ℤ :=
  (if X = {j,h} then 1 else 0) - (if X = {j} ∧ b = true then 1 else 0)

set_option maxHeartbeats 900000 in
lemma budget3 (P : Finset Sig) (s : Sig) (hs : s.2 ⊆ Ico 1 3) :
    2*cost 3 s ≤
      1*takeWt 3 P 1 0 0 s +
      1*takeWt 3 P 2 0 0 s := by
  have hx : ∀ (X : Finset ℕ), X ∈ (Ico 1 3 : Finset ℕ).powerset →
      2*prof X 3 1 ≤
      1*prize 3 X 1 0 0 false +
      1*prize 3 X 2 0 0 false := by decide +kernel
  have h := hx s.2 (mem_powerset.mpr hs)
  simpa [cost, takeWt, selected, wt, prize] using h

set_option maxHeartbeats 900000 in
lemma budget4 (P : Finset Sig) (s : Sig) (hs : s.2 ⊆ Ico 1 4) :
    10*cost 4 s + 1*credit P 1 3 s + 1*credit P 3 1 s ≤
      3*takeWt 4 P 1 0 0 s +
      3*takeWt 4 P 3 0 0 s +
      2*takeWt 4 P 2 1 3 s +
      2*takeWt 4 P 2 3 1 s := by
  have hx : ∀ (b : Bool) (X : Finset ℕ), X ∈ (Ico 1 4 : Finset ℕ).powerset →
      10*prof X 4 2 + 1*fee X 1 3 b + 1*fee X 3 1 b ≤
      3*prize 4 X 1 0 0 false +
      3*prize 4 X 3 0 0 false +
      2*prize 4 X 2 1 3 b +
      2*prize 4 X 2 3 1 b := by decide +kernel
  have h := hx (decide ((s.1,({1,3} : Finset ℕ)) ∈ P)) s.2 (mem_powerset.mpr hs)
  simpa [cost, takeWt, selected, wt, prize, credit, fee, show ({3,1} : Finset ℕ) = {1,3} by decide] using h

set_option maxHeartbeats 900000 in
lemma budget5 (P : Finset Sig) (s : Sig) (hs : s.2 ⊆ Ico 1 5) :
    20*cost 5 s + 4*credit P 1 3 s + 6*credit P 3 1 s + 6*credit P 2 4 s + 4*credit P 4 2 s ≤
      4*takeWt 5 P 1 0 0 s +
      4*takeWt 5 P 4 0 0 s +
      3*takeWt 5 P 2 1 3 s +
      3*takeWt 5 P 2 3 1 s +
      3*takeWt 5 P 3 2 4 s +
      3*takeWt 5 P 3 4 2 s := by
  have hx : ∀ (b c : Bool) (X : Finset ℕ), X ∈ (Ico 1 5 : Finset ℕ).powerset →
      20*prof X 5 3 + 4*fee X 1 3 b + 6*fee X 3 1 b + 6*fee X 2 4 c + 4*fee X 4 2 c ≤
      4*prize 5 X 1 0 0 false +
      4*prize 5 X 4 0 0 false +
      3*prize 5 X 2 1 3 b +
      3*prize 5 X 2 3 1 b +
      3*prize 5 X 3 2 4 c +
      3*prize 5 X 3 4 2 c := by decide +kernel
  have h := hx (decide ((s.1,({1,3} : Finset ℕ)) ∈ P))
    (decide ((s.1,({2,4} : Finset ℕ)) ∈ P)) s.2 (mem_powerset.mpr hs)
  simpa [cost, takeWt, selected, wt, prize, credit, fee, show ({3,1} : Finset ℕ) = {1,3} by decide,
    show ({4,2} : Finset ℕ) = {2,4} by decide] using h

end

end

/-! ### Removal of chords of lengths three, four, and five -/

section

set_option maxHeartbeats 900000 in
lemma rebate3 {n : ℕ} {W : Tr} {F : Fam} (hw : Short n 3 W) (he : earsIn n W)
    (hp : Pair n W F F) (hi : single n (W.erase (0,3))) : (F.card : ℤ) ≤ C n := by
  let P := marked n 3 W F F
  have hb := sum_le_sum (s:=P) (fun s hs => budget3 P s (valid_marked hs hp hw).2)
  simp only [sum_add_distrib,← mul_sum] at hb
  have hp0 := ticket_bound hw he hp hi (show Ticket 3 1 0 0 from
    ⟨by decide, fun hj => by omega⟩)
  have hp1 := ticket_bound hw he hp hi (show Ticket 3 2 0 0 from
    ⟨by decide, fun hj => by omega⟩)

  have ha := loss_cover hw hp
  have hc := loss_part W (0,3) F F
  dsimp only [P] at *
  linarith

set_option maxHeartbeats 900000 in
lemma rebate4 {n : ℕ} {W : Tr} {F : Fam} (hw : Short n 4 W) (he : earsIn n W)
    (hp : Pair n W F F) (hi : single n (W.erase (0,4))) : (F.card : ℤ) ≤ C n := by
  let P := marked n 4 W F F
  have hb := sum_le_sum (s:=P) (fun s hs => budget4 P s (valid_marked hs hp hw).2)
  simp only [sum_add_distrib,← mul_sum] at hb
  have hp0 := ticket_bound hw he hp hi (show Ticket 4 1 0 0 from
    ⟨by decide, fun hj => by omega⟩)
  have hp1 := ticket_bound hw he hp hi (show Ticket 4 3 0 0 from
    ⟨by decide, fun hj => by omega⟩)
  have hp2 := ticket_bound hw he hp hi (show Ticket 4 2 1 3 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hp3 := ticket_bound hw he hp hi (show Ticket 4 2 3 1 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hf0 := credit_sum P 1 3
  have hf1 := credit_sum P 3 1
  have ha := loss_cover hw hp
  have hc := loss_part W (0,4) F F
  dsimp only [P] at *
  linarith

set_option maxHeartbeats 900000 in
lemma rebate5 {n : ℕ} {W : Tr} {F : Fam} (hw : Short n 5 W) (he : earsIn n W)
    (hp : Pair n W F F) (hi : single n (W.erase (0,5))) : (F.card : ℤ) ≤ C n := by
  let P := marked n 5 W F F
  have hb := sum_le_sum (s:=P) (fun s hs => budget5 P s (valid_marked hs hp hw).2)
  simp only [sum_add_distrib,← mul_sum] at hb
  have hp0 := ticket_bound hw he hp hi (show Ticket 5 1 0 0 from
    ⟨by decide, fun hj => by omega⟩)
  have hp1 := ticket_bound hw he hp hi (show Ticket 5 4 0 0 from
    ⟨by decide, fun hj => by omega⟩)
  have hp2 := ticket_bound hw he hp hi (show Ticket 5 2 1 3 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hp3 := ticket_bound hw he hp hi (show Ticket 5 2 3 1 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hp4 := ticket_bound hw he hp hi (show Ticket 5 3 2 4 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hp5 := ticket_bound hw he hp hi (show Ticket 5 3 4 2 from
    ⟨by decide, fun hj => by decide +kernel⟩)
  have hf0 := credit_sum P 1 3
  have hf1 := credit_sum P 3 1
  have hf2 := credit_sum P 2 4
  have hf3 := credit_sum P 4 2
  have ha := loss_cover hw hp
  have hc := loss_part W (0,5) F F
  dsimp only [P] at *
  linarith


lemma earsIn.self {n : ℕ} {W : Tr} (he : earsIn n W) (hn : 4 ≤ n) :
    ∀ T ∈ tr n, touch W T T := by
  intro T ht
  obtain ⟨i,h1,h2,h3⟩ := triang_ear hn (mem_tr.mp ht)
  exact ⟨_,he i (by omega),h3,h3⟩

set_option maxHeartbeats 900000 in
lemma short_remove {n k : ℕ} {W : Tr} (hw : Short n k W) (he : earsIn n W)
    (hk : k ≤ 5) (hi : single n (W.erase (0,k))) : single n W := by
  have h1 := hw.low
  have h2 := hw.high
  intro F hf hm
  obtain ⟨G,hg,hp⟩ := sat_single hf hm (he.self (by omega))
  apply le_trans (show (F.card : ℤ) ≤ G.card by exact_mod_cast card_le_card hg)
  rcases show k=3 ∨ k=4 ∨ k=5 by omega with rfl|rfl|rfl
  · exact rebate3 hw he hp hi
  · exact rebate4 hw he hp hi
  · exact rebate5 hw he hp hi

end

/-! ### Cyclic ear labels -/

section

def allE (n : ℕ) : Tr := (range n).image (ear n)

def tips (n : ℕ) (A : Tr) : Finset ℕ := {i ∈ range n | ear n i ∈ A}

def nxt (n i : ℕ) : ℕ := if i+1=n then 0 else i+1

variable {n i j : ℕ} {d : D} {A W T : Tr}

@[simp] lemma mem_tips : i ∈ tips n A ↔ i < n ∧ ear n i ∈ A := by
  simp [tips]

set_option maxHeartbeats 900000 in
lemma mem_allE (hn : 4 ≤ n) : d ∈ allE n ↔ isEar n d := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact isEar_ear hn (mem_range.mp hx)
  intro h
  obtain ⟨x,hx,h'⟩ := ear_index hn h
  exact mem_image.mpr ⟨x,mem_range.mpr hx,h'.symm⟩

lemma ears_all (n : ℕ) : earsIn n (allE n) :=
  fun _ hi => mem_image_of_mem _ (mem_range.mpr hi)

lemma tips_sub (n : ℕ) (A : Tr) : (tips n A).image (ear n) ⊆ A := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact (mem_tips.mp hi).2

set_option maxHeartbeats 900000 in
lemma tips_eq (n : ℕ) (A : Tr) : (tips n A).image (ear n) = A ∩ allE n := by
  ext d
  rw [mem_inter]
  refine ⟨fun hd => ⟨?_,?_⟩,?_⟩
  · exact tips_sub n A hd
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact ears_all _ _ (mem_tips.mp hi).1
  intro hd
  obtain ⟨hd,h⟩ := hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_tips.mpr ⟨mem_range.mp hi,hd⟩)

lemma tips_origin (hn : 4 ≤ n) (h : ∀ d ∈ A, isEar n d) :
    (tips n A).image (ear n) = A := by
  rw [tips_eq, inter_eq_left.mpr (show A ⊆ allE n from fun _ hd => (mem_allE hn).mpr (h _ hd))]

lemma tips_count (hn : 5 ≤ n) (A : Tr) :
    (tips n A).card = (A ∩ allE n).card := by
  rw [← tips_eq,card_image_of_injOn (show Set.InjOn (ear n) (↑(tips n A)) from
    fun _ hi _ hj => ear_inj hn (mem_tips.mp hi).1 (mem_tips.mp hj).1)]

lemma nxt_lt (hi : i < n) : nxt n i < n := by unfold nxt; split <;> omega

lemma nxt_inj (_hi : i < n) (_hj : j < n) (h : nxt n i = nxt n j) : i = j := by
  unfold nxt at h; split_ifs at h <;> omega

lemma touching_nxt (hn : 4 ≤ n) (hi : i < n) : Cross (ear n i) (ear n (nxt n i)) := by
  by_contra h
  have H := (pair_ear hn hi (nxt_lt hi)).mp h
  unfold nxt at H;split at H <;> omega

set_option maxHeartbeats 900000 in
lemma tip_bound (hn : 4 ≤ n) (h : ∀ d ∈ A, ∀ e ∈ A, ¬ Cross d e) :
    2*(tips n A).card ≤ n := by
  let B := (tips n A).image (nxt n)
  have hh : B.card = (tips n A).card :=
    card_image_of_injOn (fun _ hi _ hj => nxt_inj (mem_tips.mp hi).1 (mem_tips.mp hj).1)
  have hd : Disjoint (tips n A) B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi1,hi2⟩ := mem_tips.mp hi
    exact h _ hi2 _ (mem_tips.mp hx).2 (touching_nxt hn hi1)
  have hs : tips n A ∪ B ⊆ range n := by
    intro x hx
    rcases mem_union.mp hx with h1|h2
    · exact mem_range.mpr (mem_tips.mp h1).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h2
    exact mem_range.mpr (nxt_lt (mem_tips.mp hi).1)
  have := card_le_card hs
  rw [card_union_of_disjoint hd,hh,card_range] at this
  omega

lemma clean_bound (hn : 4 ≤ n) (h : clean n A) : 2*A.card ≤ n := by
  have := card_image_le (s:=tips n A) (f:=ear n)
  rw [tips_origin hn h.1] at this
  have := tip_bound hn h.2
  omega

lemma allE_card (hn : 5 ≤ n) : (allE n).card = n := by
  rw [allE,card_image_of_injOn (show Set.InjOn (ear n) (↑(range n)) from
    fun _ hi _ hj => ear_inj hn (mem_range.mp hi) (mem_range.mp hj)),card_range]

lemma clean_of_sub (h : clean n W) (ha : A ⊆ W) : clean n A :=
  ⟨fun _ hd => h.1 _ (ha hd), fun _ hd _ he => h.2 _ (ha hd) _ (ha he)⟩

lemma single_clean (h : isEar n d) : clean n {d} := by
  refine ⟨?_,?_⟩
  · simpa using h
  simp [Cross]

lemma count_single (hn : 4 ≤ n) (h : isEar n d) : (fibre n {d}).card = catalan (n-3) := by
  rw [clean_count (by omega) (single_clean h),card_singleton,show n-2-1=n-3 by omega]

end

/-! ### Exact intersections and finite differences of Catalan numbers -/

section

section

def cut (n : ℕ) (A B : Tr) : Fam := {T ∈ fibre n A | Disjoint T B}

def face (n : ℕ) (R X A : Tr) : Fam := {T ∈ fibre n A | T ∩ R = X}

def slab (n : ℕ) (R : Tr) (P : Fam) (A : Tr) : Fam :=
  {T ∈ fibre n A | T ∩ R ∈ P}

variable {n : ℕ} {d : D} {A B T R X Y : Tr} {P : Fam}

@[simp] lemma mem_cut : T ∈ cut n A B ↔ IsTriangulation n T ∧ A ⊆ T ∧ Disjoint T B := by
  simp only [cut,mem_filter,mem_fibre,and_assoc]

@[simp] lemma mem_face : T ∈ face n R X A ↔ IsTriangulation n T ∧ A ⊆ T ∧ T ∩ R = X := by
  simp only [face,mem_filter,mem_fibre,and_assoc]

@[simp] lemma mem_slab : T ∈ slab n R P A ↔ IsTriangulation n T ∧ A ⊆ T ∧ T ∩ R ∈ P := by
  simp only [slab,mem_filter,mem_fibre,and_assoc]

set_option maxHeartbeats 900000 in
lemma cut_step (n : ℕ) (A B : Tr) (d : D) :
    (cut n (insert d A) B).card + (cut n A (insert d B)).card = (cut n A B).card := by
  have h1 : cut n (insert d A) B = {T ∈ cut n A B | d ∈ T} := by
    ext T
    simp only [mem_filter,mem_cut,insert_subset_iff]
    tauto
  have h2 : cut n A (insert d B) = {T ∈ cut n A B | d ∉ T} := by
    ext T
    simp only [mem_filter,mem_cut,disjoint_insert_right]
    tauto
  rw [h1,h2, card_filter_add_card_filter_not]

set_option maxHeartbeats 900000 in
lemma face_cut (hx : X ⊆ R) : face n R X A = cut n (A ∪ X) (R \ X) := by
  ext T
  rw [mem_face,mem_cut, union_subset_iff]
  constructor
  · rintro ⟨ht,ha,rfl⟩
    refine ⟨ht,⟨ha,inter_subset_left⟩,disjoint_left.mpr ?_⟩
    intro d hd h
    exact (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hd,(mem_sdiff.mp h).1⟩)
  rintro ⟨ht,⟨ha,hx'⟩,hb⟩
  refine ⟨ht,ha,Subset.antisymm ?_ (subset_inter hx' hx)⟩
  intro d hd
  obtain ⟨ht',hr⟩ := mem_inter.mp hd
  exact Classical.byContradiction fun h => disjoint_left.mp hb ht' (mem_sdiff.mpr ⟨hr,h⟩)

set_option maxHeartbeats 900000 in
lemma slab_sum (n : ℕ) (R : Tr) (P : Fam) (A : Tr) :
    ((slab n R P A).card : ℤ) = ∑ X ∈ P, ((face n R X A).card : ℤ) := by
  rw [card_eq_sum_card_fiberwise (s:=slab n R P A) (f:=fun T => T ∩ R) (t:=P)
      (fun _ h => (mem_slab.mp h).2.2), Nat.cast_sum]
  apply sum_congr rfl
  intro X hx
  have h : {T ∈ slab n R P A | T ∩ R = X} = face n R X A := by
    ext T
    rw [mem_filter,mem_slab,mem_face]
    exact ⟨fun ⟨⟨ht,ha,_⟩,he⟩ => ⟨ht,ha,he⟩,
      fun ⟨ht,ha,he⟩ => ⟨⟨ht,ha,he.symm ▸ hx⟩,he⟩⟩
  rw [h]

set_option maxHeartbeats 900000 in
lemma cut_compare (n : ℕ) (B : Tr) (h :
    ∀ X ⊆ B, (fibre n (A ∪ X)).card = (fibre n (Y ∪ X)).card) :
    (cut n A B).card = (cut n Y B).card := by
  induction B using Finset.induction_on generalizing A Y with
  | empty => simpa [cut] using h ∅ (by simp)
  | @insert d B hd ih =>
    have h1 : (cut n A B).card = (cut n Y B).card :=
      ih fun X hx => h X (hx.trans (subset_insert ..))
    have h2 : (cut n (insert d A) B).card = (cut n (insert d Y) B).card := by
      apply ih
      intro X hx
      simpa only [insert_union, union_insert] using h (insert d X) (insert_subset_insert d hx)
    have := cut_step n A B d
    have := cut_step n Y B d
    omega

end

section

def delta (s : ℕ) : ℕ → ℤ
  | 0 => cat s
  | r+1 => delta (s+1) r - delta s r
termination_by r => r

set_option maxHeartbeats 900000 in
lemma delta_rec (s r : ℕ) : ((s:ℤ)+r+2)*delta s (r+1) =
    (3*(s:ℤ)+2*r)*delta s r + 3*r*delta s (r-1) := by
  induction r generalizing s with
  | zero =>
    simp only [delta,Nat.cast_zero]
    linarith only [cat_step s]
  | succ r ih =>
    have h : 3*(r:ℤ)*(delta (s+1) (r-1) - delta s (r-1)) = 3*r*delta s r := by
      cases r with
      | zero => simp
      | succ r => rw [Nat.succ_sub_one,← delta]
    have h1 := ih (s+1)
    have h2 := ih s
    have h3 := (show delta s (r+1) = delta (s+1) r - delta s r by rw [delta])
    have h4 := (show delta s (r+1+1) = delta (s+1) (r+1) - delta s (r+1) by rw [delta])
    rw [Nat.succ_sub_one]
    push_cast at h1 ⊢
    linear_combination h1 - h2 + h + ((s:ℤ)+r+3)*h4 - (3*(s:ℤ)+2*r+3)*h3

set_option maxHeartbeats 900000 in
lemma delta_growth (s r : ℕ) (hs : 2 ≤ s) :
    0 < delta s r ∧ 3*((s:ℤ)+r)*delta s r ≤ ((s:ℤ)+r+2)*delta s (r+1) ∧
    delta s (r+1) ≤ 3*delta s r := by
  induction r with
  | zero =>
    have h0 : 0 < delta s 0 := by rw [delta]; exact cat_pos _
    have h := delta_rec s 0
    push_cast at *
    refine ⟨h0,by linarith,?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℤ)+2 by positivity)
    linarith
  | succ r ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have h3 : 0 < delta s (r+1) := by
      have hh : 0 < 3*((s:ℤ)+r)*delta s r := by
        have hs' : 0 < (s:ℤ) := by omega
        positivity
      exact pos_of_mul_pos_right (lt_of_lt_of_le hh h1) (by positivity)
    have h := delta_rec s (r+1)
    rw [Nat.succ_sub_one] at h
    push_cast at h ⊢
    refine ⟨h3, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r:ℤ)+1 by positivity)
      linarith only [h,hmul]
    · have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s:ℤ)-1 by omega)
      apply le_of_mul_le_mul_left _ (show 0 < (s:ℤ)+(r+1)+2 by positivity)
      linarith only [h,h1,hmul,h3]

lemma delta_low (s r : ℕ) (hs : 2 ≤ s) (a b : ℤ) (hb : 0 < b)
    (h : a*((s:ℤ)+r+2) ≤ b*(3*((s:ℤ)+r))) : a*delta s r ≤ b*delta s (r+1) := by
  obtain ⟨h1,h2,_⟩ := delta_growth s r hs
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℤ)+r+2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h h1.le, mul_le_mul_of_nonneg_left h2 hb.le]

set_option maxHeartbeats 900000 in
lemma delta_low2 (s r : ℕ) (hs : 2 ≤ s) (ha : 4 ≤ s ∨ 1 ≤ r) :
    2*delta s r ≤ delta s (r+1) := by
  by_cases h : 4 ≤ s+r
  · simpa only [one_mul] using delta_low s r hs 2 1 (by decide) (by omega)
  have hs' : s=2 := by omega
  have hr : r=1 := by omega
  subst s r
  simp only [delta,cat,catalan_eq_centralBinom_div]
  decide +kernel

end

end

/-! ### Masses of disjoint-ear traces -/

section

variable {n : ℕ} {d : D} {A B T W X : Tr} {F G P : Fam}

set_option maxHeartbeats 900000 in
lemma cut_mass (hn : 4 ≤ n) (hc : clean n (A ∪ B)) (hd : Disjoint A B) :
    ((cut n A B).card : ℤ) = delta (n-2-A.card-B.card) B.card := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have ha : clean n A := by simpa using hc
    simp [cut,clean_count (by omega) ha,delta,cat]
  | @insert d B hdB ih =>
    obtain ⟨hnot,hdb⟩ := disjoint_insert_right.mp hd
    have h1 := ih (clean_of_sub hc (union_subset_union (Subset.refl A) (subset_insert d B))) hdb
    have h2 := ih (A:=insert d A) (by simpa only [insert_union,union_insert] using hc)
      (disjoint_insert_left.mpr ⟨hdB,hdb⟩)
    have hle := clean_le hc
    rw [card_union_of_disjoint hd,card_insert_of_notMem hdB] at hle
    rw [card_insert_of_notMem hnot,
      show n-2-(A.card+1)-B.card = n-2-A.card-(B.card+1) by omega] at h2
    rw [card_insert_of_notMem hdB,delta,
      show n-2-A.card-(B.card+1)+1=n-2-A.card-B.card by omega,← h1,← h2]
    have := cut_step n A B d
    omega

set_option maxHeartbeats 900000 in
lemma face_mass (hn : 4 ≤ n) (hc : clean n W) (hd : d ∈ W) (hx : X ⊆ W.erase d) :
    let s := n-2-W.card
    let r := (W.erase d \ X).card
    ((face n (W.erase d) X {d}).card : ℤ) = delta s r ∧
    ((face n (W.erase d) X ∅).card : ℤ) = delta s r + delta s (r+1) := by
  have hdX : d ∉ X := fun h => notMem_erase d W (hx h)
  have hsub : X ⊆ W := hx.trans (erase_subset ..)
  have hA : clean n (({d} ∪ X) ∪ (W.erase d \ X)) := by
    apply clean_of_sub hc
    exact union_subset (union_subset (singleton_subset_iff.mpr hd) hsub)
      (sdiff_subset.trans (erase_subset ..))
  have hB : clean n (X ∪ (W.erase d \ X)) :=
    clean_of_sub hc (union_subset hsub (sdiff_subset.trans (erase_subset ..)))
  have hdis : Disjoint X (W.erase d \ X) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hdis' : Disjoint ({d} ∪ X) (W.erase d \ X) := by
    rw [singleton_union]
    exact disjoint_insert_left.mpr ⟨fun h => notMem_erase d W (mem_sdiff.mp h).1,hdis⟩
  have heq : ({d} ∪ X).card = X.card+1 := by rw [singleton_union,card_insert_of_notMem hdX]
  have hc' := clean_le hc
  have hy := card_sdiff_add_card_eq_card hx
  have hz := card_erase_add_one hd
  dsimp only
  rw [face_cut hx,face_cut hx,empty_union,cut_mass hn hA hdis',cut_mass hn hB hdis,heq,
    show n-2-(X.card+1)-(W.erase d \ X).card=n-2-W.card by omega,
    show n-2-X.card-(W.erase d \ X).card=n-2-W.card+1 by omega]
  constructor
  · rfl
  rw [show delta (n-2-W.card) ((W.erase d \ X).card+1) =
    delta (n-2-W.card+1) (W.erase d \ X).card - delta (n-2-W.card) (W.erase d \ X).card by rw [delta]]
  ring

lemma clean_s (hn : 7 ≤ n) (hc : clean n W) :
    2 ≤ n-2-W.card ∧ (9 ≤ n → 3 ≤ n-2-W.card) ∧ (11 ≤ n → 4 ≤ n-2-W.card) := by
  have := clean_bound (by omega) hc
  omega

def strips (R : Tr) (F : Fam) : Fam := F.image (fun T => T ∩ R)

lemma strips_sub (h : X ∈ strips W F) : X ⊆ W := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
  exact inter_subset_right

set_option maxHeartbeats 900000 in
lemma slab_retain (hn : 7 ≤ n) (hc : clean n W) (hd : d ∈ W) (F : Fam) :
    ((slab n (W.erase d) (strips (W.erase d) F) ∅).card : ℤ) ≤
      4*(slab n (W.erase d) (strips (W.erase d) F) {d}).card := by
  rw [slab_sum,slab_sum,mul_sum]
  apply sum_le_sum
  intro X hx
  obtain ⟨ha,hb⟩ := face_mass (by omega) hc hd (strips_sub hx)
  rw [ha,hb]
  have hh := (delta_growth _ (W.erase d \ X).card (clean_s hn hc).1).2.2
  omega

end

/-! ### Changing a witness while retaining the other hits -/

section

structure Trim (n : ℕ) (W : Tr) (d : D) (R : Tr) : Prop where
  sub : R ⊆ W.erase d
  full : ∀ T ∈ tr n, d ∈ T → ∀ e ∈ W.erase d, e ∈ T → e ∈ R

def tags (W : Tr) (d : D) (R : Tr) (F G : Fam) : Fam := strips R (lost W d F G)

def swapF (n : ℕ) (W : Tr) (d : D) (R A : Tr) (F G : Fam) : Fam :=
  keep W d F G ∪ slab n R (tags W d R F G) A

variable {n : ℕ} {d : D} {W R T V Z : Tr} {F G : Fam}

lemma Trim.id (n : ℕ) (W : Tr) (d : D) : Trim n W d (W.erase d) :=
  ⟨Subset.rfl,fun _ _ _ _ he _ => he⟩

set_option maxHeartbeats 900000 in
lemma Trim.move (hr : Trim n W d R) (ht : T ∈ tr n) (hd : d ∈ T) (hz : T ∩ R = Z ∩ R)
    (hh : touch (W.erase d) T V) : touch (W.erase d) Z V := by
  obtain ⟨e,he,het,hev⟩ := hh
  have hy : e ∈ T ∩ R := mem_inter.mpr ⟨het,hr.full _ ht hd e he het⟩
  rw [hz] at hy
  exact ⟨e,he,(mem_inter.mp hy).1,hev⟩

lemma tag_cover (hp : Pair n W F G) (d : D) (R : Tr) :
    lost W d F G ⊆ slab n R (tags W d R F G) {d} := by
  intro T ht
  exact mem_slab.mpr ⟨mem_tr.mp (hp.left (lost_sub _ _ _ _ ht)),
    singleton_subset_iff.mpr (private_mate hp.hit ht).1,mem_image_of_mem _ ht⟩

lemma swap_sub (hp : Pair n W F G) (d : D) (R A : Tr) :
    swapF n W d R A F G ⊆ tr n :=
  union_subset ((keep_sub ..).trans hp.left)
    (fun _ h => mem_tr.mpr (mem_slab.mp h).1)

set_option maxHeartbeats 900000 in
lemma swap_size (hp : Pair n W F G) (hr : Trim n W d R) (A : Tr) :
    ((swapF n W d R A F G).card : ℤ) =
      ((keep W d F G).card : ℤ) + (slab n R (tags W d R F G) A).card := by
  have hx : Disjoint (keep W d F G) (slab n R (tags W d R F G) A) := by
    apply disjoint_left.mpr
    intro Z hz h
    obtain ⟨Y,hy,he⟩ := mem_image.mp (mem_slab.mp h).2.2
    obtain ⟨_,V,hv,hvD,hh⟩ := private_mate hp.hit hy
    apply hh
    obtain ⟨e,h1,h2,h3⟩ := (mem_keep.mp hz).2 V hv
    have hm : e ∈ Z ∩ R := mem_inter.mpr ⟨h2,hr.full _ (hp.right hv) hvD _ h1 h3⟩
    change Y ∩ R = Z ∩ R at he
    rw [← he] at hm
    exact ⟨e,h1,(mem_inter.mp hm).1,h3⟩
  rw [swapF,card_union_of_disjoint hx,Nat.cast_add]

set_option maxHeartbeats 900000 in
lemma swap_hit (hp : Pair n W F G) (hr : Trim n W d R) (A : Tr) :
    mix (W.erase d) (swapF n W d R A F G) (keep W d G F) := by
  intro Z hz V hv
  rcases mem_union.mp hz with h|h
  · exact (mem_keep.mp h).2 _ (keep_sub _ _ _ _ hv)
  obtain ⟨Y,hy,he⟩ := mem_image.mp (mem_slab.mp h).2.2
  have ht := lost_sub _ _ _ _ hy
  exact hr.move (hp.left ht) (private_mate hp.hit hy).1 he ((mem_keep.mp hv).2 _ ht).flip

set_option maxHeartbeats 900000 in
lemma swap_gain (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n) (hd : d ∈ W)
    (hi : strong n (W.erase d)) {p q : ℤ} (hp' : 0 < p) (hq : 0 < q)
    (hw : ∀ X ∈ tags W d (W.erase d) F G,
      p*delta (n-2-W.card) (W.erase d \ X).card ≤
      q*delta (n-2-W.card) ((W.erase d \ X).card+1)) :
    gain n W d F G p q := by
  let P := tags W d (W.erase d) F G
  have h1 : (p+q)*((lost W d F G).card : ℤ) ≤
      q*((slab n (W.erase d) P ∅).card : ℤ) := by
    have hx : ((lost W d F G).card : ℤ) ≤ (slab n (W.erase d) P {d}).card :=
      by exact_mod_cast card_le_card (tag_cover hp d (W.erase d))
    refine le_trans (mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ p+q)) ?_
    rw [slab_sum,slab_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro X hX
    obtain ⟨hA,hB⟩ := face_mass (by omega) hc hd (strips_sub hX)
    rw [hA,hB]
    linarith only [hw X hX]
  have h2 := hi _ _ (swap_sub hp d (W.erase d) ∅) ((keep_sub ..).trans hp.right)
    (swap_hit hp (Trim.id n W d) ∅)
  rw [swap_size hp (Trim.id n W d)] at h2
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 hq.le)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← loss_part W d F G]
  dsimp only [P] at h1
  linarith only [h1]

end

/-! ### Excluding singleton traces and counting retained members -/

section

section

def rich (W : Tr) (F : Fam) : Prop := ∀ T ∈ F, 2 ≤ (T ∩ W).card

variable {n : ℕ} {d e : D} {W T V : Tr} {F G : Fam}

set_option maxHeartbeats 900000 in
lemma rich_more (hr : rich W F) (ht : T ∈ F) (d : D) : ∃ e ∈ W.erase d, e ∈ T := by
  have h := hr T ht
  by_contra! hnot
  have hs : T ∩ W ⊆ {d} := by
    intro e he
    obtain ⟨heT,heW⟩ := mem_inter.mp he
    exact mem_singleton.mpr (Classical.byContradiction fun h' =>
      hnot e (mem_erase.mpr ⟨h',heW⟩) heT)
  have := card_le_card hs
  rw [card_singleton] at this
  omega

set_option maxHeartbeats 900000 in
lemma of_sparse (hp : Pair n W F G) (h : ¬ rich W G) (hf : F.Nonempty) :
    ∃ d ∈ W, F ⊆ fibre n {d} := by
  unfold rich at h
  push Not at h
  obtain ⟨T,ht,hm⟩ := h
  obtain ⟨V,hv⟩ := hf
  obtain ⟨e,he,hv',ht'⟩ := hp.hit V hv T ht
  have h1 : (T ∩ W).Nonempty := ⟨e,mem_inter.mpr ⟨ht',he⟩⟩
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (T ∩ W).card = 1 by
    have := card_pos.mpr h1; omega)
  have h2 : d ∈ W := (mem_inter.mp (show d ∈ T ∩ W by simp [hd])).2
  refine ⟨d,h2,?_⟩
  intro Y hy
  obtain ⟨a,ha,hy',ht''⟩ := hp.hit Y hy T ht
  have h3 : a ∈ T ∩ W := mem_inter.mpr ⟨ht'',ha⟩
  rw [hd,mem_singleton] at h3
  exact mem_fibre.mpr ⟨mem_tr.mp (hp.left hy),singleton_subset_iff.mpr (h3 ▸ hy')⟩

set_option maxHeartbeats 900000 in
lemma gain2 (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n) (hd : d ∈ W)
    (hi : strong n (W.erase d)) (hr : rich W G) : gain n W d F G 2 1 := by
  apply swap_gain hp hc hn hd hi (by decide) (by decide)
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨_,Z,hz,_,hm⟩ := private_mate hp.hit hy
  obtain ⟨e,he,hez⟩ := rich_more hr hz d
  have he' : e ∉ Y := fun heY => hm ⟨e,he,heY,hez⟩
  have hh : (W.erase d \ (Y ∩ W.erase d)).Nonempty :=
    ⟨e,mem_sdiff.mpr ⟨he,fun h => he' (mem_inter.mp h).1⟩⟩
  rw [one_mul]
  exact delta_low2 _ _ (clean_s hn hc).1 (Or.inr (card_pos.mpr hh))

set_option maxHeartbeats 900000 in
lemma gain15 (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n) (hd : d ∈ W)
    (hi : strong n (W.erase d)) : gain n W d F G 3 2 := by
  apply swap_gain hp hc hn hd hi (by decide) (by decide)
  intro X hx
  have := (clean_s hn hc).1
  exact delta_low _ _ this _ _ (by decide) (by omega)

set_option maxHeartbeats 900000 in
lemma gain18 (hp : Pair n W F G) (hc : clean n W) (hn : 9 ≤ n) (hd : d ∈ W)
    (hi : strong n (W.erase d)) : gain n W d F G 9 5 := by
  apply swap_gain hp hc (by omega) hd hi (by decide) (by decide)
  intro X hx
  have h := clean_s (by omega) hc
  have := h.2.1 hn
  exact delta_low _ _ h.1 _ _ (by decide) (by omega)

lemma clean_two (hn : 4 ≤ n) (hc : clean n W) (hd : d ∈ W) (he : e ∈ W) (hne : d ≠ e) :
    (fibre n {d,e}).card = catalan (n-4) := by
  have hs : ({d,e} : Tr) ⊆ W := insert_subset_iff.mpr ⟨hd,singleton_subset_iff.mpr he⟩
  rw [clean_count (by omega) (clean_of_sub hc hs),card_insert_of_notMem (by simpa using hne),
    card_singleton, show n-2-(1+1)=n-4 by omega]

set_option maxHeartbeats 900000 in
lemma sparse_loss (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n)
    (hd : d ∈ W) (he : e ∈ W) (hne : d ≠ e) (hg : G ⊆ fibre n {d}) :
    ((lost W e F G).card : ℤ) + C n ≤ F.card ∧
    ((lost W e F G).card : ℤ) + cat (n-4) ≤ C n := by
  have h1 : fibre n {d} ⊆ keep W e F G := by
    intro T ht
    obtain ⟨ht',hdt⟩ := mem_fibre.mp ht
    have hh : ∀ V ∈ G, touch (W.erase e) T V := fun V hv =>
      ⟨d,mem_erase.mpr ⟨hne,hd⟩,singleton_subset_iff.mp hdt,
        singleton_subset_iff.mp (mem_fibre.mp (hg hv)).2⟩
    refine mem_keep.mpr ⟨hp.full _ (mem_tr.mpr ht') ?_,hh⟩
    intro V hv
    obtain ⟨a,ha,h2,h3⟩ := hh V hv
    exact ⟨a,mem_of_mem_erase ha,h2,h3⟩
  have h2 : lost W e F G ∪ fibre n {d,e} ⊆ fibre n {e} := by
    intro T ht
    rcases mem_union.mp ht with hx|hy
    · exact mem_fibre.mpr ⟨mem_tr.mp (hp.left (lost_sub _ _ _ _ hx)),
        singleton_subset_iff.mpr (private_mate hp.hit hx).1⟩
    exact mem_fibre.mpr ⟨(mem_fibre.mp hy).1,(singleton_subset_iff.mpr
      ((mem_fibre.mp hy).2 (by simp)))⟩
  have h3 : Disjoint (lost W e F G) (fibre n {d,e}) := by
    apply disjoint_left.mpr
    intro T ht hy
    exact (mem_sdiff.mp ht).2 (h1 (mem_fibre.mpr ⟨(mem_fibre.mp hy).1,
      singleton_subset_iff.mpr ((mem_fibre.mp hy).2 (by simp))⟩))
  have h4 := card_le_card h1
  have h5 := card_le_card h2
  rw [count_single (by omega) (hc.1 _ hd)] at h4
  rw [card_union_of_disjoint h3,clean_two (by omega) hc hd he hne,
    count_single (by omega) (hc.1 _ he)] at h5
  have := loss_part W e F G
  unfold C cat
  omega

end

section

def col (F : Fam) (d : D) : Fam := {T ∈ F | d ∈ T}

def row (T W : Tr) : ℤ := (T ∩ W).card

variable {n : ℕ} {d : D} {W : Tr} {F G : Fam}

set_option maxHeartbeats 900000 in
lemma cat_fourth (hn : 7 ≤ n) : C n ≤ 4*cat (n-4) := by
  have h := cat_step (n-4)
  rw [show n-4+1=n-3 by omega] at h
  apply le_of_mul_le_mul_left _ (show 0 < ((n-4:ℕ) : ℤ)+2 by positivity)
  change _ * cat (n-3) ≤ _
  linarith only [h,cat_pos (n-4)]

lemma cat_small (hn : 7 ≤ n) (hl : n ≤ 8) : C n ≤ 3*cat (n-4) := by
  rcases show n=7 ∨ n=8 by omega with rfl|rfl <;>
    simp only [C,cat,catalan_eq_centralBinom_div] <;> decide +kernel

set_option maxHeartbeats 900000 in
lemma both_rich (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n)
    (hle : G.card ≤ F.card) (h : C n*C n < (F.card : ℤ)*G.card)
    (hi : ∀ d ∈ W, strong n (W.erase d)) :
    rich W F ∧ rich W G ∧ F.Nonempty ∧ G.Nonempty := by
  have hl := large_left hle h
  have hpos : 0 < C n := cat_pos _
  have hf : F.Nonempty := card_pos.mp (by omega)
  have hg : G.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at h
    exact (not_lt_of_ge (mul_self_nonneg _)) h
  have hr : rich W G := by
    by_contra he
    obtain ⟨a,ha,hh⟩ := of_sparse hp he hf
    have hb := card_le_card hh
    rw [count_single (by omega) (hc.1 _ ha)] at hb
    unfold C at hl
    omega
  refine ⟨?_,hr,hf,hg⟩
  by_contra he
  obtain ⟨a,ha,hh⟩ := of_sparse hp.flip he hg
  obtain ⟨Y,hy⟩ := hg
  obtain ⟨e,he',_⟩ := rich_more hr hy a
  obtain ⟨hne,hew⟩ := mem_erase.mp he'
  obtain ⟨h1,h2⟩ := sparse_loss hp hc hn ha hew hne.symm hh
  have hx := gain2 hp hc hn hew (hi _ hew) hr
  by_cases hn' : 9 ≤ n
  · have hy := gain18 hp.flip hc hn' hew (hi _ hew)
    have hh' := force_loss h (by decide) (by decide) (by decide) (by decide) hx hy
    have := cat_fourth hn
    omega
  have hy := gain15 hp.flip hc hn hew (hi _ hew)
  have hh' := force_loss h (by decide) (by decide) (by decide) (by decide) hx hy
  have := cat_small hn (by omega)
  omega

set_option maxHeartbeats 900000 in
lemma retain_col (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n) (hd : d ∈ W) :
    ((F.card : ℤ) - (col F d).card) + 3*(lost W d F G).card ≤ 3*(col F d).card := by
  let H := {T ∈ F | d ∉ T}
  let R := W.erase d
  let P := strips R H
  let J := slab n R P {d}
  have hJ : J ⊆ keep W d F G := by
    intro T ht
    obtain ⟨hT,_,hP⟩ := mem_slab.mp ht
    obtain ⟨Y,hy,he⟩ := mem_image.mp hP
    obtain ⟨hy',hny⟩ := mem_filter.mp hy
    have hm : ∀ Z ∈ G, touch R T Z := by
      intro Z hz
      obtain ⟨e,he',heY,heZ⟩ := (hp.hit Y hy' Z hz).erase hny
      have hx : e ∈ Y ∩ R := mem_inter.mpr ⟨heY,he'⟩
      change Y ∩ R = T ∩ R at he
      rw [he] at hx
      exact ⟨e,he',(mem_inter.mp hx).1,heZ⟩
    refine mem_keep.mpr ⟨hp.full _ (mem_tr.mpr hT) ?_,hm⟩
    intro Z hz
    obtain ⟨e,h1,h2,h3⟩ := hm _ hz
    exact ⟨e,mem_of_mem_erase h1,h2,h3⟩
  have hs : H ∪ J ⊆ slab n R P ∅ := by
    intro T ht
    rcases mem_union.mp ht with h|h
    · exact mem_slab.mpr ⟨mem_tr.mp (hp.left (mem_filter.mp h).1),empty_subset _,
          mem_image_of_mem _ h⟩
    exact mem_slab.mpr ⟨(mem_slab.mp h).1,empty_subset _,(mem_slab.mp h).2.2⟩
  have hdj : Disjoint H J := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2 (singleton_subset_iff.mp (mem_slab.mp h').2.1)
  have ha : lost W d F G ∪ J ⊆ col F d := by
    intro T ht
    rcases mem_union.mp ht with h|h
    · exact mem_filter.mpr ⟨lost_sub _ _ _ _ h,(private_mate hp.hit h).1⟩
    exact mem_filter.mpr ⟨keep_sub _ _ _ _ (hJ h),
      singleton_subset_iff.mp (mem_slab.mp h).2.1⟩
  have hda : Disjoint (lost W d F G) J :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hJ h')
  have hb := card_le_card hs
  have h1 := card_le_card ha
  rw [card_union_of_disjoint hdj] at hb
  rw [card_union_of_disjoint hda] at h1
  have h2 : (col F d).card + H.card = F.card := card_filter_add_card_filter_not ..
  have h3 : ((slab n R P ∅).card : ℤ) ≤ 4*J.card := slab_retain hn hc hd H
  omega

set_option maxHeartbeats 900000 in
lemma heavy_col (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n)
    (h : C n*C n < (F.card : ℤ)*G.card)
    (hi : ∀ d ∈ W, strong n (W.erase d))
    (hr : rich W F) (hr' : rich W G) (hd : d ∈ W) :
    5*(F.card : ℤ) < 8*(col F d).card := by
  have h1 := force_loss h (by decide) (by decide) (by decide) (by decide)
    (gain2 hp hc hn hd (hi _ hd) hr') (gain2 hp.flip hc hn hd (hi _ hd) hr)
  have h2 := retain_col hp hc hn hd
  omega

end

end

/-! ### First and second factorial moments: the disjoint-ear case -/

section

section

variable {n : ℕ} {d e : D} {W T : Tr} {F G : Fam}

lemma filter_hit (T W : Tr) : {d ∈ W | d ∈ T} = T ∩ W := by ext; simp [and_comm]

set_option maxHeartbeats 900000 in
lemma first_count (F : Fam) (W : Tr) :
    ∑ T ∈ F, row T W = ∑ d ∈ W, ((col F d).card : ℤ) := by
  calc
    _ = ∑ T ∈ F, ∑ d ∈ W, (if d ∈ T then (1:ℤ) else 0) := by
      apply sum_congr rfl
      intro T ht
      rw [← sum_filter,filter_hit,sum_const,nsmul_eq_mul,mul_one]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl

set_option maxHeartbeats 900000 in
lemma row_erase (hd : d ∈ W) (ht : d ∈ T) : row T (W.erase d) = row T W - 1 := by
  have he : T ∩ W.erase d = (T ∩ W).erase d := by ext; simp; tauto
  unfold row
  rw [he]
  have := card_erase_add_one (mem_inter.mpr ⟨ht,hd⟩)
  omega

def second (F : Fam) (W : Tr) : ℤ := ∑ T ∈ F, row T W * (row T W - 1)

set_option maxHeartbeats 900000 in
lemma second_count (F : Fam) (W : Tr) :
    second F W = ∑ d ∈ W, ∑ T ∈ col F d, row T (W.erase d) := by
  simp only [col,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T ht
  have eq : ∑ d ∈ W, (if d ∈ T then row T (W.erase d) else 0) =
      ∑ d ∈ W, (if d ∈ T then row T W - 1 else 0) := by
    apply sum_congr rfl
    intro d hd
    split
    · exact row_erase hd (by assumption)
    rfl
  rw [eq,← sum_filter,filter_hit,sum_const,nsmul_eq_mul]
  rfl

set_option maxHeartbeats 900000 in
lemma cols_cap (hf : F ⊆ tr n) (hc : clean n W) (hn : 7 ≤ n)
    (hd : d ∈ W) (he : e ∈ W.erase d) :
    ((col (col F d) e).card : ℤ) ≤ cat (n-4) := by
  have hs : col (col F d) e ⊆ fibre n {d,e} := by
    intro Y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    obtain ⟨h1',h2'⟩ := mem_filter.mp h1
    exact mem_fibre.mpr ⟨mem_tr.mp (hf h1'),insert_subset_iff.mpr
      ⟨h2',singleton_subset_iff.mpr h2⟩⟩
  have h := card_le_card hs
  rw [clean_two (by omega) hc hd (mem_of_mem_erase he) (ne_of_mem_erase he).symm] at h
  exact_mod_cast h

set_option maxHeartbeats 900000 in
lemma second_cap (hf : F ⊆ tr n) (hc : clean n W) (hn : 7 ≤ n) :
    second F W ≤ (W.card : ℤ) * (W.card - 1 : ℤ) * cat (n-4) := by
  rw [second_count,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  have hh : (W.card : ℤ)-1 = ((W.erase d).card : ℤ) := by have := card_erase_add_one hd;omega
  rw [hh,← nsmul_eq_mul,← sum_const,first_count]
  exact sum_le_sum fun e he => cols_cap hf hc hn hd he

set_option maxHeartbeats 900000 in
lemma full_in (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n) (hr : rich W G) :
    ∃ T ∈ F, row T W = W.card := by
  have h0 : (fibre n W).Nonempty := by
    rw [← card_pos,clean_count (by omega) hc]
    exact_mod_cast cat_pos (n-2-W.card)
  obtain ⟨T,ht⟩ := h0
  obtain ⟨hT,hW⟩ := mem_fibre.mp ht
  refine ⟨T, hp.full T (mem_tr.mpr hT) ?_, ?_⟩
  · intro V hv
    obtain ⟨d,hd,hv'⟩ := rich_more hr hv (0,0)
    exact ⟨d,mem_of_mem_erase hd,hW (mem_of_mem_erase hd),hv'⟩
  rw [row,inter_eq_right.mpr hW]

set_option maxHeartbeats 900000 in
lemma second_floor (hp : Pair n W F G) (hc : clean n W) (hn : 7 ≤ n)
    (hr : rich W F) (hr' : rich W G) :
    2*((F.card : ℤ)-1)+(W.card : ℤ)*(W.card-1:ℤ) ≤ second F W := by
  obtain ⟨T,ht,he⟩ := full_in hp hc hn hr'
  have h : ∑ _ ∈ F.erase T, (2:ℤ) ≤
      ∑ V ∈ F.erase T, row V W * (row V W-1) := by
    apply sum_le_sum
    intro V hv
    have h1 : 2 ≤ row V W := by unfold row; exact_mod_cast hr _ (mem_of_mem_erase hv)
    nlinarith
  rw [sum_const,nsmul_eq_mul, show ((F.erase T).card : ℤ) = F.card-1 by
    have := card_erase_add_one ht;omega] at h
  rw [second,← sum_erase_add _ _ ht,he,mul_comm 2]
  exact add_le_add_left h _

end

section

set_option maxHeartbeats 900000 in
lemma cat_third {n : ℕ} (hn : 8 ≤ n) : 3*cat (n-4) ≤ C n := by
  have h := cat_step (n-4)
  rw [show n-4+1=n-3 by omega] at h
  apply le_of_mul_le_mul_left _ (show 0 < ((n-4:ℕ) : ℤ)+2 by positivity)
  have hf : 0 ≤ ((n-4:ℕ):ℤ)-4 := by omega
  change _ ≤ _ * cat (n-3)
  linarith only [h,mul_nonneg hf (cat_pos (n-4)).le]

set_option maxHeartbeats 900000 in
lemma tangent {m : ℤ} (hm : 4 ≤ m) : ∃ a : ℤ, 0 < a ∧
    ∀ p : ℤ, a*(8*p-5*m)+8*m*(m-1) ≤ 24*(p*(p-1)) := by
  rcases show m=4 ∨ m=5 ∨ 6 ≤ m by omega with rfl|rfl|hm'
  · refine ⟨12,by decide,fun p => ?_⟩
    rcases show p≤2 ∨ 3≤p by omega with hp|hp <;> nlinarith
  · refine ⟨18,by decide,fun p => ?_⟩
    rcases show p≤3 ∨ 4≤p by omega with hp|hp <;> nlinarith
  refine ⟨4*m-3,by omega,fun p => ?_⟩
  nlinarith [sq_nonneg (3*p-2*m)]

set_option maxHeartbeats 900000 in
lemma dense_floor {F : Fam} {W : Tr} (hm : 4 ≤ W.card)
    (hh : ∀ d ∈ W, 5*(F.card : ℤ) < 8*(col F d).card) :
    8*(W.card : ℤ)*(W.card-1:ℤ)*F.card < 24*second F W := by
  obtain ⟨a,ha,hp⟩ := tangent (show (4:ℤ) ≤ W.card by omega)
  have h1 : 0 < 8*(∑ T ∈ F, row T W) - 5*W.card*F.card := by
    have h := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < W.card by omega)) hh
    rw [sum_const,nsmul_eq_mul,← mul_sum,← first_count] at h
    linarith
  have h2 := sum_le_sum (s:=F) (fun T _ => hp (row T W))
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    sum_const,nsmul_eq_mul,← mul_sum] at h2
  unfold second
  linarith only [h2,mul_pos ha h1]

set_option maxHeartbeats 900000 in
lemma clean_ind {n : ℕ} {W : Tr} (hc : clean n W) (hn : 7 ≤ n)
    (hi : ∀ d ∈ W, strong n (W.erase d)) : strong n W := by
  apply strong_inductive
  intro F G hp hle h
  obtain ⟨hr,hr',_,_⟩ := both_rich hp hc hn hle h hi
  have hh := large_left hle h
  have h1 := second_cap hp.left hc hn
  have h2 := second_floor hp hc hn hr hr'
  by_cases hm : 4 ≤ W.card
  · have h3 := clean_bound (by omega) hc
    have h4 := cat_third (show 8 ≤ n by omega)
    have h5 := dense_floor hm (fun d hd => heavy_col hp hc hn h hi hr hr' hd)
    have hz : 0 ≤ (W.card : ℤ)*(W.card-1:ℤ) :=
      mul_nonneg (by positivity) (by omega)
    linarith only [h1,h5,mul_le_mul_of_nonneg_left (le_trans h4 hh.le) hz]
  have h4 : 3*cat (n-4) ≤ C n + 1 := by
    by_cases hn' : 8 ≤ n
    · have := cat_third hn'; omega
    have heq : n = 7 := by omega
    subst n
    simp only [cat,C,catalan_eq_centralBinom_div]
    decide +kernel
  have hz : (W.card : ℤ)*(W.card-1:ℤ) ≤ 6 := by
    have : (W.card : ℤ) ≤ 3 := by omega
    nlinarith
  have hx : 0 ≤ cat (n-4)-1 := by have := cat_pos (n-4);omega
  linarith only [h1,h2,hh,h4,mul_le_mul_of_nonneg_right hz hx]

end

end

/-! ### Compression of a boundary pair -/

section

structure Twin (n : ℕ) (W : Tr) (a b : D) (R : Tr) : Prop where
  inA : a ∈ W.erase b
  ea : isEar n a
  eb : isEar n b
  trim : Trim n W b R
  sep : ∀ d ∈ R, isEar n d ∧ a ≠ d ∧ ¬ Cross a d ∧ ¬ Cross b d

variable {n : ℕ} {W R X T : Tr} {a b : D} {F G : Fam}

set_option maxHeartbeats 900000 in
lemma clean_insert_count (hn : 4 ≤ n) (ha : isEar n a)
    (hx : ∀ d ∈ X, isEar n d ∧ a ≠ d ∧ ¬ Cross a d) :
    (fibre n (insert a X)).card =
      if clean n X then catalan (n-2-(X.card+1)) else 0 := by
  by_cases hc : clean n X
  · have hnot : a ∉ X := fun h => (hx _ h).2.1 rfl
    have hi : clean n (insert a X) := by
      constructor
      · intro d hd
        rcases mem_insert.mp hd with rfl|h
        · exact ha
        exact hc.1 _ h
      intro d hd e he
      rcases mem_insert.mp hd with rfl|h1 <;> rcases mem_insert.mp he with rfl|h2
      · simp [Cross]
      · exact (hx _ h2).2.2
      · exact fun h => (hx _ h1).2.2 (cross_symm h)
      exact hc.2 _ h1 _ h2
    rw [if_pos hc,clean_count (by omega) hi,card_insert_of_notMem hnot]
  rw [if_neg hc,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro V hv
  obtain ⟨ht,ha'⟩ := mem_fibre.mp hv
  have hs : X ⊆ V := (insert_subset_iff.mp ha').2
  exact hc ⟨fun d hd => (hx _ hd).1, fun d hd e he => ht.2.2 _ (hs hd) _ (hs he)⟩

set_option maxHeartbeats 900000 in
lemma Twin.face_eq (hn : 4 ≤ n) (ht : Twin n W a b R) (hx : X ⊆ R) :
    (face n R X {a}).card = (face n R X {b}).card := by
  rw [face_cut hx,face_cut hx]
  apply cut_compare
  intro Y hy
  have hs : X ∪ Y ⊆ R := union_subset hx (hy.trans sdiff_subset)
  rw [union_assoc,union_assoc,singleton_union,singleton_union]
  have ha : ∀ d ∈ X ∪ Y, isEar n d ∧ a ≠ d ∧ ¬ Cross a d := fun d hd =>
    ⟨(ht.sep _ (hs hd)).1,(ht.sep _ (hs hd)).2.1,(ht.sep _ (hs hd)).2.2.1⟩
  have hb : ∀ d ∈ X ∪ Y, isEar n d ∧ b ≠ d ∧ ¬ Cross b d := fun d hd =>
    ⟨(ht.sep _ (hs hd)).1,(ne_of_mem_erase (ht.trim.sub (hs hd))).symm,
      (ht.sep _ (hs hd)).2.2.2⟩
  rw [clean_insert_count hn ht.ea ha,clean_insert_count hn ht.eb hb]

set_option maxHeartbeats 900000 in
lemma Twin.large (hn : 4 ≤ n) (ht : Twin n W a b R) (hp : Pair n W F G) :
    (F.card : ℤ) ≤ (swapF n W b R {a} F G).card := by
  rw [swap_size hp ht.trim,← loss_part W b F G]
  have h1 : ((lost W b F G).card : ℤ) ≤ (slab n R (tags W b R F G) {b}).card := by
    exact_mod_cast card_le_card (tag_cover hp b R)
  rw [slab_sum] at h1
  rw [slab_sum]
  apply add_le_add_right
  exact le_trans h1 (sum_le_sum fun X hx =>
    le_of_eq (congrArg Nat.cast (ht.face_eq hn (strips_sub hx)).symm))

set_option maxHeartbeats 900000 in
lemma Twin.elim (hn : 4 ≤ n) (ht : Twin n W a b R) (hi : strong n (W.erase b)) :
    strong n W := by
  apply strong_inductive
  intro F G hp hle h
  have hm : mix (W.erase b) (swapF n W b R {a} F G) (swapF n W b R {a} G F) := by
    intro T ht' V hv
    by_cases h1 : V ∈ keep W b G F
    · exact swap_hit hp ht.trim {a} _ ht' _ h1
    by_cases h2 : T ∈ keep W b F G
    · exact (swap_hit hp.flip ht.trim {a} _ hv _ h2).flip
    have hh1 := mem_slab.mp ((mem_union.mp ht').resolve_left h2)
    have hh2 := mem_slab.mp ((mem_union.mp hv).resolve_left h1)
    exact ⟨a,ht.inA,singleton_subset_iff.mp hh1.2.1,singleton_subset_iff.mp hh2.2.1⟩
  have hb := hi _ _ (swap_sub hp _ _ _) (swap_sub hp.flip _ _ _) hm
  exact (not_le_of_gt h) ((mul_le_mul (ht.large hn hp) (ht.large hn hp.flip)
    (by positivity) (by positivity)).trans hb)

end

/-! ### Cross-intersection on a proper subset of ears -/

section

variable {n i j : ℕ} {W : Tr}

lemma nxt_cross (hn : 4 ≤ n) (hi : i < n) (hj : j < n)
    (h : Cross (ear n i) (ear n j)) : nxt n i = j ∨ nxt n j = i := by
  have h' := mt (pair_ear hn hi hj).mpr (not_not.mpr h)
  unfold nxt
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
lemma nxt_full {P : ℕ → Prop} (h : ∀ j < n, P j → P (nxt n j))
    (hb : ∃ i < n, P i) : ∀ j < n, P j := by
  obtain ⟨i,hi,hp⟩ := hb
  have hf : ∀ a b, a ≤ b → b < n → P a → P b := by
    intro a b hab
    induction b,hab using Nat.le_induction with
    | base => exact fun _ => id
    | succ b _ ih =>
      intro hb ha
      have hh := h b (by omega) (ih (by omega) ha)
      rwa [nxt,if_neg (by omega)] at hh
  have h0 := h (n-1) (by omega) (hf i _ (by omega) (by omega) hp)
  rw [nxt,if_pos (by omega)] at h0
  exact fun j hj => hf 0 j (Nat.zero_le _) hj h0

set_option maxHeartbeats 900000 in
lemma partial_twin (hn : 7 ≤ n) (hw : W ⊂ allE n) (hbad : ¬ clean n W) :
    ∃ b ∈ W, ∃ a R, Twin n W a b R := by
  have hA : ∀ d ∈ W, isEar n d := fun _ hd => (mem_allE (by omega)).mp (hw.1 hd)
  let P := fun i => ear n i ∈ W ∧ ear n (nxt n i) ∈ W
  have h0 : ∃ i < n, P i := by
    have hx : ¬ ∀ d ∈ W, ∀ e ∈ W, ¬ Cross d e := fun h => hbad ⟨hA,h⟩
    push Not at hx
    obtain ⟨d,hd,e,he,hc⟩ := hx
    obtain ⟨i,hi,rfl⟩ := ear_index (by omega) (hA _ hd)
    obtain ⟨j,hj,rfl⟩ := ear_index (by omega) (hA _ he)
    rcases nxt_cross (by omega) hi hj hc with h|h
    · exact ⟨i,hi,hd,h.symm ▸ he⟩
    · exact ⟨j,hj,he,h.symm ▸ hd⟩
  have h1 : ¬ ∀ j < n, P j → P (nxt n j) := by
    intro h
    have hh := nxt_full h h0
    apply hw.2
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact (hh x (mem_range.mp hx)).1
  push Not at h1
  obtain ⟨j,hj,hp,hm⟩ := h1
  let a := ear n (nxt n j)
  let b := ear n j
  let R := {d ∈ W.erase b | ¬ Cross b d}
  have hab : Cross b a := touching_nxt (by omega) hj
  have hne : a ≠ b := by intro h;rw [h] at hab;simp [Cross] at hab
  refine ⟨b,hp.1,a,R,mem_erase.mpr ⟨hne,hp.2⟩,hA _ hp.2,hA _ hp.1,?_,?_⟩
  · exact ⟨filter_subset _ _,fun T ht hb d hd hd' =>
      mem_filter.mpr ⟨hd,(mem_tr.mp ht).2.2 _ hb _ hd'⟩⟩
  intro d hd
  obtain ⟨hdb,hc⟩ := mem_filter.mp hd
  have hd' := mem_of_mem_erase hdb
  refine ⟨hA _ hd',(fun h => hc (h ▸ hab)),?_,hc⟩
  intro ha
  obtain ⟨i,hi,rfl⟩ := ear_index (by omega) (hA _ hd')
  rcases nxt_cross (by omega) (nxt_lt hj) hi ha with h|h
  · exact hm ⟨hp.2,h.symm ▸ hd'⟩
  · exact ne_of_mem_erase hdb (congrArg (ear n) (nxt_inj hi hj h))

set_option maxHeartbeats 900000 in
lemma proper_ears (hn : 7 ≤ n) (hw : W ⊂ allE n) : strong n W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have h : ∀ d ∈ W, strong n (W.erase d) := by
      intro d hd
      exact ih (W.erase d) (erase_ssubset hd)
        ⟨(erase_subset ..).trans hw.1, fun h => hw.2 (h.trans (erase_subset ..))⟩
    by_cases hc : clean n W
    · exact clean_ind hc hn h
    obtain ⟨b,hb,a,R,ht⟩ := partial_twin hn hw hc
    exact ht.elim (by omega) (h _ hb)

end

/-! ### Rotation of the cut and transport of families -/

section

section

-- Rotation lemma from @Venkat-RJ's merged reduction mo-114646.R1.
/-- The cyclic shift is injective, preserves triangulations and carries
every triangulation to one with no shared diagonal. -/
lemma rotate_tri (n : ℕ) (r : ℕ × ℕ → ℕ × ℕ)
    (hr : ∀ d, r d = if d.1 < d.2 ∧ d.2 < n then
        if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1)
      else d) :
    Function.Injective r ∧ ∀ (T : Finset (ℕ × ℕ)), IsTriangulation n T →
      IsTriangulation n (T.image r) ∧ Disjoint T (T.image r) := by
  have hinj : Function.Injective r := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [hr, hr] at he
    dsimp only at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  refine ⟨hinj, ?_⟩
  intro T ht
  have hrot (d : ℕ × ℕ) (hd : d ∈ T) : r d =
      if d.2 + 1 = n then (0, d.1 + 1) else (d.1 + 1, d.2 + 1) := by
    rw [hr, if_pos ⟨(ht.2.1 _ hd).1, (ht.2.1 _ hd).2.1⟩]
  constructor
  · refine ⟨(Finset.card_image_of_injective T hinj).trans ht.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      have hg := ht.2.1 d hd
      rw [hrot d hd]
      unfold IsDiagonal at *
      split_ifs <;> dsimp only <;> simp only [false_and, not_false_eq_true, and_true] <;> omega
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      have hg := ht.2.2 d hd e he
      have hdg := ht.2.1 d hd
      have heg := ht.2.1 e he
      rw [hrot d hd, hrot e he]
      unfold IsDiagonal at hdg heg
      unfold Cross at hg ⊢
      split_ifs <;> dsimp only <;> omega
  · apply Finset.disjoint_left.mpr
    intro a ha hrange
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hrange
    have no := ht.2.2 d hd (r d) ha
    have hg := ht.2.1 d hd
    rw [hrot d hd] at no
    unfold Cross at no
    unfold IsDiagonal at hg
    split_ifs at no <;> dsimp only at no <;> omega



def rot (n : ℕ) (d : D) : D :=
  if d.1 < d.2 ∧ d.2 < n then
    if d.2+1=n then (0,d.1+1) else (d.1+1,d.2+1)
  else d

def len (n : ℕ) (d : D) : ℕ := min (d.2-d.1) (n-(d.2-d.1))

structure Spin (n : ℕ) (f : D → D) : Prop where
  inj : Function.Injective f
  tri : ∀ T, IsTriangulation n T → IsTriangulation n (T.image f)
  diag : ∀ d, IsDiagonal n d → IsDiagonal n (f d)
  dist : ∀ d, IsDiagonal n d → len n (f d) = len n d

variable {n : ℕ} {f g : D → D} {d : D}

set_option maxHeartbeats 900000 in
lemma rot_spin (n : ℕ) : Spin n (rot n) := by
  obtain ⟨h1,h2⟩ := rotate_tri n (rot n) (fun _ => rfl)
  refine ⟨h1,fun T ht => (h2 T ht).1,?_,?_⟩
  · intro d hd
    rw [rot,if_pos ⟨hd.1,hd.2.1⟩]
    unfold IsDiagonal at hd ⊢
    split <;> simp only <;> omega
  intro d hd
  rw [rot,if_pos ⟨hd.1,hd.2.1⟩]
  unfold IsDiagonal at hd
  unfold len
  split <;> dsimp only <;> omega

set_option maxHeartbeats 900000 in
lemma Spin.comp (hf : Spin n f) (hg : Spin n g) : Spin n (f ∘ g) := by
  refine ⟨hf.inj.comp hg.inj, ?_, fun d hd => hf.diag _ (hg.diag d hd),
    fun d hd => (hf.dist _ (hg.diag d hd)).trans (hg.dist d hd)⟩
  intro T ht
  rw [← image_image]
  exact hf.tri _ (hg.tri T ht)

set_option maxHeartbeats 900000 in
lemma turn_once (hd : IsDiagonal n d) : ∃ f, Spin n f ∧ f d = (0,n-(d.2-d.1)) := by
  have hr := rot_spin n
  suffices h : ∀ m e, IsDiagonal n e → n-e.2-1 = m →
      ∃ f, Spin n f ∧ f e = (0,n-(e.2-e.1)) from h _ _ hd rfl
  intro m
  induction m with
  | zero =>
    intro e he hm
    refine ⟨_,hr,?_⟩
    have := he.2.1
    rw [rot,if_pos ⟨he.1,he.2.1⟩,if_pos (by omega)]
    unfold IsDiagonal at he
    simp only [Prod.mk.injEq,true_and]; omega
  | succ m ih =>
    intro e he hm
    have hx : rot n e = (e.1+1,e.2+1) := by
      rw [rot,if_pos ⟨he.1,he.2.1⟩,if_neg (by omega)]
    obtain ⟨g,hg,heq⟩ := ih (rot n e) (hr.diag e he) (by rw [hx];dsimp;omega)
    refine ⟨_,hg.comp hr, ?_⟩
    rw [Function.comp_apply,heq,hx]
    simp

set_option maxHeartbeats 900000 in
lemma turn_min (hd : IsDiagonal n d) : ∃ f, Spin n f ∧ f d = (0,len n d) := by
  obtain ⟨f,hf,hx⟩ := turn_once hd
  obtain ⟨g,hg,hy⟩ := turn_once (hf.diag _ hd)
  by_cases h : n-(d.2-d.1) ≤ d.2-d.1
  · exact ⟨_,hf,by rwa [len,min_eq_right h]⟩
  refine ⟨_,hg.comp hf,?_⟩
  rw [Function.comp_apply,hy,hx]
  unfold IsDiagonal at hd
  simp only [len,Prod.mk.injEq,true_and];omega

lemma ear_len (hd : IsDiagonal n d) : isEar n d ↔ len n d = 2 := by
  simp only [isEar,hd,true_and,len]
  unfold IsDiagonal at hd
  omega

set_option maxHeartbeats 900000 in
lemma turn_ear (he : isEar n d) : ∃ f, Spin n f ∧ f d = (0,n-2) := by
  obtain ⟨f,hf,hx⟩ := turn_min he.1
  obtain ⟨g,hg,hy⟩ := turn_once (hf.diag _ he.1)
  refine ⟨_,hg.comp hf,?_⟩
  rw [Function.comp_apply,hy,hx,(ear_len he.1).mp he]
  rfl

set_option maxHeartbeats 900000 in
lemma Spin.on_ears (hf : Spin n f) (hn : 5 ≤ n) :
    (allE n).image f = allE n := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ hf.inj])
  intro e he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  have h := (mem_allE (by omega)).mp hd
  rw [mem_allE (by omega),ear_len (hf.diag _ h.1),hf.dist _ h.1]
  exact (ear_len h.1).mp h

end

section

def move (f : D → D) (F : Fam) : Fam := F.image (fun T => T.image f)

variable {f : D → D} {n : ℕ} {T V W : Tr} {F G : Fam} {d : D}

lemma Spin.move_card (hf : Spin n f) (F : Fam) : (move f F).card = F.card :=
  card_image_of_injective _ (image_injective hf.inj)

lemma Spin.image_sub (hf : Spin n f) (h : F ⊆ tr n) : move f F ⊆ tr n := by
  intro T ht
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp ht
  exact mem_tr.mpr (hf.tri Y (mem_tr.mp (h hy)))

lemma Spin.permute (hf : Spin n f) : move f (tr n) = tr n :=
  eq_of_subset_of_card_le (hf.image_sub Subset.rfl) (hf.move_card _).ge

lemma Spin.image_mem (hf : Spin n f) : f d ∈ T.image f ↔ d ∈ T := by
  refine ⟨?_,mem_image_of_mem _⟩
  intro h
  obtain ⟨a,ha,he⟩ := mem_image.mp h
  exact (hf.inj he) ▸ ha

set_option maxHeartbeats 900000 in
lemma Spin.touch (hf : Spin n f) :
    TriangEKR.touch (W.image f) (T.image f) (V.image f) ↔ TriangEKR.touch W T V := by
  constructor
  · rintro ⟨x,hx,ht,hv⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨e,he,hf.image_mem.mp ht,hf.image_mem.mp hv⟩
  rintro ⟨x,hx,ht,hv⟩
  exact ⟨f x,hf.image_mem.mpr hx,hf.image_mem.mpr ht,hf.image_mem.mpr hv⟩

set_option maxHeartbeats 900000 in
lemma Spin.mix (hf : Spin n f) (h : TriangEKR.mix W F G) :
    TriangEKR.mix (W.image f) (move f F) (move f G) := by
  intro Y hy Z hz
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hz
  exact hf.touch.mpr (h T ht V hv)

set_option maxHeartbeats 900000 in
lemma Spin.sat (hf : Spin n f) (h : TriangEKR.sat n W F G) :
    TriangEKR.sat n (W.image f) (move f F) (move f G) := by
  intro Y hy hhit
  rw [← hf.permute] at hy
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
  apply mem_image_of_mem
  apply h T ht
  intro V hv
  exact hf.touch.mp (hhit _ (mem_image_of_mem _ hv))

lemma Spin.pair (hf : Spin n f) (hp : Pair n W F G) :
    Pair n (W.image f) (move f F) (move f G) :=
  ⟨hf.image_sub hp.left,hf.image_sub hp.right,hf.mix hp.hit,hf.sat hp.full,hf.sat hp.full'⟩

lemma Spin.single (hf : Spin n f) (h : TriangEKR.single n (W.image f)) :
    TriangEKR.single n W := by
  intro F hs hm
  have hh := h _ (hf.image_sub hs) (hf.mix hm)
  rwa [hf.move_card] at hh

lemma Spin.strong (hf : Spin n f) (h : TriangEKR.strong n (W.image f)) :
    TriangEKR.strong n W := by
  intro F G hs hg hm
  have hh := h _ _ (hf.image_sub hs) (hf.image_sub hg) (hf.mix hm)
  rwa [hf.move_card,hf.move_card] at hh

set_option maxHeartbeats 900000 in
lemma Spin.col (hf : Spin n f) (F : Fam) (d : D) :
    (TriangEKR.col (move f F) (f d)).card = (TriangEKR.col F d).card := by
  have heq : TriangEKR.col (move f F) (f d) = move f (TriangEKR.col F d) := by
    ext T
    constructor
    · intro ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,hf.image_mem.mp h2⟩,rfl⟩
    intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ h1,hf.image_mem.mpr h2⟩
  rw [heq,hf.move_card]

lemma Spin.row (hf : Spin n f) (hn : 5 ≤ n) (T : Tr) :
    TriangEKR.row (T.image f) (allE n) = TriangEKR.row T (allE n) := by
  unfold TriangEKR.row
  have h : T.image f ∩ allE n = (T ∩ allE n).image f := by rw [image_inter _ _ hf.inj,hf.on_ears hn]
  rw [h,card_image_of_injective _ hf.inj]

end

end

/-! ### Pivotal estimates and the three-ear traces of a heptagon -/

section

section

variable {n : ℕ} {F G : Fam} {d : D}

lemma lost_col (hp : Pair n (allE n) F G) (d : D) :
    (lost (allE n) d F G).card ≤ (col F d).card :=
  card_le_card (fun _ h => mem_filter.mpr ⟨lost_sub _ _ _ _ h, (private_mate hp.hit h).1⟩)

lemma single_square (h : C n < (F.card : ℤ)) : C n*C n < (F.card : ℤ)*F.card := by
  have : 0 < C n := cat_pos _
  nlinarith

set_option maxHeartbeats 900000 in
lemma at_eight (hw : Short 8 6 (allE 8)) (hp : Pair 8 (allE 8) F F)
    (h : C 8*C 8 < (F.card : ℤ)*F.card) (hi : strong 8 ((allE 8).erase (0,6)))
    (hl : (F.card : ℤ) < 3*(lost (allE 8) (0,6) F F).card) :
    4*(F.card : ℤ) < 9*(col F (0,6)).card + 6 := by
  let l : ℤ := (lost (allE 8) (0,6) F F).card
  let A := ∑ s ∈ marked 8 6 (allE 8) F F, wt 6 s
  have h1 : 14*l ≤ 5*A+3 := by
    have hh := exception_total hw hp
    rw [show cat (8-6-1)=1 by exact_mod_cast catalan_one,mul_one] at hh
    exact hh
  have h2 := lt_of_le_of_lt (all_enlarged hw hp hi) h
  change (F.card : ℤ) < 3*l at hl
  have h3 : ((keep (allE 8) (0,6) F F).card : ℤ) = F.card-l := by
    unfold l;have := loss_part (allE 8) (0,6) F F;omega
  rw [h3] at h2
  change ((F.card : ℤ)-l+A)*(F.card-l)<F.card*F.card at h2
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (F.card : ℤ)-l by omega)
  have h5 : 4*(F.card : ℤ) < 9*l+6 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ l by omega)
    linarith only [h2,h4,hl]
  have h6 := lost_col hp (0,6)
  unfold l at h5;omega

set_option maxHeartbeats 900000 in
lemma norm_data (hn : 7 ≤ n) :
    Short n (n-2) (allE n) ∧ strong n ((allE n).erase (0,n-2)) := by
  refine ⟨⟨by omega,by omega,fun e he => Or.inl ((mem_allE (by omega)).mp he)⟩,?_⟩
  apply proper_ears hn
  apply erase_ssubset
  have he : ear n (n-1) = (0,n-2) := by rw [ear,if_neg (by omega),if_pos (by omega)]
  rw [← he]
  exact ears_all _ _ (by omega)

set_option maxHeartbeats 900000 in
lemma full_single_pressure (hn : 7 ≤ n) (hp : Pair n (allE n) F F)
    (h : C n < (F.card : ℤ)) (hd : d ∈ allE n) :
    (F.card : ℤ) < 3*(col F d).card ∧
    (n=8 → 4*(F.card : ℤ) < 9*(col F d).card + 6) ∧
    (9 ≤ n → 4*(F.card : ℤ) < 9*(col F d).card) := by
  obtain ⟨f,hf,hfd⟩ := turn_ear ((mem_allE (by omega)).mp hd)
  have hp' := hf.pair hp
  rw [hf.on_ears (by omega)] at hp'
  obtain ⟨hw,hi⟩ := norm_data hn
  have hs := single_square h
  rw [← hf.move_card F] at hs ⊢
  rw [← hf.col F d,hfd]
  have hx : gain n (allE n) (0,n-2) (move f F) (move f F) 3 2 :=
    term_gain hw hp' hi (by decide) (by decide) (fun s _ => prof_ratio5 (by omega) s)
  have hl := force_loss hs (by decide) (by decide) (by decide) (by decide) hx hx
  have hc := lost_col hp' (0,n-2)
  refine ⟨by omega,?_,?_⟩
  · intro he
    subst n
    norm_num only [Nat.reduceSub] at hl
    exact at_eight hw hp' hs hi (by omega)
  intro hn'
  have hx' : gain n (allE n) (0,n-2) (move f F) (move f F) 9 5 :=
    term_gain hw hp' hi (by decide) (by decide) (fun s _ => prof_ratio14 (by omega) s)
  have := force_loss hs (by decide) (by decide) (by decide) (by decide) hx' hx'
  omega

set_option maxHeartbeats 900000 in
lemma full_pressure (hn : 11 ≤ n) (hp : Pair n (allE n) F G)
    (h : C n*C n < (F.card : ℤ)*G.card) (hd : d ∈ allE n) :
    (F.card : ℤ) < 2*(col F d).card := by
  obtain ⟨f,hf,hfd⟩ := turn_ear ((mem_allE (by omega)).mp hd)
  have hp' := hf.pair hp
  rw [hf.on_ears (by omega)] at hp'
  obtain ⟨hw,hi⟩ := norm_data (show 7 ≤ n by omega)
  rw [← hf.move_card F, ← hf.move_card G] at h
  have hx : gain n (allE n) (0,n-2) (move f F) (move f G) 2 1 :=
    term_gain hw hp' hi (by decide) (by decide) (fun s _ => by
      simpa using prof_ratio3 (k:=n-2) (by omega) s)
  have hy : gain n (allE n) (0,n-2) (move f G) (move f F) 2 1 :=
    term_gain hw hp'.flip hi (by decide) (by decide) (fun s _ => by
      simpa using prof_ratio3 (k:=n-2) (by omega) s)
  have hl := force_loss h (by decide) (by decide) (by decide) (by decide) hx hy
  have hc := lost_col hp' (0,n-2)
  rw [← hf.move_card F, ← hf.col F d, hfd]
  omega

end

section

def peak (n k : ℕ) (F : Fam) : Fam :=
  {T ∈ F | row T (allE n) = k}

variable {n k : ℕ} {T : Tr} {F : Fam}

lemma row_le_half (hn : 5 ≤ n) (ht : T ∈ tr n) : 2*row T (allE n) ≤ n := by
  have hh := tip_bound (show 4 ≤ n by omega) (mem_tr.mp ht).2.2
  rw [tips_count hn] at hh
  unfold row;omega

set_option maxHeartbeats 900000 in
lemma two_ears (hn : 5 ≤ n) (ht : T ∈ tr n) : 2 ≤ row T (allE n) := by
  have hT := mem_tr.mp ht
  obtain ⟨j,h1,h2,h3⟩ := triang_ear (by omega) hT
  obtain ⟨f,hf,he⟩ := turn_ear (isEar_ear (show 4 ≤ n by omega) (show j<n by omega))
  obtain ⟨i,hi,hi',he'⟩ := triang_ear (by omega) (hf.tri T hT)
  have hneq : ear n i ≠ f (ear n j) := by
    rw [he,ear,if_neg (by omega),if_neg (by omega)]
    simp only [ne_eq,Prod.mk.injEq]
    omega
  have hs : {ear n i, f (ear n j)} ⊆ T.image f ∩ allE n := by
    have hfm : f (ear n j) ∈ allE n := by
      rw [← hf.on_ears hn]
      exact mem_image_of_mem _ (ears_all n _ (by omega))
    exact insert_subset_iff.mpr ⟨mem_inter.mpr ⟨he',ears_all n i (by omega)⟩,
      singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem _ h3,hfm⟩)⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem (by simpa using hneq),card_singleton] at hh
  rw [← hf.row hn]
  unfold row;omega

set_option maxHeartbeats 900000 in
lemma peak_sum (hn : 5 ≤ n) (hk : n ≤ 2*k+1) (hf : F ⊆ tr n) :
    ∑ T ∈ F, row T (allE n) ≤ ((k:ℤ)-1)*F.card + (peak n k F).card := by
  have hh : ∑ T ∈ F, row T (allE n) ≤
      ∑ T ∈ F, (((k:ℤ)-1) + if row T (allE n) = k then (1:ℤ) else 0) := by
    apply sum_le_sum
    intro T ht
    have := row_le_half hn (hf ht)
    split <;> omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    mul_comm (F.card : ℤ)] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma peak7_count : (peak 7 3 (tr 7)).card ≤ 14 := by
  have h : ∑ T ∈ tr 7, ((2:ℤ) + if row T (allE 7) = 3 then 1 else 0) ≤
      ∑ T ∈ tr 7, row T (allE 7) := by
    apply sum_le_sum
    intro T ht
    have := two_ears (by decide) ht
    split <;> omega
  have he : ∑ T ∈ tr 7, row T (allE 7) = 98 := by
    rw [first_count]
    calc
      _ = ∑ _ ∈ allE 7, (14:ℤ) := by
        apply sum_congr rfl
        intro d hd
        have h1 : col (tr 7) d = fibre 7 {d} := by ext; simp [col]
        rw [h1,count_single (by decide) ((mem_allE (by decide)).mp hd)]
        simp only [catalan_eq_centralBinom_div]
        decide +kernel
      _ = _ := by rw [sum_const,nsmul_eq_mul,allE_card (by decide)]; decide
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,
    tr_card _ (by decide)] at h
  have hh : catalan (7-2) = 42 := by exact_mod_cast cat5
  rw [hh] at h
  unfold peak
  norm_num at h ⊢
  omega

set_option maxHeartbeats 900000 in
lemma seven_peak (hp : Pair 7 (allE 7) F F) : (peak 7 3 F).card ≤ 7 := by
  let A := peak 7 3 F
  let f := rot 7
  have hf := rot_spin 7
  have ha : A ⊆ peak 7 3 (tr 7) := fun _ h => mem_filter.mpr
    ⟨hp.left (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hb : move f A ⊆ peak 7 3 (tr 7) := by
    intro T ht
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨ht',hY⟩ := mem_filter.mp (ha hy)
    exact mem_filter.mpr ⟨mem_tr.mpr (hf.tri Y (mem_tr.mp ht')),
      (hf.row (by decide) Y).trans hY⟩
  have hdis : Disjoint A (move f A) := by
    apply disjoint_left.mpr
    intro T ht hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨d,_,hd,hd'⟩ := hp.hit Y (mem_filter.mp hy).1 _ (mem_filter.mp ht).1
    have hy' := mem_tr.mp (hp.left (mem_filter.mp hy).1)
    exact disjoint_left.mp (((rotate_tri 7 f (fun _ => rfl)).2 Y hy').2) hd hd'
  have h := (card_le_card (union_subset ha hb)).trans peak7_count
  rw [card_union_of_disjoint hdis,hf.move_card] at h
  exact Nat.le_of_mul_le_mul_left (show 2*A.card ≤ 2*7 by omega) (by decide)

end

end

/-! ### Maximal traces in even cycles -/

section

variable {n k : ℕ} {T V : Tr} {F : Fam}

set_option maxHeartbeats 900000 in
lemma alternate_peak (hn : 5 ≤ n) (he : n=2*k) (ht : T ∈ tr n)
    (h : row T (allE n) = k) {i : ℕ} (hi : i < n) :
    ear n (nxt n i) ∈ T ↔ ear n i ∉ T := by
  let A := tips n T
  let B := A.image (nxt n)
  have hb : B.card = A.card :=
    card_image_of_injOn (fun _ hx _ hy => nxt_inj (mem_tips.mp hx).1 (mem_tips.mp hy).1)
  have ht' := (mem_tr.mp ht).2.2
  have hh : A.card = k := by
    unfold row at h
    change (tips n T).card = k
    rw [tips_count hn]
    omega
  have h1 : ∀ j < n, ear n j ∈ T → ear n (nxt n j) ∉ T := by
    intro j hj hjt hh'
    exact ht' _ hjt _ hh' (touching_nxt (by omega) hj)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact h1 j (mem_tips.mp hj).1 (mem_tips.mp hj).2 (mem_tips.mp hx).2
  have hs : A ∪ B = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_union.mp hx with h1'|h2
      · exact mem_range.mpr (mem_tips.mp h1').1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
      exact mem_range.mpr (nxt_lt (mem_tips.mp hj).1)
    rw [card_union_of_disjoint hd,hb,hh,card_range]
    omega
  refine ⟨fun hx hy => h1 i hi hy hx,fun hx => ?_⟩
  have hx' : nxt n i ∈ A ∪ B := hs.symm ▸ mem_range.mpr (nxt_lt hi)
  rcases mem_union.mp hx' with hA|hB
  · exact (mem_tips.mp hA).2
  obtain ⟨j,hj,hji⟩ := mem_image.mp hB
  have hh' := nxt_inj (mem_tips.mp hj).1 hi hji
  exact False.elim (hx (hh' ▸ (mem_tips.mp hj).2))

set_option maxHeartbeats 900000 in
lemma peak_same (hn : 5 ≤ n) (he : n=2*k) (hp : Pair n (allE n) F F)
    (ht : T ∈ peak n k F) (hv : V ∈ peak n k F) : T ∩ allE n ⊆ V := by
  obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  obtain ⟨d,hd,hT,hV⟩ := hp.hit _ ht1 _ hv1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  let P := fun j => ear n j ∈ T ↔ ear n j ∈ V
  have h0 : ∃ i < n, P i := ⟨i,mem_range.mp hi,iff_of_true hT hV⟩
  have h1 : ∀ j < n, P j → P (nxt n j) := by
    intro j hj h
    exact (alternate_peak hn he (hp.left ht1) ht2 hj).trans
      ((not_congr h).trans (alternate_peak hn he (hp.left hv1) hv2 hj).symm)
  intro e hx
  obtain ⟨hET,hE⟩ := mem_inter.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hE
  exact (nxt_full h1 h0 j (mem_range.mp hj)).mp hET

set_option maxHeartbeats 900000 in
lemma peak_even (hn : 5 ≤ n) (he : n=2*k) (hp : Pair n (allE n) F F) :
    ((peak n k F).card : ℤ) ≤ cat (n-2-k) := by
  by_cases hh : (peak n k F).Nonempty
  · obtain ⟨T,ht⟩ := hh
    have hs : peak n k F ⊆ fibre n (T ∩ allE n) := by
      intro V hv
      exact mem_fibre.mpr ⟨mem_tr.mp (hp.left (mem_filter.mp hv).1),peak_same hn he hp ht hv⟩
    have hc : clean n (T ∩ allE n) := by
      have hT := mem_tr.mp (hp.left (mem_filter.mp ht).1)
      exact ⟨fun d hd => (mem_allE (by omega)).mp (mem_inter.mp hd).2, fun _ hd _ he' =>
        hT.2.2 _ (mem_inter.mp hd).1 _ (mem_inter.mp he').1⟩
    have hh' := card_le_card hs
    have hsize : (T ∩ allE n).card = k := by
      have ht' := (mem_filter.mp ht).2
      unfold row at ht'
      omega
    rw [clean_count (by omega) hc,hsize] at hh'
    exact_mod_cast hh'
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  exact (cat_pos _).le

end

/-! ### The all-ear bound -/

section

def mass (n : ℕ) (F : Fam) : ℤ := ∑ T ∈ F, row T (allE n)

variable {n : ℕ} {F G : Fam} {p q u : ℤ}

set_option maxHeartbeats 900000 in
lemma mass_gt (hn : 7 ≤ n)
    (h : ∀ d ∈ allE n, p < q*(col F d).card+u) :
    (n:ℤ)*p < q*mass n F + n*u := by
  have h0 : (allE n).Nonempty := card_pos.mp (by rw [allE_card (by omega)]; omega)
  have hh := sum_lt_sum_of_nonempty h0 h
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    allE_card (by omega),← first_count] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma mass_le (hn : 7 ≤ n) (hf : F ⊆ tr n) {k : ℤ} (hk : n ≤ 2*k+1) :
    mass n F ≤ k*(F.card : ℤ) := by
  have hh : ∑ T ∈ F, row T (allE n) ≤ ∑ _ ∈ F, k := by
    apply sum_le_sum
    intro T ht
    have := row_le_half (by omega) (hf ht)
    omega
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma big_ears (hn : 11 ≤ n) : strong n (allE n) := by
  apply strong_inductive
  intro F G hp _ h
  have h1 := mass_gt (show 7 ≤ n by omega) (F:=F) (p:=F.card) (q:=2) (u:=0)
    (fun d hd => by simpa using full_pressure hn hp h hd)
  have h2 : ∑ T ∈ F, 2 * row T (allE n) ≤ ∑ _ ∈ F, (n:ℤ) :=
    sum_le_sum fun _ ht => row_le_half (by omega) (hp.left ht)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_comm (F.card : ℤ)] at h2
  unfold mass at h1
  linarith only [h1,h2]

set_option maxHeartbeats 900000 in
lemma full_ears (hn : 7 ≤ n) : single n (allE n) := by
  by_cases hb : 11 ≤ n
  · exact (big_ears hb).single
  intro F hf hm
  obtain ⟨G,hg,hp⟩ := sat_single hf hm ((ears_all n).self (by omega))
  apply le_trans (show (F.card : ℤ) ≤ G.card by exact_mod_cast card_le_card hg)
  by_contra! h
  have hc := fun d hd => full_single_pressure hn hp h (d:=d) hd
  rcases show n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega with rfl|rfl|rfl|rfl
  · have h1 : (7:ℤ)*(G.card/3+1) ≤ mass 7 G := by
      have h0 : ∀ d ∈ allE 7, (G.card:ℤ)/3+1 ≤ (col G d).card :=
        fun d hd => by have := (hc d hd).1; omega
      have hh := sum_le_sum h0
      rw [sum_const,nsmul_eq_mul,allE_card (by decide),← first_count] at hh
      exact hh
    have h2 : mass 7 G ≤ 2*G.card + (peak 7 3 G).card :=
      by simpa [mass] using peak_sum (k:=3) (n:=7) (by decide) (by decide) hp.left
    have h3 := seven_peak hp
    rw [show C 7 = 14 by simp only [C,catalan_eq_centralBinom_div];decide +kernel] at h
    omega
  · have h1 := mass_gt hn (F:=G) (p:=4*(G.card : ℤ)) (q:=9) (u:=6)
      (fun d hd => (hc d hd).2.1 rfl)
    have h2 : mass 8 G ≤ 3*G.card + (peak 8 4 G).card :=
      by simpa [mass] using peak_sum (k:=4) (n:=8) (by decide) (by decide) hp.left
    have h3 := peak_even (n:=8) (k:=4) (by decide) rfl hp
    rw [show cat (8-2-4) = 2 by exact_mod_cast catalan_two] at h3
    rw [show C 8 = 42 from cat5] at h
    omega
  · have h1 := mass_gt hn (F:=G) (p:=4*(G.card : ℤ)) (q:=9) (u:=0)
      (fun d hd => by simpa using (hc d hd).2.2 (by decide))
    have h2 := mass_le hn hp.left (k:=4) (by decide)
    omega
  · have h1 := mass_gt hn (F:=G) (p:=4*(G.card : ℤ)) (q:=9) (u:=0)
      (fun d hd => by simpa using (hc d hd).2.2 (by decide))
    have h2 : mass 10 G ≤ 4*G.card + (peak 10 5 G).card :=
      by simpa [mass] using peak_sum (k:=5) (n:=10) (by decide) (by decide) hp.left
    have h3 := peak_even (n:=10) (k:=5) (by decide) rfl hp
    rw [show cat (10-2-5) = 5 by exact_mod_cast catalan_three] at h3
    rw [show C 10 = 429 by simp only [C,catalan_eq_centralBinom_div];decide +kernel] at h
    omega

end

/-! ### Witness induction and the theorem -/

section

structure Pool (n : ℕ) (W : Tr) : Prop where
  ears : allE n ⊆ W
  diag : ∀ d ∈ W, IsDiagonal n d

def longOnly (n : ℕ) (W : Tr) : Prop := ∀ d ∈ W, isEar n d ∨ 6 ≤ len n d

variable {n : ℕ} {W : Tr}

set_option maxHeartbeats 900000 in
lemma choose_cut (hn : 7 ≤ n) (hw : Pool n W) (h : W ≠ allE n) :
    ∃ f k, Spin n f ∧ Short n k (W.image f) ∧ earsIn n (W.image f) ∧
      2*k ≤ n ∧ (0,k) ∈ W.image f ∧ Pool n ((W.image f).erase (0,k)) ∧
      (6 ≤ k → longOnly n ((W.image f).erase (0,k))) ∧ (longOnly n W → 6 ≤ k) := by
  let B := W \ allE n
  have hB : B.Nonempty := sdiff_nonempty.mpr (fun hx => h (Subset.antisymm hx hw.ears))
  obtain ⟨d,hd,hmin⟩ := exists_min_image B (len n) hB
  obtain ⟨hdw,hde⟩ := mem_sdiff.mp hd
  have hD := hw.diag d hdw
  have hne : ¬ isEar n d := mt (mem_allE (by omega)).mpr hde
  have hk : 3 ≤ len n d ∧ 2*len n d ≤ n := by
    rw [ear_len hD] at hne
    unfold len at hne ⊢
    unfold IsDiagonal at hD
    omega
  obtain ⟨f,hf,hfd⟩ := turn_min hD
  have hsub : allE n ⊆ W.image f := by
    rw [← hf.on_ears (by omega)]
    exact image_mono f hw.ears
  have hmem : (0,len n d) ∈ W.image f := hfd ▸ mem_image_of_mem f hdw
  have hsmall : ∀ e ∈ W.image f, isEar n e ∨ len n d ≤ len n e := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [ear_len (hf.diag _ (hw.diag _ hx)),hf.dist _ (hw.diag _ hx)]
    by_cases ht : x ∈ allE n
    · exact Or.inl ((ear_len (hw.diag _ hx)).mp ((mem_allE (by omega)).mp ht))
    exact Or.inr (hmin x (mem_sdiff.mpr ⟨hx,ht⟩))
  refine ⟨f,len n d,hf,⟨hk.1,by omega,?_⟩,fun i hi => hsub (ears_all _ i hi),
    hk.2,hmem,⟨?_,?_⟩,?_,?_⟩
  · intro e he
    exact (hsmall e he).imp id (fun hle => le_trans hle (min_le_left _ _))
  · intro e he
    refine mem_erase.mpr ⟨?_,hsub he⟩
    intro heq
    rw [heq,← hfd] at he
    have h1 := (mem_allE (by omega)).mp he
    rw [ear_len (hf.diag _ hD),hf.dist _ hD] at h1
    omega
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_of_mem_erase he)
    exact hf.diag _ (hw.diag _ hx)
  · intro h6 e he
    exact (hsmall _ (mem_of_mem_erase he)).imp id (le_trans h6)
  · intro hl
    exact (hl d hdw).resolve_left hne

set_option maxHeartbeats 900000 in
lemma eliminate (hn : 7 ≤ n) (hw : Pool n W) :
    single n W ∧ (11 ≤ n → longOnly n W → strong n W) := by
  suffices h : ∀ m (R : Tr), R.card ≤ m → Pool n R →
      single n R ∧ (11 ≤ n → longOnly n R → strong n R) from h _ W le_rfl hw
  intro m
  induction m with
  | zero =>
    intro R hr hR
    have := card_le_card hR.ears
    rw [allE_card (by omega)] at this
    omega
  | succ m ih =>
    intro R hr hR
    by_cases hb : R = allE n
    · subst R
      exact ⟨full_ears hn, fun hn' _ => big_ears hn'⟩
    obtain ⟨f,k,hf,hs,he,hk,hd,hR',hl,hl'⟩ := choose_cut hn hR hb
    have hcard : ((R.image f).erase (0,k)).card ≤ m := by
      rw [card_erase_of_mem hd,card_image_of_injective _ hf.inj]
      omega
    obtain ⟨h1,h2⟩ := ih _ hcard hR'
    by_cases h6 : 6 ≤ k
    · have hh := hf.strong (long_reduce hs h6 hk (h2 (by omega) (hl h6)))
      exact ⟨hh.single, fun _ _ => hh⟩
    exact ⟨hf.single (short_remove hs he (by omega) h1),fun _ hL => False.elim (h6 (hl' hL))⟩

set_option maxHeartbeats 900000 in
lemma kalai (hn : 7 ≤ n) (F : Fam) (hf : ∀ T ∈ F, IsTriangulation n T)
    (hm : ∀ T ∈ F, ∀ V ∈ F, (T ∩ V).Nonempty) :
    F.card ≤ catalan (n-3) := by
  let R := ((range n) ×ˢ (range n)).filter (IsDiagonal n)
  have hR : ∀ d, IsDiagonal n d → d ∈ R := fun d hd =>
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hd.1.trans hd.2.1),
      mem_range.mpr hd.2.1⟩,hd⟩
  have hw : Pool n R :=
    ⟨fun _ hd => hR _ ((mem_allE (by omega)).mp hd).1, fun _ hd => (mem_filter.mp hd).2⟩
  have hh : mix R F F := by
    intro T ht V hv
    obtain ⟨d,hd⟩ := hm T ht V hv
    obtain ⟨hd1,hd2⟩ := mem_inter.mp hd
    exact ⟨d,hR _ ((hf T ht).2.1 _ hd1),hd1,hd2⟩
  have h := (eliminate hn hw).1 F (fun _ ht => mem_tr.mpr (hf _ ht)) hh
  unfold C at h
  exact_mod_cast h

end

end

end TriangEKR

theorem result : OMA.R_mo_114646_R3.H2 := by
  intro n hn F hf hm _ _
  exact TriangEKR.kalai hn F hf hm

end Child1

theorem OMA.solution : type_of% @OMA.S_mo_114646.main := OMA.R_mo_114646_R3.main Child0.result Child1.result
