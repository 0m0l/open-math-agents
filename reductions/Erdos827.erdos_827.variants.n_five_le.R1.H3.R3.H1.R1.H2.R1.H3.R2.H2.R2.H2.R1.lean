import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.H2
-- Credit: @07RUST
-- Reused code: radius coloring, fan/edge bounds, and chord/center lemmas from
-- OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.

/-! # Erdős 827, two dense vertices: sharp pair-deficit bound and extremal 36-36 split

For two distinct dense vertices `a ≠ b` at radius `r` (with all other 35 vertices having
`k(z) ≤ 12`), the radius-`r` triangles through `{a, x}` and `{b, x}` intersect only in
`{a, b, x}` (which occurs for at most `p(a, b) ≤ 2` vertices `x ∈ X \ {a, b}`). Hence

  `p(a, x) + p(b, x) ≤ k(x) + 1_{OnCircleOfRadius {a, b, x} r}`.

Using this strictly tighter bound (in place of `max(p(a, x), p(b, x))` in
`CircumradiusProfile.twelve_of_two`) together with the `H2` concentration inequality forces:
- `D ≤ 2065` (tightening the upstream `D ≤ 12700` bound by more than 6×),
- `25 ≤ max (k a) (k b)`, and
- whenever `2000 ≤ D`, the unique extremal profile `k a = 36 ∧ k b = 36`, which forces
  full 2-regularity in both hub links (`p(a, x) = 2` for all `x ∈ X \ {a}`, `p(b, x) = 2`
  for all `x ∈ X \ {b}`, and `C(a, b) = 35`).

We also include `shared_two_path_symm`: any shared 2-path `x₀ - x₁ - x₂` (`x₀ ≠ x₂`) in
the radius-`r` links of `a` and `b` forces `x₀ + x₂ = a + b`.

Splitting on whether `D ≤ 1999` (`H1`) or `2000 ≤ D ≤ 2065` (`H2`) isolates the extremal
36-36 full-degree configuration cleanly. -/

open Erdos827 EuclideanGeometry Finset
open scoped Classical

namespace OMA.Erdos827TwoHub

/-- For any two distinct vertices `a, b ∈ X` and any `x ∈ X \ {a, b}`, the radius-`r`
triangles through `{a, x}` and `{b, x}` overlap only in `{a, b, x}`. -/
theorem hub_disjoint_lower {X : Finset ℝ²} {r : ℝ}
    {a b x : ℝ²}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    let F := fun v => ((X.powersetCard 3).filter (v ∈ ·)).filter fun T => OnCircleOfRadius T r
    let p := fun u v => ((F u).filter fun T => v ∈ T ∧ v ≠ u).card
    p a x + p b x ≤ (F x).card + (if OnCircleOfRadius ({a, b, x} : Finset ℝ²) r then 1 else 0) := by
  dsimp only
  let F := fun v => ((X.powersetCard 3).filter (v ∈ ·)).filter fun T => OnCircleOfRadius T r
  let Sa := (F a).filter fun T => x ∈ T ∧ x ≠ a
  let Sb := (F b).filter fun T => x ∈ T ∧ x ≠ b
  have hsub : Sa ∪ Sb ⊆ F x := by
    intro T hT
    rcases mem_union.mp hT with h | h
    · obtain ⟨hFa, hxT, -⟩ := mem_filter.mp h
      obtain ⟨h3a, hr⟩ := mem_filter.mp hFa
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h3a).1, hxT⟩, hr⟩
    · obtain ⟨hFb, hxT, -⟩ := mem_filter.mp h
      obtain ⟨h3b, hr⟩ := mem_filter.mp hFb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h3b).1, hxT⟩, hr⟩
  have hcard_u : Sa.card + Sb.card = (Sa ∪ Sb).card + (Sa ∩ Sb).card :=
    (card_union_add_card_inter Sa Sb).symm
  have hU_le : (Sa ∪ Sb).card ≤ (F x).card := card_le_card hsub
  have hI_le : (Sa ∩ Sb).card ≤ (if OnCircleOfRadius ({a, b, x} : Finset ℝ²) r then 1 else 0) := by
    have hmem_eq : ∀ T ∈ Sa ∩ Sb, T = {a, b, x} := by
      intro T hT
      obtain ⟨hTa, hTb⟩ := mem_inter.mp hT
      obtain ⟨hFa, hxT, -⟩ := mem_filter.mp hTa
      obtain ⟨hFb, -, -⟩ := mem_filter.mp hTb
      obtain ⟨h3a, -⟩ := mem_filter.mp hFa
      obtain ⟨h3b, -⟩ := mem_filter.mp hFb
      obtain ⟨hT3, haT⟩ := mem_filter.mp h3a
      obtain ⟨-, hbT⟩ := mem_filter.mp h3b
      have hTc := (mem_powersetCard.mp hT3).2
      have h3 : ({a, b, x} : Finset ℝ²).card = 3 :=
        card_eq_three.mpr ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [hTc, h3]
    by_cases hcr : OnCircleOfRadius ({a, b, x} : Finset ℝ²) r
    · rw [if_pos hcr]
      refine (card_le_card (s := Sa ∩ Sb) (t := {{a, b, x}}) ?_).trans (by simp)
      intro T hT
      exact mem_singleton.mpr (hmem_eq T hT)
    · rw [if_neg hcr]
      suffices h : Sa ∩ Sb = ∅ by simp [h]
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      have heq := hmem_eq T hT
      obtain ⟨hFa, -, -⟩ := mem_filter.mp (mem_inter.mp hT).1
      exact hcr (heq ▸ (mem_filter.mp hFa).2)
  change Sa.card + Sb.card ≤ (F x).card + _
  omega

private lemma hub_sum_lower {X : Finset ℝ²} {r : ℝ}
    {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    let F := fun v => ((X.powersetCard 3).filter (v ∈ ·)).filter fun T => OnCircleOfRadius T r
    let p := fun u v => ((F u).filter fun T => v ∈ T ∧ v ≠ u).card
    let e := fun x => if OnCircleOfRadius ({a, b, x} : Finset ℝ²) r then 1 else 0
    (∀ x ∈ (X.erase a).erase b, p a x + p b x ≤ (F x).card + e x) ∧
    (∑ x ∈ (X.erase a).erase b, e x) = p a b ∧
    (∑ x ∈ X, p a x = 2 * (F a).card) ∧
    (∑ x ∈ X, p b x = 2 * (F b).card) := by
  dsimp only
  let F := fun v => ((X.powersetCard 3).filter (v ∈ ·)).filter fun T => OnCircleOfRadius T r
  let p := fun u v => ((F u).filter fun T => v ∈ T ∧ v ≠ u).card
  let e := fun x => if OnCircleOfRadius ({a, b, x} : Finset ℝ²) r then 1 else 0
  have hcount : ∀ u, ∑ x ∈ X, p u x = 2 * (F u).card := by
    intro u
    change ∑ x ∈ X, ((F u).filter fun T => x ∈ T ∧ x ≠ u).card = _
    rw [OMA.DenseMany.exchange X (F u) (fun x T => x ∈ T ∧ x ≠ u)]
    have each : ∀ T ∈ F u, (X.filter fun x => x ∈ T ∧ x ≠ u).card = 2 := by
      intro T hT
      obtain ⟨h3u, -⟩ := mem_filter.mp hT
      obtain ⟨hT3, huT⟩ := mem_filter.mp h3u
      obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
      have heq : X.filter (fun x => x ∈ T ∧ x ≠ u) = T.erase u := by
        ext x
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hTX h.2, h.2, h.1⟩⟩
      rw [heq, card_erase_of_mem huT, hTc]
    rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]
  have he_eq : (∑ x ∈ (X.erase a).erase b, e x) = p a b := by
    dsimp only [e]
    rw [← card_filter]
    have hbij : (((X.erase a).erase b).filter (fun x => OnCircleOfRadius ({a, b, x} : Finset ℝ²) r)).card =
        ((F a).filter fun T => b ∈ T ∧ b ≠ a).card := by
      apply card_bij (fun x _ => ({a, b, x} : Finset ℝ²))
      · intro x hx
        obtain ⟨hx', hr⟩ := mem_filter.mp hx
        obtain ⟨hxb, hx''⟩ := mem_erase.mp hx'
        obtain ⟨hxa, hxX⟩ := mem_erase.mp hx''
        have h3 : ({a, b, x} : Finset ℝ²).card = 3 :=
          card_eq_three.mpr ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩
        have hsub : ({a, b, x} : Finset ℝ²) ⊆ X := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, h3⟩,
          by simp⟩, hr⟩, by simp, hab.symm⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨hx₁', -⟩ := mem_filter.mp hx₁
        obtain ⟨h1b, hx₁''⟩ := mem_erase.mp hx₁'
        obtain ⟨h1a, -⟩ := mem_erase.mp hx₁''
        have hmem : x₁ ∈ ({a, b, x₂} : Finset ℝ²) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd h h1a
        · exact absurd h h1b
        · exact h
      · intro T hT
        obtain ⟨hFa, hbT, -⟩ := mem_filter.mp hT
        obtain ⟨h3a, hr⟩ := mem_filter.mp hFa
        obtain ⟨hT3, haT⟩ := mem_filter.mp h3a
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have cs : ((T.erase a).erase b).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbT⟩), card_erase_of_mem haT, hTc]
        obtain ⟨x, hx⟩ := card_eq_one.mp cs
        have hx' : x ∈ (T.erase a).erase b := hx ▸ mem_singleton_self x
        obtain ⟨hxb, hx''⟩ := mem_erase.mp hx'
        obtain ⟨hxa, hxT⟩ := mem_erase.mp hx''
        have hTeq : ({a, b, x} : Finset ℝ²) = T := by
          apply eq_of_subset_of_card_le
          · intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · rw [hTc, card_eq_three.mpr ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩]
        exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hTX hxT⟩⟩,
          hTeq.symm ▸ hr⟩, hTeq⟩
    exact hbij
  refine ⟨?_, he_eq, hcount a, hcount b⟩
  intro x hx
  obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
  obtain ⟨hxa, _⟩ := mem_erase.mp hx'
  exact hub_disjoint_lower hab hxa hxb

private lemma charge_2066_all :
    ∀ t : Fin 13, ∀ m : Fin 5, m.val ≤ t.val →
      (23310 * ((13 * (t.val * t.val) + 10 * Nat.dist t.val (12 * ((t.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (t.val : ℤ)) + 12897420 ≤ 3224355 * (4 - (m.val : ℤ)) := by
  decide

private lemma charge_2066_tight :
    ∀ t : Fin 13, ∀ m : Fin 5, 2 ≤ m.val → m.val ≤ t.val →
      (23310 * ((13 * (t.val * t.val) + 10 * Nat.dist t.val (12 * ((t.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (t.val : ℤ)) + 12897420 ≤ 2576725 * (4 - (m.val : ℤ)) := by
  decide

private lemma pair_2066_tight :
    ∀ i : Fin 37, ∀ j : Fin 37, ∀ pab : Fin 3,
      13 ≤ i.val → 13 ≤ j.val → 138 ≤ 2 * i.val + 2 * j.val - 3 * pab.val →
      (23310 * ((13 * (i.val * i.val) + 10 * Nat.dist i.val (12 * ((i.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (i.val : ℤ)) +
      (23310 * ((13 * (j.val * j.val) + 10 * Nat.dist j.val (12 * ((j.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (j.val : ℤ)) -
      35 * 12897420 + 2576725 * (140 - (2 * i.val + 2 * j.val - 3 * pab.val : ℤ)) ≤ 0 := by
  decide

private lemma pair_2066_wide :
    ∀ i : Fin 37, ∀ j : Fin 37, ∀ pab : Fin 3,
      13 ≤ i.val → 13 ≤ j.val → 2 * i.val + 2 * j.val - 3 * pab.val ≤ 137 →
      (23310 * ((13 * (i.val * i.val) + 10 * Nat.dist i.val (12 * ((i.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (i.val : ℤ)) +
      (23310 * ((13 * (j.val * j.val) + 10 * Nat.dist j.val (12 * ((j.val + 6) / 12)) : ℕ) : ℤ) -
        4711145 * (j.val : ℤ)) -
      35 * 12897420 + 3224355 * (140 - (2 * i.val + 2 * j.val - 3 * pab.val : ℤ)) ≤ 0 := by
  decide

private lemma charge_2000_all :
    ∀ t : Fin 13, ∀ m : Fin 5, m.val ≤ t.val →
      (23310 * ((13 * (t.val * t.val) + 10 * Nat.dist t.val (12 * ((t.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (t.val : ℤ)) + 12700212 ≤ 3175053 * (4 - (m.val : ℤ)) := by
  decide

private lemma charge_2000_tight :
    ∀ t : Fin 13, ∀ m : Fin 5, 1 ≤ m.val → m.val ≤ t.val →
      (23310 * ((13 * (t.val * t.val) + 10 * Nat.dist t.val (12 * ((t.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (t.val : ℤ)) + 12700212 ≤ 2847211 * (4 - (m.val : ℤ)) := by
  decide

private lemma pair_2000_tight :
    ∀ i : Fin 37, ∀ j : Fin 37, ∀ pab : Fin 3,
      13 ≤ i.val → 13 ≤ j.val → ¬ (i.val = 36 ∧ j.val = 36) →
      137 ≤ 2 * i.val + 2 * j.val - 3 * pab.val →
      (23310 * ((13 * (i.val * i.val) + 10 * Nat.dist i.val (12 * ((i.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (i.val : ℤ)) +
      (23310 * ((13 * (j.val * j.val) + 10 * Nat.dist j.val (12 * ((j.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (j.val : ℤ)) -
      35 * 12700212 + 2847211 * (140 - (2 * i.val + 2 * j.val - 3 * pab.val : ℤ)) ≤ 0 := by
  decide

private lemma pair_2000_wide :
    ∀ i : Fin 37, ∀ j : Fin 37, ∀ pab : Fin 3,
      13 ≤ i.val → 13 ≤ j.val → ¬ (i.val = 36 ∧ j.val = 36) →
      2 * i.val + 2 * j.val - 3 * pab.val ≤ 136 →
      (23310 * ((13 * (i.val * i.val) + 10 * Nat.dist i.val (12 * ((i.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (i.val : ℤ)) +
      (23310 * ((13 * (j.val * j.val) + 10 * Nat.dist j.val (12 * ((j.val + 6) / 12)) : ℕ) : ℤ) -
        4694711 * (j.val : ℤ)) -
      35 * 12700212 + 3175053 * (140 - (2 * i.val + 2 * j.val - 3 * pab.val : ℤ)) ≤ 0 := by
  decide

private lemma charge_0_all :
    ∀ t : Fin 13, ∀ m : Fin 5, m.val ≤ t.val →
      (23310 * ((13 * (t.val * t.val) + 10 * Nat.dist t.val (12 * ((t.val + 6) / 12)) : ℕ) : ℤ) -
        4196711 * (t.val : ℤ)) + 6724212 ≤ 1681053 * (4 - (m.val : ℤ)) := by
  decide

private lemma pair_0_max24 :
    ∀ i : Fin 25, ∀ j : Fin 25, ∀ pab : Fin 3,
      13 ≤ i.val → 13 ≤ j.val →
      (23310 * ((13 * (i.val * i.val) + 10 * Nat.dist i.val (12 * ((i.val + 6) / 12)) : ℕ) : ℤ) -
        4196711 * (i.val : ℤ)) +
      (23310 * ((13 * (j.val * j.val) + 10 * Nat.dist j.val (12 * ((j.val + 6) / 12)) : ℕ) : ℤ) -
        4196711 * (j.val : ℤ)) -
      35 * 6724212 + 1681053 * (140 - (2 * i.val + 2 * j.val - 3 * pab.val : ℤ)) ≤ 0 := by
  decide

/-- Purely combinatorial core yielding `D ≤ 2065`, `25 ≤ max (k a) (k b)`, and
`2000 ≤ D → k a = 36 ∧ k b = 36`. -/
theorem H2_bounds_core {X : Finset ℝ²} {r : ℝ} {D : ℕ}
    (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 →
      ((X \ B).filter fun z => OnCircleOfRadius (insert z B) r).card ≤ 2)
    (a b : ℝ²) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (k_cap : ∀ x ∈ X, (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card ≤ 36)
    (da : 13 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter fun T => OnCircleOfRadius T r).card)
    (db : 13 ≤ (((X.powersetCard 3).filter (b ∈ ·)).filter fun T => OnCircleOfRadius T r).card)
    (onlyTwo : ∀ z ∈ X,
      13 ≤ (((X.powersetCard 3).filter (z ∈ ·)).filter fun T => OnCircleOfRadius T r).card →
      z = a ∨ z = b)
    (hineq : (4196711 + 249 * D) *
        (∑ x ∈ X, (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card) <
      23310 * (∑ x ∈ X, (13 * ((((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card *
          (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card) +
        10 * Nat.dist (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card
          (12 * (((((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card + 6) / 12))))) :
    let k := fun x => (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card
    D ≤ 2065 ∧ 25 ≤ max (k a) (k b) ∧ (2000 ≤ D → k a = 36 ∧ k b = 36) := by
  let F := fun v => ((X.powersetCard 3).filter (v ∈ ·)).filter fun T => OnCircleOfRadius T r
  let k := fun v => (F v).card
  let wt := fun t : ℕ => 13 * (t * t) + 10 * Nat.dist t (12 * ((t + 6) / 12))
  let p := fun u v => ((F u).filter fun T => v ∈ T ∧ v ≠ u).card
  let e := fun x => if OnCircleOfRadius ({a, b, x} : Finset ℝ²) r then 1 else 0
  let V := (X.erase a).erase b
  have hVcard : V.card = 35 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hX]
  obtain ⟨hlow, he_eq, hca, hcb⟩ := hub_sum_lower (r := r) ha hb hab
  have hcodeg : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → p u v ≤ 2 := by
    intro u hu v hv huv
    have hBsub : ({u, v} : Finset ℝ²) ⊆ X := insert_subset hu (singleton_subset_iff.mpr hv)
    have hB2 : ({u, v} : Finset ℝ²).card = 2 := card_pair huv
    have hsub : (F u).filter (fun T => v ∈ T ∧ v ≠ u) ⊆
        ((X \ {u, v}).filter fun z => OnCircleOfRadius (insert z {u, v}) r).image (fun z => insert z {u, v}) := by
      intro T hT
      obtain ⟨hFu, hvT, -⟩ := mem_filter.mp hT
      obtain ⟨h3u, hr⟩ := mem_filter.mp hFu
      obtain ⟨hT3, huT⟩ := mem_filter.mp h3u
      obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
      have hBT : ({u, v} : Finset ℝ²) ⊆ T := insert_subset huT (singleton_subset_iff.mpr hvT)
      have cs : (T \ {u, v}).card = 1 := by rw [card_sdiff_of_subset hBT, hTc, hB2]
      obtain ⟨z, hz⟩ := card_eq_one.mp cs
      have hz' : z ∈ T \ {u, v} := hz ▸ mem_singleton_self z
      have heq : insert z {u, v} = T := by
        rw [← singleton_union, ← hz, sdiff_union_of_subset hBT]
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨hTX (mem_sdiff.mp hz').1, (mem_sdiff.mp hz').2⟩, heq.symm ▸ hr⟩, heq⟩
    exact (card_le_card hsub).trans (card_image_le.trans (edges {u, v} hBsub hB2))
  have hpab : p a b ≤ 2 := hcodeg a ha b hb hab
  have hpaa : p a a = 0 := by simp [p]
  have hpbb : p b b = 0 := by simp [p]
  let m := fun x => p a x + p b x - e x
  have hm_le : ∀ x ∈ V, m x ≤ 4 := by
    intro x hx
    obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    obtain ⟨hxa, hxX⟩ := mem_erase.mp hx'
    have h1 := hcodeg a ha x hxX hxa.symm
    have h2 := hcodeg b hb x hxX hxb.symm
    dsimp only [m]; omega
  have hm_le_k : ∀ x ∈ V, m x ≤ k x := by
    intro x hx
    have h := hlow x hx
    change p a x + p b x ≤ k x + e x at h
    dsimp only [m]; omega
  have hk_le_12 : ∀ x ∈ V, k x ≤ 12 := by
    intro x hx
    obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    obtain ⟨hxa, hxX⟩ := mem_erase.mp hx'
    by_contra h
    push Not at h
    exact (onlyTwo x hxX h).elim hxa hxb
  have hpab_symm : p b a = p a b := by
    apply card_bij (fun T _ => T)
    · intro T hT
      obtain ⟨hFb, haT, -⟩ := mem_filter.mp hT
      obtain ⟨h3b, hr⟩ := mem_filter.mp hFb
      obtain ⟨hT3, hbT⟩ := mem_filter.mp h3b
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hT3, haT⟩, hr⟩, hbT, hab.symm⟩
    · intro _ _ _ _ h; exact h
    · intro T hT
      obtain ⟨hFa, hbT, -⟩ := mem_filter.mp hT
      obtain ⟨h3a, hr⟩ := mem_filter.mp hFa
      obtain ⟨hT3, haT⟩ := mem_filter.mp h3a
      exact ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hT3, hbT⟩, hr⟩, haT, hab⟩, rfl⟩
  have hsum_pa : ∑ x ∈ V, p a x + p a b = 2 * k a := by
    have h1 := add_sum_erase X (p a) ha
    have h2 := add_sum_erase (X.erase a) (p a) (mem_erase.mpr ⟨hab.symm, hb⟩)
    rw [hpaa, zero_add] at h1
    change p a b + ∑ x ∈ V, p a x = ∑ x ∈ X.erase a, p a x at h2
    have h3 : ∑ x ∈ X, p a x = 2 * k a := hca
    omega
  have hsum_pb : ∑ x ∈ V, p b x + p a b = 2 * k b := by
    have h1 := add_sum_erase X (p b) hb
    have h2 := add_sum_erase (X.erase b) (p b) (mem_erase.mpr ⟨hab, ha⟩)
    have hVe : (X.erase b).erase a = V := erase_right_comm
    rw [hpbb, zero_add] at h1
    rw [hVe, hpab_symm] at h2
    have h3 : ∑ x ∈ X, p b x = 2 * k b := hcb
    omega
  have hsum_m : (∑ x ∈ V, (m x : ℤ)) = 2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ) := by
    have he_le : ∀ x ∈ V, e x ≤ p a x + p b x := by
      intro x hx
      dsimp only [e]
      split_ifs with hcr
      · obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
        obtain ⟨hxa, hxX⟩ := mem_erase.mp hx'
        have h3 : ({a, b, x} : Finset ℝ²).card = 3 :=
          card_eq_three.mpr ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩
        have hsub : ({a, b, x} : Finset ℝ²) ⊆ X := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hpos : 0 < p a x := card_pos.mpr ⟨{a, b, x}, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, h3⟩, by simp⟩, hcr⟩,
           by simp, hxa⟩⟩
        omega
      · omega
    have hz : ∀ x ∈ V, (m x : ℤ) = (p a x : ℤ) + (p b x : ℤ) - (e x : ℤ) := by
      intro x hx; have := he_le x hx; dsimp only [m]; omega
    rw [sum_congr rfl hz, sum_sub_distrib, sum_add_distrib]
    have h1 : (∑ x ∈ V, (p a x : ℤ)) + (p a b : ℤ) = 2 * (k a : ℤ) := by exact_mod_cast hsum_pa
    have h2 : (∑ x ∈ V, (p b x : ℤ)) + (p a b : ℤ) = 2 * (k b : ℤ) := by exact_mod_cast hsum_pb
    have h3 : (∑ x ∈ V, (e x : ℤ)) = (p a b : ℤ) := by exact_mod_cast he_eq
    linarith
  have hsum_split_S : (∑ x ∈ X, (k x : ℤ)) = (k a : ℤ) + (k b : ℤ) + ∑ x ∈ V, (k x : ℤ) := by
    have h1 := add_sum_erase X (fun x => (k x : ℤ)) ha
    have h2 := add_sum_erase (X.erase a) (fun x => (k x : ℤ)) (mem_erase.mpr ⟨hab.symm, hb⟩)
    change (k b : ℤ) + ∑ x ∈ V, (k x : ℤ) = _ at h2
    omega
  have hsum_split_W : (∑ x ∈ X, (wt (k x) : ℤ)) =
      (wt (k a) : ℤ) + (wt (k b) : ℤ) + ∑ x ∈ V, (wt (k x) : ℤ) := by
    have h1 := add_sum_erase X (fun x => (wt (k x) : ℤ)) ha
    have h2 := add_sum_erase (X.erase a) (fun x => (wt (k x) : ℤ)) (mem_erase.mpr ⟨hab.symm, hb⟩)
    change (wt (k b) : ℤ) + ∑ x ∈ V, (wt (k x) : ℤ) = _ at h2
    omega
  have hineq_z : (4196711 + 249 * (D : ℤ)) * (∑ x ∈ X, (k x : ℤ)) <
      23310 * (∑ x ∈ X, (wt (k x) : ℤ)) := by
    exact_mod_cast hineq
  have hka36 : k a ≤ 36 := k_cap a ha
  have hkb36 : k b ≤ 36 := k_cap b hb
  have hdef_sum : (∑ x ∈ V, (4 - (m x : ℤ))) =
      140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ)) := by
    rw [sum_sub_distrib, sum_const, hVcard, hsum_m]
    norm_num
  have hpos_D0 : ∀ D0 : ℕ, D0 ≤ D →
      0 < (23310 * (wt (k a) : ℤ) - (4196711 + 249 * (D0 : ℤ)) * (k a : ℤ)) +
          (23310 * (wt (k b) : ℤ) - (4196711 + 249 * (D0 : ℤ)) * (k b : ℤ)) +
          ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - (4196711 + 249 * (D0 : ℤ)) * (k x : ℤ)) := by
    intro D0 hD0
    have hmul : (4196711 + 249 * (D0 : ℤ)) * (∑ x ∈ X, (k x : ℤ)) ≤
        (4196711 + 249 * (D : ℤ)) * (∑ x ∈ X, (k x : ℤ)) :=
      mul_le_mul_of_nonneg_right (by omega) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hdiff : 0 < 23310 * (∑ x ∈ X, (wt (k x) : ℤ)) -
        (4196711 + 249 * (D0 : ℤ)) * (∑ x ∈ X, (k x : ℤ)) := by linarith
    rw [hsum_split_W, hsum_split_S] at hdiff
    have hrhs : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - (4196711 + 249 * (D0 : ℤ)) * (k x : ℤ)) =
        23310 * (∑ x ∈ V, (wt (k x) : ℤ)) - (4196711 + 249 * (D0 : ℤ)) * (∑ x ∈ V, (k x : ℤ)) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    linarith
  have hm_sum_nat : 2 * k a + 2 * k b - 3 * p a b ≤ 140 := by
    have : ∑ x ∈ V, m x ≤ ∑ _x ∈ V, 4 := sum_le_sum fun x hx => hm_le x hx
    rw [sum_const, hVcard, smul_eq_mul] at this
    have hz : (∑ x ∈ V, (m x : ℤ)) ≤ 140 := by exact_mod_cast this
    omega
  have hm_sum_eq_nat : ∑ y ∈ V, m y = 2 * k a + 2 * k b - 3 * p a b := by
    have hz : ((∑ y ∈ V, m y : ℕ) : ℤ) = (∑ y ∈ V, (m y : ℤ)) := Nat.cast_sum V m
    rw [hsum_m] at hz
    omega
  have hwt_sum_shift : ∀ (c0 C0 : ℤ),
      ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - c0 * (k x : ℤ)) + C0) =
      (∑ x ∈ V, (23310 * (wt (k x) : ℤ) - c0 * (k x : ℤ))) + 35 * C0 := by
    intro c0 C0
    rw [sum_add_distrib, sum_const, hVcard]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- D ≤ 2065
    by_contra hD
    push Not at hD
    have hpos := hpos_D0 2066 hD
    change 0 < (23310 * (wt (k a) : ℤ) - 4711145 * (k a : ℤ)) +
        (23310 * (wt (k b) : ℤ) - 4711145 * (k b : ℤ)) +
        ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4711145 * (k x : ℤ)) at hpos
    by_cases htight : 138 ≤ 2 * k a + 2 * k b - 3 * p a b
    · have hm_ge2 : ∀ x ∈ V, 2 ≤ m x := by
        intro x hx
        by_contra hlt
        push Not at hlt
        have hrest : ∑ y ∈ V.erase x, m y ≤ 34 * 4 := by
          calc ∑ y ∈ V.erase x, m y ≤ ∑ _y ∈ V.erase x, 4 := sum_le_sum fun y hy => hm_le y (mem_of_mem_erase hy)
            _ = 34 * 4 := by rw [sum_const, card_erase_of_mem hx, hVcard, smul_eq_mul]
        have hsplit := add_sum_erase V m hx
        omega
      have hVub : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4711145 * (k x : ℤ)) ≤
          -(35 * 12897420) + 2576725 * (140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ))) := by
        have h1 : ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - 4711145 * (k x : ℤ)) + 12897420) ≤
            ∑ x ∈ V, (2576725 * (4 - (m x : ℤ))) := sum_le_sum fun x hx =>
          charge_2066_tight ⟨k x, by have := hk_le_12 x hx; omega⟩
            ⟨m x, by have := hm_le x hx; omega⟩ (hm_ge2 x hx) (hm_le_k x hx)
        rw [hwt_sum_shift 4711145 12897420, ← mul_sum, hdef_sum] at h1
        linarith
      have hpair := pair_2066_tight ⟨k a, by omega⟩ ⟨k b, by omega⟩ ⟨p a b, by omega⟩ da db htight
      dsimp only at hpair
      linarith
    · have hVub : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4711145 * (k x : ℤ)) ≤
          -(35 * 12897420) + 3224355 * (140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ))) := by
        have h1 : ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - 4711145 * (k x : ℤ)) + 12897420) ≤
            ∑ x ∈ V, (3224355 * (4 - (m x : ℤ))) := sum_le_sum fun x hx =>
          charge_2066_all ⟨k x, by have := hk_le_12 x hx; omega⟩
            ⟨m x, by have := hm_le x hx; omega⟩ (hm_le_k x hx)
        rw [hwt_sum_shift 4711145 12897420, ← mul_sum, hdef_sum] at h1
        linarith
      have hpair := pair_2066_wide ⟨k a, by omega⟩ ⟨k b, by omega⟩ ⟨p a b, by omega⟩ da db
        (show 2 * k a + 2 * k b - 3 * p a b ≤ 137 by omega)
      dsimp only at hpair
      linarith
  · -- 25 ≤ max (k a) (k b)
    by_contra hmax
    push Not at hmax
    have hka24 : k a ≤ 24 := Nat.le_of_lt_succ (lt_of_le_of_lt (le_max_left (k a) (k b)) hmax)
    have hkb24 : k b ≤ 24 := Nat.le_of_lt_succ (lt_of_le_of_lt (le_max_right (k a) (k b)) hmax)
    have hpos := hpos_D0 0 (Nat.zero_le D)
    change 0 < (23310 * (wt (k a) : ℤ) - 4196711 * (k a : ℤ)) +
        (23310 * (wt (k b) : ℤ) - 4196711 * (k b : ℤ)) +
        ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4196711 * (k x : ℤ)) at hpos
    have hVub : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4196711 * (k x : ℤ)) ≤
        -(35 * 6724212) + 1681053 * (140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ))) := by
      have h1 : ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - 4196711 * (k x : ℤ)) + 6724212) ≤
          ∑ x ∈ V, (1681053 * (4 - (m x : ℤ))) := sum_le_sum fun x hx =>
        charge_0_all ⟨k x, by have := hk_le_12 x hx; omega⟩
          ⟨m x, by have := hm_le x hx; omega⟩ (hm_le_k x hx)
      rw [hwt_sum_shift 4196711 6724212, ← mul_sum, hdef_sum] at h1
      linarith
    have hpair := pair_0_max24 ⟨k a, by omega⟩ ⟨k b, by omega⟩ ⟨p a b, by omega⟩ da db
    dsimp only at hpair
    linarith
  · -- 2000 ≤ D → k a = 36 ∧ k b = 36
    intro hD
    by_contra hne
    have hpos := hpos_D0 2000 hD
    change 0 < (23310 * (wt (k a) : ℤ) - 4694711 * (k a : ℤ)) +
        (23310 * (wt (k b) : ℤ) - 4694711 * (k b : ℤ)) +
        ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4694711 * (k x : ℤ)) at hpos
    by_cases htight : 137 ≤ 2 * k a + 2 * k b - 3 * p a b
    · have hm_ge1 : ∀ x ∈ V, 1 ≤ m x := by
        intro x hx
        by_contra hlt
        push Not at hlt
        have hrest : ∑ y ∈ V.erase x, m y ≤ 34 * 4 := by
          calc ∑ y ∈ V.erase x, m y ≤ ∑ _y ∈ V.erase x, 4 := sum_le_sum fun y hy => hm_le y (mem_of_mem_erase hy)
            _ = 34 * 4 := by rw [sum_const, card_erase_of_mem hx, hVcard, smul_eq_mul]
        have hsplit := add_sum_erase V m hx
        omega
      have hVub : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4694711 * (k x : ℤ)) ≤
          -(35 * 12700212) + 2847211 * (140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ))) := by
        have h1 : ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - 4694711 * (k x : ℤ)) + 12700212) ≤
            ∑ x ∈ V, (2847211 * (4 - (m x : ℤ))) := sum_le_sum fun x hx =>
          charge_2000_tight ⟨k x, by have := hk_le_12 x hx; omega⟩
            ⟨m x, by have := hm_le x hx; omega⟩ (hm_ge1 x hx) (hm_le_k x hx)
        rw [hwt_sum_shift 4694711 12700212, ← mul_sum, hdef_sum] at h1
        linarith
      have hpair := pair_2000_tight ⟨k a, by omega⟩ ⟨k b, by omega⟩ ⟨p a b, by omega⟩ da db hne htight
      dsimp only at hpair
      linarith
    · have hVub : ∑ x ∈ V, (23310 * (wt (k x) : ℤ) - 4694711 * (k x : ℤ)) ≤
          -(35 * 12700212) + 3175053 * (140 - (2 * (k a : ℤ) + 2 * (k b : ℤ) - 3 * (p a b : ℤ))) := by
        have h1 : ∑ x ∈ V, ((23310 * (wt (k x) : ℤ) - 4694711 * (k x : ℤ)) + 12700212) ≤
            ∑ x ∈ V, (3175053 * (4 - (m x : ℤ))) := sum_le_sum fun x hx =>
          charge_2000_all ⟨k x, by have := hk_le_12 x hx; omega⟩
            ⟨m x, by have := hm_le x hx; omega⟩ (hm_le_k x hx)
        rw [hwt_sum_shift 4694711 12700212, ← mul_sum, hdef_sum] at h1
        linarith
      have hpair := pair_2000_wide ⟨k a, by omega⟩ ⟨k b, by omega⟩ ⟨p a b, by omega⟩ da db hne
        (show 2 * k a + 2 * k b - 3 * p a b ≤ 136 by omega)
      dsimp only at hpair
      linarith

/-- If a hub `u ∈ X` (with `|X| = 37`) has `k(u) = 36` triangles of radius `r`, and each pair
`{u, v}` lies in at most 2 of them, then every `v ∈ X.erase u` lies in exactly 2 of them. -/
theorem full_degree_of_36 {X : Finset ℝ²} {r : ℝ} (hX : X.card = 37)
    {u : ℝ²} (hu : u ∈ X)
    (edges : ∀ B ⊆ X, B.card = 2 →
      ((X \ B).filter fun z => OnCircleOfRadius (insert z B) r).card ≤ 2)
    (hk : (((X.powersetCard 3).filter (u ∈ ·)).filter fun T => OnCircleOfRadius T r).card = 36) :
    ∀ v ∈ X.erase u,
      ((((X.powersetCard 3).filter (u ∈ ·)).filter fun T => OnCircleOfRadius T r).filter
        fun T => v ∈ T ∧ v ≠ u).card = 2 := by
  let F := ((X.powersetCard 3).filter (u ∈ ·)).filter fun T => OnCircleOfRadius T r
  let f := fun v => (F.filter fun T => v ∈ T ∧ v ≠ u).card
  have hle : ∀ v ∈ X.erase u, f v ≤ 2 := by
    intro v hv
    obtain ⟨hvu, hvX⟩ := mem_erase.mp hv
    have hBsub : ({u, v} : Finset ℝ²) ⊆ X := insert_subset hu (singleton_subset_iff.mpr hvX)
    have hB2 : ({u, v} : Finset ℝ²).card = 2 := card_pair hvu.symm
    have hsub : F.filter (fun T => v ∈ T ∧ v ≠ u) ⊆
        ((X \ {u, v}).filter fun z => OnCircleOfRadius (insert z {u, v}) r).image (fun z => insert z {u, v}) := by
      intro T hT
      obtain ⟨hFu, hvT, -⟩ := mem_filter.mp hT
      obtain ⟨h3u, hr⟩ := mem_filter.mp hFu
      obtain ⟨hT3, huT⟩ := mem_filter.mp h3u
      obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
      have hBT : ({u, v} : Finset ℝ²) ⊆ T := insert_subset huT (singleton_subset_iff.mpr hvT)
      have cs : (T \ {u, v}).card = 1 := by rw [card_sdiff_of_subset hBT, hTc, hB2]
      obtain ⟨z, hz⟩ := card_eq_one.mp cs
      have hz' : z ∈ T \ {u, v} := hz ▸ mem_singleton_self z
      have heq : insert z {u, v} = T := by
        rw [← singleton_union, ← hz, sdiff_union_of_subset hBT]
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨hTX (mem_sdiff.mp hz').1, (mem_sdiff.mp hz').2⟩, heq.symm ▸ hr⟩, heq⟩
    exact (card_le_card hsub).trans (card_image_le.trans (edges {u, v} hBsub hB2))
  have hsum : ∑ v ∈ X.erase u, f v = 72 := by
    have htot : ∑ v ∈ X, f v = 2 * F.card := by
      change ∑ v ∈ X, (F.filter fun T => v ∈ T ∧ v ≠ u).card = _
      rw [OMA.DenseMany.exchange X F (fun v T => v ∈ T ∧ v ≠ u)]
      have each : ∀ T ∈ F, (X.filter fun v => v ∈ T ∧ v ≠ u).card = 2 := by
        intro T hT
        obtain ⟨h3u, -⟩ := mem_filter.mp hT
        obtain ⟨hT3, huT⟩ := mem_filter.mp h3u
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have heq : X.filter (fun v => v ∈ T ∧ v ≠ u) = T.erase u := by
          ext v; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hTX h.2, h.2, h.1⟩⟩
        rw [heq, card_erase_of_mem huT, hTc]
      rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]
    have hsplit := add_sum_erase X f hu
    have hself : f u = 0 := by simp [f]
    rw [hself, zero_add] at hsplit
    have hFc : F.card = 36 := hk
    omega
  intro v hv
  by_contra hne
  have hlt : f v ≤ 1 := by
    have hne' : f v ≠ 2 := hne
    have := hle v hv
    omega
  have hrest : ∑ w ∈ (X.erase u).erase v, f w ≤ 35 * 2 := by
    calc ∑ w ∈ (X.erase u).erase v, f w ≤ ∑ _w ∈ (X.erase u).erase v, 2 :=
          sum_le_sum fun w hw => hle w (mem_of_mem_erase hw)
      _ = 35 * 2 := by
          rw [sum_const, card_erase_of_mem hv, card_erase_of_mem hu, hX, smul_eq_mul]
  have hsplit := add_sum_erase (X.erase u) f hv
  omega

/-- If two hubs `a ≠ b` in a general-position set `X` share a 2-path `x₀ - x₁ - x₂` (`x₀ ≠ x₂`)
in their radius-`r` link graphs, then `x₀ + x₂ = a + b` (i.e. `x₂` is the reflection of `x₀`
across the midpoint `(a + b) / 2`). -/
theorem shared_two_path_symm {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b x₀ x₁ x₂ : ℝ²} {r : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (h0 : x₀ ∈ X) (h1 : x₁ ∈ X) (h2 : x₂ ∈ X)
    (hab : a ≠ b) (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h02 : x₀ ≠ x₂)
    (ha0 : a ≠ x₀) (ha1 : a ≠ x₁) (ha2 : a ≠ x₂)
    (hb0 : b ≠ x₀) (hb1 : b ≠ x₁) (hb2 : b ≠ x₂)
    (ca01 : OnCircleOfRadius {a, x₀, x₁} r)
    (ca12 : OnCircleOfRadius {a, x₁, x₂} r)
    (cb01 : OnCircleOfRadius {b, x₀, x₁} r)
    (cb12 : OnCircleOfRadius {b, x₁, x₂} r) :
    x₀ + x₂ = a + b := by
  obtain ⟨Oa1, hOa1⟩ := ca01
  obtain ⟨Oa2, hOa2⟩ := ca12
  obtain ⟨Ob1, hOb1⟩ := cb01
  obtain ⟨Ob2, hOb2⟩ := cb12
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have nOa : Oa1 ≠ Oa2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.centres_ne
      (r := r) hNF ha h0 h1 h2 (card4 _ _ _ _ ha0 ha1 ha2 h01 h02 h12)
      (fun p hp => hOa1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
      (fun p hp => hOa2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have nOb : Ob1 ≠ Ob2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.centres_ne
      (r := r) hNF hb h0 h1 h2 (card4 _ _ _ _ hb0 hb1 hb2 h01 h02 h12)
      (fun p hp => hOb1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
      (fun p hp => hOb2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n1 : Oa1 ≠ Ob1 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.centres_ne
      (r := r) hNF h0 ha h1 hb (card4 _ _ _ _ ha0.symm h01 hb0.symm ha1 hab hb1.symm)
      (fun p hp => hOa1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
      (fun p hp => hOb1 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n2 : Oa2 ≠ Ob2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.centres_ne
      (r := r) hNF h1 ha h2 hb (card4 _ _ _ _ ha1.symm h12 hb1.symm ha2 hab hb2.symm)
      (fun p hp => hOa2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
      (fun p hp => hOb2 p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have ea : a + x₁ = Oa1 + Oa2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.chord_sum
      ha1 nOa (hOa1 a (by simp)) (hOa2 a (by simp)) (hOa1 x₁ (by simp)) (hOa2 x₁ (by simp))
  have eb : b + x₁ = Ob1 + Ob2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.chord_sum
      hb1 nOb (hOb1 b (by simp)) (hOb2 b (by simp)) (hOb1 x₁ (by simp)) (hOb2 x₁ (by simp))
  have e1 : x₀ + x₁ = Oa1 + Ob1 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.chord_sum
      h01 n1 (hOa1 x₀ (by simp)) (hOb1 x₀ (by simp)) (hOa1 x₁ (by simp)) (hOb1 x₁ (by simp))
  have e2 : x₁ + x₂ = Oa2 + Ob2 :=
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.DiskIncidences.chord_sum
      h12 n2 (hOa2 x₁ (by simp)) (hOb2 x₁ (by simp)) (hOa2 x₂ (by simp)) (hOb2 x₂ (by simp))
  have hsum : (x₀ + x₂) + (x₁ + x₁) = (a + b) + (x₁ + x₁) := by
    calc (x₀ + x₂) + (x₁ + x₁) = (x₀ + x₁) + (x₁ + x₂) := by abel
      _ = (Oa1 + Ob1) + (Oa2 + Ob2) := by rw [e1, e2]
      _ = (Oa1 + Oa2) + (Ob1 + Ob2) := by abel
      _ = (a + x₁) + (b + x₁) := by rw [← ea, ← eb]
      _ = (a + b) + (x₁ + x₁) := by abel
  exact add_right_cancel hsum

end OMA.Erdos827TwoHub

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2_H2_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Non-extremal pair-deficit case: `D ≤ 1999` and `25 ≤ max (k a) (k b)`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  ∀ r : ℝ,
  let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let F := fun x => ((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r
  let k := fun x => (F x).card
  let L := fun t : ℕ => Nat.dist t (12 * ((t + 6) / 12))
  let C := fun a b => (X.filter fun x =>
    0 < ((F a).filter fun T => x ∈ T ∧ x ≠ a).card ∧
    0 < ((F b).filter fun T => x ∈ T ∧ x ≠ b).card).card
  (4196711 + 249 * D) * (∑ x ∈ X, k x) <
    23310 * (∑ x ∈ X, (13 * (k x * k x) + 10 * L (k x))) →
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 13 ≤ k a → 13 ≤ k b →
  12 ≤ C a b → (∀ z ∈ X, 13 ≤ k z → z = a ∨ z = b) →
  D ≤ 1999 → 25 ≤ max (k a) (k b) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Extremal 36-36 case: `2000 ≤ D ≤ 2065`, `k a = k b = 36`, `C a b = 35`, and both hubs have
full codegree 2 with every other vertex of `X`. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
      (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
    Z.card ≤ 12) →
  ∀ r : ℝ,
  let D := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  let F := fun x => ((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r
  let k := fun x => (F x).card
  let L := fun t : ℕ => Nat.dist t (12 * ((t + 6) / 12))
  let C := fun a b => (X.filter fun x =>
    0 < ((F a).filter fun T => x ∈ T ∧ x ≠ a).card ∧
    0 < ((F b).filter fun T => x ∈ T ∧ x ≠ b).card).card
  (4196711 + 249 * D) * (∑ x ∈ X, k x) <
    23310 * (∑ x ∈ X, (13 * (k x * k x) + 10 * L (k x))) →
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
  2000 ≤ D → D ≤ 2065 → k a = 36 → k b = 36 → C a b = 35 →
  (∀ x ∈ X.erase a, ((F a).filter fun T => x ∈ T ∧ x ≠ a).card = 2) →
  (∀ x ∈ X.erase b, ((F b).filter fun T => x ∈ T ∧ x ≠ b).card = 2) →
  (∀ z ∈ X, 13 ≤ k z → z = a ∨ z = b) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 →
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2.H2 := by
  intro hlow hhigh X size gp poor r D F k L C gain a ha b hb hab da db hC uniq
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have edges : ∀ B ⊆ X, B.card = 2 →
      ((X \ B).filter fun z => OnCircleOfRadius (insert z B) r).card ≤ 2 := by
    intro B hBX hB2
    have hcongr : (X \ B).filter (fun z => OnCircleOfRadius (insert z B) r) =
        (X \ B).filter (fun z => c (insert z B) = r) := by
      apply filter_congr
      intro z hz
      obtain ⟨hzX, hzB⟩ := mem_sdiff.mp hz
      exact (track (insert z B) (insert_subset hzX hBX) (by rw [card_insert_of_notMem hzB, hB2]) r).symm
    rw [hcongr]
    exact cap B hBX hB2 r
  have k_cap : ∀ x ∈ X, (((X.powersetCard 3).filter (x ∈ ·)).filter fun T => OnCircleOfRadius T r).card ≤ 36 := by
    intro x hx
    have hsub : ((X.powersetCard 3).filter (x ∈ ·)).filter (fun T => OnCircleOfRadius T r) =
        ((X.powersetCard 3).filter ({x} ⊆ ·)).filter (fun T => c T = r) := by
      ext T
      simp only [mem_filter, singleton_subset_iff]
      constructor
      · rintro ⟨⟨hT3, hxT⟩, hr⟩
        exact ⟨⟨hT3, hxT⟩, (track T (mem_powersetCard.mp hT3).1 (mem_powersetCard.mp hT3).2 r).mpr hr⟩
      · rintro ⟨⟨hT3, hxT⟩, hcr⟩
        exact ⟨⟨hT3, hxT⟩, (track T (mem_powersetCard.mp hT3).1 (mem_powersetCard.mp hT3).2 r).mp hcr⟩
    rw [hsub]
    exact OMA.DenseMany.vertex_fiber X c x r 36 (OMA.DenseMany.fan_le X c size cap hx r)
  obtain ⟨hD2065, hmax25, h36⟩ := OMA.Erdos827TwoHub.H2_bounds_core size edges a b ha hb hab k_cap da db uniq gain
  by_cases hD : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 1999
  · exact hlow X size gp poor r gain a ha b hb hab da db hC uniq hD hmax25
  · have hD2000 : 2000 ≤ ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
          ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by omega
    obtain ⟨hka, hkb⟩ := h36 hD2000
    have hdega := OMA.Erdos827TwoHub.full_degree_of_36 size ha edges hka
    have hdegb := OMA.Erdos827TwoHub.full_degree_of_36 size hb edges hkb
    have hC35 : (X.filter fun x =>
        0 < ((((X.powersetCard 3).filter (a ∈ ·)).filter fun T => OnCircleOfRadius T r).filter
          fun T => x ∈ T ∧ x ≠ a).card ∧
        0 < ((((X.powersetCard 3).filter (b ∈ ·)).filter fun T => OnCircleOfRadius T r).filter
          fun T => x ∈ T ∧ x ≠ b).card).card = 35 := by
      have heq : X.filter (fun x =>
          0 < ((((X.powersetCard 3).filter (a ∈ ·)).filter fun T => OnCircleOfRadius T r).filter
            fun T => x ∈ T ∧ x ≠ a).card ∧
          0 < ((((X.powersetCard 3).filter (b ∈ ·)).filter fun T => OnCircleOfRadius T r).filter
            fun T => x ∈ T ∧ x ≠ b).card) = (X.erase a).erase b := by
        ext x
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hxX, hpa, hpb⟩
          refine ⟨?_, ?_, hxX⟩
          · rintro rfl
            simp at hpb
          · rintro rfl
            simp at hpa
        · rintro ⟨hxb, hxa, hxX⟩
          exact ⟨hxX, by rw [hdega x (mem_erase.mpr ⟨hxa, hxX⟩)]; decide,
            by rw [hdegb x (mem_erase.mpr ⟨hxb, hxX⟩)]; decide⟩
      rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, size]
    exact hhigh X size gp poor r gain a ha b hb hab hD2000 hD2065 hka hkb hC35 hdega hdegb uniq

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2_H2_R1
