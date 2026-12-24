import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1
import Mathlib

-- Proof of step mo-514705.R1.H2.R2.H2.R1.H1 (codimension exactly five)
-- Credit: @bigdegenenergy

/-!
# Codimension five of the weighted union-closed inequality

Let `n = m + 5` and let `D` be the family of complements of the members of `F`. It is closed under
intersection and contains the empty set. An `m`-subset `B` sees only the members of `D` inside the
five points outside `B`. Assume that no point works.

* `Level.level`: the least member `V k` of `D` through each point `k` has at most two points, or it
  has three points and is an atom.
* `without`: assume that there is no pendant pair, that is, no pair `{j, k}` in `D` with `{j}` in `D`
  and `{k}` not in `D`. Then each point is in one atom. Take one point from each atom. The sum of the
  excesses over these points is nonnegative on each set of five points.
* `withPendant`: with a pendant pair `{j, k}`, the point `k` is a pendant of the root `j`.
  For three roots, or two roots with (2, 2) or (3, 1) pendants, a pendant `p` gets the weight `x p`.
  This uses the product form of the weights and gives a claim about sets of four points.
  For two roots with (1, 1) or (2, 1) pendants, and for one root, constant weights by type work on
  each set of five points.

The local claims are finite. The kernel checks them by a sound search over bit masks.
The same method is used for the sibling steps below mo-514705.R1.H2.R1.H2.R1.H2.R1.H1.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H2_R1_H1

open Finset

namespace Level

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

/-- In an intersection-closed family let `V` be the least member through `k`. Assume that each
point is in a member with at most `|V|` points. Inside a set `Q` with at most `|V| + 1` points,
at least half of the members avoid `k`. The same holds for `|V| + 2` points if `V` contains a
smaller nonempty member. -/
private theorem local_level {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (Q V : Finset α) (k : α) (hkV : k ∈ V)
    (hmin : ∀ T ∈ D, k ∈ T → V ⊆ T) (hc : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ V.card)
    (hQ : Q.card ≤ V.card + 2)
    (hE : Q.card = V.card + 2 → ∃ E ∈ D, E ⊆ V ∧ k ∉ E ∧ E.Nonempty) :
    (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  classical
  have side (T : Finset α) (hT : T ∈ D) (hkT : k ∈ T) (hne : T ≠ V) :
      ∃ S ∈ D, S ⊆ T ∧ k ∉ S ∧ ¬ S ⊆ V := by
    obtain ⟨a, haT, haV⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmin T hT hkT, hne.symm⟩)
    obtain ⟨W, hW, haW, hWc⟩ := hc a
    refine ⟨W ∩ T, hD W hW T hT, inter_subset_right, fun hk => ?_, fun h =>
      haV (h (mem_inter.mpr ⟨haW, haT⟩))⟩
    have := eq_of_subset_of_card_le (hmin W hW (mem_inter.mp hk).1) hWc
    exact haV (this ▸ haW)
  have pick (T : Finset α) : ∃ S : Finset α, T ∈ D → T ⊆ Q → k ∈ T →
      (S ∈ D ∧ S ⊆ T ∧ k ∉ S) ∧ (T = V → S = ∅) ∧ (T.card = V.card + 1 → ¬ S ⊆ V) ∧
        (T.card = V.card + 2 → S ⊆ V ∧ S.Nonempty) := by
    by_cases h : T ∈ D ∧ T ⊆ Q ∧ k ∈ T
    · obtain ⟨hT, hTQ, hkT⟩ := h
      by_cases e : T = V
      · subst e
        exact ⟨∅, fun _ _ _ => ⟨⟨h0, empty_subset _, notMem_empty k⟩, fun _ => rfl,
          fun h => by omega, fun h => by omega⟩⟩
      by_cases e2 : T.card = V.card + 2
      · obtain ⟨E, h1, h2, h3, h4⟩ := hE (le_antisymm hQ (e2 ▸ card_le_card hTQ))
        exact ⟨E, fun _ _ _ => ⟨⟨h1, h2.trans (hmin T hT hkT), h3⟩, fun h => absurd h e,
          fun h => by omega, fun _ => ⟨h2, h4⟩⟩⟩
      · obtain ⟨S, h1, h2, h3, h4⟩ := side T hT hkT e
        exact ⟨S, fun _ _ _ => ⟨⟨h1, h2, h3⟩, fun h => absurd h e, fun _ => h4,
          fun h => absurd h e2⟩⟩
    · exact ⟨∅, fun a b d => absurd ⟨a, b, d⟩ h⟩
  choose g hg using pick
  have cases (T : Finset α) (hT : T ∈ D) (hTQ : T ⊆ Q) (hkT : k ∈ T) :
      T = V ∨ T.card = V.card + 1 ∨ T.card = V.card + 2 := by
    by_cases e : T = V
    · exact Or.inl e
    · have h1 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmin T hT hkT, Ne.symm e⟩)
      have h2 := card_le_card hTQ
      omega
  refine card_le_card_of_injOn g ?_ ?_
  · intro T hT
    obtain ⟨a, b, d⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := hg T a b d
    exact mem_coe.mpr (mem_filter.mpr ⟨h1, h2.trans b, h3⟩)
  · intro T hT T' hT' e
    obtain ⟨a, b, d⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨a', b', d'⟩ := mem_filter.mp (mem_coe.mp hT')
    obtain ⟨⟨h1, h2, h3⟩, hV, hone, htwo⟩ := hg T a b d
    obtain ⟨⟨h1', h2', h3'⟩, hV', hone', htwo'⟩ := hg T' a' b' d'
    rw [← e] at h1' h2' h3' hV' hone' htwo'
    rcases cases T a b d with c | c | c <;> rcases cases T' a' b' d' with c' | c' | c'
    · exact c.trans c'.symm
    · exact absurd (hV c ▸ empty_subset V) (hone' c')
    · exact absurd (hV c) (htwo' c').2.ne_empty
    · exact absurd (hV' c' ▸ empty_subset V) (hone c)
    · have hsub : V ⊆ T ∩ T' := subset_inter (hmin T a d) (hmin T' a' d')
      have hne : V ≠ T ∩ T' := fun h => hone c (h ▸ subset_inter h2 h2')
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have e1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact e1.symm.trans e2
    · exact absurd (htwo' c').1 (hone c)
    · exact absurd (hV' c') (htwo c).2.ne_empty
    · exact absurd (htwo c).1 (hone' c')
    · have hle := card_le_card b
      have hle' := card_le_card b'
      exact (eq_of_subset_of_card_le b (by omega)).trans
        (eq_of_subset_of_card_le b' (by omega)).symm

/-- If no point works, each point is missed by a member with at least `m + 3` points, or by a
maximal proper member with `m + 2` points. -/
private theorem level {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmiss : ∀ k : Fin n, ∃ A ∈ F, k ∉ A)
    (hbad : ∀ k : Fin n, ¬ (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) (k : Fin n) :
    ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ) := by
  classical
  have top (k : Fin n) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA⟩ := hmiss k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card
      ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  choose V hVF hkV hVmax using top
  have hcc (A : Finset (Fin n)) : Aᶜ.card + A.card = n := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ A
    rw [Fintype.card_fin] at this
    omega
  -- A point with a smallest greatest avoiding member works in the low cases.
  have key (j : Fin n) (hj : ∀ p, (V j).card ≤ (V p).card) (hle : (V j).card ≤ m + 2)
      (hE : (V j).card = m + 2 → ∃ B ∈ F, V j ⊂ B ∧ B ≠ univ) : False := by
    apply hbad j
    rw [sum_out, sum_in]
    refine sum_le_sum fun B hB => ?_
    split_ifs with hjB
    · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hc B)
      have hBc := hcc B
      rw [(mem_powersetCard.mp hB).2] at hBc
      have hVc := hcc (V j)
      refine local_level (F.image compl) (mem_image.mpr ⟨univ, hU, compl_univ⟩) ?_ Bᶜ (V j)ᶜ j
        (mem_compl.mpr (hkV j)) ?_ ?_ (by omega) ?_
      · intro S hS T hT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
        exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
      · intro T hT hjT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
        exact compl_subset_compl.mpr (hVmax j A hA (mem_compl.mp hjT))
      · intro p
        refine ⟨(V p)ᶜ, mem_image_of_mem _ (hVF p), mem_compl.mpr (hkV p), ?_⟩
        have := hcc (V p)
        have := hj p
        omega
      · intro hq
        obtain ⟨C, hC, hlt, hne⟩ := hE (by omega)
        refine ⟨Cᶜ, mem_image_of_mem _ hC, compl_subset_compl.mpr hlt.1, ?_, ?_⟩
        · intro h
          exact hlt.2 (hVmax j C hC (mem_compl.mp h))
        · rw [nonempty_iff_ne_empty]
          exact fun h => hne (compl_eq_empty_iff C |>.mp h)
    · exact le_rfl
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun p => (V p).card) ⟨k, mem_univ k⟩
  have hlow : m + 2 ≤ (V j).card := by
    by_contra h
    exact key j (fun p => hj p (mem_univ p)) (by omega) (fun h => by omega)
  have hk := hlow.trans (hj k (mem_univ k))
  refine ⟨V k, hVF k, hkV k, ?_⟩
  by_cases h3 : m + 3 ≤ (V k).card
  · exact Or.inl h3
  refine Or.inr ⟨by omega, fun B hB hlt => ?_⟩
  by_contra hne
  exact key k (fun p => by have := hj p (mem_univ p); omega) (by omega)
    fun _ => ⟨B, hB, hlt, hne⟩

end Level

namespace NoPendant

/-- Three-point sets, two-point sets and four-point sets in a closed family on five points. -/
private theorem check_one : ∀ b15 b23 b27 b29 b30 : Bool, ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool,
    ((b15 && b23 && !b7) || (b15 && b27 && !b11) || (b15 && b29 && !b13) || (b15 && b30 && !b14) || (b23 && b27 && !b19) || (b23 && b29 && !b21) || (b23 && b30 && !b22) || (b27 && b29 && !b25) || (b27 && b30 && !b26) || (b29 && b30 && !b28) ||
      Nat.ble (b7.toNat + b11.toNat + b13.toNat + b14.toNat + b19.toNat + b21.toNat + b22.toNat + b25.toNat + b26.toNat + b28.toNat + 3 * (b15.toNat + b23.toNat + b27.toNat + b29.toNat + b30.toNat))
        (15 + (((b7 && b11) || (b7 && b19) || (b7 && b27) || (b11 && b19) || (b11 && b23) || (b19 && b15)).toNat + ((b7 && b13) || (b7 && b21) || (b7 && b29) || (b13 && b21) || (b13 && b23) || (b21 && b15)).toNat + ((b7 && b14) || (b7 && b22) || (b7 && b30) || (b14 && b22) || (b14 && b23) || (b22 && b15)).toNat + ((b11 && b13) || (b11 && b25) || (b11 && b29) || (b13 && b25) || (b13 && b27) || (b25 && b15)).toNat + ((b11 && b14) || (b11 && b26) || (b11 && b30) || (b14 && b26) || (b14 && b27) || (b26 && b15)).toNat + ((b13 && b14) || (b13 && b28) || (b13 && b30) || (b14 && b28) || (b14 && b29) || (b28 && b15)).toNat + ((b19 && b21) || (b19 && b25) || (b19 && b29) || (b21 && b25) || (b21 && b27) || (b25 && b23)).toNat + ((b19 && b22) || (b19 && b26) || (b19 && b30) || (b22 && b26) || (b22 && b27) || (b26 && b23)).toNat + ((b21 && b22) || (b21 && b28) || (b21 && b30) || (b22 && b28) || (b22 && b29) || (b28 && b23)).toNat + ((b25 && b26) || (b25 && b28) || (b25 && b30) || (b26 && b28) || (b26 && b29) || (b28 && b27)).toNat))) = true := by
  decide +kernel

private theorem check_two : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool,
    Nat.ble (b7.toNat + b11.toNat + b13.toNat + b14.toNat + b19.toNat + b21.toNat + b22.toNat + b25.toNat + b26.toNat + b28.toNat)
        (5 + (((b7 && b11) || (b7 && b19) || (b11 && b19)).toNat + ((b7 && b13) || (b7 && b21) || (b13 && b21)).toNat + ((b7 && b14) || (b7 && b22) || (b14 && b22)).toNat + ((b11 && b13) || (b11 && b25) || (b13 && b25)).toNat + ((b11 && b14) || (b11 && b26) || (b14 && b26)).toNat + ((b13 && b14) || (b13 && b28) || (b14 && b28)).toNat + ((b19 && b21) || (b19 && b25) || (b21 && b25)).toNat + ((b19 && b22) || (b19 && b26) || (b22 && b26)).toNat + ((b21 && b22) || (b21 && b28) || (b22 && b28)).toNat + ((b25 && b26) || (b25 && b28) || (b26 && b28)).toNat) +
          3 * (((b7 && b25) || (b11 && b21) || (b13 && b19)).toNat + ((b7 && b26) || (b11 && b22) || (b14 && b19)).toNat + ((b7 && b28) || (b13 && b22) || (b14 && b21)).toNat + ((b11 && b28) || (b13 && b26) || (b14 && b25)).toNat + ((b19 && b28) || (b21 && b26) || (b22 && b25)).toNat)) = true := by
  decide +kernel

private theorem toNat_le {x y : Bool} (h : x = true → y = true) : x.toNat ≤ y.toNat := by
  cases x <;> cases y <;> simp_all

private theorem guard_aux {x y z : Bool} (h : x = true → y = true → z = true) :
    (x && y && !z) = false := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- The five-point inequality in coded form. -/
private theorem coded (b : ℕ → Bool) (h0 : b 0 = true)
    (hcl : ∀ s t, s < 32 → t < 32 → b s = true → b t = true → b (s &&& t) = true)
    (h : (b 1 = true ∧ b 2 = true ∧ b 4 = true ∧ b 8 = true ∧ b 16 = true) ∨
      (b 15 = false ∧ b 23 = false ∧ b 27 = false ∧ b 29 = false ∧ b 30 = false ∧ b 31 = false)) :
    2 * (0 + (b 0).toNat * 0 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 2 + (b 4).toNat * 1 + (b 5).toNat * 2 + (b 6).toNat * 2 + (b 7).toNat * 3 + (b 8).toNat * 1 + (b 9).toNat * 2 + (b 10).toNat * 2 + (b 11).toNat * 3 + (b 12).toNat * 2 + (b 13).toNat * 3 + (b 14).toNat * 3 + (b 15).toNat * 4 + (b 16).toNat * 1 + (b 17).toNat * 2 + (b 18).toNat * 2 + (b 19).toNat * 3 + (b 20).toNat * 2 + (b 21).toNat * 3 + (b 22).toNat * 3 + (b 23).toNat * 4 + (b 24).toNat * 2 + (b 25).toNat * 3 + (b 26).toNat * 3 + (b 27).toNat * 4 + (b 28).toNat * 3 + (b 29).toNat * 4 + (b 30).toNat * 4 + (b 31).toNat * 5) ≤ 5 * (0 + (b 0).toNat * 1 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 1 + (b 4).toNat * 1 + (b 5).toNat * 1 + (b 6).toNat * 1 + (b 7).toNat * 1 + (b 8).toNat * 1 + (b 9).toNat * 1 + (b 10).toNat * 1 + (b 11).toNat * 1 + (b 12).toNat * 1 + (b 13).toNat * 1 + (b 14).toNat * 1 + (b 15).toNat * 1 + (b 16).toNat * 1 + (b 17).toNat * 1 + (b 18).toNat * 1 + (b 19).toNat * 1 + (b 20).toNat * 1 + (b 21).toNat * 1 + (b 22).toNat * 1 + (b 23).toNat * 1 + (b 24).toNat * 1 + (b 25).toNat * 1 + (b 26).toNat * 1 + (b 27).toNat * 1 + (b 28).toNat * 1 + (b 29).toNat * 1 + (b 30).toNat * 1 + (b 31).toNat * 1) := by
  have e0 : (b 0).toNat = 1 := by rw [h0]; rfl
  have e31 := Bool.toNat_le (b 31)
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · have c := check_one (b 15) (b 23) (b 27) (b 29) (b 30) (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28)
    have hg : ((b 15 && b 23 && !b 7) || (b 15 && b 27 && !b 11) || (b 15 && b 29 && !b 13) || (b 15 && b 30 && !b 14) || (b 23 && b 27 && !b 19) || (b 23 && b 29 && !b 21) || (b 23 && b 30 && !b 22) || (b 27 && b 29 && !b 25) || (b 27 && b 30 && !b 26) || (b 29 && b 30 && !b 28)) = false := by
      simp only [Bool.or_eq_false_iff]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨guard_aux (hcl 15 23 (by decide) (by decide)), guard_aux (hcl 15 27 (by decide) (by decide))⟩, guard_aux (hcl 15 29 (by decide) (by decide))⟩, guard_aux (hcl 15 30 (by decide) (by decide))⟩, guard_aux (hcl 23 27 (by decide) (by decide))⟩, guard_aux (hcl 23 29 (by decide) (by decide))⟩, guard_aux (hcl 23 30 (by decide) (by decide))⟩, guard_aux (hcl 27 29 (by decide) (by decide))⟩, guard_aux (hcl 27 30 (by decide) (by decide))⟩, guard_aux (hcl 29 30 (by decide) (by decide))⟩
    rw [hg, Bool.false_or] at c
    have c := Nat.le_of_ble_eq_true c
    have f3 : ((b 7 && b 11) || (b 7 && b 19) || (b 7 && b 27) || (b 11 && b 19) || (b 11 && b 23) || (b 19 && b 15)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 11 (by decide) (by decide) h.1 h.2
      · exact hcl 7 19 (by decide) (by decide) h.1 h.2
      · exact hcl 7 27 (by decide) (by decide) h.1 h.2
      · exact hcl 11 19 (by decide) (by decide) h.1 h.2
      · exact hcl 11 23 (by decide) (by decide) h.1 h.2
      · exact hcl 19 15 (by decide) (by decide) h.1 h.2)
    have f5 : ((b 7 && b 13) || (b 7 && b 21) || (b 7 && b 29) || (b 13 && b 21) || (b 13 && b 23) || (b 21 && b 15)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 13 (by decide) (by decide) h.1 h.2
      · exact hcl 7 21 (by decide) (by decide) h.1 h.2
      · exact hcl 7 29 (by decide) (by decide) h.1 h.2
      · exact hcl 13 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 23 (by decide) (by decide) h.1 h.2
      · exact hcl 21 15 (by decide) (by decide) h.1 h.2)
    have f6 : ((b 7 && b 14) || (b 7 && b 22) || (b 7 && b 30) || (b 14 && b 22) || (b 14 && b 23) || (b 22 && b 15)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 14 (by decide) (by decide) h.1 h.2
      · exact hcl 7 22 (by decide) (by decide) h.1 h.2
      · exact hcl 7 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 23 (by decide) (by decide) h.1 h.2
      · exact hcl 22 15 (by decide) (by decide) h.1 h.2)
    have f9 : ((b 11 && b 13) || (b 11 && b 25) || (b 11 && b 29) || (b 13 && b 25) || (b 13 && b 27) || (b 25 && b 15)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 11 13 (by decide) (by decide) h.1 h.2
      · exact hcl 11 25 (by decide) (by decide) h.1 h.2
      · exact hcl 11 29 (by decide) (by decide) h.1 h.2
      · exact hcl 13 25 (by decide) (by decide) h.1 h.2
      · exact hcl 13 27 (by decide) (by decide) h.1 h.2
      · exact hcl 25 15 (by decide) (by decide) h.1 h.2)
    have f10 : ((b 11 && b 14) || (b 11 && b 26) || (b 11 && b 30) || (b 14 && b 26) || (b 14 && b 27) || (b 26 && b 15)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 11 14 (by decide) (by decide) h.1 h.2
      · exact hcl 11 26 (by decide) (by decide) h.1 h.2
      · exact hcl 11 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 27 (by decide) (by decide) h.1 h.2
      · exact hcl 26 15 (by decide) (by decide) h.1 h.2)
    have f12 : ((b 13 && b 14) || (b 13 && b 28) || (b 13 && b 30) || (b 14 && b 28) || (b 14 && b 29) || (b 28 && b 15)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 13 14 (by decide) (by decide) h.1 h.2
      · exact hcl 13 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 28 (by decide) (by decide) h.1 h.2
      · exact hcl 14 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 15 (by decide) (by decide) h.1 h.2)
    have f17 : ((b 19 && b 21) || (b 19 && b 25) || (b 19 && b 29) || (b 21 && b 25) || (b 21 && b 27) || (b 25 && b 23)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 19 21 (by decide) (by decide) h.1 h.2
      · exact hcl 19 25 (by decide) (by decide) h.1 h.2
      · exact hcl 19 29 (by decide) (by decide) h.1 h.2
      · exact hcl 21 25 (by decide) (by decide) h.1 h.2
      · exact hcl 21 27 (by decide) (by decide) h.1 h.2
      · exact hcl 25 23 (by decide) (by decide) h.1 h.2)
    have f18 : ((b 19 && b 22) || (b 19 && b 26) || (b 19 && b 30) || (b 22 && b 26) || (b 22 && b 27) || (b 26 && b 23)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 19 22 (by decide) (by decide) h.1 h.2
      · exact hcl 19 26 (by decide) (by decide) h.1 h.2
      · exact hcl 19 30 (by decide) (by decide) h.1 h.2
      · exact hcl 22 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 27 (by decide) (by decide) h.1 h.2
      · exact hcl 26 23 (by decide) (by decide) h.1 h.2)
    have f20 : ((b 21 && b 22) || (b 21 && b 28) || (b 21 && b 30) || (b 22 && b 28) || (b 22 && b 29) || (b 28 && b 23)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 21 22 (by decide) (by decide) h.1 h.2
      · exact hcl 21 28 (by decide) (by decide) h.1 h.2
      · exact hcl 21 30 (by decide) (by decide) h.1 h.2
      · exact hcl 22 28 (by decide) (by decide) h.1 h.2
      · exact hcl 22 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 23 (by decide) (by decide) h.1 h.2)
    have f24 : ((b 25 && b 26) || (b 25 && b 28) || (b 25 && b 30) || (b 26 && b 28) || (b 26 && b 29) || (b 28 && b 27)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 25 26 (by decide) (by decide) h.1 h.2
      · exact hcl 25 28 (by decide) (by decide) h.1 h.2
      · exact hcl 25 30 (by decide) (by decide) h.1 h.2
      · exact hcl 26 28 (by decide) (by decide) h.1 h.2
      · exact hcl 26 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 27 (by decide) (by decide) h.1 h.2)
    have s1 : (b 1).toNat = 1 := by rw [h1]; rfl
    have s2 : (b 2).toNat = 1 := by rw [h2]; rfl
    have s4 : (b 4).toNat = 1 := by rw [h3]; rfl
    have s8 : (b 8).toNat = 1 := by rw [h4]; rfl
    have s16 : (b 16).toNat = 1 := by rw [h5]; rfl
    omega
  · have c := Nat.le_of_ble_eq_true (check_two (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28))
    have f3 : ((b 7 && b 11) || (b 7 && b 19) || (b 11 && b 19)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 11 (by decide) (by decide) h.1 h.2
      · exact hcl 7 19 (by decide) (by decide) h.1 h.2
      · exact hcl 11 19 (by decide) (by decide) h.1 h.2)
    have f5 : ((b 7 && b 13) || (b 7 && b 21) || (b 13 && b 21)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 13 (by decide) (by decide) h.1 h.2
      · exact hcl 7 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 21 (by decide) (by decide) h.1 h.2)
    have f6 : ((b 7 && b 14) || (b 7 && b 22) || (b 14 && b 22)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 14 (by decide) (by decide) h.1 h.2
      · exact hcl 7 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 22 (by decide) (by decide) h.1 h.2)
    have f9 : ((b 11 && b 13) || (b 11 && b 25) || (b 13 && b 25)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 13 (by decide) (by decide) h.1 h.2
      · exact hcl 11 25 (by decide) (by decide) h.1 h.2
      · exact hcl 13 25 (by decide) (by decide) h.1 h.2)
    have f10 : ((b 11 && b 14) || (b 11 && b 26) || (b 14 && b 26)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 14 (by decide) (by decide) h.1 h.2
      · exact hcl 11 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 26 (by decide) (by decide) h.1 h.2)
    have f12 : ((b 13 && b 14) || (b 13 && b 28) || (b 14 && b 28)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 13 14 (by decide) (by decide) h.1 h.2
      · exact hcl 13 28 (by decide) (by decide) h.1 h.2
      · exact hcl 14 28 (by decide) (by decide) h.1 h.2)
    have f17 : ((b 19 && b 21) || (b 19 && b 25) || (b 21 && b 25)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 21 (by decide) (by decide) h.1 h.2
      · exact hcl 19 25 (by decide) (by decide) h.1 h.2
      · exact hcl 21 25 (by decide) (by decide) h.1 h.2)
    have f18 : ((b 19 && b 22) || (b 19 && b 26) || (b 22 && b 26)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 22 (by decide) (by decide) h.1 h.2
      · exact hcl 19 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 26 (by decide) (by decide) h.1 h.2)
    have f20 : ((b 21 && b 22) || (b 21 && b 28) || (b 22 && b 28)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 21 22 (by decide) (by decide) h.1 h.2
      · exact hcl 21 28 (by decide) (by decide) h.1 h.2
      · exact hcl 22 28 (by decide) (by decide) h.1 h.2)
    have f24 : ((b 25 && b 26) || (b 25 && b 28) || (b 26 && b 28)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 25 26 (by decide) (by decide) h.1 h.2
      · exact hcl 25 28 (by decide) (by decide) h.1 h.2
      · exact hcl 26 28 (by decide) (by decide) h.1 h.2)
    have f1 : ((b 7 && b 25) || (b 11 && b 21) || (b 13 && b 19)).toNat ≤ (b 1).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 25 (by decide) (by decide) h.1 h.2
      · exact hcl 11 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 19 (by decide) (by decide) h.1 h.2)
    have f2 : ((b 7 && b 26) || (b 11 && b 22) || (b 14 && b 19)).toNat ≤ (b 2).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 26 (by decide) (by decide) h.1 h.2
      · exact hcl 11 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 19 (by decide) (by decide) h.1 h.2)
    have f4 : ((b 7 && b 28) || (b 13 && b 22) || (b 14 && b 21)).toNat ≤ (b 4).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 21 (by decide) (by decide) h.1 h.2)
    have f8 : ((b 11 && b 28) || (b 13 && b 26) || (b 14 && b 25)).toNat ≤ (b 8).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 25 (by decide) (by decide) h.1 h.2)
    have f16 : ((b 19 && b 28) || (b 21 && b 26) || (b 22 && b 25)).toNat ≤ (b 16).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 28 (by decide) (by decide) h.1 h.2
      · exact hcl 21 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 25 (by decide) (by decide) h.1 h.2)
    have s15 : (b 15).toNat = 0 := by rw [h1]; rfl
    have s23 : (b 23).toNat = 0 := by rw [h2]; rfl
    have s27 : (b 27).toNat = 0 := by rw [h3]; rfl
    have s29 : (b 29).toNat = 0 := by rw [h4]; rfl
    have s30 : (b 30).toNat = 0 := by rw [h5]; rfl
    have s31 : (b 31).toNat = 0 := by rw [h6]; rfl
    omega

private theorem expand (b : ℕ → Bool) (w : ℕ → ℕ) : ∑ s ∈ range 32, (b s).toNat * w s =
    0 + (b 0).toNat * w 0 + (b 1).toNat * w 1 + (b 2).toNat * w 2 + (b 3).toNat * w 3 + (b 4).toNat * w 4 + (b 5).toNat * w 5 + (b 6).toNat * w 6 + (b 7).toNat * w 7 + (b 8).toNat * w 8 + (b 9).toNat * w 9 + (b 10).toNat * w 10 + (b 11).toNat * w 11 + (b 12).toNat * w 12 + (b 13).toNat * w 13 + (b 14).toNat * w 14 + (b 15).toNat * w 15 + (b 16).toNat * w 16 + (b 17).toNat * w 17 + (b 18).toNat * w 18 + (b 19).toNat * w 19 + (b 20).toNat * w 20 + (b 21).toNat * w 21 + (b 22).toNat * w 22 + (b 23).toNat * w 23 + (b 24).toNat * w 24 + (b 25).toNat * w 25 + (b 26).toNat * w 26 + (b 27).toNat * w 27 + (b 28).toNat * w 28 + (b 29).toNat * w 29 + (b 30).toNat * w 30 + (b 31).toNat * w 31 := by
  simp only [sum_range_succ, sum_range_zero]


private def dec (s : ℕ) : Finset (Fin 5) := univ.filter fun i => s.testBit i = true
private theorem dec_and (s t : ℕ) : dec (s &&& t) = dec s ∩ dec t := by
  ext i; simp [dec, Nat.testBit_and]
private theorem dec_inj : ∀ s ∈ range 32, ∀ t ∈ range 32, dec s = dec t → s = t := by decide +kernel
private theorem dec_surj : ∀ T : Finset (Fin 5), ∃ s < 32, dec s = T := by decide +kernel

/-- Mean size at most half of the ground set, for five points. -/
private theorem five_fin (G : Finset (Finset (Fin 5))) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G) (h : (∀ i, {i} ∈ G) ∨ ∀ T ∈ G, T.card ≤ 3) :
    2 * ∑ T ∈ G, T.card ≤ 5 * G.card := by
  classical
  let b : ℕ → Bool := fun s => decide (dec s ∈ G)
  have hb (s : ℕ) : b s = true ↔ dec s ∈ G := by simp [b]
  have key (g : Finset (Fin 5) → ℕ) : ∑ T ∈ G, g T = ∑ s ∈ range 32, (b s).toNat * g (dec s) := by
    have e : G = ((range 32).filter (fun s => b s = true)).image dec := by
      ext T
      simp only [mem_image, mem_filter, mem_range, hb]
      constructor
      · intro hT
        obtain ⟨s, hs, rfl⟩ := dec_surj T
        exact ⟨s, ⟨hs, hT⟩, rfl⟩
      · rintro ⟨s, ⟨_, hT⟩, rfl⟩
        exact hT
    conv_lhs => rw [e]
    rw [sum_image (fun s hs t ht e => dec_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 e),
      sum_filter]
    refine sum_congr rfl fun s _ => ?_
    cases b s <;> simp
  have hc : ∀ s ∈ range 32, (dec s).card = (List.range 5).countP fun i => s.testBit i := by
    decide +kernel
  have k1 := key card
  have k2 := key fun _ => 1
  have k1' : ∑ s ∈ range 32, (b s).toNat * (dec s).card =
      ∑ s ∈ range 32, (b s).toNat * (List.range 5).countP fun i => s.testBit i :=
    sum_congr rfl fun s hs => by rw [hc s hs]
  rw [k1'] at k1
  rw [expand b (fun s => (List.range 5).countP fun i => s.testBit i)] at k1
  rw [expand b fun _ => 1] at k2
  rw [← card_eq_sum_ones] at k2
  rw [k1, k2]
  refine coded b ((hb 0).mpr (by simpa [dec] using h0)) (fun s t _ _ hs ht => (hb _).mpr ?_) ?_
  · rw [dec_and]
    exact hG _ ((hb s).mp hs) _ ((hb t).mp ht)
  · rcases h with h | h
    · refine Or.inl ⟨(hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_⟩
      · exact (by decide : dec 1 = {0}) ▸ h 0
      · exact (by decide : dec 2 = {1}) ▸ h 1
      · exact (by decide : dec 4 = {2}) ▸ h 2
      · exact (by decide : dec 8 = {3}) ▸ h 3
      · exact (by decide : dec 16 = {4}) ▸ h 4
    · have no (s : ℕ) (hs : 3 < (dec s).card) : b s = false := by
        rw [← Bool.not_eq_true, hb]
        exact fun hT => absurd (h _ hT) (not_le.mpr hs)
      exact Or.inr ⟨no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide),
        no _ (by decide), no _ (by decide)⟩

/-- An intersection-closed family on at most five points which contains the empty set has mean
size at most half of the number of points if it contains all singletons, or if there are five
points and no member has more than three. -/
private theorem five {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (hP : P.card ≤ 5) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : (∀ i ∈ P, {i} ∈ G) ∨ P.card = 5 ∧ ∀ T ∈ G, T.card ≤ 3) :
    2 * ∑ T ∈ G, T.card ≤ P.card * G.card := by
  classical
  by_cases h5 : P.card = 5
  · let e : Fin 5 ↪ α := (P.equivFinOfCardEq h5).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have he : univ.map e = P := by
      ext x
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((P.equivFinOfCardEq h5).symm i).2
      · intro hx
        exact ⟨P.equivFinOfCardEq h5 ⟨x, hx⟩, by simp [e]⟩
    let G' : Finset (Finset (Fin 5)) := univ.filter fun T => T.map e ∈ G
    have hG' : G'.map (mapEmbedding e).toEmbedding = G := by
      ext S
      constructor
      · intro hS
        obtain ⟨T, hT, rfl⟩ := mem_map.mp hS
        exact (mem_filter.mp hT).2
      · intro hS
        obtain ⟨T, _, rfl⟩ := subset_map_iff.mp (he.symm ▸ hs S hS)
        exact mem_map.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩
    have r := five_fin G' (by simpa [G'] using h0) (by
      intro S hS T hT
      simp only [G', mem_filter, mem_univ, true_and] at hS hT ⊢
      rw [map_inter]
      exact hG _ hS _ hT) (by
      rcases h with h | h
      · refine Or.inl fun i => ?_
        simp only [G', mem_filter, mem_univ, true_and, map_singleton]
        exact h _ (he ▸ mem_map_of_mem e (mem_univ i))
      · refine Or.inr fun T hT => ?_
        have := h.2 _ (mem_filter.mp hT).2
        rwa [card_map] at this)
    rw [h5, ← hG', sum_map, card_map]
    simpa using r
  · have h1 : ∀ i ∈ P, {i} ∈ G := h.resolve_right fun h => h5 h.1
    let H := G.filter fun T => P \ T ∈ G
    have hcard (T : Finset α) (hT : T ∈ G) : T.card + (P \ T).card = P.card := by
      rw [card_sdiff_of_subset (hs T hT)]
      have := card_le_card (hs T hT)
      omega
    have hinv : ∑ T ∈ H, T.card = ∑ T ∈ H, (P \ T).card := by
      refine sum_nbij' (P \ ·) (P \ ·) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨b, by rwa [Finset.sdiff_sdiff_eq_self (hs T a)]⟩
      · intro T hT
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨b, by rwa [Finset.sdiff_sdiff_eq_self (hs T a)]⟩
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)
      · intro T hT
        rw [Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)]
    have hout : ∑ T ∈ G.filter (fun T => ¬ P \ T ∈ G), T.card ≤
        ∑ T ∈ G.filter (fun T => ¬ P \ T ∈ G), (P \ T).card := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨a, b⟩ := mem_filter.mp hT
      have hc := hcard T a
      have : 2 ≤ (P \ T).card := by
        by_contra hlt
        rcases (by omega : (P \ T).card = 0 ∨ (P \ T).card = 1) with z | z
        · exact b (card_eq_zero.mp z ▸ h0)
        · obtain ⟨x, hx⟩ := card_eq_one.mp z
          have hxP : x ∈ P := (mem_sdiff.mp (hx ▸ mem_singleton_self x : x ∈ P \ T)).1
          exact b (hx ▸ h1 x hxP)
      omega
    have s1 := sum_filter_add_sum_filter_not G (fun T => P \ T ∈ G) card
    have s2 := sum_filter_add_sum_filter_not G (fun T => P \ T ∈ G) fun T => (P \ T).card
    have s3 : ∑ T ∈ G, (T.card + (P \ T).card) = P.card * G.card := by
      rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
    rw [sum_add_distrib] at s3
    change ∑ T ∈ G.filter (fun T => P \ T ∈ G), T.card =
      ∑ T ∈ G.filter (fun T => P \ T ∈ G), (P \ T).card at hinv
    omega

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

/-- Double counting of `five`. -/
private theorem five_points {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (hP : P.card ≤ 5) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : (∀ i ∈ P, {i} ∈ G) ∨ P.card = 5 ∧ ∀ T ∈ G, T.card ≤ 3) :
    ∑ k ∈ P, (G.filter (k ∈ ·)).card ≤ ∑ k ∈ P, (G.filter (k ∉ ·)).card := by
  classical
  have h1 := five P G hP hs h0 hG h
  have h2 : ∑ k ∈ P, (G.filter (k ∈ ·)).card = ∑ T ∈ G, T.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs T hT)]
  have h3 : ∑ k ∈ P, ((G.filter (k ∈ ·)).card + (G.filter (k ∉ ·)).card) = P.card * G.card := by
    rw [sum_congr rfl fun k _ => card_filter_add_card_filter_not (s := G) (k ∈ ·), sum_const,
      smul_eq_mul]
  rw [sum_add_distrib] at h3
  omega

/-- One point from each atom: the sum of the local excesses is nonnegative. -/
private theorem atoms {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : α → Finset α) (hVD : ∀ k, V k ∈ D)
    (hkV : ∀ k, k ∈ V k) (hmin : ∀ k, ∀ T ∈ D, k ∈ T → V k ⊆ T)
    (hsame : ∀ j k, j ∈ V k → V j = V k) (rep : α → α) (hrep : ∀ k, rep k ∈ V k)
    (hrepc : ∀ j k, V j = V k → rep j = rep k) (Q : Finset α) (hQ : Q.card ≤ 5) :
    ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤
      ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  classical
  let P := (Q.filter fun k => rep k = k).filter fun k => V k ⊆ Q
  have hPQ : P ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  let E := D.filter (· ⊆ Q)
  let G := E.image (· ∩ P)
  have inj : Set.InjOn (· ∩ P) (E : Set (Finset α)) := by
    have sub (S T : Finset α) (hS : S ∈ E) (hT : T ∈ E) (e : S ∩ P = T ∩ P) : S ⊆ T := by
      intro x hx
      obtain ⟨hSD, hSQ⟩ := mem_filter.mp hS
      have h1 := hmin x S hSD hx
      have h2 := hsame _ _ (hrep x)
      have h3 : rep x ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨hSQ (h1 (hrep x)), hrepc _ _ h2⟩,
        h2 ▸ h1.trans hSQ⟩
      have h4 : rep x ∈ T ∩ P := e ▸ mem_inter.mpr ⟨h1 (hrep x), h3⟩
      exact (h2 ▸ hmin _ T (mem_filter.mp hT).1 (mem_inter.mp h4).1) (hkV x)
    intro S hS T hT e
    exact (sub S T (mem_coe.mp hS) (mem_coe.mp hT) e).antisymm
      (sub T S (mem_coe.mp hT) (mem_coe.mp hS) e.symm)
  have cin (k : α) (hk : k ∈ P) :
      (G.filter (k ∈ ·)).card = (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card := by
    rw [filter_image, card_image_of_injOn (inj.mono fun _ h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).1), filter_filter]
    simp [hk]
  have cout (k : α) (hk : k ∈ P) :
      (G.filter (k ∉ ·)).card = (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
    rw [filter_image, card_image_of_injOn (inj.mono fun _ h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).1), filter_filter]
    simp [hk]
  have main := five_points P G ((card_le_card hPQ).trans hQ) (by
      intro T hT
      obtain ⟨S, _, rfl⟩ := mem_image.mp hT
      exact inter_subset_right)
    (mem_image.mpr ⟨∅, mem_filter.mpr ⟨h0, empty_subset _⟩, empty_inter _⟩) (by
      intro S hS T hT
      obtain ⟨S, hS', rfl⟩ := mem_image.mp hS
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hT
      obtain ⟨a, b⟩ := mem_filter.mp hS'
      refine mem_image.mpr ⟨S ∩ T, mem_filter.mpr ⟨hD S a T (mem_filter.mp hT').1,
        inter_subset_left.trans b⟩, ?_⟩
      ext x
      simp only [mem_inter]
      tauto) (Or.inl (by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      refine mem_image.mpr ⟨V k, mem_filter.mpr ⟨hVD k, hk2⟩, ?_⟩
      ext x
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hx, hxP⟩
        have h1 := hrepc _ _ (hsame _ _ hx)
        rwa [(mem_filter.mp (mem_filter.mp hxP).1).2, (mem_filter.mp hk1).2] at h1
      · rintro rfl
        exact ⟨hkV _, hk⟩))
  rw [sum_congr rfl cin, sum_congr rfl cout] at main
  calc ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card
      = ∑ k ∈ P, (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card := by
        symm
        refine sum_subset (filter_subset _ _) fun k hk hkP => ?_
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro T hT ⟨hTQ, hkT⟩
        exact hkP (mem_filter.mpr ⟨hk, (hmin k T hT hkT).trans hTQ⟩)
    _ ≤ _ := main
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Local averages over a set `R` of points give one good point. -/
private theorem average {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (R : Finset (Fin n)) (hR : R.Nonempty)
    (h : ∀ B : Finset (Fin n), B.card = m →
      ∑ k ∈ Bᶜ.filter (· ∈ R), ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card ≤
        ∑ k ∈ Bᶜ.filter (· ∈ R), ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  simp only [sum_out, sum_in]
  refine Exists.imp (fun _ h => h.2) (exists_le_of_sum_le hR ?_)
  rw [sum_comm, sum_comm (s := R)]
  refine sum_le_sum fun B hB => ?_
  have e : R.filter (· ∈ Bᶜ) = Bᶜ.filter (· ∈ R) := by
    ext x
    simp only [mem_filter]
    tauto
  rw [← sum_filter, ← sum_filter, ← sum_mul, ← sum_mul, e]
  refine mul_le_mul_of_nonneg_right ?_ (hc B)
  exact_mod_cast h B (mem_powersetCard.mp hB).2

end NoPendant

namespace Pendant

/-! ### Search over intersection-closed families of bit masks -/

private def bt (a i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight a i) 1) 1
private def mem (T : ℕ) : List ℕ → Bool
  | [] => false
  | S :: r => bif Nat.beq T S then true else mem T r
private def tot (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | T :: r => f T + tot f r
private def need (p q : ℕ → ℕ) (inn : List ℕ) : List ℕ → ℕ
  | [] => 0
  | T :: r => (bif mem T inn then 0 else q T - p T) + need p q inn r
private def add1 (l : List ℕ) (s : ℕ) : List ℕ := bif mem s l then l else s :: l
private def meets (T : ℕ) : List ℕ → List ℕ → List ℕ
  | [], l => l
  | S :: r, l => meets T r (add1 l (Nat.land T S))
private def ins (T : ℕ) (inn : List ℕ) : List ℕ := meets T inn (add1 inn T)
/-- `inn` lists members, `rem` lists the undecided sets of negative weight. -/
private def go (p q : ℕ → ℕ) (B : List ℕ) : List ℕ → List ℕ → Bool
  | [], inn => B.any (fun b => mem b inn) || Nat.ble (tot q inn) (tot p inn)
  | T :: r, inn => B.any (fun b => mem b inn) ||
      (Nat.ble (tot q inn + need p q inn (T :: r)) (tot p inn) ||
        (bif mem T inn then go p q B r inn else (go p q B r inn && go p q B r (ins T inn))))
private def allowed (vm : ℕ → ℕ) (N T : ℕ) : Bool :=
  (List.range N).all fun i => !bt T i || (!Nat.beq (vm i) 0 && Nat.beq (Nat.land (vm i) T) (vm i))
private def start (vm : ℕ → ℕ) (N : ℕ) (F : List ℕ) : List ℕ :=
  (F ++ (List.range N).map vm).foldl (fun l f => ins f l) [0]
private def run (p q vm : ℕ → ℕ) (N : ℕ) (F B ord : List ℕ) : Bool :=
  go p q B (ord.filter fun T => allowed vm N T && Nat.blt (p T) (q T)) (start vm N F)

/-! ### The five-point checks -/

private def sel (a b c d e : ℕ) : ℕ → ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => 0
/-- Codes: 0 inactive, 1 and 2 single, 3 first root, 4 second root, 5 and 6 their pendants. -/
private def vm5 (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  match c i with
  | 0 => 0
  | 5 => 2 ^ i + 1
  | 6 => 2 ^ i + 2
  | _ => 2 ^ i
private def ord5 : List ℕ := [31, 15, 23, 27, 29, 30, 7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 1, 2, 4, 8, 16]
private def q5 (w c : ℕ → ℕ) (T : ℕ) : ℕ :=
  2 * ((bif bt T 0 then w (c 0) else 0) + (bif bt T 1 then w (c 1) else 0) +
    (bif bt T 2 then w (c 2) else 0) + (bif bt T 3 then w (c 3) else 0) +
    (bif bt T 4 then w (c 4) else 0))
private def rootSets (k : ℕ) (c : ℕ → ℕ) : List ℕ :=
  bif Nat.beq (c 0) 3 then ((List.range 5).filter fun i => Nat.beq (c i) k).map fun i => 2 ^ i + 1
  else []
private def run5 (w : ℕ → ℕ) (ban : Bool) (c : ℕ → ℕ) : Bool :=
  run (fun _ => w (c 0) + w (c 1) + w (c 2) + w (c 3) + w (c 4)) (q5 w c) (vm5 c) 5
    (rootSets 2 c) (bif ban then rootSets 1 c else []) ord5
/-- Weights for one root. -/
private def wA : ℕ → ℕ
  | 1 => 12 | 2 => 11 | 3 => 6 | 5 => 24 | _ => 0
/-- Weights for two roots with at most two and one pendants. -/
private def wB : ℕ → ℕ
  | 1 => 10 | 3 => 8 | 4 => 9 | 5 => 15 | 6 => 13 | _ => 0
private def cnt5 (c : ℕ → ℕ) (k : ℕ) : ℕ := ((List.range 5).filter fun i => Nat.beq (c i) k).length
private def chkA1 (a : ℕ) : Bool := [0, 1, 2, 5].all fun b => [0, 1, 2, 5].all fun c =>
  [0, 1, 2, 5].all fun d => run5 wA true (sel 3 a b c d)
private def chkA2 (a b : ℕ) : Bool := [0, 1, 2].all fun c =>
  [0, 1, 2].all fun d => [0, 1, 2].all fun e => run5 wA true (sel a b c d e)
private def okB (c : ℕ → ℕ) : Bool :=
  (Nat.beq (c 0) 3 || Nat.beq (cnt5 c 5) 0) && (Nat.beq (c 1) 4 || Nat.beq (cnt5 c 6) 0) &&
    Nat.ble (cnt5 c 5) 2 && Nat.ble (cnt5 c 6) 1
private def chkB (a b : ℕ) : Bool := [0, 1, 5, 6].all fun c => [0, 1, 5, 6].all fun d =>
  [0, 1, 5, 6].all fun e => !okB (sel a b c d e) || run5 wB false (sel a b c d e)

/-! ### The four-point checks -/

/-- Codes on the four points: 0 inactive, 1 single, `2 + y` pendant of the point `y`.
Codes of the named pendants: 0 inside, 1 outside and the root outside, `2 + g` outside and the
root at the point `g`. -/
private def vm4 (c e : ℕ → ℕ) (i : ℕ) : ℕ :=
  bif Nat.blt i 4 then
    match c i with
    | 0 => 0
    | 1 => 2 ^ i
    | y + 2 => 2 ^ i + 2 ^ y
  else
    match e (i - 4) with
    | 0 => 0
    | 1 => 0
    | y + 2 => 2 ^ i + 2 ^ y
private def ord4 (K : ℕ) : List ℕ :=
  ([31, 47, 79, 143, 23, 39, 71, 135, 27, 43, 75, 139, 29, 45, 77, 141, 30, 46, 78, 142, 19, 35,
    67, 131, 21, 37, 69, 133, 22, 38, 70, 134, 25, 41, 73, 137, 26, 42, 74, 138, 28, 44, 76,
    140, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136].filter fun T => Nat.blt T (2 ^ (4 + K)))
private def outs (K : ℕ) (e : ℕ → ℕ) : ℕ := ((List.range K).filter fun i => !Nat.beq (e i) 0).length
private def rr (l : List ℕ) (X : ℕ) : ℕ := (l.filter fun T => Nat.beq (T % 16) X).length
/-- Two sets `X + p` and `X + p'` force `X`, so a trace `X` outside the family counts once. -/
private def shot (o : ℕ) (inn rem : List ℕ) : Bool :=
  (List.range 16).all (fun X => Nat.ble (rr rem X) o) &&
    Nat.ble (tot (fun X => bif mem X inn then rr rem X else (bif Nat.beq (rr rem X) 0 then 0 else 1))
      (List.range 16)) (o * (inn.filter fun X => Nat.blt X 16).length)
private def cand4 (K : ℕ) (c e : ℕ → ℕ) : List ℕ :=
  (ord4 K).filter fun T => allowed (vm4 c e) (4 + K) T &&
    Nat.blt (bif Nat.blt T 16 then outs K e else 0) (bif Nat.blt T 16 then 0 else 1)
private def run4 (K : ℕ) (c e : ℕ → ℕ) : Bool :=
  shot (outs K e) (start (vm4 c e) (4 + K) []) (cand4 K c e)
private def cnt4 (c : ℕ → ℕ) (k : ℕ) : ℕ := ((List.range 4).filter fun i => Nat.beq (c i) k).length
private def insd (K : ℕ) (rho e : ℕ → ℕ) (g : ℕ) : ℕ :=
  ((List.range K).filter fun i => Nat.beq (rho i) g && Nat.beq (e i) 0).length
/-- Necessary conditions: `h g` says that the root `g` is one of the four points. -/
private def ok4 (K : ℕ) (rho : ℕ → ℕ) (h : ℕ → Bool) (c e : ℕ → ℕ) : Bool :=
  ((List.range 3).all fun g => !h g || (Nat.beq (c g) 1 && Nat.ble (insd K rho e g) (cnt4 c (2 + g)))) &&
  ((List.range 4).all fun i => Nat.ble (c i) 1 || Nat.beq (c (c i - 2)) 1) &&
  Nat.ble (((List.range K).filter fun i => !h (rho i) && Nat.beq (e i) 0).length) (cnt4 c 0)
private def ex (rho : ℕ → ℕ) (h : ℕ → Bool) (o : ℕ → Bool) (i : ℕ) : ℕ :=
  bif o i then (bif h (rho i) then 2 + rho i else 1) else 0
private def sb (a b c d : Bool) : ℕ → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => false
private def bs : List Bool := [false, true]
private def cs : List ℕ := [0, 1, 2, 3, 4, 5]
private def chk4 (K : ℕ) (rho : ℕ → ℕ) (h : ℕ → Bool) (o : ℕ → Bool) : Bool :=
  cs.all fun a => (h 0 && !Nat.beq a 1) || cs.all fun b => cs.all fun c => cs.all fun d =>
    !ok4 K rho h (sel a b c d 0) (ex rho h o) || run4 K (sel a b c d 0) (ex rho h o)

/-- The codes in which each pendant points to a single point. -/
private def codes : List (ℕ × ℕ × ℕ × ℕ) :=
   [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 1, 4), (0, 0, 5, 1), (0, 1,
    0, 0), (0, 1, 0, 1), (0, 1, 0, 3), (0, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 3), (0, 1, 1, 4),
    (0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 3, 3), (0, 1, 5, 1), (0, 4, 1, 0), (0, 4, 1, 1), (0, 4,
    1, 4), (0, 5, 0, 1), (0, 5, 1, 1), (0, 5, 5, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 2),
    (1, 0, 1, 0), (1, 0, 1, 1), (1, 0, 1, 2), (1, 0, 1, 4), (1, 0, 2, 0), (1, 0, 2, 1), (1, 0,
    2, 2), (1, 0, 5, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 0, 2), (1, 1, 0, 3), (1, 1, 1, 0),
    (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 1, 3), (1, 1, 1, 4), (1, 1, 2, 0), (1, 1, 2, 1), (1, 1,
    2, 2), (1, 1, 2, 3), (1, 1, 3, 0), (1, 1, 3, 1), (1, 1, 3, 2), (1, 1, 3, 3), (1, 1, 5, 1),
    (1, 2, 0, 0), (1, 2, 0, 1), (1, 2, 0, 2), (1, 2, 1, 0), (1, 2, 1, 1), (1, 2, 1, 2), (1, 2,
    1, 4), (1, 2, 2, 0), (1, 2, 2, 1), (1, 2, 2, 2), (1, 2, 5, 1), (1, 4, 1, 0), (1, 4, 1, 1),
    (1, 4, 1, 2), (1, 4, 1, 4), (1, 5, 0, 1), (1, 5, 1, 1), (1, 5, 2, 1), (1, 5, 5, 1), (3, 1,
    0, 0), (3, 1, 0, 1), (3, 1, 0, 3), (3, 1, 1, 0), (3, 1, 1, 1), (3, 1, 1, 3), (3, 1, 1, 4),
    (3, 1, 3, 0), (3, 1, 3, 1), (3, 1, 3, 3), (3, 1, 5, 1), (4, 0, 1, 0), (4, 0, 1, 1), (4, 0,
    1, 4), (4, 1, 1, 0), (4, 1, 1, 1), (4, 1, 1, 3), (4, 1, 1, 4), (4, 4, 1, 0), (4, 4, 1, 1),
    (4, 4, 1, 4), (4, 5, 1, 1), (5, 0, 0, 1), (5, 0, 1, 1), (5, 0, 5, 1), (5, 1, 0, 1), (5, 1,
    1, 1), (5, 1, 3, 1), (5, 1, 5, 1), (5, 4, 1, 1), (5, 5, 0, 1), (5, 5, 1, 1), (5, 5, 5, 1)]
private theorem codes_all : ∀ a ∈ cs, ∀ b ∈ cs, ∀ c ∈ cs, ∀ d ∈ cs,
    ((List.range 4).all fun i => Nat.ble (sel a b c d 0 i) 1 ||
      Nat.beq (sel a b c d 0 (sel a b c d 0 i - 2)) 1) = true → (a, b, c, d) ∈ codes := by
  decide +kernel
private def fst4 (K : ℕ) (rho : ℕ → ℕ) (h : ℕ → Bool) (o : ℕ → Bool) : Bool :=
  codes.all fun t => (h 0 && !Nat.beq t.1 1) ||
    (!ok4 K rho h (sel t.1 t.2.1 t.2.2.1 t.2.2.2 0) (ex rho h o) ||
      run4 K (sel t.1 t.2.1 t.2.2.1 t.2.2.2 0) (ex rho h o))
private theorem chk4_of {K : ℕ} {rho : ℕ → ℕ} {h o : ℕ → Bool} (H : fst4 K rho h o = true) :
    chk4 K rho h o = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  cases h1 : (h 0 && !Nat.beq a 1)
  · rw [Bool.false_or]
    refine List.all_eq_true.mpr fun b hb => List.all_eq_true.mpr fun c hc =>
      List.all_eq_true.mpr fun d hd => ?_
    cases h2 : ok4 K rho h (sel a b c d 0) (ex rho h o)
    · rfl
    · have h3 := h2
      unfold ok4 at h3
      have h4 := codes_all a ha b hb c hc d hd (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h3).1).2
      have h5 := List.all_eq_true.mp H _ h4
      simpa only [h1, h2, Bool.false_or, Bool.not_true] using h5
  · rfl

/-! ### The tables -/

set_option maxHeartbeats 40000000 in
/-- All five-point checks. One theorem keeps the memory low. -/
private theorem five_tables :
    (chkA1 0 = true) ∧
    (chkA1 1 = true) ∧
    (chkA1 2 = true) ∧
    (chkA1 5 = true) ∧
    (chkA2 0 0 = true) ∧
    (chkA2 0 1 = true) ∧
    (chkA2 0 2 = true) ∧
    (chkA2 1 0 = true) ∧
    (chkA2 1 1 = true) ∧
    (chkA2 1 2 = true) ∧
    (chkA2 2 0 = true) ∧
    (chkA2 2 1 = true) ∧
    (chkA2 2 2 = true) ∧
    (chkB 0 0 = true) ∧
    (chkB 0 1 = true) ∧
    (chkB 0 4 = true) ∧
    (chkB 0 5 = true) ∧
    (chkB 1 0 = true) ∧
    (chkB 1 1 = true) ∧
    (chkB 1 4 = true) ∧
    (chkB 1 5 = true) ∧
    (chkB 3 0 = true) ∧
    (chkB 3 1 = true) ∧
    (chkB 3 4 = true) ∧
    (chkB 3 5 = true) ∧
    (chkB 6 0 = true) ∧
    (chkB 6 1 = true) ∧
    (chkB 6 4 = true) ∧
    (chkB 6 5 = true) :=
  ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩
private theorem a1_0 : chkA1 0 = true := five_tables.1
private theorem a1_1 : chkA1 1 = true := five_tables.2.1
private theorem a1_2 : chkA1 2 = true := five_tables.2.2.1
private theorem a1_5 : chkA1 5 = true := five_tables.2.2.2.1
private theorem a2_00 : chkA2 0 0 = true := five_tables.2.2.2.2.1
private theorem a2_01 : chkA2 0 1 = true := five_tables.2.2.2.2.2.1
private theorem a2_02 : chkA2 0 2 = true := five_tables.2.2.2.2.2.2.1
private theorem a2_10 : chkA2 1 0 = true := five_tables.2.2.2.2.2.2.2.1
private theorem a2_11 : chkA2 1 1 = true := five_tables.2.2.2.2.2.2.2.2.1
private theorem a2_12 : chkA2 1 2 = true := five_tables.2.2.2.2.2.2.2.2.2.1
private theorem a2_20 : chkA2 2 0 = true := five_tables.2.2.2.2.2.2.2.2.2.2.1
private theorem a2_21 : chkA2 2 1 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.1
private theorem a2_22 : chkA2 2 2 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_00 : chkB 0 0 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_01 : chkB 0 1 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_04 : chkB 0 4 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_05 : chkB 0 5 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_10 : chkB 1 0 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_11 : chkB 1 1 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_14 : chkB 1 4 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_15 : chkB 1 5 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_30 : chkB 3 0 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_31 : chkB 3 1 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_34 : chkB 3 4 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_35 : chkB 3 5 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_60 : chkB 6 0 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_61 : chkB 6 1 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_64 : chkB 6 4 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem b_65 : chkB 6 5 = true := five_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private def rA : ℕ → ℕ | 1 => 1 | 2 => 2 | _ => 0
private def rB : ℕ → ℕ | 2 => 1 | 3 => 1 | _ => 0
private def rC : ℕ → ℕ | 3 => 1 | _ => 0
set_option maxHeartbeats 40000000 in
/-- All four-point checks. -/
private theorem four_tables :
    (∀ o1 o2 : Bool, chk4 3 rA (sb false false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false false true false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false false true false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false true true false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb false true true false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true false true false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true false true false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true true true false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 3 rA (sb true true true false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb true o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb false o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb true o1 o2 false) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb false o1 o2 true) = true) ∧
    (∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb true o1 o2 true) = true) :=
  ⟨fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false false true false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false false true false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false true true false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb false true true false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true false true false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true false true false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true true true false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 3 rA (sb true true true false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false false false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false false false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false true false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb false true false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true false false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true false false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true true false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rB (sb true true false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false false false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false false false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false true false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb false true false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true false false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true false false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true false false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true false false false) (sb true o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true true false false) (sb false o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true true false false) (sb true o1 o2 false) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true true false false) (sb false o1 o2 true) = true) o1 o2),
    fun o1 o2 => chk4_of ((by decide +kernel : ∀ o1 o2 : Bool, fst4 4 rC (sb true true false false) (sb true o1 o2 true) = true) o1 o2)⟩
private theorem tA_fffff : ∀ o1 o2 : Bool, chk4 3 rA (sb false false false false) (sb false o1 o2 false) = true := four_tables.1
private theorem tA_ffftf : ∀ o1 o2 : Bool, chk4 3 rA (sb false false false false) (sb true o1 o2 false) = true := four_tables.2.1
private theorem tA_fftff : ∀ o1 o2 : Bool, chk4 3 rA (sb false false true false) (sb false o1 o2 false) = true := four_tables.2.2.1
private theorem tA_ffttf : ∀ o1 o2 : Bool, chk4 3 rA (sb false false true false) (sb true o1 o2 false) = true := four_tables.2.2.2.1
private theorem tA_ftfff : ∀ o1 o2 : Bool, chk4 3 rA (sb false true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.1
private theorem tA_ftftf : ∀ o1 o2 : Bool, chk4 3 rA (sb false true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.1
private theorem tA_fttff : ∀ o1 o2 : Bool, chk4 3 rA (sb false true true false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.1
private theorem tA_ftttf : ∀ o1 o2 : Bool, chk4 3 rA (sb false true true false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.1
private theorem tA_tffff : ∀ o1 o2 : Bool, chk4 3 rA (sb true false false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.1
private theorem tA_tfftf : ∀ o1 o2 : Bool, chk4 3 rA (sb true false false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.1
private theorem tA_tftff : ∀ o1 o2 : Bool, chk4 3 rA (sb true false true false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.1
private theorem tA_tfttf : ∀ o1 o2 : Bool, chk4 3 rA (sb true false true false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tA_ttfff : ∀ o1 o2 : Bool, chk4 3 rA (sb true true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tA_ttftf : ∀ o1 o2 : Bool, chk4 3 rA (sb true true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tA_tttff : ∀ o1 o2 : Bool, chk4 3 rA (sb true true true false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tA_ttttf : ∀ o1 o2 : Bool, chk4 3 rA (sb true true true false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_fffff : ∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ffftf : ∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_fffft : ∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ffftt : ∀ o1 o2 : Bool, chk4 4 rB (sb false false false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ftfff : ∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ftftf : ∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ftfft : ∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ftftt : ∀ o1 o2 : Bool, chk4 4 rB (sb false true false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_tffff : ∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_tfftf : ∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_tffft : ∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_tfftt : ∀ o1 o2 : Bool, chk4 4 rB (sb true false false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ttfff : ∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ttftf : ∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ttfft : ∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tB_ttftt : ∀ o1 o2 : Bool, chk4 4 rB (sb true true false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_fffff : ∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ffftf : ∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_fffft : ∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ffftt : ∀ o1 o2 : Bool, chk4 4 rC (sb false false false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ftfff : ∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ftftf : ∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ftfft : ∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ftftt : ∀ o1 o2 : Bool, chk4 4 rC (sb false true false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_tffff : ∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_tfftf : ∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_tffft : ∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_tfftt : ∀ o1 o2 : Bool, chk4 4 rC (sb true false false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ttfff : ∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb false o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ttftf : ∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb true o1 o2 false) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ttfft : ∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb false o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem tC_ttftt : ∀ o1 o2 : Bool, chk4 4 rC (sb true true false false) (sb true o1 o2 true) = true := four_tables.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


private theorem tabTA : ∀ h0 h1 h2 o0 o1 o2 : Bool, chk4 3 rA (sb h0 h1 h2 false) (sb o0 o1 o2 false) = true := by
  intro h0 h1 h2 o0 o1 o2
  cases h0 <;> cases h1 <;> cases h2 <;> cases o0
  · exact tA_fffff o1 o2
  · exact tA_ffftf o1 o2
  · exact tA_fftff o1 o2
  · exact tA_ffttf o1 o2
  · exact tA_ftfff o1 o2
  · exact tA_ftftf o1 o2
  · exact tA_fttff o1 o2
  · exact tA_ftttf o1 o2
  · exact tA_tffff o1 o2
  · exact tA_tfftf o1 o2
  · exact tA_tftff o1 o2
  · exact tA_tfttf o1 o2
  · exact tA_ttfff o1 o2
  · exact tA_ttftf o1 o2
  · exact tA_tttff o1 o2
  · exact tA_ttttf o1 o2
private theorem tabTB : ∀ h0 h1 o0 o1 o2 o3 : Bool, chk4 4 rB (sb h0 h1 false false) (sb o0 o1 o2 o3) = true := by
  intro h0 h1 o0 o1 o2 o3
  cases h0 <;> cases h1 <;> cases o0 <;> cases o3
  · exact tB_fffff o1 o2
  · exact tB_fffft o1 o2
  · exact tB_ffftf o1 o2
  · exact tB_ffftt o1 o2
  · exact tB_ftfff o1 o2
  · exact tB_ftfft o1 o2
  · exact tB_ftftf o1 o2
  · exact tB_ftftt o1 o2
  · exact tB_tffff o1 o2
  · exact tB_tffft o1 o2
  · exact tB_tfftf o1 o2
  · exact tB_tfftt o1 o2
  · exact tB_ttfff o1 o2
  · exact tB_ttfft o1 o2
  · exact tB_ttftf o1 o2
  · exact tB_ttftt o1 o2
private theorem tabTC : ∀ h0 h1 o0 o1 o2 o3 : Bool, chk4 4 rC (sb h0 h1 false false) (sb o0 o1 o2 o3) = true := by
  intro h0 h1 o0 o1 o2 o3
  cases h0 <;> cases h1 <;> cases o0 <;> cases o3
  · exact tC_fffff o1 o2
  · exact tC_fffft o1 o2
  · exact tC_ffftf o1 o2
  · exact tC_ffftt o1 o2
  · exact tC_ftfff o1 o2
  · exact tC_ftfft o1 o2
  · exact tC_ftftf o1 o2
  · exact tC_ftftt o1 o2
  · exact tC_tffff o1 o2
  · exact tC_tffft o1 o2
  · exact tC_tfftf o1 o2
  · exact tC_tfftt o1 o2
  · exact tC_ttfff o1 o2
  · exact tC_ttfft o1 o2
  · exact tC_ttftf o1 o2
  · exact tC_ttftt o1 o2

/-! ### Soundness of the search -/

private theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem mem_iff (T : ℕ) (l : List ℕ) : mem T l = true ↔ T ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons S r ih =>
    rw [mem, List.mem_cons, ← ih]
    cases h : Nat.beq T S
    · have : T ≠ S := fun e => by rw [beq_iff.mpr e] at h; exact absurd h (by simp)
      simp [this]
    · simp [Nat.eq_of_beq_eq_true h]

private theorem add1_mem (l : List ℕ) (s x : ℕ) : x ∈ add1 l s ↔ x = s ∨ x ∈ l := by
  rw [add1]
  cases h : mem s l
  · simp
  · have := (mem_iff s l).mp h
    simp only [cond_true]
    constructor
    · exact Or.inr
    · rintro (rfl | h) <;> assumption

private theorem add1_nodup (l : List ℕ) (s : ℕ) (hl : l.Nodup) : (add1 l s).Nodup := by
  rw [add1]
  cases h : mem s l
  · simp only [cond_false, List.nodup_cons]
    exact ⟨fun h' => by rw [(mem_iff s l).mpr h'] at h; exact absurd h (by simp), hl⟩
  · simpa using hl

private theorem meets_spec (G : Finset ℕ) (T : ℕ) (r : List ℕ) : ∀ l : List ℕ,
    (∀ S ∈ r, Nat.land T S ∈ G) → (∀ x ∈ l, x ∈ G) → l.Nodup →
    (∀ x ∈ meets T r l, x ∈ G) ∧ (meets T r l).Nodup ∧ ∀ x ∈ l, x ∈ meets T r l := by
  induction r with
  | nil => intro l _ h1 h2; exact ⟨h1, h2, fun x hx => hx⟩
  | cons S r ih =>
    intro l h h1 h2
    obtain ⟨a, b, c⟩ := ih (add1 l (Nat.land T S)) (fun S' hS' => h S' (List.mem_cons_of_mem _ hS'))
      (fun x hx => by
        rcases (add1_mem _ _ _).mp hx with rfl | hx
        · exact h S List.mem_cons_self
        · exact h1 x hx) (add1_nodup _ _ h2)
    exact ⟨a, b, fun x hx => c x ((add1_mem _ _ _).mpr (Or.inr hx))⟩

private theorem ins_spec (G : Finset ℕ) (hG : ∀ S ∈ G, ∀ T ∈ G, Nat.land S T ∈ G) (T : ℕ) (l : List ℕ)
    (hT : T ∈ G) (h1 : ∀ x ∈ l, x ∈ G) (h2 : l.Nodup) :
    (∀ x ∈ ins T l, x ∈ G) ∧ (ins T l).Nodup ∧ (∀ x ∈ l, x ∈ ins T l) ∧ T ∈ ins T l := by
  obtain ⟨a, b, c⟩ := meets_spec G T l (add1 l T) (fun S hS => hG T hT S (h1 S hS)) (fun x hx => by
    rcases (add1_mem _ _ _).mp hx with rfl | hx
    · exact hT
    · exact h1 x hx) (add1_nodup _ _ h2)
  exact ⟨a, b, fun x hx => c x ((add1_mem _ _ _).mpr (Or.inr hx)), c T ((add1_mem _ _ _).mpr (Or.inl rfl))⟩

private theorem tot_eq (f : ℕ → ℕ) (l : List ℕ) (h : l.Nodup) : tot f l = ∑ T ∈ l.toFinset, f T := by
  induction l with
  | nil => simp [tot]
  | cons T r ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rw [tot, List.toFinset_cons, sum_insert (by simpa using h1), ih h2]

private theorem need_le (p q : ℕ → ℕ) (inn rem : List ℕ) : ∀ S : Finset ℕ,
    (∀ T ∈ S, T ∉ inn ∧ (p T < q T → T ∈ rem)) → ∑ T ∈ S, (q T - p T) ≤ need p q inn rem := by
  induction rem with
  | nil =>
    intro S h
    rw [need, Nat.le_zero, sum_eq_zero_iff]
    intro T hT
    have := (h T hT).2
    simp only [List.not_mem_nil, imp_false, not_lt] at this
    omega
  | cons T r ih =>
    intro S h
    rw [need]
    have h' := ih (S.erase T) (fun X hX => by
      obtain ⟨a, b⟩ := mem_erase.mp hX
      exact ⟨(h X b).1, fun hp => (List.mem_cons.mp ((h X b).2 hp)).resolve_left a⟩)
    by_cases hT : T ∈ S
    · have hm : mem T inn = false := by
        rw [← Bool.not_eq_true, mem_iff]
        exact (h T hT).1
      rw [← add_sum_erase S _ hT, hm]
      simpa using h'
    · rw [erase_eq_of_notMem hT] at h'
      omega

private theorem bound (p q : ℕ → ℕ) (G : Finset ℕ) (inn rem : List ℕ) (h1 : ∀ x ∈ inn, x ∈ G)
    (h2 : inn.Nodup) (h3 : ∀ T ∈ G, p T < q T → T ∈ rem ∨ T ∈ inn)
    (h : tot q inn + need p q inn rem ≤ tot p inn) : ∑ T ∈ G, q T ≤ ∑ T ∈ G, p T := by
  have hs : inn.toFinset ⊆ G := fun x hx => h1 x (List.mem_toFinset.mp hx)
  rw [tot_eq q _ h2, tot_eq p _ h2] at h
  rw [← sum_sdiff hs, ← sum_sdiff (f := p) hs]
  have h4 := need_le p q inn rem (G \ inn.toFinset) (fun T hT => by
    obtain ⟨a, b⟩ := mem_sdiff.mp hT
    have b' : T ∉ inn := fun h => b (List.mem_toFinset.mpr h)
    exact ⟨b', fun hp => (h3 T a hp).resolve_right b'⟩)
  have h5 : ∑ T ∈ G \ inn.toFinset, q T ≤
      ∑ T ∈ G \ inn.toFinset, p T + ∑ T ∈ G \ inn.toFinset, (q T - p T) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun T _ => by omega
  omega

private theorem go_spec (p q : ℕ → ℕ) (B : List ℕ) (G : Finset ℕ)
    (hG : ∀ S ∈ G, ∀ T ∈ G, Nat.land S T ∈ G) (hB : ∀ b ∈ B, b ∉ G) (rem : List ℕ) :
    ∀ inn : List ℕ, (∀ x ∈ inn, x ∈ G) → inn.Nodup →
    (∀ T ∈ G, p T < q T → T ∈ rem ∨ T ∈ inn) → go p q B rem inn = true →
    ∑ T ∈ G, q T ≤ ∑ T ∈ G, p T := by
  have hBf (inn : List ℕ) (h1 : ∀ x ∈ inn, x ∈ G) : (B.any fun b => mem b inn) = false := by
    rw [List.any_eq_false]
    intro b hb h
    exact hB b hb (h1 b ((mem_iff _ _).mp h))
  induction rem with
  | nil =>
    intro inn h1 h2 h3 h
    rw [go, hBf inn h1, Bool.false_or] at h
    exact bound p q G inn [] h1 h2 h3 (by simpa [need] using Nat.le_of_ble_eq_true h)
  | cons T r ih =>
    intro inn h1 h2 h3 h
    rw [go, hBf inn h1, Bool.false_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact bound p q G inn (T :: r) h1 h2 h3 (Nat.le_of_ble_eq_true h)
    · cases hm : mem T inn
      · rw [hm, cond_false, Bool.and_eq_true] at h
        by_cases hT : T ∈ G
        · obtain ⟨a, b, c, d⟩ := ins_spec G hG T inn hT h1 h2
          refine ih _ a b (fun X hX hp => ?_) h.2
          rcases h3 X hX hp with h' | h'
          · rcases List.mem_cons.mp h' with rfl | h'
            · exact Or.inr d
            · exact Or.inl h'
          · exact Or.inr (c X h')
        · refine ih _ h1 h2 (fun X hX hp => ?_) h.1
          rcases h3 X hX hp with h' | h'
          · rcases List.mem_cons.mp h' with rfl | h'
            · exact absurd hX hT
            · exact Or.inl h'
          · exact Or.inr h'
      · rw [hm, cond_true] at h
        refine ih _ h1 h2 (fun X hX hp => ?_) h
        rcases h3 X hX hp with h' | h'
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact Or.inr ((mem_iff _ _).mp hm)
          · exact Or.inl h'
        · exact Or.inr h'

private theorem start_spec (G : Finset ℕ) (hG : ∀ S ∈ G, ∀ T ∈ G, Nat.land S T ∈ G) (l : List ℕ)
    (hl : ∀ x ∈ l, x ∈ G) : ∀ i : List ℕ, (∀ x ∈ i, x ∈ G) → i.Nodup →
    (∀ x ∈ l.foldl (fun l f => ins f l) i, x ∈ G) ∧ (l.foldl (fun l f => ins f l) i).Nodup := by
  induction l with
  | nil => exact fun i h1 h2 => ⟨h1, h2⟩
  | cons f l ih =>
    intro i h1 h2
    obtain ⟨a, b, _, _⟩ := ins_spec G hG f i (hl f List.mem_cons_self) h1 h2
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ a b

private theorem bt_iff (a i : ℕ) : bt a i = a.testBit i := by
  have h : bt a i = decide (a >>> i &&& 1 = 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact beq_iff
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- Transfer to a family of finite sets through a code `f`. -/
private theorem transfer {α : Type*} [DecidableEq α] {N : ℕ} (G : Finset (Finset α)) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G) (f : Finset α → Fin N → Bool) (hf0 : ∀ i, f ∅ i = false)
    (hf : ∀ S T i, f (S ∩ T) i = (f S i && f T i))
    (hinj : ∀ S ∈ G, ∀ T ∈ G, (∀ i, f S i = f T i) → S = T)
    (p q vm : ℕ → ℕ) (F B ord : List ℕ)
    (hvm : ∀ i < N, vm i = 0 ∨ ∃ T ∈ G, Nat.ofBits (f T) = vm i)
    (hF : ∀ x ∈ F, ∃ T ∈ G, Nat.ofBits (f T) = x)
    (hB : ∀ b ∈ B, ∀ T ∈ G, Nat.ofBits (f T) ≠ b)
    (hc : ∀ T ∈ G, ∀ i : Fin N, f T i = true → vm i ≠ 0 ∧
      ∀ j, (vm i).testBit j = true → (Nat.ofBits (f T)).testBit j = true)
    (hord : ∀ T ∈ G, p (Nat.ofBits (f T)) < q (Nat.ofBits (f T)) → Nat.ofBits (f T) ∈ ord)
    (hrun : ∀ H : Finset ℕ, (∀ S ∈ H, ∀ T ∈ H, Nat.land S T ∈ H) → (∀ b ∈ B, b ∉ H) →
      (∀ x ∈ start vm N F, x ∈ H) → (start vm N F).Nodup →
      (∀ T ∈ H, p T < q T → T ∈ ord.filter fun T => allowed vm N T && Nat.blt (p T) (q T)) →
      ∑ T ∈ H, q T ≤ ∑ T ∈ H, p T) :
    ∑ T ∈ G, q (Nat.ofBits (f T)) ≤ ∑ T ∈ G, p (Nat.ofBits (f T)) := by
  classical
  have tb (T : Finset α) (i : Fin N) : (Nat.ofBits (f T)).testBit i = f T i :=
    Nat.testBit_ofBits_lt _ _ i.2
  have hz : Nat.ofBits (f ∅) = 0 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.zero_testBit]
    by_cases hj : j < N
    · rw [Nat.testBit_ofBits_lt _ _ hj, hf0]
    · exact Nat.testBit_ofBits_ge _ _ (not_lt.mp hj)
  have inj : ∀ S ∈ G, ∀ T ∈ G, Nat.ofBits (f S) = Nat.ofBits (f T) → S = T := fun S hS T hT h =>
    hinj S hS T hT fun i => by rw [← tb, ← tb, h]
  let H : Finset ℕ := G.image fun T => Nat.ofBits (f T)
  have hH0 : 0 ∈ H := mem_image.mpr ⟨∅, h0, hz⟩
  have hH : ∀ S ∈ H, ∀ T ∈ H, Nat.land S T ∈ H := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
    refine mem_image.mpr ⟨A ∩ C, hG A hA C hC, Nat.eq_of_testBit_eq fun j => ?_⟩
    change _ = (Nat.ofBits (f A) &&& Nat.ofBits (f C)).testBit j
    rw [Nat.testBit_and]
    by_cases hj : j < N
    · rw [Nat.testBit_ofBits_lt _ _ hj, Nat.testBit_ofBits_lt _ _ hj, Nat.testBit_ofBits_lt _ _ hj, hf]
    · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hj), Nat.testBit_ofBits_ge _ _ (not_lt.mp hj),
        Bool.false_and]
  have e (g : ℕ → ℕ) : ∑ T ∈ G, g (Nat.ofBits (f T)) = ∑ x ∈ H, g x :=
    (sum_image fun S hS T hT h => inj S hS T hT h).symm
  rw [e p, e q]
  obtain ⟨a, b⟩ := start_spec H hH (F ++ (List.range N).map vm) (fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨T, hT, rfl⟩ := hF x hx
      exact mem_image_of_mem _ hT
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rcases hvm i (List.mem_range.mp hi) with h | ⟨T, hT, h⟩
      · rw [h]; exact hH0
      · rw [← h]; exact mem_image_of_mem _ hT) [0] (by simpa using hH0) (by simp)
  refine hrun H hH (fun b hb h => ?_) a b (fun x hx hp => ?_)
  · obtain ⟨T, hT, h⟩ := mem_image.mp h
    exact hB b hb T hT h
  · obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    refine List.mem_filter.mpr ⟨hord T hT hp, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Nat.blt_eq]; exact hp⟩
    rw [allowed, List.all_eq_true]
    intro i hi
    have hi := List.mem_range.mp hi
    rw [bt_iff, Nat.testBit_ofBits_lt _ _ hi]
    cases hfi : f T ⟨i, hi⟩
    · rfl
    · obtain ⟨h1, h2⟩ := hc T hT ⟨i, hi⟩ hfi
      have h3 : Nat.beq (vm i) 0 = false := by
        rw [← Bool.not_eq_true, beq_iff]; exact h1
      have h4 : Nat.land (vm i) (Nat.ofBits (f T)) = vm i := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        change (vm i &&& Nat.ofBits (f T)).testBit j = _
        rw [Nat.testBit_and]
        cases h5 : (vm i).testBit j
        · rfl
        · rw [h2 j h5]; rfl
      change (!true || (!Nat.beq (vm i) 0 && Nat.beq (Nat.land (vm i) (Nat.ofBits (f T))) (vm i))) = true
      rw [h3, h4, beq_iff.mpr rfl]
      rfl

/-! ### The local claim on five points -/

private theorem tb1 : ∀ i < 8, ∀ j < 8, (2 ^ i).testBit j = decide (j = i) := by decide +kernel
private theorem tb2 : ∀ i < 8, ∀ y < 4, i ≠ y → ∀ j < 8,
    (2 ^ i + 2 ^ y).testBit j = decide (j = i ∨ j = y) := by decide +kernel
private theorem ord5_all : ∀ m < 32, m ≠ 0 → m ∈ ord5 := by decide +kernel

private theorem ofBits_eq {N : ℕ} (f : Fin N → Bool) (v : ℕ) (hv : v < 2 ^ N)
    (h : ∀ j : Fin N, f j = v.testBit j) : Nat.ofBits f = v := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < N
  · rw [Nat.testBit_ofBits_lt _ _ hj, h]
  · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hj), Nat.testBit_lt_two_pow]
    exact hv.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))

set_option maxHeartbeats 2000000 in
private theorem local5 {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : α → Finset α) (hVD : ∀ x, V x ∈ D)
    (hxV : ∀ x, x ∈ V x) (hmin : ∀ x, ∀ T ∈ D, x ∈ T → V x ⊆ T) (j0 j1 : α) (hV0 : V j0 = {j0})
    (ty : α → ℕ) (w : ℕ → ℕ) (ban : Bool) (hw0 : w 0 = 0) (ht : ∀ x, ty x ≤ 6)
    (ht0 : ty j0 = 3) (h3 : ∀ x, ty x = 3 → x = j0) (_ : ∀ x, ty x = 4 → x = j1)
    (hs : ∀ x, ty x ≠ 0 → ty x ≤ 4 → ∀ y ∈ V x, ty y ≠ 0 → y = x)
    (h5 : ∀ x, ty x = 5 → V x = {j0, x}) (h6 : ∀ x, ty x = 6 → V x = {j1, x} ∧ ty j1 = 4)
    (hrep : ∀ x, ∃ y, V y = V x ∧ ty y ≠ 0)
    (hq : ∀ x, ty x = 2 → insert j0 (V x) ∈ D)
    (hb : ban = true → ∀ x, ty x = 1 → insert j0 (V x) ∉ D)
    (Q : Finset α) (pt : Fin 5 → α) (hpt : Function.Injective pt) (hQ : univ.image pt = Q)
    (hp0 : j0 ∈ Q → pt 0 = j0) (hp1 : j1 ∈ Q → pt 1 = j1) (c : ℕ → ℕ)
    (hc1 : ∀ i : Fin 5, V (pt i) ⊆ Q → c i = ty (pt i))
    (hc2 : ∀ i : Fin 5, ¬ V (pt i) ⊆ Q → c i = 0)
    (hrun : run5 w ban c = true) :
    ∑ x ∈ Q, w (ty x) * (D.filter (fun T => T ⊆ Q ∧ x ∈ T)).card ≤
      ∑ x ∈ Q, w (ty x) * (D.filter (fun T => T ⊆ Q ∧ x ∉ T)).card := by
  classical
  have hptQ (i : Fin 5) : pt i ∈ Q := hQ ▸ mem_image_of_mem pt (mem_univ i)
  have hsurj (x : α) (hx : x ∈ Q) : ∃ i, pt i = x := by
    rw [← hQ] at hx
    obtain ⟨i, _, h⟩ := mem_image.mp hx
    exact ⟨i, h⟩
  have act (i : Fin 5) (h : c i ≠ 0) : V (pt i) ⊆ Q ∧ c i = ty (pt i) := by
    by_cases h' : V (pt i) ⊆ Q
    · exact ⟨h', hc1 i h'⟩
    · exact absurd (hc2 i h') h
  let G := D.filter (· ⊆ Q)
  have memG (T : Finset α) : T ∈ G ↔ T ∈ D ∧ T ⊆ Q := mem_filter
  let f : Finset α → Fin 5 → Bool := fun T i => decide (pt i ∈ T) && decide (c i ≠ 0)
  have hf (T : Finset α) (i : Fin 5) : f T i = true ↔ pt i ∈ T ∧ c i ≠ 0 := by simp [f]
  have rep (T : Finset α) (hT : T ∈ G) (x : α) (hx : x ∈ T) : ∃ i, f T i = true ∧ V (pt i) = V x := by
    obtain ⟨hTD, hTQ⟩ := (memG T).mp hT
    obtain ⟨y, hy, hy'⟩ := hrep x
    have hVT := hmin x T hTD hx
    have hyT : y ∈ T := hVT (hy ▸ hxV y)
    obtain ⟨i, rfl⟩ := hsurj y (hTQ hyT)
    exact ⟨i, (hf T i).mpr ⟨hyT, by rw [hc1 i (hy ▸ hVT.trans hTQ)]; exact hy'⟩, hy⟩
  have sub (S T : Finset α) (hS : S ∈ G) (hT : T ∈ G) (h : ∀ i, f S i = true → f T i = true) :
      S ⊆ T := by
    intro x hx
    obtain ⟨i, h1, h2⟩ := rep S hS x hx
    exact hmin _ T ((memG T).mp hT).1 ((hf T i).mp (h i h1)).1 (h2 ▸ hxV x)
  have root (i : Fin 5) (h : c i ≠ 0) (hj : j0 ∈ V (pt i)) : pt 0 = j0 ∧ c 0 = 3 := by
    have h1 := (act i h).1
    have h2 := hp0 (h1 hj)
    refine ⟨h2, ?_⟩
    have h3 := hc1 0 (by rw [h2, hV0]; exact singleton_subset_iff.mpr (h1 hj))
    rw [h2, ht0] at h3
    exact h3
  have code (i : Fin 5) (h : c i ≠ 0) :
      vm5 c i < 2 ^ 5 ∧ ∀ j : Fin 5, f (V (pt i)) j = (vm5 c i).testBit j := by
    obtain ⟨hVQ, hci⟩ := act i h
    have hi := i.2
    by_cases e5 : c i = 5
    · have hV := h5 _ (hci ▸ e5)
      obtain ⟨r1, r2⟩ := root i h (by rw [hV]; exact mem_insert_self _ _)
      have hi0 : (i : ℕ) ≠ 0 := by intro e; rw [e, r2] at e5; omega
      have hv : vm5 c i = 2 ^ (i : ℕ) + 2 ^ 0 := by rw [vm5, e5]; rfl
      rw [hv]
      refine ⟨by fin_cases i <;> first | (exact absurd rfl hi0) | norm_num, fun j => ?_⟩
      rw [tb2 i (by omega) 0 (by omega) hi0 j (by omega), Bool.eq_iff_iff, hf, hV, decide_eq_true_iff,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨a | a, _⟩
        · exact Or.inr (congrArg Fin.val (hpt (a.trans r1.symm)))
        · exact Or.inl (congrArg Fin.val (hpt a))
      · rintro (a | a)
        · obtain rfl := Fin.ext a
          exact ⟨Or.inr rfl, h⟩
        · obtain rfl : j = 0 := Fin.ext a
          exact ⟨Or.inl r1, by change c 0 ≠ 0; omega⟩
    by_cases e6 : c i = 6
    · obtain ⟨hV, hj1⟩ := h6 _ (hci ▸ e6)
      have hjV : j1 ∈ V (pt i) := by rw [hV]; exact mem_insert_self _ _
      have r1 := hp1 (hVQ hjV)
      have r2 : c 1 = 4 := by
        have := hc1 1 (by rw [r1]; exact (hmin _ _ (hVD _) hjV).trans hVQ)
        rw [r1, hj1] at this
        exact this
      have hi0 : (i : ℕ) ≠ 1 := by intro e; rw [e, r2] at e6; omega
      have hv : vm5 c i = 2 ^ (i : ℕ) + 2 ^ 1 := by simp only [vm5, e6]; rfl
      rw [hv]
      refine ⟨by fin_cases i <;> first | (exact absurd rfl hi0) | norm_num, fun j => ?_⟩
      rw [tb2 i (by omega) 1 (by omega) hi0 j (by omega), Bool.eq_iff_iff, hf, hV, decide_eq_true_iff,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨a | a, _⟩
        · exact Or.inr (congrArg Fin.val (hpt (a.trans r1.symm)))
        · exact Or.inl (congrArg Fin.val (hpt a))
      · rintro (a | a)
        · obtain rfl := Fin.ext a
          exact ⟨Or.inr rfl, h⟩
        · obtain rfl : j = 1 := Fin.ext a
          exact ⟨Or.inl r1, by change c 1 ≠ 0; omega⟩
    · have hle := ht (pt i)
      have hv : vm5 c i = 2 ^ (i : ℕ) := by
        rw [vm5]
        split
        · contradiction
        · contradiction
        · contradiction
        · rfl
      rw [hv]
      refine ⟨Nat.pow_lt_pow_right (by norm_num) hi, fun j => ?_⟩
      rw [tb1 i (by omega) j (by omega), Bool.eq_iff_iff, hf, decide_eq_true_iff]
      constructor
      · rintro ⟨a, b⟩
        exact congrArg Fin.val (hpt (hs _ (hci ▸ h) (by omega) _ a ((act j b).2 ▸ b)))
      · intro a
        obtain rfl := Fin.ext a
        exact ⟨hxV _, h⟩
  have enc (i : Fin 5) (h : c i ≠ 0) : Nat.ofBits (f (V (pt i))) = vm5 c i :=
    ofBits_eq _ _ (code i h).1 (code i h).2
  -- The set `insert j0 (V x)` for a single point `x`.
  have two (i : Fin 5) (h : c i ≠ 0) (hle : c i ≤ 2) (h00 : c 0 = 3) :
      pt 0 = j0 ∧ (i : ℕ) ≠ 0 ∧ ∀ j : Fin 5, f (insert j0 (V (pt i))) j = (2 ^ (i : ℕ) + 2 ^ 0).testBit j := by
    have hi := i.2
    have r1 : pt 0 = j0 := h3 _ (((act 0 (by change c 0 ≠ 0; omega)).2).symm.trans h00)
    have hi0 : (i : ℕ) ≠ 0 := by intro e; rw [e, h00] at hle; omega
    refine ⟨r1, hi0, fun j => ?_⟩
    rw [tb2 i (by omega) 0 (by omega) hi0 j (by omega), Bool.eq_iff_iff, hf, decide_eq_true_iff,
      mem_insert]
    have hci := (act i h).2
    constructor
    · rintro ⟨a | a, b⟩
      · exact Or.inr (congrArg Fin.val (hpt (a.trans r1.symm)))
      · exact Or.inl (congrArg Fin.val (hpt (hs _ (hci ▸ h) (by omega) _ a ((act j b).2 ▸ b))))
    · rintro (a | a)
      · obtain rfl := Fin.ext a
        exact ⟨Or.inr (hxV _), h⟩
      · obtain rfl : j = 0 := Fin.ext a
        exact ⟨Or.inl r1, by change c 0 ≠ 0; omega⟩
  have hroot (k x : ℕ) (hx : x ∈ rootSets k c) : c 0 = 3 ∧ ∃ i : Fin 5, c i = k ∧ x = 2 ^ (i : ℕ) + 2 ^ 0 := by
    rw [rootSets] at hx
    cases h : Nat.beq (c 0) 3
    · rw [h] at hx; simp at hx
    · rw [h, cond_true] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, b⟩ := List.mem_filter.mp hi
      exact ⟨beq_iff.mp h, ⟨i, List.mem_range.mp a⟩, beq_iff.mp b, rfl⟩
  have key := transfer G ((memG _).mpr ⟨h0, empty_subset _⟩) (fun S hS T hT => by
      obtain ⟨a, b⟩ := (memG S).mp hS
      exact (memG _).mpr ⟨hD S a T ((memG T).mp hT).1, inter_subset_left.trans b⟩) f
    (fun i => by simp [f]) (fun S T i => by
      have a := hf S i
      have b := hf T i
      have d := hf (S ∩ T) i
      rw [mem_inter] at d
      rw [Bool.eq_iff_iff, d, Bool.and_eq_true, a, b]
      tauto)
    (fun S hS T hT h => (sub S T hS hT fun i hi => h i ▸ hi).antisymm (sub T S hT hS fun i hi => h i ▸ hi))
    (fun _ => w (c 0) + w (c 1) + w (c 2) + w (c 3) + w (c 4)) (q5 w c) (vm5 c)
    (rootSets 2 c) (bif ban then rootSets 1 c else []) ord5
    (fun i hi => by
      by_cases h : c i = 0
      · left; simp only [vm5, h]
      · exact Or.inr ⟨V (pt ⟨i, hi⟩), (memG _).mpr ⟨hVD _, (act ⟨i, hi⟩ h).1⟩, enc ⟨i, hi⟩ h⟩)
    (fun x hx => by
      obtain ⟨h00, i, hi, rfl⟩ := hroot 2 x hx
      have hne : c i ≠ 0 := by omega
      obtain ⟨r1, r2, r3⟩ := two i hne (by omega) h00
      refine ⟨insert j0 (V (pt i)), (memG _).mpr ⟨hq _ ((act i hne).2 ▸ hi), ?_⟩, ofBits_eq _ _ ?_ r3⟩
      · exact insert_subset (r1 ▸ hptQ 0) (act i hne).1
      · fin_cases i <;> first | (exact absurd rfl r2) | norm_num)
    (fun x hx T hT he => by
      cases hban : ban
      · rw [hban] at hx; simp at hx
      · rw [hban, cond_true] at hx
        obtain ⟨h00, i, hi, rfl⟩ := hroot 1 x hx
        have hne : c i ≠ 0 := by omega
        obtain ⟨r1, r2, r3⟩ := two i hne (by omega) h00
        have hfT (j : Fin 5) : f T j = f (insert j0 (V (pt i))) j := by
          rw [r3, ← he, Nat.testBit_ofBits_lt _ _ j.2]
        have hTD := ((memG T).mp hT).1
        have a0 : j0 ∈ T := by
          have : f T 0 = true := by
            rw [hfT, hf]
            exact ⟨r1 ▸ mem_insert_self _ _, by change c 0 ≠ 0; omega⟩
          exact r1 ▸ ((hf T 0).mp this).1
        have a1 : pt i ∈ T := by
          have : f T i = true := by
            rw [hfT, hf]
            exact ⟨mem_insert_of_mem (hxV _), hne⟩
          exact ((hf T i).mp this).1
        refine hb hban (pt i) ((act i hne).2 ▸ hi) ?_
        have e : insert j0 (V (pt i)) = T := by
          refine (insert_subset a0 (hmin _ T hTD a1)).antisymm fun x hx => ?_
          obtain ⟨k, k1, k2⟩ := rep T hT x hx
          rw [hfT] at k1
          obtain ⟨k3, _⟩ := (hf _ k).mp k1
          rcases mem_insert.mp k3 with k3 | k3
          · have : x ∈ V x := hxV x
            rw [← k2, k3, hV0] at this
            exact mem_insert.mpr (Or.inl (mem_singleton.mp this))
          · exact mem_insert_of_mem (hmin _ _ (hVD _) k3 (k2 ▸ hxV x))
        exact e ▸ hTD)
    (fun T hT i hi => by
      obtain ⟨a, b⟩ := (hf T i).mp hi
      have hsubT := hmin _ T ((memG T).mp hT).1 a
      have k1 : f (V (pt i)) i = true := (hf _ i).mpr ⟨hxV _, b⟩
      refine ⟨fun e => ?_, fun j hj => ?_⟩
      · rw [(code i b).2, e] at k1
        simp at k1
      · by_cases hj5 : j < 5
        · have := (code i b).2 ⟨j, hj5⟩
          rw [hj, hf] at this
          rw [Nat.testBit_ofBits_lt _ _ hj5, hf]
          exact ⟨hsubT this.1, this.2⟩
        · rw [Nat.testBit_lt_two_pow ((code i b).1.trans_le
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj5)))] at hj
          exact absurd hj (by simp))
    (fun T hT hp => by
      refine ord5_all _ (Nat.ofBits_lt_two_pow _) fun e => ?_
      rw [e] at hp
      have : q5 w c 0 = 0 := by rfl
      omega)
    (fun H h1 h2 h3 h4 h5 => go_spec _ _ _ H h1 h2 _ _ h3 h4 (fun T hT hp => Or.inl (h5 T hT hp)) hrun)
  -- Rewrite both sides through points.
  have q5e (T : Finset α) : q5 w c (Nat.ofBits (f T)) = 2 * ∑ i : Fin 5, if f T i = true then w (c i) else 0 := by
    have b (i : Fin 5) : bt (Nat.ofBits (f T)) i = f T i := by
      rw [bt_iff, Nat.testBit_ofBits_lt _ _ i.2]
    have b0 := b 0
    have b1 := b 1
    have b2 := b 2
    have b3 := b 3
    have b4 := b 4
    change bt _ 0 = _ at b0
    change bt _ 1 = _ at b1
    change bt _ 2 = _ at b2
    change bt _ 3 = _ at b3
    change bt _ 4 = _ at b4
    have cnd (b : Bool) (u : ℕ) : (bif b then u else 0) = if b = true then u else 0 := by cases b <;> rfl
    rw [q5, b0, b1, b2, b3, b4, Fin.sum_univ_five]
    simp only [cnd]
    rfl
  simp only [q5e] at key
  rw [← mul_sum, sum_comm, sum_const, smul_eq_mul] at key
  have tr (g : α → ℕ) : ∑ x ∈ Q, g x = ∑ i, g (pt i) := by
    rw [← hQ, sum_image fun a _ b _ h => hpt h]
  rw [tr, tr]
  have hin (i : Fin 5) : ∑ T ∈ G, (if f T i = true then w (c i) else 0) =
      w (ty (pt i)) * (D.filter (fun T => T ⊆ Q ∧ pt i ∈ T)).card := by
    rw [← filter_filter, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
    by_cases h : c i = 0
    · rw [h, hw0, zero_mul]
      by_cases h' : V (pt i) ⊆ Q
      · rw [← hc1 i h', h, hw0, zero_mul]
      · rw [show (D.filter (· ⊆ Q)).filter (pt i ∈ ·) = ∅ from filter_eq_empty_iff.mpr fun T hT hi =>
          h' ((hmin _ T (mem_filter.mp hT).1 hi).trans (mem_filter.mp hT).2), card_empty, mul_zero]
    · rw [(act i h).2]
      congr 2
      ext T
      simp only [mem_filter, G, hf]
      tauto
  have hout (i : Fin 5) : G.card * w (c i) ≤
      w (ty (pt i)) * (D.filter (fun T => T ⊆ Q ∧ pt i ∈ T)).card +
        w (ty (pt i)) * (D.filter (fun T => T ⊆ Q ∧ pt i ∉ T)).card := by
    rw [← mul_add, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    by_cases h : c i = 0
    · rw [h, hw0]; exact Nat.zero_le _
    · rw [(act i h).2]
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 5))) => hout i
  rw [← mul_sum, sum_add_distrib, Fin.sum_univ_five (fun i : Fin 5 => w (c i))] at hsum
  rw [sum_congr rfl fun i _ => hin i] at key
  have e5 : w (c (0 : Fin 5)) + w (c (1 : Fin 5)) + w (c (2 : Fin 5)) + w (c (3 : Fin 5)) + w (c (4 : Fin 5)) =
      w (c 0) + w (c 1) + w (c 2) + w (c 3) + w (c 4) := rfl
  rw [e5] at hsum
  omega

/-! ### The local claim on four points -/

private theorem ord4_chk : ((List.range 5).all fun K => (List.range 16).all fun X =>
    (List.range K).all fun k => Nat.beq X 0 || mem (2 ^ (4 + k) + X) (ord4 K)) = true := by
  decide +kernel
private theorem ord4_all (K : ℕ) (hK : K < 5) (X : ℕ) (hX : X < 16) (k : ℕ) (hk : k < K) (h : X ≠ 0) :
    2 ^ (4 + k) + X ∈ ord4 K := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ord4_chk K
    (List.mem_range.mpr hK)) X (List.mem_range.mpr hX)) k (List.mem_range.mpr hk)
  rw [Bool.or_eq_true, beq_iff, mem_iff] at a
  exact a.resolve_left h

private theorem length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((range n).filter fun i => p i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp

private theorem land4 : ∀ k < 4, ∀ l < 4, k ≠ l → ∀ X < 16,
    Nat.land (2 ^ (4 + k) + X) (2 ^ (4 + l) + X) = X := by decide +kernel
private theorem ord4_mem : ((List.range 5).all fun K => (ord4 K).all fun T =>
    (List.range K).any fun k => Nat.beq T (2 ^ (4 + k) + T % 16) && Nat.ble 16 T) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem shot_spec (K : ℕ) (hK : K < 5) (o : ℕ) (inn rem : List ℕ) (H : Finset ℕ)
    (hH : ∀ S ∈ H, ∀ T ∈ H, Nat.land S T ∈ H) (h1 : ∀ x ∈ inn, x ∈ H) (h2 : inn.Nodup)
    (h3 : ∀ T ∈ H, 16 ≤ T → T ∈ rem) (h4 : ∀ T ∈ rem, T ∈ ord4 K) (h : shot o inn rem = true) :
    ∑ T ∈ H, (bif Nat.blt T 16 then 0 else 1) ≤ ∑ T ∈ H, (bif Nat.blt T 16 then o else 0) := by
  classical
  rw [shot, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hr, h⟩ := h
  have h := Nat.le_of_ble_eq_true h
  have hr (X : ℕ) (hX : X < 16) : rr rem X ≤ o := Nat.le_of_ble_eq_true (hr X (List.mem_range.mpr hX))
  have cb (T a b : ℕ) : (bif Nat.blt T 16 then a else b) = if T < 16 then a else b := by
    by_cases hT : T < 16
    · rw [if_pos hT, Nat.blt_eq.mpr hT]; rfl
    · rw [if_neg hT, show Nat.blt T 16 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact hT]; rfl
  simp only [cb]
  let A : ℕ → Finset ℕ := fun X => H.filter fun T => 16 ≤ T ∧ T % 16 = X
  have hl : ∑ T ∈ H, (if T < 16 then 0 else 1) = ∑ X ∈ range 16, (A X).card := by
    rw [← card_eq_sum_card_fiberwise (s := H.filter fun T => 16 ≤ T) (t := range 16) (f := fun T => T % 16)
      (fun T _ => mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ (by norm_num)))) |>.trans
      (sum_congr rfl fun X _ => by rw [filter_filter])]
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : T < 16
    · rw [if_pos hT, if_neg (by omega)]
    · rw [if_neg hT, if_pos (by omega)]
  have hp : ∑ T ∈ H, (if T < 16 then o else 0) = o * (H.filter (· < 16)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hA (X : ℕ) : (A X).card ≤ rr rem X := by
    refine le_trans (card_le_card ?_) (List.toFinset_card_le (l := rem.filter fun T => Nat.beq (T % 16) X))
    intro T hT
    obtain ⟨a, b, c⟩ := mem_filter.mp hT
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h3 T a b, beq_iff.mpr c⟩)
  have form (T : ℕ) (hT : T ∈ H) (h16 : 16 ≤ T) : ∃ k < K, T = 2 ^ (4 + k) + T % 16 := by
    have a := List.all_eq_true.mp (List.all_eq_true.mp ord4_mem K (List.mem_range.mpr hK)) T (h4 T (h3 T hT h16))
    obtain ⟨k, hk, b⟩ := List.any_eq_true.mp a
    rw [Bool.and_eq_true] at b
    exact ⟨k, List.mem_range.mp hk, beq_iff.mp b.1⟩
  have hone (X : ℕ) (hX : X < 16) (hXH : X ∉ H) : (A X).card ≤ 1 := by
    rw [card_le_one]
    intro S hS T hT
    obtain ⟨a, b, c⟩ := mem_filter.mp hS
    obtain ⟨a', b', c'⟩ := mem_filter.mp hT
    obtain ⟨k, hk, e⟩ := form S a b
    obtain ⟨l, hl, e'⟩ := form T a' b'
    rw [c] at e
    rw [c'] at e'
    by_contra hne
    have hkl : k ≠ l := fun h => hne (by rw [e, e', h])
    have := hH S a T a'
    rw [e, e', land4 k (by omega) l (by omega) hkl X hX] at this
    exact hXH this
  let I := (inn.filter fun X => Nat.blt X 16).toFinset
  have hI : I.card = (inn.filter fun X => Nat.blt X 16).length := List.toFinset_card_of_nodup (h2.filter _)
  have memI (X : ℕ) : X ∈ I ↔ X ∈ inn ∧ X < 16 := by simp [I]
  have hIH : I ⊆ H.filter (· < 16) := fun X hX => by
    obtain ⟨a, b⟩ := (memI X).mp hX
    exact mem_filter.mpr ⟨h1 X a, b⟩
  rw [tot_eq _ _ List.nodup_range, List.toFinset_range, ← hI] at h
  have each (X : ℕ) (hX : X ∈ range 16) : (A X).card ≤
      (bif mem X inn then rr rem X else (bif Nat.beq (rr rem X) 0 then 0 else 1)) +
        if X ∈ H.filter (· < 16) \ I then o else 0 := by
    have hX := mem_range.mp hX
    cases hm : mem X inn
    · have hXi : X ∉ inn := fun a => by rw [(mem_iff _ _).mpr a] at hm; exact absurd hm (by simp)
      rw [cond_false]
      by_cases hXH : X ∈ H
      · rw [if_pos (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hXH, hX⟩, fun a => hXi ((memI X).mp a).1⟩)]
        exact ((hA X).trans (hr X hX)).trans (Nat.le_add_left _ _)
      · refine le_trans ?_ (Nat.le_add_right _ _)
        cases h0 : Nat.beq (rr rem X) 0
        · exact hone X hX hXH
        · have := hA X
          rw [beq_iff.mp h0] at this
          exact this
    · rw [cond_true]
      exact (hA X).trans (Nat.le_add_right _ _)
  have hsum := sum_le_sum each
  rw [sum_add_distrib] at hsum
  have h5 : ∑ X ∈ range 16, (if X ∈ H.filter (· < 16) \ I then o else 0) = o * (H.filter (· < 16) \ I).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext X
    rw [mem_filter, mem_range]
    exact ⟨fun a => a.2, fun a => ⟨(mem_filter.mp (mem_sdiff.mp a).1).2, a⟩⟩
  have h6 : I.card + (H.filter (· < 16) \ I).card = (H.filter (· < 16)).card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hIH
  rw [hl, hp, ← h6, mul_add]
  rw [h5] at hsum
  exact hsum.trans (Nat.add_le_add_right h _)

set_option maxHeartbeats 2000000 in
private theorem local4 {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : α → Finset α) (hVD : ∀ x, V x ∈ D)
    (hxV : ∀ x, x ∈ V x) (hmin : ∀ x, ∀ T ∈ D, x ∈ T → V x ⊆ T)
    (hty : ∀ x, (∀ y ∈ V x, V y = V x) ∨ ∃ r, r ≠ x ∧ V x = {r, x} ∧ V r = {r})
    (rp : α → Prop) (hr1 : ∀ x, ∃ y, V y = V x ∧ rp y) (hr2 : ∀ x y, V x = V y → rp x → rp y → x = y)
    (K : ℕ) (hK : K < 5) (rho : ℕ → ℕ) (_ : ∀ k < K, rho k < 3) (J P : ℕ → α)
    (hPi : ∀ k < K, ∀ l < K, P k = P l → k = l)
    (hP : ∀ k < K, P k ≠ J (rho k) ∧ V (P k) = {J (rho k), P k} ∧ V (J (rho k)) = {J (rho k)})
    (U : Finset α) (pt : Fin 4 → α) (hpt : Function.Injective pt) (hU : univ.image pt = U)
    (h : ℕ → Bool) (hh : ∀ g, h g = true → ∃ i : Fin 4, (i : ℕ) = g ∧ pt i = J g ∧ V (J g) = {J g})
    (hh' : ∀ k < K, h (rho k) = false → J (rho k) ∉ U)
    (o : ℕ → Bool) (ho : ∀ k < K, o k = true ↔ P k ∉ U)
    (hrun : ∀ a b c d : ℕ, a < 6 → b < 6 → c < 6 → d < 6 → ok4 K rho h (sel a b c d 0) (ex rho h o) = true →
      run4 K (sel a b c d 0) (ex rho h o) = true) :
    ∑ k ∈ (range K).filter (fun k => P k ∉ U),
        (D.filter (fun T => T ⊆ insert (P k) U ∧ P k ∈ T)).card ≤
      ((range K).filter fun k => P k ∉ U).card * (D.filter (· ⊆ U)).card := by
  classical
  have hptU (i : Fin 4) : pt i ∈ U := hU ▸ mem_image_of_mem pt (mem_univ i)
  have hsurj (x : α) (hx : x ∈ U) : ∃ i, pt i = x := by
    rw [← hU] at hx
    obtain ⟨i, _, h⟩ := mem_image.mp hx
    exact ⟨i, h⟩
  have rs (x : α) (h : V x = {x}) : rp x := by
    obtain ⟨y, hy, hy'⟩ := hr1 x
    have := hxV y
    rw [hy, h, mem_singleton] at this
    exact this ▸ hy'
  have rpd (x r : α) (hrx : r ≠ x) (h : V x = {r, x}) (h' : V r = {r}) : rp x := by
    obtain ⟨y, hy, hy'⟩ := hr1 x
    have := hxV y
    rw [hy, h, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · rw [h', h] at hy
      have : x ∈ ({y} : Finset α) := hy ▸ mem_insert_of_mem (mem_singleton_self x)
      exact absurd (mem_singleton.mp this).symm hrx
    · exact hy'
  -- codes of the four points
  have hcode (i : Fin 4) : ∃ c : ℕ, (c = 0 ∧ ¬ (V (pt i) ⊆ U ∧ rp (pt i))) ∨
      (c = 1 ∧ (V (pt i) ⊆ U ∧ rp (pt i)) ∧ ∀ y ∈ V (pt i), V y = V (pt i)) ∨
      (∃ y : Fin 4, y ≠ i ∧ c = y + 2 ∧ (V (pt i) ⊆ U ∧ rp (pt i)) ∧ V (pt i) = {pt y, pt i} ∧
        V (pt y) = {pt y}) := by
    by_cases ha : V (pt i) ⊆ U ∧ rp (pt i)
    · rcases hty (pt i) with h1 | ⟨r, h1, h2, h3⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, ha, h1⟩)⟩
      · obtain ⟨y, rfl⟩ := hsurj r (ha.1 (by rw [h2]; exact mem_insert_self _ _))
        exact ⟨y + 2, Or.inr (Or.inr ⟨y, fun e => h1 (e ▸ rfl), rfl, ha, h2, h3⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, ha⟩⟩
  choose c' hc' using hcode
  let c : ℕ → ℕ := sel (c' 0) (c' 1) (c' 2) (c' 3) 0
  have hcc (i : Fin 4) : c i = c' i := by fin_cases i <;> rfl
  have hc (i : Fin 4) := hcc i ▸ hc' i
  have act (i : Fin 4) (hi : c i ≠ 0) : V (pt i) ⊆ U ∧ rp (pt i) := by
    rcases hc i with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨_, _, _, a, _⟩
    · exact absurd a hi
    · exact a
    · exact a
  have act' (i : Fin 4) (h1 : V (pt i) ⊆ U) (h2 : rp (pt i)) : c i ≠ 0 := by
    rcases hc i with ⟨_, a⟩ | ⟨a, _⟩ | ⟨_, _, a, _⟩
    · exact absurd ⟨h1, h2⟩ a
    · omega
    · omega
  have sing (i : Fin 4) (h1 : V (pt i) = {pt i}) : c i = 1 := by
    rcases hc i with ⟨_, a⟩ | ⟨a, _⟩ | ⟨y, hy, _, _, a, _⟩
    · exact absurd ⟨h1 ▸ singleton_subset_iff.mpr (hptU i), rs _ h1⟩ a
    · exact a
    · have : pt y ∈ V (pt i) := by rw [a]; exact mem_insert_self _ _
      rw [h1, mem_singleton] at this
      exact absurd (hpt this) hy
  let e : ℕ → ℕ := ex rho h o
  have he (k : ℕ) (hk : k < K) : e k = if P k ∈ U then 0 else if h (rho k) = true then 2 + rho k else 1 := by
    change ex rho h o k = _
    rw [ex]
    have a := ho k hk
    cases b : o k
    · rw [b] at a
      have : P k ∈ U := by by_contra h'; exact absurd (a.mpr h') (by simp)
      simp [this]
    · rw [b] at a
      have : P k ∉ U := a.mp rfl
      simp only [cond_true, this, if_false]
      cases h (rho k) <;> simp
  have hck (c'' : ℕ) (i : Fin 4) (e : c i = c'') : c'' < 6 := by
    have := i.2
    rcases hc i with ⟨a, _⟩ | ⟨a, _⟩ | ⟨y, _, a, _⟩
    · omega
    · omega
    · have := y.2; omega
  have hok : ok4 K rho h c e = true := by
    have cnt (k : ℕ) : cnt4 c k = ((univ : Finset (Fin 4)).filter fun i : Fin 4 => c i = k).card := by
      rw [cnt4, length_filter_range]
      refine (card_bij (fun i _ => (i : Fin 4).val) ?_ ?_ ?_).symm
      · intro i hi
        exact mem_filter.mpr ⟨mem_range.mpr i.2, beq_iff.mpr (mem_filter.mp hi).2⟩
      · intro i _ j _ h
        exact Fin.ext h
      · intro j hj
        obtain ⟨a, b⟩ := mem_filter.mp hj
        exact ⟨⟨j, mem_range.mp a⟩, mem_filter.mpr ⟨mem_univ _, beq_iff.mp b⟩, rfl⟩
    have cmp (p : ℕ → Bool) (v : ℕ) (hp : ∀ k < K, p k = true → ∃ i : Fin 4, pt i = P k ∧ c i = v) :
        ((List.range K).filter p).length ≤ cnt4 c v := by
      rw [cnt, length_filter_range]
      have : ∀ k : ℕ, ∃ i : Fin 4, k < K → p k = true → pt i = P k ∧ c i = v := by
        intro k
        by_cases h1 : k < K ∧ p k = true
        · obtain ⟨i, hi⟩ := hp k h1.1 h1.2
          exact ⟨i, fun _ _ => hi⟩
        · exact ⟨0, fun a b => absurd ⟨a, b⟩ h1⟩
      choose g hg using this
      refine card_le_card_of_injOn g ?_ ?_
      · intro k hk
        obtain ⟨a, b⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_univ _, (hg k (mem_range.mp a) b).2⟩
      · intro k hk l hl hkl
        obtain ⟨a, b⟩ := mem_filter.mp hk
        obtain ⟨a', b'⟩ := mem_filter.mp hl
        have h1 := (hg k (mem_range.mp a) b).1
        have h2 := (hg l (mem_range.mp a') b').1
        exact hPi k (mem_range.mp a) l (mem_range.mp a') (by rw [← h1, ← h2, hkl])
    have ez (k : ℕ) (hk : k < K) (h1 : e k = 0) : P k ∈ U := by
      by_contra h2
      rw [he k hk, if_neg h2] at h1
      split_ifs at h1
      omega
    rw [ok4, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨⟨fun g hg => ?_, fun i hi => ?_⟩, Nat.ble_eq.mpr (cmp _ _ fun k hk h1 => ?_)⟩
    · cases hgg : h g
      · rfl
      · obtain ⟨i, rfl, h1, h2⟩ := hh g hgg
        have h3 : c i = 1 := sing i (by rw [h1, h2])
        rw [h3]
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
        refine ⟨rfl, Nat.ble_eq.mpr (cmp _ _ fun k hk h4 => ?_)⟩
        rw [Bool.and_eq_true, beq_iff, beq_iff] at h4
        obtain ⟨h5, h6⟩ := h4
        obtain ⟨l, hl⟩ := hsurj _ (ez k hk h6)
        obtain ⟨p1, p2, p3⟩ := hP k hk
        rw [h5] at p1 p2 p3
        refine ⟨l, hl, ?_⟩
        have p4 : pt i ∈ V (pt l) := by rw [hl, p2, h1]; exact mem_insert_self _ _
        rcases hc l with ⟨_, a⟩ | ⟨_, _, a⟩ | ⟨y, hy, a, _, b, _⟩
        · refine absurd ⟨?_, ?_⟩ a
          · rw [hl, p2, ← hl, ← h1]
            exact insert_subset (hptU i) (singleton_subset_iff.mpr (hptU l))
          · exact rpd _ (J i) (hl ▸ p1.symm) (hl ▸ p2) p3
        · have := a _ p4
          rw [h1, h2, hl, p2] at this
          have h7 : P k ∈ ({J i} : Finset α) := this ▸ mem_insert_of_mem (mem_singleton_self _)
          exact absurd (mem_singleton.mp h7) p1
        · rw [b, mem_insert, mem_singleton] at p4
          rcases p4 with p4 | p4
          · rw [a, hpt p4]; exact Nat.add_comm _ _
          · exact absurd (by rw [← hl, ← p4, h1]) p1
    · have hi := List.mem_range.mp hi
      rcases hc ⟨i, hi⟩ with ⟨a, _⟩ | ⟨a, _⟩ | ⟨y, _, a, _, _, b⟩
      · change c i = 0 at a; rw [a]; rfl
      · change c i = 1 at a; rw [a]; rfl
      · change c i = y + 2 at a
        rw [a, Nat.add_sub_cancel, sing y b]
        simp [Nat.beq]
    · rw [Bool.and_eq_true, beq_iff] at h1
      obtain ⟨h1, h2⟩ := h1
      obtain ⟨l, hl⟩ := hsurj _ (ez k hk h2)
      refine ⟨l, hl, ?_⟩
      by_contra h3
      have h4 := (act l h3).1
      rw [hl, (hP k hk).2.1] at h4
      exact hh' k hk (by simpa using h1) (h4 (mem_insert_self _ _))
  have hrun' : run4 K c e = true := hrun _ _ _ _ (hck _ 0 rfl) (hck _ 1 rfl) (hck _ 2 rfl) (hck _ 3 rfl) hok
  -- the family and its code
  let G := D.filter fun T => T ⊆ U ∨ ∃ k < K, 2 ≤ e k ∧ T ⊆ insert (P k) U
  have memG (T : Finset α) : T ∈ G ↔ T ∈ D ∧ (T ⊆ U ∨ ∃ k < K, 2 ≤ e k ∧ T ⊆ insert (P k) U) := mem_filter
  have e2 (k : ℕ) (hk : k < K) (h1 : 2 ≤ e k) : P k ∉ U ∧ h (rho k) = true ∧ e k = 2 + rho k := by
    rw [he k hk] at h1 ⊢
    split_ifs at h1 ⊢ with a b
    all_goals first | omega | exact ⟨a, b, rfl⟩
  let f : Finset α → Fin (4 + K) → Bool := fun T i =>
    if hi : (i : ℕ) < 4 then decide (pt ⟨i, hi⟩ ∈ T) && decide (c i ≠ 0)
    else decide (P (i - 4) ∈ T) && decide (2 ≤ e (i - 4))
  have hf1 (T : Finset α) (i : Fin (4 + K)) (l : Fin 4) (hl : (i : ℕ) = l) :
      f T i = true ↔ pt l ∈ T ∧ c l ≠ 0 := by
    obtain ⟨i, hi'⟩ := i
    change i = l at hl
    subst hl
    simp [f]
  have hf2 (T : Finset α) (i : Fin (4 + K)) (k : ℕ) (hk : (i : ℕ) = 4 + k) :
      f T i = true ↔ P k ∈ T ∧ 2 ≤ e k := by
    have hi : ¬ (i : ℕ) < 4 := by omega
    have : (i : ℕ) - 4 = k := by omega
    simp only [f, hi, dif_neg, this, Bool.and_eq_true, decide_eq_true_iff, not_false_eq_true]
  have ic (i : Fin (4 + K)) : (∃ l : Fin 4, (i : ℕ) = l) ∨ ∃ k < K, (i : ℕ) = 4 + k := by
    have := i.2
    by_cases hi : (i : ℕ) < 4
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨i - 4, by omega, by omega⟩
  have rep (T : Finset α) (hT : T ∈ G) (x : α) (hx : x ∈ T) :
      (∃ i l, (i : Fin (4 + K)).val = (l : Fin 4).val ∧ f T i = true ∧ V (pt l) = V x) ∨
      (∃ i : Fin (4 + K), ∃ k < K, (i : ℕ) = 4 + k ∧ f T i = true ∧ x = P k) := by
    obtain ⟨hTD, hTU⟩ := (memG T).mp hT
    have hVT := hmin x T hTD hx
    have inU (hVU : V x ⊆ U) : ∃ i l, (i : Fin (4 + K)).val = (l : Fin 4).val ∧ f T i = true ∧ V (pt l) = V x := by
      obtain ⟨y, hy, hy'⟩ := hr1 x
      have hyV : y ∈ V x := hy ▸ hxV y
      obtain ⟨l, rfl⟩ := hsurj y (hVU hyV)
      exact ⟨⟨l, by have := l.2; omega⟩, l, rfl, (hf1 T _ l rfl).mpr ⟨hVT hyV, act' l (hy ▸ hVU) hy'⟩, hy⟩
    rcases hTU with hTU | ⟨k, hk, hek, hTU⟩
    · exact Or.inl (inU (hVT.trans hTU))
    · by_cases hxP : x = P k
      · refine Or.inr ⟨⟨4 + k, by omega⟩, k, hk, rfl, (hf2 T _ k rfl).mpr ⟨hxP ▸ hx, hek⟩, hxP⟩
      · refine Or.inl (inU fun y hy => ?_)
        rcases mem_insert.mp (hTU (hVT hy)) with rfl | h1
        · exfalso
          obtain ⟨p1, p2, p3⟩ := hP k hk
          rcases hty x with h2 | ⟨r, h1, h2, h3⟩
          · have h4 := h2 _ hy
            have h5 : x ∈ V (P k) := h4 ▸ hxV x
            rw [p2, mem_insert, mem_singleton] at h5
            rcases h5 with h5 | h5
            · rw [p2, h5, p3] at h4
              have : P k ∈ ({J (rho k)} : Finset α) := h4 ▸ mem_insert_of_mem (mem_singleton_self _)
              exact p1 (mem_singleton.mp this)
            · exact hxP h5
          · rw [h2, mem_insert, mem_singleton] at hy
            rcases hy with hy | hy
            · rw [← hy, p2] at h3
              have : J (rho k) ∈ ({P k} : Finset α) := h3 ▸ mem_insert_self _ _
              exact p1 (mem_singleton.mp this).symm
            · exact hxP hy.symm
        · exact h1
  have sub (S T : Finset α) (hS : S ∈ G) (hT : T ∈ G) (h : ∀ i, f S i = true → f T i = true) :
      S ⊆ T := by
    intro x hx
    rcases rep S hS x hx with ⟨i, l, h1, h2, h3⟩ | ⟨i, k, _, h1, h2, rfl⟩
    · exact hmin _ T ((memG T).mp hT).1 ((hf1 T i l h1).mp (h i h2)).1 (h3 ▸ hxV x)
    · exact ((hf2 T i k h1).mp (h i h2)).1
  have hKp : 2 ^ (4 + K) ≤ 256 := by
    calc 2 ^ (4 + K) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num
  have two (a y : ℕ) (ha : a < 4 + K) (hy : y < 4) (hay : a ≠ y) (T : Finset α)
      (hT : ∀ j : Fin (4 + K), f T j = true ↔ ((j : ℕ) = a ∨ (j : ℕ) = y)) :
      Nat.ofBits (f T) = 2 ^ a + 2 ^ y := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    have hlt : 2 ^ a + 2 ^ y < 2 ^ (4 + K) := by
      have := (by decide +kernel : ∀ K < 5, ∀ a < 4 + K, ∀ y < 4, a ≠ y → 2 ^ a + 2 ^ y < 2 ^ (4 + K))
      exact this K hK a ha y hy hay
    by_cases hj : j < 4 + K
    · rw [Nat.testBit_ofBits_lt _ _ hj, tb2 a (by omega) y hy hay j (by omega), Bool.eq_iff_iff, hT,
        decide_eq_true_iff]
    · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hj), Nat.testBit_lt_two_pow]
      exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))
  have one (a : ℕ) (ha : a < 4 + K) (T : Finset α) (hT : ∀ j : Fin (4 + K), f T j = true ↔ (j : ℕ) = a) :
      Nat.ofBits (f T) = 2 ^ a := by
    refine ofBits_eq _ _ (Nat.pow_lt_pow_right (by norm_num) ha) fun j => ?_
    rw [tb1 a (by omega) j (by omega), Bool.eq_iff_iff, hT, decide_eq_true_iff]
  have fU (S : Finset α) (hS : S ⊆ U) (i : Fin (4 + K)) (k : ℕ) (hk : k < K) (hik : (i : ℕ) = 4 + k) :
      f S i ≠ true := fun h1 => by
    obtain ⟨a, b⟩ := (hf2 S i k hik).mp h1
    exact (e2 k hk b).1 (hS a)
  have encl (l : Fin 4) (hl : c l ≠ 0) : Nat.ofBits (f (V (pt l))) = vm4 c e l := by
    obtain ⟨hVU, hrpl⟩ := act l hl
    have hl4 := l.2
    have hv : vm4 c e l = match c l with | 0 => 0 | 1 => 2 ^ (l : ℕ) | y + 2 => 2 ^ (l : ℕ) + 2 ^ y := by
      rw [vm4, show Nat.blt l 4 = true from Nat.blt_eq.mpr hl4]; rfl
    rcases hc l with ⟨a, _⟩ | ⟨a, _, b⟩ | ⟨y, hy, a, _, b, b'⟩
    · exact absurd a hl
    · rw [hv, a]
      refine one l (by omega) _ fun j => ?_
      rcases ic j with ⟨m, hm⟩ | ⟨k, hk, hjk⟩
      · rw [hf1 _ j m hm, hm]
        constructor
        · rintro ⟨p1, p2⟩
          exact congrArg Fin.val (hr2 _ _ (b _ p1) (act m p2).2 hrpl |> fun h => hpt h)
        · intro p1
          obtain rfl := Fin.ext p1
          exact ⟨hxV _, hl⟩
      · exact iff_of_false (fU _ hVU j k hk hjk) (by omega)
    · rw [hv, a]
      refine two l y (by omega) y.2 (fun e => hy (Fin.ext e).symm) _ fun j => ?_
      rcases ic j with ⟨m, hm⟩ | ⟨k, hk, hjk⟩
      · rw [hf1 _ j m hm, hm, b, mem_insert, mem_singleton]
        constructor
        · rintro ⟨p1 | p1, _⟩
          · exact Or.inr (congrArg Fin.val (hpt p1))
          · exact Or.inl (congrArg Fin.val (hpt p1))
        · rintro (p1 | p1)
          · obtain rfl := Fin.ext p1
            exact ⟨Or.inr rfl, hl⟩
          · obtain rfl := Fin.ext p1
            exact ⟨Or.inl rfl, by rw [sing m b']; omega⟩
      · exact iff_of_false (fU _ hVU j k hk hjk) (by have := y.2; omega)
  have enck (k : ℕ) (hk : k < K) (hek : 2 ≤ e k) :
      Nat.ofBits (f (V (P k))) = vm4 c e (4 + k) ∧ V (P k) ⊆ insert (P k) U := by
    obtain ⟨h1, h2, h3⟩ := e2 k hk hek
    obtain ⟨i, h4, h5, h6⟩ := hh _ h2
    obtain ⟨p1, p2, p3⟩ := hP k hk
    have hv : vm4 c e (4 + k) = 2 ^ (4 + k) + 2 ^ (rho k) := by
      rw [vm4, show Nat.blt (4 + k) 4 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, cond_false,
        Nat.add_sub_cancel_left, h3, Nat.add_comm 2]
    have hi := i.2
    refine ⟨?_, ?_⟩
    · rw [hv]
      refine two (4 + k) (rho k) (by omega) (by omega) (by omega) _ fun j => ?_
      rcases ic j with ⟨m, hm⟩ | ⟨l, hl, hjl⟩
      · rw [hf1 _ j m hm, hm, p2, mem_insert, mem_singleton]
        constructor
        · rintro ⟨p4 | p4, _⟩
          · exact Or.inr (by rw [← h4, hpt (p4.trans h5.symm)])
          · exact absurd (p4 ▸ hptU m) h1
        · rintro (p4 | p4)
          · have := m.2; omega
          · obtain rfl : m = i := Fin.ext (p4.trans h4.symm)
            exact ⟨Or.inl h5, by rw [sing m (by rw [h5, h6])]; omega⟩
      · rw [hf2 _ j l hjl, hjl, p2, mem_insert, mem_singleton]
        constructor
        · rintro ⟨p4 | p4, p5⟩
          · refine absurd (p4 ▸ ?_) (e2 l hl p5).1
            exact h5 ▸ hptU i
          · exact Or.inl (by rw [hPi l hl k hk p4])
        · rintro (p4 | p4)
          · obtain rfl : l = k := by omega
            exact ⟨Or.inr rfl, hek⟩
          · omega
    · rw [p2]
      exact insert_subset (mem_insert_of_mem (h5 ▸ hptU i)) (singleton_subset_iff.mpr (mem_insert_self _ _))
  -- a set is inside `U` exactly when its code is less than 16
  have low (T : Finset α) (hT : T ∈ G) (hlt : Nat.ofBits (f T) < 16) : T ⊆ U := by
    rcases ((memG T).mp hT).2 with h1 | ⟨k, hk, hek, h1⟩
    · exact h1
    · intro x hx
      rcases mem_insert.mp (h1 hx) with rfl | h2
      · exfalso
        have h3 : f T ⟨4 + k, by omega⟩ = true := (hf2 T _ k rfl).mpr ⟨hx, hek⟩
        rw [← Nat.testBit_ofBits_lt (f T) (4 + k) (by omega), Nat.testBit_lt_two_pow] at h3
        · exact absurd h3 (by simp)
        · exact hlt.trans_le (show 2 ^ 4 ≤ 2 ^ (4 + k) from Nat.pow_le_pow_right (by norm_num) (by omega))
      · exact h2
  have high (T : Finset α) (k : ℕ) (hk : k < K) (hx : P k ∈ T) (hek : 2 ≤ e k) :
      ¬ Nat.ofBits (f T) < 16 := by
    intro hlt
    have h3 : f T ⟨4 + k, by omega⟩ = true := (hf2 T _ k rfl).mpr ⟨hx, hek⟩
    rw [← Nat.testBit_ofBits_lt (f T) (4 + k) (by omega), Nat.testBit_lt_two_pow] at h3
    · exact absurd h3 (by simp)
    · exact hlt.trans_le (show 2 ^ 4 ≤ 2 ^ (4 + k) from Nat.pow_le_pow_right (by norm_num) (by omega))
  have key := transfer G ((memG _).mpr ⟨h0, Or.inl (empty_subset _)⟩) (fun S hS T hT => by
      obtain ⟨a, b⟩ := (memG S).mp hS
      refine (memG _).mpr ⟨hD S a T ((memG T).mp hT).1, ?_⟩
      rcases b with b | ⟨k, hk, hek, b⟩
      · exact Or.inl (inter_subset_left.trans b)
      · exact Or.inr ⟨k, hk, hek, inter_subset_left.trans b⟩) f
    (fun i => by simp only [f, notMem_empty, decide_false, Bool.false_and]; split_ifs <;> rfl)
    (fun S T i => by
      rw [Bool.eq_iff_iff, Bool.and_eq_true]
      rcases ic i with ⟨m, hm⟩ | ⟨k, hk, hjk⟩
      · rw [hf1 _ i m hm, hf1 _ i m hm, hf1 _ i m hm, mem_inter]; tauto
      · rw [hf2 _ i k hjk, hf2 _ i k hjk, hf2 _ i k hjk, mem_inter]; tauto)
    (fun S hS T hT h => (sub S T hS hT fun i hi => h i ▸ hi).antisymm (sub T S hT hS fun i hi => h i ▸ hi))
    (fun T => bif Nat.blt T 16 then outs K e else 0) (fun T => bif Nat.blt T 16 then 0 else 1) (vm4 c e)
    [] [] (ord4 K)
    (fun i hi => by
      rcases ic ⟨i, hi⟩ with ⟨m, hm⟩ | ⟨k, hk, hik⟩
      · obtain rfl : i = m := hm
        by_cases h1 : c m = 0
        · left
          rw [vm4, show Nat.blt m 4 = true from Nat.blt_eq.mpr m.2, h1]; rfl
        · exact Or.inr ⟨V (pt m), (memG _).mpr ⟨hVD _, Or.inl (act m h1).1⟩, encl m h1⟩
      · obtain rfl : i = 4 + k := hik
        by_cases h1 : 2 ≤ e k
        · obtain ⟨a, b⟩ := enck k hk h1
          exact Or.inr ⟨V (P k), (memG _).mpr ⟨hVD _, Or.inr ⟨k, hk, h1, b⟩⟩, a⟩
        · left
          rw [vm4, show Nat.blt (4 + k) 4 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, cond_false,
            Nat.add_sub_cancel_left]
          rcases (by omega : e k = 0 ∨ e k = 1) with h2 | h2 <;> rw [h2])
    (fun x hx => absurd hx (by simp)) (fun x hx => absurd hx (by simp))
    (fun T hT i hi => by
      have fin (x : α) (hx : x ∈ T) (v : ℕ) (h1 : Nat.ofBits (f (V x)) = v) (h2 : f (V x) i = true) :
          v ≠ 0 ∧ ∀ j, v.testBit j = true → (Nat.ofBits (f T)).testBit j = true := by
        have hsubT := hmin _ T ((memG T).mp hT).1 hx
        subst h1
        refine ⟨fun e => ?_, fun j hj => ?_⟩
        · rw [← Nat.testBit_ofBits_lt (f (V x)) i i.2] at h2
          change (Nat.ofBits (f (V x))).testBit i = true at h2
          rw [e] at h2
          simp at h2
        · by_cases hj5 : j < 4 + K
          · rw [Nat.testBit_ofBits_lt _ _ hj5] at hj ⊢
            rcases ic ⟨j, hj5⟩ with ⟨m, hm⟩ | ⟨k, hk, hjk⟩
            · rw [hf1 _ _ m hm] at hj ⊢
              exact ⟨hsubT hj.1, hj.2⟩
            · rw [hf2 _ _ k hjk] at hj ⊢
              exact ⟨hsubT hj.1, hj.2⟩
          · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hj5)] at hj
            exact absurd hj (by simp)
      rcases ic i with ⟨m, hm⟩ | ⟨k, hk, hik⟩
      · obtain ⟨a, b⟩ := (hf1 T i m hm).mp hi
        rw [hm]
        exact fin _ a _ (encl m b) ((hf1 _ i m hm).mpr ⟨hxV _, b⟩)
      · obtain ⟨a, b⟩ := (hf2 T i k hik).mp hi
        rw [hik]
        exact fin _ a _ (enck k hk b).1 ((hf2 _ i k hik).mpr ⟨hxV _, b⟩))
    (fun T hT hp => by
      have hge : ¬ Nat.ofBits (f T) < 16 := by
        intro hlt
        simp only [Nat.blt_eq.mpr hlt, cond_true] at hp
        omega
      have hnU : ¬ T ⊆ U := by
        intro hTU
        apply hge
        have : Nat.ofBits (f T) < 2 ^ 4 := by
          refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
          by_cases hj5 : j < 4 + K
          · rw [Nat.testBit_ofBits_lt _ _ hj5]
            exact Bool.not_eq_true _ ▸ fU T hTU ⟨j, hj5⟩ (j - 4) (by omega) (by simp only; omega)
          · exact Nat.testBit_ofBits_ge _ _ (not_lt.mp hj5)
        simpa using this
      obtain ⟨k, hk, hek, hTk⟩ := (((memG T).mp hT).2).resolve_left hnU
      have hPT : P k ∈ T := by
        by_contra h1
        exact hnU fun x hx => (mem_insert.mp (hTk hx)).resolve_left fun e => h1 (e ▸ hx)
      have hTD := ((memG T).mp hT).1
      -- split the code
      have hbit : ∀ j, 4 ≤ j → (Nat.ofBits (f T)).testBit j = decide (j = 4 + k) := by
        intro j hj
        by_cases hj5 : j < 4 + K
        · rw [Nat.testBit_ofBits_lt _ _ hj5, Bool.eq_iff_iff, hf2 T ⟨j, hj5⟩ (j - 4) (by simp only; omega),
            decide_eq_true_iff]
          constructor
          · rintro ⟨a, b⟩
            rcases mem_insert.mp (hTk a) with a | a
            · have := hPi _ (by omega) _ hk a; omega
            · exact absurd a (e2 _ (by omega) b).1
          · intro a
            have : j - 4 = k := by omega
            rw [this]; exact ⟨hPT, hek⟩
        · rw [Nat.testBit_ofBits_ge _ _ (not_lt.mp hj5)]
          symm; rw [decide_eq_false_iff_not]; omega
      have hdiv : Nat.ofBits (f T) / 2 ^ 4 = 2 ^ k := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_div_two_pow, hbit _ (by omega), Nat.testBit_two_pow]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        omega
      have hmod := Nat.div_add_mod (Nat.ofBits (f T)) (2 ^ 4)
      rw [hdiv] at hmod
      have hne : Nat.ofBits (f T) % 2 ^ 4 ≠ 0 := by
        obtain ⟨_, q2, q3⟩ := e2 k hk hek
        obtain ⟨i, q4, q5, q6⟩ := hh _ q2
        have hJT : J (rho k) ∈ T := hmin _ T hTD hPT (by rw [(hP k hk).2.1]; exact mem_insert_self _ _)
        have hi := i.2
        have q7 : f T ⟨i, by omega⟩ = true :=
          (hf1 T _ i rfl).mpr ⟨q5 ▸ hJT, by rw [sing i (by rw [q5, q6])]; omega⟩
        rw [← Nat.testBit_ofBits_lt (f T) i (by omega)] at q7
        intro h1
        have q8 : (Nat.ofBits (f T) % 2 ^ 4).testBit i = true := by
          rw [Nat.testBit_mod_two_pow, q7, Bool.and_true, decide_eq_true_iff]; exact hi
        rw [h1] at q8
        simp at q8
      rw [← hmod, ← pow_add]
      exact ord4_all K hK _ (Nat.mod_lt _ (by norm_num)) k hk hne)
    (fun H h1 _ h3 h4 h5 => shot_spec K hK (outs K e) _ (cand4 K c e) H h1 h3 h4 (fun T hT h16 => h5 T hT (by
      rw [show Nat.blt T 16 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega]
      exact Nat.one_pos)) (fun T hT => (List.mem_filter.mp hT).1) hrun')
  -- count both sides
  have houts : outs K e = ((range K).filter fun k => P k ∉ U).card := by
    rw [outs, length_filter_range]
    congr 1
    refine filter_congr fun k hk => ?_
    have hk := mem_range.mp hk
    rw [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff, he k hk]
    split_ifs with a b
    · simp [a]
    · simp [a]
    · simp [a]
  rw [← houts]
  calc ∑ k ∈ (range K).filter (fun k => P k ∉ U), (D.filter (fun T => T ⊆ insert (P k) U ∧ P k ∈ T)).card
      ≤ ∑ T ∈ G, (bif Nat.blt (Nat.ofBits (f T)) 16 then 0 else 1) := by
        rw [← card_biUnion]
        · refine le_trans (card_le_card (t := G.filter fun T => ¬ Nat.ofBits (f T) < 16) ?_) ?_
          · intro T hT
            obtain ⟨k, hk, hT⟩ := mem_biUnion.mp hT
            obtain ⟨hk, hkU⟩ := mem_filter.mp hk
            have hk := mem_range.mp hk
            obtain ⟨a, b, b'⟩ := mem_filter.mp hT
            have hek : 2 ≤ e k := by
              rw [he k hk, if_neg hkU]
              cases h1 : h (rho k)
              · exfalso
                have h2 := hmin _ T a b' (show J (rho k) ∈ V (P k) by rw [(hP k hk).2.1]; exact mem_insert_self _ _)
                rcases mem_insert.mp (b h2) with h3 | h3
                · exact (hP k hk).1 h3.symm
                · exact hh' k hk h1 h3
              · simp
            exact mem_filter.mpr ⟨(memG T).mpr ⟨a, Or.inr ⟨k, hk, hek, b⟩⟩, high T k hk b' hek⟩
          · rw [card_eq_sum_ones, sum_filter]
            refine sum_le_sum fun T _ => ?_
            by_cases h1 : Nat.ofBits (f T) < 16
            · simp [h1]
            · rw [if_pos h1, show Nat.blt (Nat.ofBits (f T)) 16 = false by
                rw [← Bool.not_eq_true, Nat.blt_eq]; exact h1]
              exact le_rfl
        · intro k hk l hl hkl
          rw [Function.onFun, disjoint_left]
          intro T h1 h2
          obtain ⟨hk, hkU⟩ := mem_filter.mp hk
          obtain ⟨hl, hlU⟩ := mem_filter.mp hl
          obtain ⟨_, a, _⟩ := mem_filter.mp h1
          obtain ⟨_, _, b⟩ := mem_filter.mp h2
          rcases mem_insert.mp (a b) with h3 | h3
          · exact hkl (hPi l (mem_range.mp hl) k (mem_range.mp hk) h3).symm
          · exact hlU h3
    _ ≤ ∑ T ∈ G, (bif Nat.blt (Nat.ofBits (f T)) 16 then outs K e else 0) := key
    _ ≤ outs K e * (D.filter (· ⊆ U)).card := by
        have : ∀ T ∈ G, (bif Nat.blt (Nat.ofBits (f T)) 16 then outs K e else 0) ≤
            if T ⊆ U then outs K e else 0 := by
          intro T hT
          by_cases h1 : Nat.ofBits (f T) < 16
          · rw [if_pos (low T hT h1), Nat.blt_eq.mpr h1]; exact le_rfl
          · rw [show Nat.blt (Nat.ofBits (f T)) 16 = false by
                rw [← Bool.not_eq_true, Nat.blt_eq]; exact h1]
            exact Nat.zero_le _
        refine (sum_le_sum this).trans ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        refine Nat.mul_le_mul_left _ (card_le_card fun T hT => ?_)
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨((memG T).mp a).1, b⟩

/-! ### Averaging -/

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

/-- Local weighted averages give one good point. -/
private theorem average {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (W : Fin n → ℕ) (k0 : Fin n) (hk0 : 0 < W k0)
    (h : ∀ B : Finset (Fin n), B.card = m →
      ∑ k ∈ Bᶜ, W k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card ≤
        ∑ k ∈ Bᶜ, W k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  by_contra hno
  push_neg at hno
  simp only [sum_out, sum_in] at hno
  have h1 := sum_lt_sum (s := (univ : Finset (Fin n)))
    (fun k _ => mul_le_mul_of_nonneg_left (hno k).le (Nat.cast_nonneg (α := ℝ) (W k)))
    ⟨k0, mem_univ _, mul_lt_mul_of_pos_left (hno k0) (Nat.cast_pos.mpr hk0)⟩
  refine absurd h1 (not_lt.mpr ?_)
  simp only [mul_sum, mul_ite, mul_zero, ← mul_assoc]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Fin n)).powersetCard m)]
  refine sum_le_sum fun B hB => ?_
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hc B)
  exact_mod_cast h B (mem_powersetCard.mp hB).2

/-- Multiplication by the weight of `p` moves `p` into the `m`-subset. -/
private theorem reindex {n m : ℕ} (x : Fin n → ℝ) (p : Fin n) (g : Finset (Fin n) → ℕ) :
    x p * (∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if p ∈ Bᶜ then (g Bᶜ : ℝ) * ∏ i ∈ B, x i else 0) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
        if p ∉ Bᶜ then (g (insert p Bᶜ) : ℝ) * ∏ i ∈ B, x i else 0 := by
  classical
  rw [← sum_filter, ← sum_filter, mul_sum]
  refine sum_nbij' (insert p) (·.erase p) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨a, b⟩ := mem_filter.mp hB
    have b := mem_compl.mp b
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp⟩
    rw [card_insert_of_notMem b, (mem_powersetCard.mp a).2]
  · intro B hB
    obtain ⟨a, b⟩ := mem_filter.mp hB
    have b : p ∈ B := by simpa using b
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp⟩
    rw [card_erase_of_mem b, (mem_powersetCard.mp a).2, Nat.add_sub_cancel]
  · intro B hB
    exact erase_insert (mem_compl.mp (mem_filter.mp hB).2)
  · intro B hB
    exact insert_erase (by simpa using (mem_filter.mp hB).2)
  · intro B hB
    have b := mem_compl.mp (mem_filter.mp hB).2
    have e : insert p (insert p B)ᶜ = Bᶜ := by
      ext y
      simp only [mem_insert, mem_compl, not_or]
      constructor
      · rintro (rfl | h)
        · exact b
        · exact h.2
      · intro h
        by_cases hy : y = p
        · exact Or.inl hy
        · exact Or.inr ⟨hy, h⟩
    rw [e, prod_insert b]
    ring

/-- The average with weight `x p` over some points `P k`. -/
private theorem averageP {n m : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hn : n = m + 5) (K : ℕ) (hK : 0 < K) (P : ℕ → Fin n)
    (h : ∀ U : Finset (Fin n), U.card = 4 →
      ∑ k ∈ (range K).filter (fun k => P k ∉ U),
        ((F.image compl).filter (fun T => T ⊆ insert (P k) U ∧ P k ∈ T)).card ≤
      ((range K).filter fun k => P k ∉ U).card * ((F.image compl).filter (· ⊆ U)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  by_contra hno
  push_neg at hno
  simp only [sum_out F m (fun B => ∏ i ∈ B, x i), sum_in F m (fun B => ∏ i ∈ B, x i)] at hno
  have h1 := sum_lt_sum_of_nonempty (s := range K) ⟨0, mem_range.mpr hK⟩
    (fun k _ => mul_lt_mul_of_pos_left (hno (P k)) (hx (P k)))
  refine absurd h1 (not_lt.mpr ?_)
  have r1 (k : ℕ) := reindex (m := m) x (P k) fun U => ((F.image compl).filter (fun T => T ⊆ U ∧ P k ∈ T)).card
  have r2 (k : ℕ) := reindex (m := m) x (P k) fun U => ((F.image compl).filter (fun T => T ⊆ U ∧ P k ∉ T)).card
  simp only [r1, r2]
  rw [sum_comm, sum_comm (s := range K)]
  refine sum_le_sum fun B hB => ?_
  rw [← sum_filter, ← sum_filter, ← sum_mul, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => (hx i).le)
  have hBc : Bᶜ.card = 4 := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hB).2]; omega
  have h2 := h Bᶜ hBc
  have h3 : ∑ k ∈ (range K).filter (fun k => P k ∉ Bᶜ),
      ((F.image compl).filter (fun T => T ⊆ insert (P k) Bᶜ ∧ P k ∉ T)).card =
      ((range K).filter fun k => P k ∉ Bᶜ).card * ((F.image compl).filter (· ⊆ Bᶜ)).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun k hk => ?_
    congr 1
    refine filter_congr fun T _ => ?_
    constructor
    · rintro ⟨a, b⟩ y hy
      exact (mem_insert.mp (a hy)).resolve_left fun e => b (e ▸ hy)
    · intro a
      exact ⟨a.trans (subset_insert _ _), fun b => (mem_filter.mp hk).2 (a b)⟩
  rw [← h3] at h2
  exact_mod_cast h2

private theorem enum {α : Type*} [DecidableEq α] {N : ℕ} (U : Finset α) (hU : U.card = N) (J : ℕ → α)
    (G : ℕ) (hJ : ∀ a < G, ∀ b < G, J a = J b → a = b) :
    ∃ pt : Fin N → α, Function.Injective pt ∧ univ.image pt = U ∧
      ∀ i : Fin N, (i : ℕ) < G → J i ∈ U → pt i = J i := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin N) (t := U) (by simp [hU])
    (s := univ.filter fun i : Fin N => (i : ℕ) < G ∧ J i ∈ U) (f := fun i => J i)
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hi).2.2)
    (by
      intro a ha b hb h
      have ha := (mem_filter.mp ha).2.1
      have hb := (mem_filter.mp hb).2.1
      exact Fin.ext (hJ _ ha _ hb h))
  refine ⟨fun i => g i, fun a b h => g.injective (Subtype.ext h), ?_, fun i h1 h2 =>
    hg i (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact (g i).2
  · intro hy
    exact mem_image.mpr ⟨g.symm ⟨y, hy⟩, mem_univ _, by simp⟩

/-! ### Pendants of several roots -/

private theorem of_chk4 (K : ℕ) (rho : ℕ → ℕ) (h o : ℕ → Bool) (hchk : chk4 K rho h o = true)
    (a b c d : ℕ) (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6)
    (hok : ok4 K rho h (sel a b c d 0) (ex rho h o) = true) :
    run4 K (sel a b c d 0) (ex rho h o) = true := by
  have hcs : ∀ v < 6, v ∈ cs := by decide
  have h1 := List.all_eq_true.mp hchk a (hcs a ha)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exfalso
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [ok4, Bool.and_eq_true, Bool.and_eq_true] at hok
    have h2 := List.all_eq_true.mp hok.1.1 0 (by decide)
    rw [h1.1] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    have h3 : Nat.beq a 1 = true := h2.1
    rw [h1.2] at h3
    exact absurd h3 (by simp)
  · have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 b (hcs b hb)) c
      (hcs c hc)) d (hcs d hd)
    rw [hok] at h2
    simpa using h2

private theorem several {n m : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hn : n = m + 5) (D : Finset (Finset (Fin n))) (hDF : D = F.image compl) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : Fin n → Finset (Fin n)) (hVD : ∀ x, V x ∈ D)
    (hxV : ∀ x, x ∈ V x) (hmin : ∀ x, ∀ T ∈ D, x ∈ T → V x ⊆ T)
    (hty : ∀ x, (∀ y ∈ V x, V y = V x) ∨ ∃ r, r ≠ x ∧ V x = {r, x} ∧ V r = {r})
    (rp : Fin n → Prop) (hr1 : ∀ x, ∃ y, V y = V x ∧ rp y) (hr2 : ∀ x y, V x = V y → rp x → rp y → x = y)
    (K G : ℕ) (hK0 : 0 < K) (hK : K < 5) (hG : G < 4) (rho : ℕ → ℕ) (hrho : ∀ k < K, rho k < G)
    (J P : ℕ → Fin n) (hJ : ∀ a < G, ∀ b < G, J a = J b → a = b)
    (hJV : ∀ a < G, V (J a) = {J a})
    (hPi : ∀ k < K, ∀ l < K, P k = P l → k = l)
    (hP : ∀ k < K, P k ≠ J (rho k) ∧ V (P k) = {J (rho k), P k})
    (htab : ∀ h0 h1 h2 o0 o1 o2 o3 : Bool, (h2 = true → 2 < G) → (o3 = true → 3 < K) →
      chk4 K rho (sb h0 h1 h2 false) (sb o0 o1 o2 o3) = true) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  refine averageP F x hx hn K hK0 P fun U hU => ?_
  rw [← hDF]
  obtain ⟨pt, h1, h2, h3⟩ := enum U hU J G hJ
  let h : ℕ → Bool := fun g => decide (g < G ∧ J g ∈ U)
  let o : ℕ → Bool := fun k => decide (k < K ∧ P k ∉ U)
  have eh : h = sb (h 0) (h 1) (h 2) false := by
    funext g
    match g with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => simp only [h, sb, decide_eq_false_iff_not]; omega
    | g + 4 => simp only [h, sb, decide_eq_false_iff_not]; omega
  have eo : o = sb (o 0) (o 1) (o 2) (o 3) := by
    funext g
    match g with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | g + 4 => simp only [o, sb, decide_eq_false_iff_not]; omega
  have hchk : chk4 K rho h o = true := by
    rw [eh, eo]
    refine htab _ _ _ _ _ _ _ (fun a => ?_) (fun a => ?_)
    · exact (of_decide_eq_true a).1
    · exact (of_decide_eq_true a).1
  refine local4 D h0 hD V hVD hxV hmin hty rp hr1 hr2 K hK rho (fun k hk => by have := hrho k hk; omega) J P hPi
    (fun k hk => ⟨(hP k hk).1, (hP k hk).2, hJV _ (hrho k hk)⟩) U pt h1 h2 h (fun g hg => ?_) (fun k hk hf hU' => ?_)
    o (fun k hk => ?_) (of_chk4 K rho h o hchk)
  · obtain ⟨a, b⟩ := of_decide_eq_true hg
    exact ⟨⟨g, by omega⟩, rfl, h3 ⟨g, by omega⟩ a b, hJV g a⟩
  · exact of_decide_eq_false hf ⟨hrho k hk, hU'⟩
  · simp only [o, decide_eq_true_iff, hk, true_and]

/-! ### Constant weights: one root, or two roots with few pendants -/

private theorem tabA {c : ℕ → ℕ} (hc : c = sel (c 0) (c 1) (c 2) (c 3) (c 4))
    (h : (c 0 = 3 ∧ ∀ i < 5, i ≠ 0 → c i ∈ [0, 1, 2, 5]) ∨ ∀ i < 5, c i ∈ [0, 1, 2]) :
    run5 wA true c = true := by
  rcases h with ⟨h0, h⟩ | h
  · have h1 := h 1 (by omega) (by omega)
    have h2 := h 2 (by omega) (by omega)
    have h3 := h 3 (by omega) (by omega)
    have h4 := h 4 (by omega) (by omega)
    rw [hc, h0]
    have t : chkA1 (c 1) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with e | e | e | e <;> rw [e]
      · exact a1_0
      · exact a1_1
      · exact a1_2
      · exact a1_5
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t _ h2) _ h3) _ h4
  · have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    have h4 := h 4 (by omega)
    rw [hc]
    have t : chkA2 (c 0) (c 1) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
      rcases h0 with e | e | e <;> rcases h1 with e' | e' | e' <;> rw [e, e']
      · exact a2_00
      · exact a2_01
      · exact a2_02
      · exact a2_10
      · exact a2_11
      · exact a2_12
      · exact a2_20
      · exact a2_21
      · exact a2_22
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t _ h2) _ h3) _ h4

private theorem tabB {c : ℕ → ℕ} (hc : c = sel (c 0) (c 1) (c 2) (c 3) (c 4))
    (h0 : c 0 ∈ [0, 1, 3, 6]) (h1 : c 1 ∈ [0, 1, 4, 5]) (h : ∀ i < 5, 2 ≤ i → c i ∈ [0, 1, 5, 6])
    (hok : okB c = true) : run5 wB false c = true := by
  have h2 := h 2 (by omega) (by omega)
  have h3 := h 3 (by omega) (by omega)
  have h4 := h 4 (by omega) (by omega)
  have t : chkB (c 0) (c 1) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    rcases h0 with e | e | e | e <;> rcases h1 with e' | e' | e' | e' <;> rw [e, e']
    · exact b_00
    · exact b_01
    · exact b_04
    · exact b_05
    · exact b_10
    · exact b_11
    · exact b_14
    · exact b_15
    · exact b_30
    · exact b_31
    · exact b_34
    · exact b_35
    · exact b_60
    · exact b_61
    · exact b_64
    · exact b_65
  have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t _ h2) _ h3) _ h4
  rw [← hc, hok] at r
  simpa using r

/-- Shared part of the two constant-weight cases. -/
private theorem constant {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hcn : ∀ B, 0 ≤ c B) (hn : n = m + 5) (D : Finset (Finset (Fin n))) (hDF : D = F.image compl)
    (h0 : ∅ ∈ D) (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : Fin n → Finset (Fin n)) (hVD : ∀ x, V x ∈ D)
    (hxV : ∀ x, x ∈ V x) (hmin : ∀ x, ∀ T ∈ D, x ∈ T → V x ⊆ T) (j0 j1 : Fin n) (hj : j0 ≠ j1)
    (hV0 : V j0 = {j0}) (ty : Fin n → ℕ) (w : ℕ → ℕ) (ban : Bool) (hw0 : w 0 = 0) (hw3 : 0 < w 3)
    (ht : ∀ x, ty x ≤ 6)
    (ht0 : ty j0 = 3) (h3 : ∀ x, ty x = 3 → x = j0) (h4 : ∀ x, ty x = 4 → x = j1)
    (hs : ∀ x, ty x ≠ 0 → ty x ≤ 4 → ∀ y ∈ V x, ty y ≠ 0 → y = x)
    (h5 : ∀ x, ty x = 5 → V x = {j0, x}) (h6 : ∀ x, ty x = 6 → V x = {j1, x} ∧ ty j1 = 4)
    (hrep : ∀ x, ∃ y, V y = V x ∧ ty y ≠ 0)
    (hq : ∀ x, ty x = 2 → insert j0 (V x) ∈ D)
    (hb : ban = true → ∀ x, ty x = 1 → insert j0 (V x) ∉ D)
    (hrun : ∀ (pt : Fin 5 → Fin n) (c : ℕ → ℕ), Function.Injective pt →
      c = sel (c 0) (c 1) (c 2) (c 3) (c 4) → (∀ i : Fin 5, c i = 0 ∨ c i = ty (pt i)) →
      (∀ i : Fin 5, c i = 3 → i = 0) → (∀ i : Fin 5, c i = 4 → i = 1) →
      (∀ i : Fin 5, c i = 5 → c 0 = 3 ∧ i ≠ 0) → (∀ i : Fin 5, c i = 6 → c 1 = 4 ∧ i ≠ 1) →
      run5 w ban c = true) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  refine average F c hcn (fun k => w (ty k)) j0 (by rw [ht0]; exact hw3) fun B hB => ?_
  rw [← hDF]
  have hQc : Bᶜ.card = 5 := by rw [card_compl, Fintype.card_fin, hB]; omega
  obtain ⟨pt, p1, p2, p3⟩ := enum Bᶜ hQc (fun g => if g = 0 then j0 else j1) 2 (by
    intro a ha b hb h
    by_cases a0 : a = 0 <;> by_cases b0 : b = 0
    · omega
    · rw [if_pos a0, if_neg b0] at h; exact absurd h hj
    · rw [if_neg a0, if_pos b0] at h; exact absurd h.symm hj
    · omega)
  have hp0 : j0 ∈ Bᶜ → pt 0 = j0 := fun h => p3 0 (by norm_num) h
  have hp1 : j1 ∈ Bᶜ → pt 1 = j1 := fun h => p3 1 (by norm_num) h
  let c' : Fin 5 → ℕ := fun i => if V (pt i) ⊆ Bᶜ then ty (pt i) else 0
  let d : ℕ → ℕ := sel (c' 0) (c' 1) (c' 2) (c' 3) (c' 4)
  have hd (i : Fin 5) : d i = if V (pt i) ⊆ Bᶜ then ty (pt i) else 0 := by fin_cases i <;> rfl
  have hd1 (i : Fin 5) (h : V (pt i) ⊆ Bᶜ) : d i = ty (pt i) := by rw [hd, if_pos h]
  have hd2 (i : Fin 5) (h : ¬ V (pt i) ⊆ Bᶜ) : d i = 0 := by rw [hd, if_neg h]
  have act (i : Fin 5) (h : d i ≠ 0) : V (pt i) ⊆ Bᶜ ∧ d i = ty (pt i) := by
    by_cases h' : V (pt i) ⊆ Bᶜ
    · exact ⟨h', hd1 i h'⟩
    · exact absurd (hd2 i h') h
  have hptQ (i : Fin 5) : pt i ∈ Bᶜ := p2 ▸ mem_image_of_mem pt (mem_univ i)
  refine local5 D h0 hD V hVD hxV hmin j0 j1 hV0 ty w ban hw0 ht ht0 h3 h4 hs h5 h6 hrep hq hb Bᶜ pt p1 p2
    hp0 hp1 d hd1 hd2 (hrun pt d p1 rfl (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_))
  · by_cases h : d i = 0
    · exact Or.inl h
    · exact Or.inr (act i h).2
  · have e := h3 _ ((act i (by omega)).2 ▸ hi)
    exact p1 (e.trans (hp0 (e ▸ hptQ i)).symm)
  · have e := h4 _ ((act i (by omega)).2 ▸ hi)
    exact p1 (e.trans (hp1 (e ▸ hptQ i)).symm)
  · obtain ⟨a, b⟩ := act i (by omega)
    have e := h5 _ (b ▸ hi)
    have hjQ : j0 ∈ Bᶜ := a (by rw [e]; exact mem_insert_self _ _)
    have r := hp0 hjQ
    have r3 : d 0 = 3 := by
      have := hd1 0 (by rw [r, hV0]; exact singleton_subset_iff.mpr hjQ)
      rw [r, ht0] at this
      exact this
    refine ⟨r3, fun h => ?_⟩
    rw [h] at hi
    change d 0 = 5 at hi
    omega
  · obtain ⟨a, b⟩ := act i (by omega)
    obtain ⟨e, e'⟩ := h6 _ (b ▸ hi)
    have hjV : j1 ∈ V (pt i) := by rw [e]; exact mem_insert_self _ _
    have r := hp1 (a hjV)
    have r3 : d 1 = 4 := by
      have := hd1 1 (by rw [r]; exact (hmin _ _ (hVD _) hjV).trans a)
      rw [r, e'] at this
      exact this
    refine ⟨r3, fun h => ?_⟩
    rw [h] at hi
    change d 1 = 6 at hi
    omega

/-! ### The case split -/

private theorem final {n m : ℕ} (hn : n = m + 5) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (D : Finset (Finset (Fin n))) (hDF : D = F.image compl) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : Fin n → Finset (Fin n)) (hVD : ∀ x, V x ∈ D)
    (hxV : ∀ x, x ∈ V x) (hmin : ∀ x, ∀ T ∈ D, x ∈ T → V x ⊆ T)
    (hty : ∀ x, (∀ y ∈ V x, V y = V x) ∨ ∃ r, r ≠ x ∧ V x = {r, x} ∧ V r = {r})
    (hpend : ∃ j p, j ≠ p ∧ V p = {j, p} ∧ V j = {j}) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  have hcn (B : Finset (Fin n)) : 0 ≤ ∏ i ∈ B, x i := prod_nonneg fun i _ => (hx i).le
  -- `pd r y`: the point `y` is a pendant of the root `r`.
  let pd : Fin n → Fin n → Prop := fun r y => r ≠ y ∧ V y = {r, y} ∧ V r = {r}
  have pdu (r s y : Fin n) (h1 : pd r y) (h2 : pd s y) : r = s := by
    have : r ∈ V y := by rw [h1.2.1]; exact mem_insert_self _ _
    rw [h2.2.1, mem_insert, mem_singleton] at this
    exact this.resolve_right h1.1
  have pdr (r s y : Fin n) (h1 : pd r y) (h2 : V y = {y}) : False := by
    have : r ∈ V y := by rw [h1.2.1]; exact mem_insert_self _ _
    rw [h2, mem_singleton] at this
    exact h1.1 this
  let at' : Fin n → Prop := fun y => (∀ z ∈ V y, V z = V y) ∧ ∀ z ∈ V y, y ≤ z
  let rp : Fin n → Prop := fun y => (∃ r, pd r y) ∨ at' y
  have hr1 : ∀ x, ∃ y, V y = V x ∧ rp y := by
    intro y
    rcases hty y with h | ⟨r, h1, h2, h3⟩
    · have hne : (V y).Nonempty := ⟨y, hxV y⟩
      have hm := min'_mem (V y) hne
      have e := h _ hm
      refine ⟨(V y).min' hne, e, Or.inr ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
      · rw [e] at hz ⊢; exact h z hz
      · rw [e] at hz; exact min'_le _ _ hz
    · exact ⟨y, rfl, Or.inl ⟨r, h1, h2, h3⟩⟩
  have hpa (r y z : Fin n) (h : pd r y) (e : V y = V z) (h2 : ∀ u ∈ V z, V u = V z) : False := by
    have h3 : r ∈ V z := by rw [← e, h.2.1]; exact mem_insert_self _ _
    have h4 := h2 r h3
    rw [← e] at h4
    have : y ∈ V r := h4 ▸ hxV y
    rw [h.2.2, mem_singleton] at this
    exact h.1 this.symm
  have hr2 : ∀ x y, V x = V y → rp x → rp y → x = y := by
    rintro y z e (⟨r, h⟩ | h) (⟨s, h'⟩ | h')
    · by_contra hne
      have h1 : y ∈ V z := e ▸ hxV y
      rw [h'.2.1, mem_insert, mem_singleton] at h1
      have h2 := h1.resolve_right hne
      exact pdr r s y h (h2 ▸ h'.2.2)
    · exact (hpa r y z h e h'.1).elim
    · exact (hpa s z y h' e.symm h.1).elim
    · exact le_antisymm (h.2 z (e ▸ hxV z)) (h'.2 y (e ▸ hxV y))
  have rps (y : Fin n) (h : V y = {y}) : rp y := by
    refine Or.inr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [h, mem_singleton] at hz; rw [hz]
    · rw [h, mem_singleton] at hz; rw [hz]
  have hsev := several F x hx hn D hDF h0 hD V hVD hxV hmin hty rp hr1 hr2
  -- Three distinct roots.
  by_cases c3 : ∃ a b c p q r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pd a p ∧ pd b q ∧ pd c r
  · obtain ⟨a, b, c, p, q, r, ab, ac, bc, hp, hq, hr⟩ := c3
    have pq : p ≠ q := fun e => ab (pdu a b p hp (e ▸ hq))
    have pr : p ≠ r := fun e => ac (pdu a c p hp (e ▸ hr))
    have qr : q ≠ r := fun e => bc (pdu b c q hq (e ▸ hr))
    refine hsev 3 3 (by omega) (by omega) (by omega) rA (fun k hk => ?_)
      (fun g => match g with | 0 => a | 1 => b | _ => c) (fun g => match g with | 0 => p | 1 => q | _ => r)
      ?_ ?_ ?_ ?_ ?_
    · interval_cases k <;> decide
    · intro u hu v hv h
      interval_cases u <;> interval_cases v <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · intro u hu
      interval_cases u
      · exact hp.2.2
      · exact hq.2.2
      · exact hr.2.2
    · intro u hu v hv h
      interval_cases u <;> interval_cases v <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · intro u hu
      interval_cases u
      · exact ⟨hp.1.symm, hp.2.1⟩
      · exact ⟨hq.1.symm, hq.2.1⟩
      · exact ⟨hr.1.symm, hr.2.1⟩
    · intro h0 h1 h2 o0 o1 o2 o3 _ e3
      have : o3 = false := by by_contra h; have := e3 (by simpa using h); omega
      subst this
      exact tabTA h0 h1 h2 o0 o1 o2
  -- Four pendants with two roots.
  have four (rho : ℕ → ℕ) (hrho : ∀ k < 4, rho k < 2)
      (htab : ∀ h0 h1 o0 o1 o2 o3 : Bool, chk4 4 rho (sb h0 h1 false false) (sb o0 o1 o2 o3) = true)
      (J P : ℕ → Fin n) (hJ : J 0 ≠ J 1) (hP : ∀ k < 4, pd (J (rho k)) (P k))
      (hPi : ∀ k < 4, ∀ l < 4, P k = P l → k = l) (hJ1 : V (J 0) = {J 0}) (hJ2 : V (J 1) = {J 1}) :
      ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
    refine hsev 4 2 (by omega) (by omega) (by omega) rho hrho J P ?_ ?_ hPi
      (fun k hk => ⟨(hP k hk).1.symm, (hP k hk).2.1⟩) ?_
    · intro u hu v hv h
      interval_cases u <;> interval_cases v <;> first | rfl | exact absurd h hJ | exact absurd h.symm hJ
    · intro u hu
      interval_cases u
      · exact hJ1
      · exact hJ2
    · intro h0 h1 h2 o0 o1 o2 o3 e2 _
      have : h2 = false := by by_contra h; have := e2 (by simpa using h); omega
      subst this
      exact htab h0 h1 o0 o1 o2 o3
  let S : Fin n → Finset (Fin n) := fun r => univ.filter (pd r)
  have memS (r y : Fin n) : y ∈ S r ↔ pd r y := by simp [S]
  have neS (a b y z : Fin n) (hab : a ≠ b) (hy : y ∈ S a) (hz : z ∈ S b) : y ≠ z := fun e =>
    hab (pdu a b y ((memS _ _).mp hy) (e ▸ (memS _ _).mp hz))
  -- two roots, at most two pendants of the first and one of the second
  have small (a b : Fin n) (hab : a ≠ b) (ha : V a = {a}) (hb : V b = {b})
      (hall : ∀ r y, pd r y → r = a ∨ r = b) (h2 : (S a).card ≤ 2) (h1 : (S b).card ≤ 1) :
      ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
    obtain ⟨ty, hdef⟩ : ∃ ty : Fin n → ℕ, ∀ y, ty y = if y = a then 3 else if y = b then 4 else
      if pd a y then 5 else if pd b y then 6 else if rp y then 1 else 0 := ⟨_, fun _ => rfl⟩
    have ta : ty a = 3 := by rw [hdef, if_pos rfl]
    have tb : ty b = 4 := by rw [hdef, if_neg hab.symm, if_pos rfl]
    have t5 (y) (h : ty y = 5) : pd a y := by
      rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    have t6 (y) (h : ty y = 6) : pd b y := by
      rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    have trp (y) (h : ty y ≠ 0) : rp y := by
      rw [hdef] at h
      split_ifs at h with e1 e2 e3 e4 e5
      · exact e1 ▸ rps a ha
      · exact e2 ▸ rps b hb
      · exact Or.inl ⟨_, e3⟩
      · exact Or.inl ⟨_, e4⟩
      · exact e5
      · exact absurd rfl h
    have trp' (y) (h : rp y) : ty y ≠ 0 := by
      rw [hdef]; split_ifs <;> omega
    refine constant F _ hcn hn D hDF h0 hD V hVD hxV hmin a b hab ha ty wB false rfl (by decide) ?_ ta ?_ ?_ ?_
      (fun y h => (t5 y h).2.1) (fun y h => ⟨(t6 y h).2.1, tb⟩)
      (fun y => by obtain ⟨z, h1, h2⟩ := hr1 y; exact ⟨z, h1, trp' z h2⟩) ?_ (fun h => absurd h (by simp)) ?_
    · intro y; rw [hdef]; split_ifs <;> omega
    · intro y h; rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    · intro y h; rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    · intro y h hle z hz hz'
      have hat : ∀ u ∈ V y, V u = V y := by
        rcases hty y with h' | ⟨r, h1, h2, h3⟩
        · exact h'
        · exfalso
          have hpd : pd r y := ⟨h1, h2, h3⟩
          have e1 : y ≠ a := fun e => pdr r r y hpd (e ▸ ha)
          have e2 : y ≠ b := fun e => pdr r r y hpd (e ▸ hb)
          rw [hdef, if_neg e1, if_neg e2] at hle
          rcases hall r y hpd with rfl | rfl
          · rw [if_pos hpd] at hle; omega
          · rw [if_pos hpd] at hle; split_ifs at hle <;> omega
      exact hr2 _ _ (hat z hz) (trp z hz') (trp y h)
    · intro y h; rw [hdef] at h; split_ifs at h <;> omega
    · intro pt c hpt hsel hc c3' c4 c5 c6
      have hle (i : Fin 5) : c i = 0 ∨ c i = 1 ∨ c i = 3 ∨ c i = 4 ∨ c i = 5 ∨ c i = 6 := by
        rcases hc i with h | h
        · exact Or.inl h
        · rw [h, hdef]; split_ifs <;> simp
      have cnt (k : ℕ) (hk : k ≠ 0) (r : Fin n) (hkr : ∀ y, ty y = k → pd r y) : cnt5 c k ≤ (S r).card := by
        rw [cnt5, length_filter_range]
        refine card_le_card_of_injOn (fun i => if hi : i < 5 then pt ⟨i, hi⟩ else pt 0) ?_ ?_
        · intro i hi
          obtain ⟨a1, a2⟩ := mem_filter.mp hi
          have a1 := mem_range.mp a1
          have a2 := beq_iff.mp a2
          simp only [a1, dif_pos]
          refine (memS _ _).mpr (hkr _ ?_)
          rcases hc ⟨i, a1⟩ with h | h
          · exact absurd (a2.symm.trans h) hk
          · exact h.symm.trans a2
        · intro i hi j hj hij
          have a1 := mem_range.mp (mem_filter.mp hi).1
          have a2 := mem_range.mp (mem_filter.mp hj).1
          simp only [a1, a2, dif_pos] at hij
          exact congrArg Fin.val (hpt hij)
      have cz (k : ℕ) (h : ∀ i : Fin 5, c i ≠ k) : cnt5 c k = 0 := by
        rw [cnt5, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro i hi
        rw [beq_iff]
        exact h ⟨i, List.mem_range.mp hi⟩
      refine tabB hsel ?_ ?_ ?_ ?_
      · have e := hle 0
        have e4 := c4 0
        have e5 := c5 0
        change c 0 = _ ∨ c 0 = _ ∨ c 0 = _ ∨ c 0 = _ ∨ c 0 = _ ∨ c 0 = _ at e
        change c 0 = 4 → _ at e4
        change c 0 = 5 → _ at e5
        rcases e with e | e | e | e | e | e
        · simp [e]
        · simp [e]
        · simp [e]
        · exact absurd (e4 e) (by decide)
        · exact absurd rfl (e5 e).2
        · simp [e]
      · have e := hle 1
        have e4 := c3' 1
        have e5 := c6 1
        change c 1 = _ ∨ c 1 = _ ∨ c 1 = _ ∨ c 1 = _ ∨ c 1 = _ ∨ c 1 = _ at e
        change c 1 = 3 → _ at e4
        change c 1 = 6 → _ at e5
        rcases e with e | e | e | e | e | e
        · simp [e]
        · simp [e]
        · exact absurd (e4 e) (by decide)
        · simp [e]
        · simp [e]
        · exact absurd rfl (e5 e).2
      · intro i hi h2i
        have e := hle ⟨i, hi⟩
        have e4 := c3' ⟨i, hi⟩
        have e5 := c4 ⟨i, hi⟩
        change c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ at e
        change c i = 3 → _ at e4
        change c i = 4 → _ at e5
        rcases e with e | e | e | e | e | e
        · simp [e]
        · simp [e]
        · have := congrArg Fin.val (e4 e); simp at this; omega
        · have := congrArg Fin.val (e5 e); simp at this; omega
        · simp [e]
        · simp [e]
      · rw [okB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
          beq_iff, beq_iff, beq_iff, beq_iff]
        refine ⟨⟨⟨?_, ?_⟩, Nat.ble_eq.mpr ((cnt 5 (by omega) a t5).trans h2)⟩,
          Nat.ble_eq.mpr ((cnt 6 (by omega) b t6).trans h1)⟩
        · by_cases h : ∃ i : Fin 5, c i = 5
          · obtain ⟨i, hi⟩ := h
            exact Or.inl (c5 i hi).1
          · exact Or.inr (cz 5 fun i hi => h ⟨i, hi⟩)
        · by_cases h : ∃ i : Fin 5, c i = 6
          · obtain ⟨i, hi⟩ := h
            exact Or.inl (c6 i hi).1
          · exact Or.inr (cz 6 fun i hi => h ⟨i, hi⟩)
  obtain ⟨a, p, hap, hVp, ha⟩ := hpend
  have hp : pd a p := ⟨hap, hVp, ha⟩
  by_cases c2 : ∃ b q, b ≠ a ∧ pd b q
  · obtain ⟨b, q, hba, hq⟩ := c2
    have hb := hq.2.2
    have hall : ∀ r y, pd r y → r = a ∨ r = b := by
      intro r y h
      by_contra hne
      push_neg at hne
      exact c3 ⟨a, b, r, p, q, y, hba.symm, hne.1.symm, hne.2.symm, hp, hq, h⟩
    -- three pendants of `u` and one of `v`
    have three (u v : Fin n) (huv : u ≠ v) (hu : V u = {u}) (hv : V v = {v}) (h3 : 3 ≤ (S u).card)
        (z : Fin n) (hz : pd v z) :
        ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
          ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
      obtain ⟨p0, p1, p2, m0, m1, m2, n01, n02, n12⟩ := two_lt_card_iff.mp (show 2 < (S u).card by omega)
      have hz' := (memS v z).mpr hz
      have n03 := neS u v _ _ huv m0 hz'
      have n13 := neS u v _ _ huv m1 hz'
      have n23 := neS u v _ _ huv m2 hz'
      refine four rC (fun k hk => by interval_cases k <;> decide) tabTC
        (fun g => match g with | 0 => u | _ => v)
        (fun g => match g with | 0 => p0 | 1 => p1 | 2 => p2 | _ => z) huv ?_ ?_ hu hv
      · intro k hk
        interval_cases k
        · exact (memS _ _).mp m0
        · exact (memS _ _).mp m1
        · exact (memS _ _).mp m2
        · exact hz
      · intro k hk l hl h
        interval_cases k <;> interval_cases l <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    by_cases h1 : 3 ≤ (S a).card
    · exact three a b hba.symm ha hb h1 q hq
    by_cases h2 : 3 ≤ (S b).card
    · exact three b a hba hb ha h2 p hp
    by_cases h3 : (S b).card ≤ 1
    · exact small a b hba.symm ha hb hall (by omega) h3
    by_cases h4 : (S a).card ≤ 1
    · exact small b a hba hb ha (fun r y h => (hall r y h).symm) (by omega) h4
    · obtain ⟨p0, m0, p1, m1, n01⟩ := one_lt_card.mp (show 1 < (S a).card by omega)
      obtain ⟨p2, m2, p3, m3, n23⟩ := one_lt_card.mp (show 1 < (S b).card by omega)
      have n02 := neS a b _ _ hba.symm m0 m2
      have n03 := neS a b _ _ hba.symm m0 m3
      have n12 := neS a b _ _ hba.symm m1 m2
      have n13 := neS a b _ _ hba.symm m1 m3
      refine four rB (fun k hk => by interval_cases k <;> decide) tabTB
        (fun g => match g with | 0 => a | _ => b)
        (fun g => match g with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3) hba.symm ?_ ?_ ha hb
      · intro k hk
        interval_cases k
        · exact (memS _ _).mp m0
        · exact (memS _ _).mp m1
        · exact (memS _ _).mp m2
        · exact (memS _ _).mp m3
      · intro k hk l hl h
        interval_cases k <;> interval_cases l <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  -- one root
  · have hall : ∀ r y, pd r y → r = a := by
      intro r y h
      by_contra hne
      exact c2 ⟨r, y, hne, h⟩
    obtain ⟨ty, hdef⟩ : ∃ ty : Fin n → ℕ, ∀ y, ty y = if y = a then 3 else
      if pd a y then 5 else if rp y then (if insert a (V y) ∈ D then 2 else 1) else 0 := ⟨_, fun _ => rfl⟩
    have ta : ty a = 3 := by rw [hdef, if_pos rfl]
    have t5 (y) (h : ty y = 5) : pd a y := by
      rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    have trp (y) (h : ty y ≠ 0) : rp y := by
      rw [hdef] at h
      split_ifs at h with e1 e2 e3 e4
      · exact e1 ▸ rps a ha
      · exact Or.inl ⟨_, e2⟩
      · exact e3
      · exact e3
      · exact absurd rfl h
    have trp' (y) (h : rp y) : ty y ≠ 0 := by
      rw [hdef]; split_ifs <;> omega
    have n4 (y) : ty y ≠ 4 := by rw [hdef]; split_ifs <;> omega
    have n6 (y) : ty y ≠ 6 := by rw [hdef]; split_ifs <;> omega
    refine constant F _ hcn hn D hDF h0 hD V hVD hxV hmin a p hap ha ty wA true rfl (by decide) ?_ ta ?_
      (fun y h => absurd h (n4 y)) ?_ (fun y h => (t5 y h).2.1) (fun y h => absurd h (n6 y))
      (fun y => by obtain ⟨z, h1, h2⟩ := hr1 y; exact ⟨z, h1, trp' z h2⟩) ?_ ?_ ?_
    · intro y; rw [hdef]; split_ifs <;> omega
    · intro y h; rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    · intro y h hle z hz hz'
      have hat : ∀ u ∈ V y, V u = V y := by
        rcases hty y with h' | ⟨r, h1, h2, h3⟩
        · exact h'
        · exfalso
          have hpd : pd r y := ⟨h1, h2, h3⟩
          have e1 : y ≠ a := fun e => pdr r r y hpd (e ▸ ha)
          obtain rfl := hall r y hpd
          rw [hdef, if_neg e1, if_pos hpd] at hle
          omega
      exact hr2 _ _ (hat z hz) (trp z hz') (trp y h)
    · intro y h; rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    · intro _ y h; rw [hdef] at h; split_ifs at h <;> first | assumption | omega
    · intro pt c hpt hsel hc c3' c4 c5 c6
      have hle (i : Fin 5) : c i = 0 ∨ c i = 1 ∨ c i = 2 ∨ c i = 3 ∨ c i = 5 := by
        rcases hc i with h | h
        · exact Or.inl h
        · rw [h, hdef]; split_ifs <;> simp
      refine tabA hsel ?_
      by_cases h03 : c 0 = 3
      · refine Or.inl ⟨h03, fun i hi hi0 => ?_⟩
        have e := hle ⟨i, hi⟩
        have e4 := c3' ⟨i, hi⟩
        change c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ at e
        change c i = 3 → _ at e4
        rcases e with e | e | e | e | e
        · simp [e]
        · simp [e]
        · simp [e]
        · exact absurd (congrArg Fin.val (e4 e)) hi0
        · simp [e]
      · refine Or.inr fun i hi => ?_
        have e := hle ⟨i, hi⟩
        have e4 := c3' ⟨i, hi⟩
        have e5 := c5 ⟨i, hi⟩
        change c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ ∨ c i = _ at e
        change c i = 3 → _ at e4
        change c i = 5 → _ at e5
        rcases e with e | e | e | e | e
        · simp [e]
        · simp [e]
        · simp [e]
        · have : i = 0 := congrArg Fin.val (e4 e)
          exact absurd (this ▸ e) h03
        · exact absurd (e5 e).1 h03

end Pendant

/-- No pendant pair. -/
private theorem without (m : ℕ) (F : Finset (Finset (Fin (m + 5)))) (x : Fin (m + 5) → ℝ)
    (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hx : ∀ i, 0 < x i)
    (hlevel : ∀ k : Fin (m + 5), ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ))
    (hpend : ¬ ∃ j k : Fin (m + 5), j ≠ k ∧ {j}ᶜ ∈ F ∧ {j, k}ᶜ ∈ F ∧ {k}ᶜ ∉ F) :
    ∃ k : Fin (m + 5), (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  have hc (B : Finset (Fin (m + 5))) : 0 ≤ ∏ i ∈ B, x i := prod_nonneg fun i _ => (hx i).le
  have hcc (A : Finset (Fin (m + 5))) : Aᶜ.card + A.card = m + 5 := by
    have := card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have hne : (univ : Finset (Fin (m + 5))).Nonempty := ⟨0, mem_univ _⟩
  have h0 : ∅ ∈ F.image compl := mem_image.mpr ⟨univ, hU, compl_univ⟩
  have hD : ∀ S ∈ F.image compl, ∀ T ∈ F.image compl, S ∩ T ∈ F.image compl := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
  have memD (T : Finset (Fin (m + 5))) : T ∈ F.image compl ↔ Tᶜ ∈ F := by
    constructor
    · intro hT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      rwa [compl_compl]
    · exact fun hT => mem_image.mpr ⟨Tᶜ, hT, compl_compl T⟩
  -- Without a pendant pair each point is in an atom.
  have atom (k : Fin (m + 5)) : ∃ V ∈ F.image compl, k ∈ V ∧
      ∀ T ∈ F.image compl, T ⊆ V → T.Nonempty → T = V := by
    obtain ⟨A, hA, hkA, h⟩ := hlevel k
    have hAc := hcc A
    have hAD : Aᶜ ∈ F.image compl := mem_image_of_mem _ hA
    have hkA' : k ∈ Aᶜ := mem_compl.mpr hkA
    rcases h with h | ⟨h, hmax⟩
    · by_cases hs : {k} ∈ F.image compl
      · refine ⟨{k}, hs, mem_singleton_self k, fun T _ hT hne => ?_⟩
        exact (subset_singleton_iff.mp hT).resolve_left hne.ne_empty
      · refine ⟨Aᶜ, hAD, hkA', fun T hT hTA hne => ?_⟩
        by_contra hTne
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTA, hTne⟩)
        have hpos := hne.card_pos
        obtain ⟨j, rfl⟩ := card_eq_one.mp (by omega : T.card = 1)
        have hjk : j ≠ k := fun e => hs (e ▸ hT)
        have hjA : j ∈ Aᶜ := hTA (mem_singleton_self j)
        have e : ({j, k} : Finset (Fin (m + 5))) = Aᶜ := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro i hi
            rcases mem_insert.mp hi with rfl | hi
            · exact hjA
            · exact mem_singleton.mp hi ▸ hkA'
          · rw [card_pair hjk]
            omega
        exact hpend ⟨j, k, hjk, (memD _).mp hT, (memD _).mp (e ▸ hAD), fun h => hs ((memD _).mpr h)⟩
    · refine ⟨Aᶜ, hAD, hkA', fun T hT hTA hne => ?_⟩
      by_contra hTne
      have h1 : A ⊂ Tᶜ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => hTne (by rw [e, compl_compl])⟩
        have := compl_subset_compl.mpr hTA
        rwa [compl_compl] at this
      have h2 := hmax _ ((memD T).mp hT) h1
      exact hne.ne_empty (by rw [← compl_compl T, h2, compl_univ])
  choose V hVD hkV hVatom using atom
  have hmin (k : Fin (m + 5)) (T) (hT : T ∈ F.image compl) (hkT : k ∈ T) : V k ⊆ T := by
    have h := hVatom k (V k ∩ T) (hD _ (hVD k) T hT) inter_subset_left
      ⟨k, mem_inter.mpr ⟨hkV k, hkT⟩⟩
    exact h ▸ inter_subset_right
  have hsame (j k : Fin (m + 5)) (hj : j ∈ V k) : V j = V k :=
    hVatom k (V j) (hVD j) (hmin j _ (hVD k) hj) ⟨j, hkV j⟩
  let rep : Fin (m + 5) → Fin (m + 5) := fun k => (V k).min' ⟨k, hkV k⟩
  have hrep (k : Fin (m + 5)) : rep k ∈ V k := min'_mem _ _
  have hrepc (j k : Fin (m + 5)) (h : V j = V k) : rep j = rep k := by
    simp only [rep, h]
  refine NoPendant.average F _ hc (univ.filter fun k => rep k = k)
    ⟨rep 0, mem_filter.mpr ⟨mem_univ _, hrepc _ _ (hsame _ _ (hrep 0))⟩⟩ fun B hB => ?_
  have hBc := hcc B
  have r := NoPendant.atoms (F.image compl) h0 hD V hVD hkV hmin hsame rep hrep hrepc Bᶜ (by omega)
  simpa only [mem_filter, mem_univ, true_and] using r

/-- With a pendant pair. -/
private theorem withPendant (m : ℕ) (F : Finset (Finset (Fin (m + 5)))) (x : Fin (m + 5) → ℝ)
    (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hx : ∀ i, 0 < x i)
    (hlevel : ∀ k : Fin (m + 5), ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ))
    (hpend : ∃ j k : Fin (m + 5), j ≠ k ∧ {j}ᶜ ∈ F ∧ {j, k}ᶜ ∈ F ∧ {k}ᶜ ∉ F) :
    ∃ k : Fin (m + 5), (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  have hcc (A : Finset (Fin (m + 5))) : Aᶜ.card + A.card = m + 5 := by
    have := Finset.card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have h0 : ∅ ∈ F.image compl := Finset.mem_image.mpr ⟨Finset.univ, hU, Finset.compl_univ⟩
  have hD : ∀ S ∈ F.image compl, ∀ T ∈ F.image compl, S ∩ T ∈ F.image compl := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨A ∪ C, hF A hA C hC, Finset.compl_union A C⟩
  have memD (T : Finset (Fin (m + 5))) : T ∈ F.image compl ↔ Tᶜ ∈ F := by
    constructor
    · intro hT
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
      rwa [compl_compl]
    · exact fun hT => Finset.mem_image.mpr ⟨Tᶜ, hT, compl_compl T⟩
  -- Each point is in a member with at most two points, or in an atom with three points.
  have low (k : Fin (m + 5)) : ∃ T ∈ F.image compl, k ∈ T ∧ (T.card ≤ 2 ∨ T.card = 3 ∧
      ∀ S ∈ F.image compl, S ⊆ T → S.Nonempty → S = T) := by
    obtain ⟨A, hA, hkA, h⟩ := hlevel k
    have hAc := hcc A
    refine ⟨Aᶜ, Finset.mem_image_of_mem _ hA, Finset.mem_compl.mpr hkA, ?_⟩
    rcases h with h | ⟨h, hmax⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, fun S hS hSA hne => ?_⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
      by_contra hneA
      have h1 : A ⊂ C := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.compl_subset_compl.mp hSA, fun e => hneA (by rw [e])⟩
      rw [hmax C hC h1, Finset.compl_univ] at hne
      exact Finset.not_nonempty_empty hne
  -- The least member through each point.
  have least (k : Fin (m + 5)) : ∃ V ∈ F.image compl, k ∈ V ∧ ∀ T ∈ F.image compl, k ∈ T → V ⊆ T := by
    obtain ⟨T, hT, hkT, _⟩ := low k
    obtain ⟨V, hV, hmin⟩ := ((F.image compl).filter (k ∈ ·)).exists_min_image Finset.card
      ⟨T, Finset.mem_filter.mpr ⟨hT, hkT⟩⟩
    obtain ⟨hVD, hkV⟩ := Finset.mem_filter.mp hV
    refine ⟨V, hVD, hkV, fun S hS hkS => ?_⟩
    have h := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := V) (s₂ := S))
      (hmin _ (Finset.mem_filter.mpr ⟨hD V hVD S hS, Finset.mem_inter.mpr ⟨hkV, hkS⟩⟩))
    exact h ▸ Finset.inter_subset_right
  choose V hVD hkV hmin using least
  have hty (k : Fin (m + 5)) : (∀ y ∈ V k, V y = V k) ∨ ∃ r, r ≠ k ∧ V k = {r, k} ∧ V r = {r} := by
    obtain ⟨T, hT, hkT, h⟩ := low k
    have hVT := hmin k T hT hkT
    rcases h with h | ⟨_, hat⟩
    · by_cases hall : ∀ y ∈ V k, V y = V k
      · exact Or.inl hall
      · push_neg at hall
        obtain ⟨r, hr, hne⟩ := hall
        have hsub := hmin r _ (hVD k) hr
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hpos : 0 < (V r).card := Finset.card_pos.mpr ⟨r, hkV r⟩
        have hle := Finset.card_le_card hVT
        have hrk : r ≠ k := fun e => hne (by rw [e])
        refine Or.inr ⟨r, hrk, ?_, ?_⟩
        · refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hr
            (Finset.singleton_subset_iff.mpr (hkV k))) ?_).symm
          rw [Finset.card_pair hrk]
          omega
        · exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hkV r))
            (by rw [Finset.card_singleton]; omega)).symm
    · refine Or.inl fun y hy => ?_
      have e1 := hat _ (hVD k) hVT ⟨k, hkV k⟩
      have e2 := hat _ (hVD y) ((hmin y _ (hVD k) hy).trans hVT) ⟨y, hkV y⟩
      exact e2.trans e1.symm
  refine Pendant.final rfl F x hx _ rfl h0 hD V hVD hkV hmin hty ?_
  obtain ⟨j, p, hjp, h1, h2, h3⟩ := hpend
  have hj : V j = {j} := (hmin j _ ((memD _).mpr h1) (Finset.mem_singleton_self j)).antisymm
    (Finset.singleton_subset_iff.mpr (hkV j))
  refine ⟨j, p, hjp, ?_, hj⟩
  have hsub := hmin p _ ((memD _).mpr h2) (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
  refine hsub.antisymm (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr (hkV p)))
  by_contra hjV
  have e : V p = {p} := by
    refine Finset.Subset.antisymm (fun y hy => ?_) (Finset.singleton_subset_iff.mpr (hkV p))
    rcases Finset.mem_insert.mp (hsub hy) with rfl | h
    · exact absurd hy hjV
    · exact h
  exact h3 ((memD _).mp (e ▸ hVD p))

/-- Codimension five with real weights, in every degree. -/
private theorem codim_five (m : ℕ) (F : Finset (Finset (Fin (m + 5)))) (x : Fin (m + 5) → ℝ)
    (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hx : ∀ i, 0 < x i)
    (hmiss : ∀ k : Fin (m + 5), ∃ A ∈ F, k ∉ A) :
    ∃ k : Fin (m + 5), (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  by_contra hbad
  have hl := Level.level F (fun B => ∏ i ∈ B, x i)
    (fun B => prod_nonneg fun i _ => (hx i).le) hU hF hmiss (not_exists.mp hbad)
  by_cases hpend : ∃ j k : Fin (m + 5), j ≠ k ∧ {j}ᶜ ∈ F ∧ {j, k}ᶜ ∈ F ∧ {k}ᶜ ∉ F
  · exact hbad (withPendant m F x hU hF hx hl hpend)
  · exact hbad (without m F x hU hF hx hl hpend)

end OMA.P_mo_514705_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H2_R1.H1 := by
  intro n m F y _ hn hU hF _ hy hlevel _ _
  subst hn
  obtain ⟨k, hk⟩ := OMA.P_mo_514705_R1_H2_R2_H2_R1_H1.codim_five m F (fun i => (y i : ℝ)) hU hF
    (fun i => Nat.cast_pos.mpr (hy i))
    (fun k => by obtain ⟨A, hA, hkA, _⟩ := hlevel k; exact ⟨A, hA, hkA⟩)
  exact ⟨k, by exact_mod_cast hk⟩
