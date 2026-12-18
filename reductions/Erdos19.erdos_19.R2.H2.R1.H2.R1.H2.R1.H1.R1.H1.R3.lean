import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R3 of step
-- Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @wqty123

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R3

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- Key negation characterization: if block `b` of star `z` has no accepting star,
    then `b` is fully blocked. Contrapositive of the definitions — the eviction
    obstruction is exactly full-blockedness. -/
theorem not_fits_impfullyBlocked {b : Finset (Fin n)} {z : Fin k}
    (h : ∀ j : Fin k, j ≠ z → ¬ (∀ A ∈ insert (Ld j) (Rd j), Disjoint b A)) : (∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (Ld jj) (Rd jj), (b ∩ A).Nonempty) := by
  intro j hj
  have h2 := h j hj
  push Not at h2
  obtain ⟨A, hA, hnd⟩ := h2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨x, hxb, hxA⟩ := hnd
  exact ⟨A, hA, ⟨x, Finset.mem_inter.mpr ⟨hxb, hxA⟩⟩⟩

include dwin injLv Rcardv
/-- Fully-blocked blocks outside star `z` do not obstruct eviction of `z`:
    if no block of star `z` is fully blocked, then `z` is eviction-free. -/
theorem evictionFree_of_no_fb (z : Fin k)
    (h : ∀ b ∈ (insert (Ld z) (Rd z)), ¬ (∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (Ld jj) (Rd jj), (b ∩ A).Nonempty)) : (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A)) := by
  intro b hb
  have hnb := h b hb
  push Not at hnb
  obtain ⟨j, hjz, hj⟩ := hnb
  refine ⟨j, hjz, ?_⟩
  intro A hA
  have h2 := hj A hA
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact h2

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- Pigeonhole step: if every star contains a fully-blocked block and stars are
    pairwise disjoint as block collections, then there are at least `k` distinct
    fully-blocked blocks. Contrapositive: fewer than `k` fb-blocks (counted with
    star-membership witnesses) yields an eviction-free star. -/
theorem exists_evictionFree_of_forall_not
    (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j) (Rd j))))
    (h : ¬ ∃ z : Fin k, (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A)))
    (hfb : ∀ z : Fin k, ∀ b ∈ (insert (Ld z) (Rd z)), ¬ (∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (Ld jj) (Rd jj), (b ∩ A).Nonempty) → False) :
    ∀ z : Fin k, ∃ b ∈ (insert (Ld z) (Rd z)), (∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (Ld jj) (Rd jj), (b ∩ A).Nonempty) := by
  intro z
  -- star z is not eviction-free, so some block of z is not placeable;
  -- by the contrapositive characterization, that block is fully blocked.
  have hz : ¬ (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A)) := fun hz => h ⟨z, hz⟩
  push Not at hz
  obtain ⟨b, hb, hfit⟩ := hz
  -- no star accepts b; by not_fits_impfullyBlocked (needs the ¬fits shape)
  have hb2 : ∀ j : Fin k, j ≠ z → ¬ (∀ A ∈ insert (Ld j) (Rd j), Disjoint b A) := by
    intro j hj
    obtain ⟨A, hA, hnd⟩ := hfit j hj
    intro hAll
    exact hnd (hAll A hA)
  exact ⟨b, hb, not_fits_impfullyBlocked hb2⟩

include dwin injLv Rcardv
/-- Distinctness harvesting: a choice of one fb-block per star yields `k` distinct blocks
    when stars are pairwise disjoint as collections. -/
theorem fb_choice_injective
    (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j) (Rd j))))
    (c : Fin k → Finset (Fin n))
    (hc : ∀ z, c z ∈ (insert (Ld z) (Rd z))) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  have h1 : c i ∈ (insert (Ld i) (Rd i)) := hc i
  have h2 : c i ∈ (insert (Ld j) (Rd j)) := hij ▸ hc j
  have hdj := hdisj_out i j hne
  rw [Finset.disjoint_left] at hdj
  exact absurd h2 (hdj h1)

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- Key counting fact: eviction redistributes the same blocks into one fewer group.
    Total block count is preserved; group count drops from `k` to `k − 1`;
    hence profit improves by exactly `1`. Stated as pure arithmetic. -/
theorem profit_improvement_arithmetic (totalBlocks rsum k : ℕ) (hk : 1 ≤ k)
    (htot : totalBlocks = k + rsum) :
    totalBlocks - (k - 1) = rsum + 1 := by omega

include dwin injLv Rcardv
/-- Star partition profit baseline: if every star contributes its leader plus `|R i|`
    remainder blocks, all pairwise disjoint as collections, the total number of blocks
    is `k + Σ |R i|` — so profit of the star grouping is exactly `Σ |R i|`. -/
theorem star_profit_baseline (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j) (Rd j))))
    (hcard : ∀ i, ((insert (Ld i) (Rd i))).card = (Rd i).card + 1) :
    (Finset.univ.biUnion (fun i => insert (Ld i) (Rd i))).card = k + ∑ i, (Rd i).card := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun i _ => hcard i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact Nat.add_comm _ _
  · intro i _ j _ hij
    exact hdisj_out i j hij

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

include dwin injLv Rcardv
/-- Within-group disjointness of an eviction group: the host star's blocks are
    pairwise disjoint among themselves, the absorbed blocks are pairwise disjoint
    among themselves (they came from one star), and each absorbed block fits the host. -/
theorem evictGroup_within (z j : Fin k) (hjz : j ≠ z)
    (f : Finset (Fin n) → Fin k)
    (hf : ∀ b ∈ (insert (Ld z) (Rd z)), (∀ A ∈ insert (Ld ((f b))) (Rd ((f b))), Disjoint b A)) :
    ∀ A ∈ (insert (Ld j) (Rd j) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j)), ∀ B ∈ (insert (Ld j) (Rd j) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j)), A ≠ B → Disjoint A B := by
  intro A hA B hB hne
  rw [Finset.mem_union] at hA hB
  rw [Finset.mem_filter] at hA hB
  rcases hA with hA | ⟨hAz, hfA⟩ <;> rcases hB with hB | ⟨hBz, hfB⟩
  · exact dwin j A hA B hB hne
  · -- A ∈ star j, B from star z fitting j — disjoint since fits means disjoint from all
    have hft := hf B hBz
    rw [hfB] at hft
    exact (hft A hA).symm
  · have hft := hf A hAz
    rw [hfA] at hft
    exact hft B hB
  · exact dwin z A hAz B hBz hne

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- Across-group disjointness: distinct eviction groups share no block, given that
    stars are pairwise disjoint as collections and all blocks are distinct across stars. -/
theorem evictGroup_across (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j') (Rd j'))))
    (f : Finset (Fin n) → Fin k) (j₁ j₂ : Fin k) (hj : j₁ ≠ j₂)
    (hj1z : j₁ ≠ z) (hj2z : j₂ ≠ z) :
    Disjoint ((insert (Ld j₁) (Rd j₁) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j₁))) ((insert (Ld j₂) (Rd j₂) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j₂))) := by
  rw [Finset.disjoint_left]
  intro A hA1 hA2
  rw [Finset.mem_union] at hA1 hA2
  rcases hA1 with h1 | h1f <;> rcases hA2 with h2 | h2f
  · have hdj := hdisj_out j₁ j₂ hj
    rw [Finset.disjoint_left] at hdj
    exact hdj h1 h2
  · rw [Finset.mem_filter] at h2f
    have hdj := hdisj_out j₁ z hj1z
    rw [Finset.disjoint_left] at hdj
    exact hdj h1 h2f.1
  · rw [Finset.mem_filter] at h1f
    have hdj := hdisj_out z j₂ hj2z.symm
    rw [Finset.disjoint_left] at hdj
    exact hdj h1f.1 h2
  · rw [Finset.mem_filter] at h1f h2f
    have : f A = j₁ := h1f.2
    have : f A = j₂ := h2f.2
    exact hj (h1f.2.symm.trans h2f.2)

/-- Coverage: every block of the decomposition lands in exactly its host group
    (or its assigned group, for evicted blocks) — union form, membership direction. -/
theorem evictGroup_covers (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ (insert (Ld z) (Rd z)), f b ≠ z)
    (A : Finset (Fin n)) (i : Fin k) (hA : A ∈ (insert (Ld i) (Rd i))) (hiz : i ≠ z) :
    A ∈ (insert (Ld i) (Rd i) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = i)) := by
  rw [Finset.mem_union]
  exact Or.inl hA

include dwin injLv Rcardv
/-- Evicted blocks land in their assigned group. -/
theorem evictGroup_absorbed (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (A : Finset (Fin n)) (hA : A ∈ (insert (Ld z) (Rd z))) :
    A ∈ (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)) (f A) := by
  rw [Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨hA, rfl⟩

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- Group count: the eviction grouping has exactly `k − 1` groups, provided the
    group map is injective on `univ.erase z`. -/
theorem evictionGrouping_card (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hinj : Set.InjOn ((fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2))) ((Finset.univ.erase z) : Finset (Fin k))) :
    (((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)))).card = k - 1 := by
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin]

include dwin injLv Rcardv
/-- Distinct groups are pairwise disjoint as collections — packaged for the upstream
    legality obligation. -/
theorem evictionGrouping_pairwise (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j') (Rd j'))))
    (f : Finset (Fin n) → Fin k)
    (hinj : Set.InjOn ((fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2))) ((Finset.univ.erase z) : Finset (Fin k)))
    (hfz : ∀ b ∈ (insert (Ld z) (Rd z)), f b ≠ z) :
    ∀ g₁ ∈ ((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2))), ∀ g₂ ∈ ((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2))), g₁ ≠ g₂ →
      Disjoint g₁ g₂ := by
  intro g₁ hg1 g₂ hg2 hne
  rw [Finset.mem_image] at hg1 hg2
  obtain ⟨j₁, hj1, rfl⟩ := hg1
  obtain ⟨j₂, hj2, rfl⟩ := hg2
  rw [Finset.mem_erase] at hj1 hj2
  have hj : j₁ ≠ j₂ := by
    intro heq
    subst heq
    exact hne rfl
  exact evictGroup_across z hdisj_out f j₁ j₂ hj hj1.1 hj2.1

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

include dwin injLv Rcardv
/-- The eviction group map is injective off `z`: distinct hosts give distinct groups,
    because the host leader lands in its own group and stars are mutually disjoint. -/
theorem evictGroup_injOn (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j') (Rd j'))))
    (f : Finset (Fin n) → Fin k) :
    Set.InjOn ((fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2))) ((Finset.univ.erase z) : Finset (Fin k)) := by
  intro j₁ hj1 j₂ hj2 heq
  rw [Finset.mem_coe, Finset.mem_erase] at hj1 hj2
  by_contra hne
  -- leader of j₁ is in group j₁ hence in group j₂
  have hmem1 : Ld j₁ ∈ (insert (Ld j₁) (Rd j₁) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j₁)) := by
    rw [Finset.mem_union]
    exact Or.inl (Finset.mem_insert_self _ _)
  simp only [] at heq
  rw [heq] at hmem1
  rw [Finset.mem_union, Finset.mem_filter] at hmem1
  rcases hmem1 with h | ⟨h, -⟩
  · -- L j₁ ∈ starBlocks j₂ — cross-star membership contradicts disjointness
    have hd := hdisj_out j₁ j₂ hne
    rw [Finset.disjoint_left] at hd
    exact hd (Finset.mem_insert_self _ _) h
  · -- L j₁ ∈ starBlocks z — same contradiction with star z
    have hd := hdisj_out j₁ z hj1.1
    rw [Finset.disjoint_left] at hd
    exact hd (Finset.mem_insert_self _ _) h

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

include dwin injLv Rcardv
/-- The eviction grouping covers exactly the same blocks as the star decomposition:
    finset-level equality of the union. -/
theorem evictionGrouping_biUnion_eq (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ (insert (Ld z) (Rd z)), f b ≠ z) :
    (((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)))).biUnion id = (Finset.univ.biUnion (fun i => insert (Ld i) (Rd i))) := by
  ext A
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨g, hg, hAg⟩ := h
    rw [Finset.mem_image] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [Finset.mem_erase] at hj
    simp only [id_eq] at hAg
    rw [Finset.mem_union, Finset.mem_filter] at hAg
    rw [Finset.mem_biUnion]
    rcases hAg with hA | ⟨hA, -⟩
    · exact ⟨j, Finset.mem_univ j, hA⟩
    · exact ⟨z, Finset.mem_univ z, hA⟩
  · intro h
    rw [Finset.mem_biUnion] at h
    obtain ⟨i, -, hA⟩ := h
    by_cases hiz : i = z
    · rw [hiz] at hA
      have hmem : (insert (Ld (f A)) (Rd (f A)) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = f A)) ∈ (Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)) := by
        rw [Finset.mem_image]
        exact ⟨f A, Finset.mem_erase.2 ⟨hfz A hA, Finset.mem_univ _⟩, rfl⟩
      exact ⟨_, hmem, evictGroup_absorbed dwin injLv Rcardv z f A hA⟩
    · have hmem : (insert (Ld i) (Rd i) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = i)) ∈ (Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)) := by
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_erase.2 ⟨hiz, Finset.mem_univ _⟩, rfl⟩
      exact ⟨_, hmem, evictGroup_covers z f hfz A i hA hiz⟩

include dwin injLv Rcardv
/-- **Capstone**: eviction of star `z` improves profit by exactly one —
    the redistributed grouping covers `k + Σ |R i|` blocks with only `k − 1` groups. -/
theorem eviction_profit_improvement (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j') (Rd j'))))
    (hcard : ∀ i, ((insert (Ld i) (Rd i))).card = (Rd i).card + 1)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ (insert (Ld z) (Rd z)), f b ≠ z)
    (hk : 1 ≤ k) :
    ((((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)))).biUnion id).card - (((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = jj2)))).card
      = (∑ i, (Rd i).card) + 1 := by
  rw [evictionGrouping_biUnion_eq dwin injLv Rcardv z f hfz]
  rw [star_profit_baseline dwin injLv Rcardv hdisj_out hcard]
  rw [evictionGrouping_card z f (evictGroup_injOn dwin injLv Rcardv z hdisj_out f)]
  exact profit_improvement_arithmetic _ _ k hk rfl

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

include Rcardv
/-- Each eviction group has at least 2 blocks (the host star contributes leader
    plus at least one remainder block). -/
theorem evictGroup_card_ge_two (z j : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hcard : ∀ i, ((insert (Ld i) (Rd i))).card = (Rd i).card + 1) :
    2 ≤ ((insert (Ld j) (Rd j) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j))).card := by
  have hsub : (insert (Ld j) (Rd j)) ⊆ (insert (Ld j) (Rd j) ∪ (insert (Ld z) (Rd z)).filter (fun b => f b = j)) := by
    intro A hA
    rw [Finset.mem_union]
    exact Or.inl hA
  have h1 := Finset.card_le_card hsub
  have h2 := hcard j
  have h3 := Rcardv j
  omega

include dwin injLv Rcardv
/-- **Leaf adapter — eviction closure**: given the star decomposition embedded in `K`
    (as in upstream leaf hypotheses), if some star `z` is eviction-free, then the
    upstream group-packing profit goal holds with profit `Σ |R i| + 1`. -/
theorem leaf_adapter_eviction_closes (K : Finset (Finset (Fin n)))
    (hsubK : ∀ i, ∀ A ∈ (insert (Ld i) (Rd i)), A ∈ K)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint ((insert (Ld i) (Rd i))) ((insert (Ld j') (Rd j'))))
    (hcard : ∀ i, ((insert (Ld i) (Rd i))).card = (Rd i).card + 1)
    (z : Fin k) (hz : (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A)))
    (hk : 1 ≤ k) :
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (Rd i).card) < (G'.biUnion id).card - G'.card := by
  -- extract choice function from eviction-freeness
  have hch : ∀ b ∈ (insert (Ld z) (Rd z)), ∃ j : Fin k, j ≠ z ∧ (∀ A ∈ insert (Ld j) (Rd j), Disjoint b A) := hz
  choose! f hfz hfit using hch
  classical
  set f' : Finset (Fin n) → Fin k := fun b => if h : b ∈ (insert (Ld z) (Rd z)) then f b h else z with hf'
  have hfz' : ∀ b ∈ (insert (Ld z) (Rd z)), f' b ≠ z := by
    intro b hb
    simp only [hf']
    rw [dif_pos hb]
    exact hfz b hb
  have hfit' : ∀ b ∈ (insert (Ld z) (Rd z)), (∀ A ∈ insert (Ld ((f' b))) (Rd ((f' b))), Disjoint b A) := by
    intro b hb
    simp only [hf']
    rw [dif_pos hb]
    exact hfit b hb
  refine ⟨((Finset.univ.erase z).image (fun jj2 => insert (Ld jj2) (Rd jj2) ∪ (insert (Ld z) (Rd z)).filter (fun b => f' b = jj2))), ?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [Finset.mem_erase] at hj
    refine ⟨?_, evictGroup_card_ge_two Rcardv z j f' hcard, ?_⟩
    · intro A hA
      rw [Finset.mem_union, Finset.mem_filter] at hA
      rcases hA with hA | ⟨hA, -⟩
      · exact hsubK j A hA
      · exact hsubK z A hA
    · exact evictGroup_within dwin injLv Rcardv z j hj.1 f' hfit'
  · intro g₁ hg1 g₂ hg2 hne
    exact evictionGrouping_pairwise dwin injLv Rcardv z hdisj_out f'
      (evictGroup_injOn dwin injLv Rcardv z hdisj_out f') hfz' g₁ hg1 g₂ hg2 hne
  · have hprof := eviction_profit_improvement dwin injLv Rcardv z hdisj_out hcard f' hfz' hk
    omega

end EvictionChain

namespace EvictionChain

variable {n k : ℕ} {Ld : Fin k → Finset (Fin n)} {Rd : Fin k → Finset (Finset (Fin n))}
  (dwin : ∀ i, ∀ A ∈ insert (Ld i) (Rd i), ∀ B ∈ insert (Ld i) (Rd i), A ≠ B → Disjoint A B)
  (injLv : Function.Injective Ld)
  (Rcardv : ∀ i, 1 ≤ (Rd i).card)

/-- No eviction-free star forces fully-blocked concentration. -/
theorem fb_concentration_of_no_evictionFree (h : ¬ ∃ z, (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A))) :
    ∀ z, ∃ b ∈ (insert (Ld z) (Rd z)), (∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (Ld jj) (Rd jj), (b ∩ A).Nonempty) := by
  intro z
  have hz : ¬ (∀ b ∈ insert (Ld z) (Rd z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (Ld jj) (Rd jj), Disjoint b A)) := fun ev => h ⟨z, ev⟩
  push Not at hz
  obtain ⟨b, hb, hfit⟩ := hz
  exact ⟨b, hb, not_fits_impfullyBlocked (fun j hj => by
    obtain ⟨A, hA, hnd⟩ := hfit j hj
    intro hAll
    exact hnd (hAll A hA))⟩

/-- starBlocks card from leaf hypotheses. -/
theorem starBlocks_card_of_notMem (i : Fin k)
    (h : Ld i ∉ Rd i) :
    ((insert (Ld i) (Rd i))).card = (Rd i).card + 1 := by
  rw [Finset.card_insert_of_notMem h]

end EvictionChain

open EvictionChain in
def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → n + 2*r*r - 2*r + 1 ≤ K.card → (5*r - 4)*n < (3*r - 2)*K.card → (K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4) → (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → n + 2*r*(r - 1) + M.card < K.card + 3) → (∃ A ∈ K, r < A.card) → ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n))) (U : Finset (Finset (Fin n))), (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) → (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) → (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) → Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) → (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) → K.card = U.card + k + (∑ i : Fin k, (R i).card) → U.card + k = n + 1 → r + 1 ≤ k → (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) → (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) → (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) → ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) → (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧ ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) → U.Nonempty → (∀ z : Fin k, ∃ b ∈ insert (L z) (R z), ∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (L jj) (R jj), (b ∩ A).Nonempty) → ∃ G' : Finset (Finset (Finset (Fin n))), (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧ (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧ (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

open EvictionChain in
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n → n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) → (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) → (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → n + 2*r*r - 2*r + 1 ≤ K.card → (5*r - 4)*n < (3*r - 2)*K.card → (K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4) → (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → n + 2*r*(r - 1) + M.card < K.card + 3) → (∃ A ∈ K, r < A.card) → ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n))) (U : Finset (Finset (Fin n))), (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) → (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) → (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) → Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) → (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) → K.card = U.card + k + (∑ i : Fin k, (R i).card) → U.card + k = n + 1 → r + 1 ≤ k → (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) → (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) → (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) → ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) → (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧ ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) → U = ∅ → (∀ z : Fin k, ∃ b ∈ insert (L z) (R z), ∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (L jj) (R jj), (b ∩ A).Nonempty) → ∃ G' : Finset (Finset (Finset (Fin n))), (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧ (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧ (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hfbc hfbc2 n r K hr hnn hnru hex hmin hlin hdeg htr hKl hratio hq hMn hbig
    k L R U hLK hRK hR1 hLnR hstar hcross hLinj hUK hUd hclique hhit hKc hdense hkr1 hfarkas hno5 hnomerge hsync
  classical
  have hcard : ∀ i, ((insert (L i) (R i))).card = (R i).card + 1 :=
    fun i => EvictionChain.starBlocks_card_of_notMem i (hLnR i)
  have hsubK : ∀ i, ∀ A ∈ (insert (L i) (R i)), A ∈ K := by
    intro i A hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · exact hLK i
    · exact hRK i hA
  have hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint ((insert (L i) (R i))) ((insert (L j) (R j))) := hcross
  by_cases hev : ∃ z, (∀ b ∈ insert (L z) (R z), ∃ jj : Fin k, jj ≠ z ∧ (∀ A ∈ insert (L jj) (R jj), Disjoint b A))
  · obtain ⟨z, hz⟩ := hev
    have hk1 : 1 ≤ k := by
      have h1 := hkr1
      have h2 := hr
      omega
    exact EvictionChain.leaf_adapter_eviction_closes hstar hLinj hR1 K hsubK hdisj_out hcard z hz hk1
  · have hconc := EvictionChain.fb_concentration_of_no_evictionFree hev
    by_cases hU : U = ∅
    · apply hfbc2 n r K hr hnn hnru hex hmin hlin hdeg htr hKl hratio hq hMn hbig
        k L R U hLK hRK hR1 hLnR hstar hcross hLinj hUK hUd hclique hhit hKc hdense hkr1 hfarkas hno5 hnomerge hsync hU
      intro z
      obtain ⟨b, hb, hfb⟩ := hconc z
      exact ⟨b, hb, hfb⟩
    · apply hfbc n r K hr hnn hnru hex hmin hlin hdeg htr hKl hratio hq hMn hbig
        k L R U hLK hRK hR1 hLnR hstar hcross hLinj hUK hUd hclique hhit hKc hdense hkr1 hfarkas hno5 hnomerge hsync (Finset.nonempty_iff_ne_empty.mpr hU)
      intro z
      obtain ⟨b, hb, hfb⟩ := hconc z
      exact ⟨b, hb, hfb⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R3
-- ci rerun bump
