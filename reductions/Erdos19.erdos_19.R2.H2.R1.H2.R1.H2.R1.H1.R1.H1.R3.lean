import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R3 of step
-- Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @wqty123

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R3

namespace EvictionChain

variable {n k : ℕ}

/-- Star decomposition data: leaders `L`, remainders `R` as in upstream leaf signatures. -/
structure StarDecomp (n k : ℕ) where
  L : Fin k → Finset (Fin n)
  R : Fin k → Finset (Finset (Fin n))
  disjoint_within : ∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B
  injL : Function.Injective L
  Rcard : ∀ i, 1 ≤ (R i).card

/-- The full block list of star `i`: its leader plus remainder blocks. -/
def StarDecomp.starBlocks (S : StarDecomp n k) (i : Fin k) : Finset (Finset (Fin n)) :=
  insert (S.L i) (S.R i)

/-- Block `b` fits star `j`: disjoint from every block of the star. -/
def StarDecomp.fits (S : StarDecomp n k) (b : Finset (Fin n)) (j : Fin k) : Prop :=
  ∀ A ∈ S.starBlocks j, Disjoint b A

/-- Block `b` is fully blocked: it intersects some block of every other star. -/
def StarDecomp.fullyBlocked (S : StarDecomp n k) (b : Finset (Fin n)) (own : Fin k) : Prop :=
  ∀ j : Fin k, j ≠ own → ∃ A ∈ S.starBlocks j, (b ∩ A).Nonempty

/-- Star `z` is eviction-free: every one of its blocks fits some other star. -/
def StarDecomp.evictionFree (S : StarDecomp n k) (z : Fin k) : Prop :=
  ∀ b ∈ S.starBlocks z, ∃ j : Fin k, j ≠ z ∧ S.fits b j

/-- Key negation characterization: if block `b` of star `z` has no accepting star,
    then `b` is fully blocked. Contrapositive of the definitions — the eviction
    obstruction is exactly full-blockedness. -/
theorem not_fits_impfullyBlocked {S : StarDecomp n k} {b : Finset (Fin n)} {z : Fin k}
    (h : ∀ j : Fin k, j ≠ z → ¬ S.fits b j) : S.fullyBlocked b z := by
  intro j hj
  have h2 := h j hj
  unfold StarDecomp.fits at h2
  push Not at h2
  obtain ⟨A, hA, hnd⟩ := h2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨x, hxb, hxA⟩ := hnd
  exact ⟨A, hA, ⟨x, Finset.mem_inter.mpr ⟨hxb, hxA⟩⟩⟩

/-- Fully-blocked blocks outside star `z` do not obstruct eviction of `z`:
    if no block of star `z` is fully blocked, then `z` is eviction-free. -/
theorem evictionFree_of_no_fb (S : StarDecomp n k) (z : Fin k)
    (h : ∀ b ∈ S.starBlocks z, ¬ S.fullyBlocked b z) : S.evictionFree z := by
  intro b hb
  have hnb := h b hb
  unfold StarDecomp.fullyBlocked at hnb
  push Not at hnb
  obtain ⟨j, hjz, hj⟩ := hnb
  refine ⟨j, hjz, ?_⟩
  unfold StarDecomp.fits
  intro A hA
  have h2 := hj A hA
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact h2

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- Pigeonhole step: if every star contains a fully-blocked block and stars are
    pairwise disjoint as block collections, then there are at least `k` distinct
    fully-blocked blocks. Contrapositive: fewer than `k` fb-blocks (counted with
    star-membership witnesses) yields an eviction-free star. -/
theorem exists_evictionFree_of_forall_not
    (S : StarDecomp n k)
    (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint (S.starBlocks i) (S.starBlocks j))
    (h : ¬ ∃ z : Fin k, S.evictionFree z)
    (hfb : ∀ z : Fin k, ∀ b ∈ S.starBlocks z, ¬ S.fullyBlocked b z → False) :
    ∀ z : Fin k, ∃ b ∈ S.starBlocks z, S.fullyBlocked b z := by
  intro z
  -- star z is not eviction-free, so some block of z is not placeable;
  -- by the contrapositive characterization, that block is fully blocked.
  have hz : ¬ S.evictionFree z := fun hz => h ⟨z, hz⟩
  unfold StarDecomp.evictionFree at hz
  push Not at hz
  obtain ⟨b, hb, hfit⟩ := hz
  -- no star accepts b; by not_fits_impfullyBlocked (needs the ¬fits shape)
  have hb2 : ∀ j : Fin k, j ≠ z → ¬ S.fits b j := by
    intro j hj
    exact hfit j hj
  exact ⟨b, hb, not_fits_impfullyBlocked hb2⟩

/-- Distinctness harvesting: a choice of one fb-block per star yields `k` distinct blocks
    when stars are pairwise disjoint as collections. -/
theorem fb_choice_injective
    (S : StarDecomp n k)
    (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint (S.starBlocks i) (S.starBlocks j))
    (c : Fin k → Finset (Fin n))
    (hc : ∀ z, c z ∈ S.starBlocks z) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  have h1 : c i ∈ S.starBlocks i := hc i
  have h2 : c i ∈ S.starBlocks j := hij ▸ hc j
  have hdj := hdisj_out i j hne
  rw [Finset.disjoint_left] at hdj
  exact absurd h2 (hdj h1)

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- The total block set of a decomposition: all leaders and remainder blocks. -/
def StarDecomp.allBlocks (S : StarDecomp n k) : Finset (Finset (Fin n)) :=
  Finset.univ.biUnion S.starBlocks

/-- Eviction repartition: given an eviction-free star `z` with accepting-star choice
    function `f` on its blocks, the redistributed group of star `j ≠ z`. -/
noncomputable def StarDecomp.evictGroup (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k) (j : Fin k) : Finset (Finset (Fin n)) :=
  S.starBlocks j ∪ ((S.starBlocks z).filter (fun b => f b = j))

/-- Key counting fact: eviction redistributes the same blocks into one fewer group.
    Total block count is preserved; group count drops from `k` to `k − 1`;
    hence profit improves by exactly `1`. Stated as pure arithmetic. -/
theorem profit_improvement_arithmetic (totalBlocks rsum k : ℕ) (hk : 1 ≤ k)
    (htot : totalBlocks = k + rsum) :
    totalBlocks - (k - 1) = rsum + 1 := by omega

/-- Star partition profit baseline: if every star contributes its leader plus `|R i|`
    remainder blocks, all pairwise disjoint as collections, the total number of blocks
    is `k + Σ |R i|` — so profit of the star grouping is exactly `Σ |R i|`. -/
theorem star_profit_baseline (S : StarDecomp n k)
    (hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint (S.starBlocks i) (S.starBlocks j))
    (hcard : ∀ i, (S.starBlocks i).card = (S.R i).card + 1) :
    S.allBlocks.card = k + ∑ i, (S.R i).card := by
  unfold StarDecomp.allBlocks
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun i _ => hcard i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact Nat.add_comm _ _
  · intro i _ j _ hij
    exact hdisj_out i j hij

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- Within-group disjointness of an eviction group: the host star's blocks are
    pairwise disjoint among themselves, the absorbed blocks are pairwise disjoint
    among themselves (they came from one star), and each absorbed block fits the host. -/
theorem evictGroup_within (S : StarDecomp n k) (z j : Fin k) (hjz : j ≠ z)
    (f : Finset (Fin n) → Fin k)
    (hf : ∀ b ∈ S.starBlocks z, S.fits b (f b)) :
    ∀ A ∈ S.evictGroup z f j, ∀ B ∈ S.evictGroup z f j, A ≠ B → Disjoint A B := by
  intro A hA B hB hne
  unfold StarDecomp.evictGroup at hA hB
  rw [Finset.mem_union] at hA hB
  rw [Finset.mem_filter] at hA hB
  rcases hA with hA | ⟨hAz, hfA⟩ <;> rcases hB with hB | ⟨hBz, hfB⟩
  · exact S.disjoint_within j A hA B hB hne
  · -- A ∈ star j, B from star z fitting j — disjoint since fits means disjoint from all
    have hft := hf B hBz
    rw [hfB] at hft
    exact (hft A hA).symm
  · have hft := hf A hAz
    rw [hfA] at hft
    exact hft B hB
  · exact S.disjoint_within z A hAz B hBz hne

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- Across-group disjointness: distinct eviction groups share no block, given that
    stars are pairwise disjoint as collections and all blocks are distinct across stars. -/
theorem evictGroup_across (S : StarDecomp n k) (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint (S.starBlocks i) (S.starBlocks j'))
    (f : Finset (Fin n) → Fin k) (j₁ j₂ : Fin k) (hj : j₁ ≠ j₂)
    (hj1z : j₁ ≠ z) (hj2z : j₂ ≠ z) :
    Disjoint (S.evictGroup z f j₁) (S.evictGroup z f j₂) := by
  rw [Finset.disjoint_left]
  intro A hA1 hA2
  unfold StarDecomp.evictGroup at hA1 hA2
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
theorem evictGroup_covers (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ S.starBlocks z, f b ≠ z)
    (A : Finset (Fin n)) (i : Fin k) (hA : A ∈ S.starBlocks i) (hiz : i ≠ z) :
    A ∈ S.evictGroup z f i := by
  unfold StarDecomp.evictGroup
  rw [Finset.mem_union]
  exact Or.inl hA

/-- Evicted blocks land in their assigned group. -/
theorem evictGroup_absorbed (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (A : Finset (Fin n)) (hA : A ∈ S.starBlocks z) :
    A ∈ S.evictGroup z f (f A) := by
  unfold StarDecomp.evictGroup
  rw [Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨hA, rfl⟩

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- The eviction grouping: the finite set of redistributed groups, indexed by `j ≠ z`. -/
noncomputable def StarDecomp.evictionGrouping (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k) : Finset (Finset (Finset (Fin n))) :=
  (Finset.univ.erase z).image (S.evictGroup z f)

/-- Group count: the eviction grouping has exactly `k − 1` groups, provided the
    group map is injective on `univ.erase z`. -/
theorem evictionGrouping_card (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hinj : Set.InjOn (S.evictGroup z f) ((Finset.univ.erase z) : Finset (Fin k))) :
    (S.evictionGrouping z f).card = k - 1 := by
  unfold StarDecomp.evictionGrouping
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin]

/-- Distinct groups are pairwise disjoint as collections — packaged for the upstream
    legality obligation. -/
theorem evictionGrouping_pairwise (S : StarDecomp n k) (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint (S.starBlocks i) (S.starBlocks j'))
    (f : Finset (Fin n) → Fin k)
    (hinj : Set.InjOn (S.evictGroup z f) ((Finset.univ.erase z) : Finset (Fin k)))
    (hfz : ∀ b ∈ S.starBlocks z, f b ≠ z) :
    ∀ g₁ ∈ S.evictionGrouping z f, ∀ g₂ ∈ S.evictionGrouping z f, g₁ ≠ g₂ →
      Disjoint g₁ g₂ := by
  intro g₁ hg1 g₂ hg2 hne
  unfold StarDecomp.evictionGrouping at hg1 hg2
  rw [Finset.mem_image] at hg1 hg2
  obtain ⟨j₁, hj1, rfl⟩ := hg1
  obtain ⟨j₂, hj2, rfl⟩ := hg2
  rw [Finset.mem_erase] at hj1 hj2
  have hj : j₁ ≠ j₂ := by
    intro heq
    subst heq
    exact hne rfl
  exact evictGroup_across S z hdisj_out f j₁ j₂ hj hj1.1 hj2.1

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- The eviction group map is injective off `z`: distinct hosts give distinct groups,
    because the host leader lands in its own group and stars are mutually disjoint. -/
theorem evictGroup_injOn (S : StarDecomp n k) (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint (S.starBlocks i) (S.starBlocks j'))
    (f : Finset (Fin n) → Fin k) :
    Set.InjOn (S.evictGroup z f) ((Finset.univ.erase z) : Finset (Fin k)) := by
  intro j₁ hj1 j₂ hj2 heq
  rw [Finset.mem_coe, Finset.mem_erase] at hj1 hj2
  by_contra hne
  -- leader of j₁ is in group j₁ hence in group j₂
  have hmem1 : S.L j₁ ∈ S.evictGroup z f j₁ := by
    unfold StarDecomp.evictGroup
    rw [Finset.mem_union]
    exact Or.inl (Finset.mem_insert_self _ _)
  rw [heq] at hmem1
  unfold StarDecomp.evictGroup at hmem1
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

variable {n k : ℕ}

/-- The eviction grouping covers exactly the same blocks as the star decomposition:
    finset-level equality of the union. -/
theorem evictionGrouping_biUnion_eq (S : StarDecomp n k) (z : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ S.starBlocks z, f b ≠ z) :
    (S.evictionGrouping z f).biUnion id = S.allBlocks := by
  ext A
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨g, hg, hAg⟩ := h
    unfold StarDecomp.evictionGrouping at hg
    rw [Finset.mem_image] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [Finset.mem_erase] at hj
    unfold StarDecomp.evictGroup at hAg
    simp only [id_eq] at hAg
    rw [Finset.mem_union, Finset.mem_filter] at hAg
    unfold StarDecomp.allBlocks
    rw [Finset.mem_biUnion]
    rcases hAg with hA | ⟨hA, -⟩
    · exact ⟨j, Finset.mem_univ j, hA⟩
    · exact ⟨z, Finset.mem_univ z, hA⟩
  · intro h
    unfold StarDecomp.allBlocks at h
    rw [Finset.mem_biUnion] at h
    obtain ⟨i, -, hA⟩ := h
    by_cases hiz : i = z
    · rw [hiz] at hA
      refine ⟨S.evictGroup z f (f A), ?_, ?_⟩
      · unfold StarDecomp.evictionGrouping
        rw [Finset.mem_image]
        exact ⟨f A, Finset.mem_erase.2 ⟨hfz A hA, Finset.mem_univ _⟩, rfl⟩
      · exact evictGroup_absorbed S z f A hA
    · refine ⟨S.evictGroup z f i, ?_, ?_⟩
      · unfold StarDecomp.evictionGrouping
        rw [Finset.mem_image]
        exact ⟨i, Finset.mem_erase.2 ⟨hiz, Finset.mem_univ _⟩, rfl⟩
      · exact evictGroup_covers S z f hfz A i hA hiz

/-- **Capstone**: eviction of star `z` improves profit by exactly one —
    the redistributed grouping covers `k + Σ |R i|` blocks with only `k − 1` groups. -/
theorem eviction_profit_improvement (S : StarDecomp n k) (z : Fin k)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint (S.starBlocks i) (S.starBlocks j'))
    (hcard : ∀ i, (S.starBlocks i).card = (S.R i).card + 1)
    (f : Finset (Fin n) → Fin k)
    (hfz : ∀ b ∈ S.starBlocks z, f b ≠ z)
    (hk : 1 ≤ k) :
    ((S.evictionGrouping z f).biUnion id).card - (S.evictionGrouping z f).card
      = (∑ i, (S.R i).card) + 1 := by
  rw [evictionGrouping_biUnion_eq S z f hfz]
  rw [star_profit_baseline S hdisj_out hcard]
  rw [evictionGrouping_card S z f (evictGroup_injOn S z hdisj_out f)]
  exact profit_improvement_arithmetic _ _ k hk rfl

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- Each eviction group has at least 2 blocks (the host star contributes leader
    plus at least one remainder block). -/
theorem evictGroup_card_ge_two (S : StarDecomp n k) (z j : Fin k)
    (f : Finset (Fin n) → Fin k)
    (hcard : ∀ i, (S.starBlocks i).card = (S.R i).card + 1) :
    2 ≤ (S.evictGroup z f j).card := by
  have hsub : S.starBlocks j ⊆ S.evictGroup z f j := by
    intro A hA
    unfold StarDecomp.evictGroup
    rw [Finset.mem_union]
    exact Or.inl hA
  have h1 := Finset.card_le_card hsub
  have h2 := hcard j
  have h3 := S.Rcard j
  omega

/-- **Leaf adapter — eviction closure**: given the star decomposition embedded in `K`
    (as in upstream leaf hypotheses), if some star `z` is eviction-free, then the
    upstream group-packing profit goal holds with profit `Σ |R i| + 1`. -/
theorem leaf_adapter_eviction_closes (S : StarDecomp n k)
    (K : Finset (Finset (Fin n)))
    (hsubK : ∀ i, ∀ A ∈ S.starBlocks i, A ∈ K)
    (hdisj_out : ∀ i j' : Fin k, i ≠ j' → Disjoint (S.starBlocks i) (S.starBlocks j'))
    (hcard : ∀ i, (S.starBlocks i).card = (S.R i).card + 1)
    (z : Fin k) (hz : S.evictionFree z)
    (hk : 1 ≤ k) :
    ∃ G' : Finset (Finset (Finset (Fin n))),
      (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
      (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∑ i : Fin k, (S.R i).card) < (G'.biUnion id).card - G'.card := by
  -- extract choice function from eviction-freeness
  have hch : ∀ b ∈ S.starBlocks z, ∃ j : Fin k, j ≠ z ∧ S.fits b j := hz
  choose! f hfz hfit using hch
  classical
  set f' : Finset (Fin n) → Fin k := fun b => if h : b ∈ S.starBlocks z then f b h else z with hf'
  have hfz' : ∀ b ∈ S.starBlocks z, f' b ≠ z := by
    intro b hb
    simp only [hf']
    rw [dif_pos hb]
    exact hfz b hb
  have hfit' : ∀ b ∈ S.starBlocks z, S.fits b (f' b) := by
    intro b hb
    simp only [hf']
    rw [dif_pos hb]
    exact hfit b hb
  refine ⟨S.evictionGrouping z f', ?_, ?_, ?_⟩
  · intro g hg
    unfold StarDecomp.evictionGrouping at hg
    rw [Finset.mem_image] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [Finset.mem_erase] at hj
    refine ⟨?_, evictGroup_card_ge_two S z j f' hcard, ?_⟩
    · intro A hA
      unfold StarDecomp.evictGroup at hA
      rw [Finset.mem_union, Finset.mem_filter] at hA
      rcases hA with hA | ⟨hA, -⟩
      · exact hsubK j A hA
      · exact hsubK z A hA
    · exact evictGroup_within S z j hj.1 f' hfit'
  · intro g₁ hg1 g₂ hg2 hne
    exact evictionGrouping_pairwise S z hdisj_out f'
      (evictGroup_injOn S z hdisj_out f') hfz' g₁ hg1 g₂ hg2 hne
  · have hprof := eviction_profit_improvement S z hdisj_out hcard f' hfz' hk
    omega

end EvictionChain

namespace EvictionChain

variable {n k : ℕ}

/-- No eviction-free star forces fully-blocked concentration. -/
theorem fb_concentration_of_no_evictionFree (S : StarDecomp n k)
    (h : ¬ ∃ z, S.evictionFree z) :
    ∀ z, ∃ b ∈ S.starBlocks z, S.fullyBlocked b z := by
  intro z
  have hz : ¬ S.evictionFree z := fun ev => h ⟨z, ev⟩
  unfold StarDecomp.evictionFree at hz
  push Not at hz
  obtain ⟨b, hb, hfit⟩ := hz
  exact ⟨b, hb, not_fits_impfullyBlocked (fun j hj => hfit j hj)⟩

/-- starBlocks card from leaf hypotheses. -/
theorem starBlocks_card_of_notMem (S : StarDecomp n k) (i : Fin k)
    (h : S.L i ∉ S.R i) :
    (S.starBlocks i).card = (S.R i).card + 1 := by
  unfold StarDecomp.starBlocks
  rw [Finset.card_insert_of_notMem h]

end EvictionChain

open EvictionChain in
def H1 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → 2*r*r-r ≤ n →
  n ≤ r*((n-r)/(r-1)) → (∃ T ∈ K, T.card = r) → (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  n + 2*r*r - 2*r + 1 ≤ K.card → (5*r - 4)*n < (3*r - 2)*K.card →
  (K.card ≤ 2*n → (r - 1)^2*(2*n - K.card)^5 < 6*r^2*n^4) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    n + 2*r*(r - 1) + M.card < K.card + 3) →
  (∃ A ∈ K, r < A.card) →
  ∀ (k : ℕ) (L : Fin k → Finset (Fin n)) (R : Fin k → Finset (Finset (Fin n)))
    (U : Finset (Finset (Fin n))),
  (∀ i, L i ∈ K) → (∀ i, R i ⊆ K) → (∀ i, 1 ≤ (R i).card) → (∀ i, L i ∉ R i) →
  (∀ i, ∀ A ∈ insert (L i) (R i), ∀ B ∈ insert (L i) (R i), A ≠ B → Disjoint A B) →
  (∀ i j, i ≠ j → Disjoint (insert (L i) (R i)) (insert (L j) (R j))) →
  Function.Injective L → U ⊆ K → (∀ i, Disjoint (insert (L i) (R i)) U) →
  (∀ A ∈ U, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty) → (∀ i, ∀ A ∈ U, (L i ∩ A).Nonempty) →
  K.card = U.card + k + (∑ i : Fin k, (R i).card) →
  U.card + k = n + 1 → r + 1 ≤ k →
  (¬ ∃ w : Fin n → ℝ, ∀ A ∈ U ∪ univ.image L, ∑ x ∈ A, w x = 1) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (∀ A ∈ R i, Disjoint x A) → ∃ B ∈ R j, ¬ Disjoint y B) →
  (∀ i j, i ≠ j → Disjoint (L i) (L j) → ∀ x ∈ U,
    (∀ A ∈ R i, Disjoint x A) → (∀ B ∈ R j, Disjoint x B) →
    ∃ A ∈ R i, ∃ B ∈ R j, ¬ Disjoint A B) →
  (∃ (S : Finset (Fin k)) (i₀ : Fin k), i₀ ∈ S ∧ r + 1 ≤ S.card ∧
    ∀ j ∈ S, j ≠ i₀ → Disjoint (L i₀) (L j)) →
  (∀ z : Fin k, ∃ b ∈ insert (L z) (R z),
    ∀ jj : Fin k, jj ≠ z → ∃ A ∈ insert (L jj) (R jj), (b ∩ A).Nonempty) →
  ∃ G' : Finset (Finset (Finset (Fin n))),
    (∀ g ∈ G', g ⊆ K ∧ 2 ≤ g.card ∧ ∀ A ∈ g, ∀ B ∈ g, A ≠ B → Disjoint A B) ∧
    (∀ g₁ ∈ G', ∀ g₂ ∈ G', g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
    (∑ i : Fin k, (R i).card) < (G'.biUnion id).card - G'.card

theorem main : H1 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hfbc n r K hr hnn hnru hex hmin hlin hdeg htr hKl hratio hq hMn hbig
    k L R U hLK hRK hR1 hLnR hstar hcross hLinj hUK hUd hclique hhit hKc hdense hkr1 hfarkas hno5 hnomerge hsync
  classical
  set S : EvictionChain.StarDecomp n k := ⟨L, R, hstar, hLinj, hR1⟩ with hS
  have hcard : ∀ i, (S.starBlocks i).card = (S.R i).card + 1 :=
    fun i => EvictionChain.starBlocks_card_of_notMem S i (hLnR i)
  have hsubK : ∀ i, ∀ A ∈ S.starBlocks i, A ∈ K := by
    intro i A hA
    unfold EvictionChain.StarDecomp.starBlocks at hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · exact hLK i
    · exact hRK i hA
  have hdisj_out : ∀ i j : Fin k, i ≠ j → Disjoint (S.starBlocks i) (S.starBlocks j) := hcross
  by_cases hev : ∃ z, S.evictionFree z
  · obtain ⟨z, hz⟩ := hev
    have hk1 : 1 ≤ k := by
      have h1 := hkr1
      have h2 := hr
      omega
    exact EvictionChain.leaf_adapter_eviction_closes S K hsubK hdisj_out hcard z hz hk1
  · have hconc := EvictionChain.fb_concentration_of_no_evictionFree S hev
    apply hfbc n r K hr hnn hnru hex hmin hlin hdeg htr hKl hratio hq hMn hbig
      k L R U hLK hRK hR1 hLnR hstar hcross hLinj hUK hUd hclique hhit hKc hdense hkr1 hfarkas hno5 hnomerge hsync
    intro z
    obtain ⟨b, hb, hfb⟩ := hconc z
    exact ⟨b, hb, hfb⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R3
