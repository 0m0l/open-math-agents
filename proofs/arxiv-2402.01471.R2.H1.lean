import OMAReductions.R_arxiv_2402_01471_R2

-- Step arxiv-2402.01471.R2.H1: the small-diameter branch l + 5 <= 2k, by dense counting.
-- Credit: @auto-network

namespace OMA.FL.Dense
open OMA.S_arxiv_2402_01471 Finset

theorem mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hxy,hne⟩,hs⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact ⟨x,hx,y,hy,hne,hs⟩
  · rintro ⟨x,hx,y,hy,hne,hs⟩
    exact ⟨(x,y),⟨Finset.mem_product.mpr ⟨hx,hy⟩,hne⟩,hs⟩

theorem interval_card_of_missing {A B : Finset ℕ} {l r : ℕ}
    (hB : B ⊆ A) (hrange : ∀ b ∈ B, l ≤ b ∧ b ≤ r)
    (hmiss : l+r ∉ restrictedSumset A) :
    B.card ≤ (r-l)/2+1 := by
  let f := fun a : ℕ => min (a-l) (r-a)
  refine Finset.card_le_card_of_injOn (t := Finset.range ((r-l)/2+1)) f ?_ ?_ |>.trans_eq (Finset.card_range _)
  · intro a ha
    have ha' := hrange a ha
    change f a ∈ Finset.range _
    rw [Finset.mem_range]
    dsimp [f]
    omega
  · intro a ha b hb he
    change a ∈ B at ha
    change b ∈ B at hb
    have ha' := hrange a ha
    have hb' := hrange b hb
    by_contra hn
    apply hmiss
    refine mem_restricted.mpr ⟨a,hB ha,b,hB hb,hn,?_⟩
    dsimp [f] at he
    omega

theorem hole_has_sum {A : Finset ℕ} {l w : ℕ}
    (hA : ∀ a ∈ A, a ≤ l) (hk : 2 * A.card ≥ l+5) (hw : w ≤ l) :
    w ∈ restrictedSumset A ∨ l+w ∈ restrictedSumset A := by
  by_contra! h
  have hp := interval_card_of_missing (B := A.filter (· ≤ w)) (l := 0) (r := w)
    (Finset.filter_subset _ _) (fun a ha => ⟨Nat.zero_le a,(Finset.mem_filter.mp ha).2⟩)
    (by simpa using h.1)
  have hq := interval_card_of_missing (B := A.filter (fun a => ¬ a ≤ w)) (l := w) (r := l)
    (Finset.filter_subset _ _)
    (fun a ha => ⟨Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2),
      hA a (Finset.mem_filter.mp ha).1⟩)
    (by simpa [Nat.add_comm] using h.2)
  have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun a => a ≤ w)
  omega

theorem dense_bound {A : Finset ℕ} {l : ℕ} (hlpos : 0 < l) (h0 : 0 ∈ A)
    (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) (hk : l+5 ≤ 2 * A.card) :
    l + A.card - 2 ≤ (restrictedSumset A).card := by
  let low := A.erase 0
  let high := (low.erase l).image (l + ·)
  let holes := Finset.range (l+1) \ A
  let f := fun w => if w ∈ restrictedSumset A then w else l+w
  let extra := holes.image f
  have hlow : low ⊆ restrictedSumset A := by
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    exact mem_restricted.mpr ⟨a,hm,0,h0,hne,by omega⟩
  have hhigh : high ⊆ restrictedSumset A := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact mem_restricted.mpr ⟨l,hl,b,(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2,
      (Finset.mem_erase.mp hb).1.symm,rfl⟩
  have hhole : ∀ w ∈ holes, 0 < w ∧ w < l ∧ w ∉ A := by
    intro w hw
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hw
    rw [Finset.mem_range] at hr
    exact ⟨by by_contra! hh; exact hn (by rwa [show w = 0 by omega]),
      by by_contra! hh; exact hn (by rwa [show w = l by omega]),hn⟩
  have hextra : extra ⊆ restrictedSumset A := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    dsimp [f]
    split_ifs with hs
    · exact hs
    · exact (hole_has_sum hA hk (hhole w hw).2.1.le).resolve_left hs
  have hdis1 : Disjoint low high := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hh
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
    have hb' := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hlo := hA (l+b) (Finset.mem_erase.mp ha).2
    omega
  have hdis2 : Disjoint (low ∪ high) extra := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hw0,hwl,hwa⟩ := hhole w hw
    have hlower := fun b (hb : b ∈ low) => hA b (Finset.mem_erase.mp hb).2
    rcases Finset.mem_union.mp ha with hlo | hhi
    · have hle := hlower _ hlo
      dsimp [f] at hlo hle
      split_ifs at hlo hle
      · exact hwa (Finset.mem_erase.mp hlo).2
      · omega
    · obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hhi
      have hba := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      dsimp [f] at hbe
      split_ifs at hbe
      · omega
      · exact hwa (by rwa [show w = b by omega])
  have hcardLow := Finset.card_erase_of_mem h0
  have hcardHigh : high.card = low.card-1 := by
    dsimp [high]
    rw [Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega,hl⟩)]
  have hcardExtra : extra.card = holes.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    change a ∈ holes at ha
    change b ∈ holes at hb
    have ha' := hhole a ha
    have hb' := hhole b hb
    dsimp [f] at h
    split_ifs at h <;> omega
  have hcardHoles : holes.card + A.card = l+1 := by
    have hsub : A ⊆ Finset.range (l+1) := fun a ha => Finset.mem_range.mpr (by have := hA a ha; omega)
    simpa [holes] using Finset.card_sdiff_add_card_eq_card hsub
  have hsub : (low ∪ high) ∪ extra ⊆ restrictedSumset A :=
    Finset.union_subset (Finset.union_subset hlow hhigh) hextra
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1] at hc
  change low.card = A.card - 1 at hcardLow
  omega



end OMA.FL.Dense

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2.H1 := by
  intro A l hk hkl h0 hl hle _hg hd
  exact OMA.FL.Dense.dense_bound (by omega) h0 hl hle hd
