import OMAReductions.R_arxiv_2608_04760_R2_H2_R2


-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

-- Source Common

/-!
Project Freiman–Lev, FL/Common.lean (lead, interface v0). Shared API for every step file.
Sets are `Finset ℕ`, normalized (`0 ∈ A`, max `l`), `R A := restrictedSumset A` (sums of two
distinct elements). Conditions of the papers are stated in counting form where possible
(e.g. `a_i < 2i` ⇔ `i + 1 ≤ #(A ∩ [0, 2i))`), so signatures avoid sorted-index plumbing.
-/

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

theorem R_mono {A B : Finset ℕ} (h : A ⊆ B) : R A ⊆ R B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
  exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩

/-- The second largest element is below `t`. -/
def SecondMaxLt (A : Finset ℕ) (l t : ℕ) : Prop := ∀ a ∈ A, a ≠ l → a < t

/-- Locally dense prefix in counting form: `a_i < 2i` for `1 ≤ i ≤ k − 2`. -/
def LocallyDense (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

/-- Translation: shifting by `c` shifts the restricted sumset by `2c`. -/
theorem R_add_const (A : Finset ℕ) (c : ℕ) :
    R (A.image (· + c)) = (R A).image (· + 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega, by ring⟩

/-- Reflection of a normalized set: `a ↦ l − a`. -/
theorem R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    R (A.image (l - ·)) = (R A).image (2 * l - ·) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨l - a, ⟨a, ha, rfl⟩, l - b, ⟨b, hb, rfl⟩, by omega, by omega⟩

theorem card_R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (R (A.image (l - ·))).card = (R A).card := by
  rw [R_reflect A l hA]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨c, hc, d, hd, -, rfl⟩ := mem_R.1 hy
  have := hA a ha; have := hA b hb; have := hA c hc; have := hA d hd
  simp only at hxy
  omega

/-- Adding a new maximum `m` to a set with at least two elements adds at least two sums. -/
theorem card_R_insert_max (A : Finset ℕ) (m : ℕ) (hm : ∀ a ∈ A, a < m) (h : 2 ≤ A.card) :
    (R A).card + 2 ≤ (R (insert m A)).card := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  set x := A.max' hne with hx
  have hxA : x ∈ A := max'_mem A hne
  have hne' : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]; omega
  set y := (A.erase x).max' hne' with hy
  have hyA' : y ∈ A.erase x := max'_mem _ hne'
  have hyA : y ∈ A := mem_of_mem_erase hyA'
  have hyx : y < x := by
    have h1 : y ≤ x := le_max' A y hyA
    have h2 : y ≠ x := ne_of_mem_erase hyA'
    omega
  -- every old sum is at most x + y
  have hold : ∀ s ∈ R A, s ≤ x + y := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
    have hax : a ≤ x := le_max' A a ha
    have hbx : b ≤ x := le_max' A b hb
    rcases lt_or_eq_of_le hax with hax' | hax'
    · have hay : a ≤ y := le_max' _ a (mem_erase.2 ⟨by omega, ha⟩)
      omega
    · have hby : b ≤ y := le_max' _ b (mem_erase.2 ⟨by omega, hb⟩)
      omega
  have hsub : R A ∪ {m + y, m + x} ⊆ R (insert m A) := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact R_mono (subset_insert m A) hs
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_R.2 ⟨m, mem_insert_self m A, y, mem_insert_of_mem hyA, by have := hm y hyA; omega, rfl⟩
      · exact mem_R.2 ⟨m, mem_insert_self m A, x, mem_insert_of_mem hxA, by have := hm x hxA; omega, rfl⟩
  have hdisj : Disjoint (R A) {m + y, m + x} := by
    rw [disjoint_left]
    intro s hs hs'
    have := hold s hs
    have hmx := hm x hxA
    simp only [mem_insert, mem_singleton] at hs'
    rcases hs' with rfl | rfl <;> omega
  have hpair : ({m + y, m + x} : Finset ℕ).card = 2 := by
    rw [card_pair]; omega
  calc (R A).card + 2 = (R A ∪ {m + y, m + x}).card := by
        rw [card_union_of_disjoint hdisj, hpair]
    _ ≤ _ := card_le_card hsub

/-- The elementary bound `|R A| ≥ 2|A| − 3`. -/
theorem card_R_ge (A : Finset ℕ) (h : 2 ≤ A.card) : 2 * A.card - 3 ≤ (R A).card := by
  classical
  induction hn : A.card generalizing A with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · -- |A| = 2: one sum
      have h2 : A.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have : a + b ∈ R {a, b} := mem_R.2 ⟨a, by simp, b, by simp, hab, rfl⟩
      have := card_pos.2 ⟨_, this⟩
      omega
    · have hne : A.Nonempty := card_pos.1 (by omega)
      set m := A.max' hne
      have hmA : m ∈ A := max'_mem A hne
      have hcard : (A.erase m).card = n := by rw [card_erase_of_mem hmA]; omega
      have hlt : ∀ a ∈ A.erase m, a < m := fun a ha =>
        lt_of_le_of_ne (le_max' A a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have h1 := ih (A.erase m) (by omega) hcard
      have h2 := card_R_insert_max (A.erase m) m hlt (by omega)
      rw [insert_erase hmA] at h2
      omega

end OMA.FL

-- Source Descent

/-!
Freiman–Lev, the factored descent of 2402 v3 §6 (lead). For a normalized `A` (max `l`,
second largest `< 2k − 4`) that is not locally dense, the last bad index `t` (`a_t ≥ 2t`) gives
`a_t = 2t`, `a_{t+1} = 2t + 1`, exactly `t` elements below `2t`, a further element in
`{2t+2, 2t+3}` unless `t = k − 3`, and a locally dense shifted suffix `(A ∩ [2t, ∞)) − 2t` of
size `k − t`. Everything is in counting form `f i = #(A ∩ [0, 2i))`.
-/

namespace OMA.FL
open Finset

/-- `f A i = #(A ∩ [0, 2i))`. -/
def lowCount (A : Finset ℕ) (i : ℕ) : ℕ := (A.filter (· < 2 * i)).card

lemma lowCount_succ (A : Finset ℕ) (i : ℕ) :
    lowCount A (i + 1) = lowCount A i + (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card := by
  unfold lowCount
  rw [← card_union_of_disjoint]
  · congr 1; ext a; simp only [mem_filter, mem_union]; by_cases hA : a ∈ A <;> simp [hA] <;> omega
  · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega

lemma window_card_le (A : Finset ℕ) (i : ℕ) :
    (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card ≤ 2 := by
  calc _ ≤ ({2 * i, 2 * i + 1} : Finset ℕ).card := by
        apply card_le_card; intro a ha; simp only [mem_filter] at ha
        simp only [mem_insert, mem_singleton]; omega
    _ ≤ 2 := card_le_two

lemma window_mem (A : Finset ℕ) (i : ℕ) (h : 2 ≤ (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card) :
    2 * i ∈ A ∧ 2 * i + 1 ∈ A := by
  have hsub : A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2) ⊆ {2 * i, 2 * i + 1} := by
    intro a ha; simp only [mem_filter] at ha; simp only [mem_insert, mem_singleton]; omega
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair (by omega)]; exact h)
  constructor
  · have : 2 * i ∈ A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2) := by rw [heq]; simp
    exact (mem_filter.1 this).1
  · have : 2 * i + 1 ∈ A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2) := by rw [heq]; simp
    exact (mem_filter.1 this).1

lemma window_pos (A : Finset ℕ) (i : ℕ) (h : 1 ≤ (A.filter (fun a => 2 * i ≤ a ∧ a < 2 * i + 2)).card) :
    2 * i ∈ A ∨ 2 * i + 1 ∈ A := by
  obtain ⟨a, ha⟩ := card_pos.1 h
  simp only [mem_filter] at ha
  rcases (show a = 2 * i ∨ a = 2 * i + 1 by omega) with rfl | rfl
  · exact Or.inl ha.1
  · exact Or.inr ha.1

/-- Counting below `2(t + j)` versus below `2t` is monotone, and the difference is the window. -/
lemma lowCount_mono (A : Finset ℕ) {i j : ℕ} (h : i ≤ j) : lowCount A i ≤ lowCount A j := by
  unfold lowCount; apply card_le_card; intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩

/-- **The factored descent.** -/
theorem descent (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ a ∈ A, a ≤ l) (hk : 3 ≤ A.card)
    (hsec : SecondMaxLt A l (2 * A.card - 4)) (hnd : ¬ LocallyDense A) :
    ∃ t, 1 ≤ t ∧ t + 3 ≤ A.card ∧ 2 * t ∈ A ∧ 2 * t + 1 ∈ A ∧ lowCount A t = t ∧
      (t + 3 < A.card → (2 * t + 2 ∈ A ∨ 2 * t + 3 ∈ A)) ∧
      ((A.filter (2 * t ≤ ·)).card = A.card - t) ∧
      LocallyDense ((A.filter (2 * t ≤ ·)).image (· - 2 * t)) := by
  classical
  set k := A.card with hkdef
  -- bad indices
  have hbadex : ∃ i, 1 ≤ i ∧ i + 2 ≤ k ∧ lowCount A i ≤ i := by
    unfold LocallyDense at hnd; push Not at hnd
    obtain ⟨i, h1, h2, h3⟩ := hnd; exact ⟨i, h1, h2, by unfold lowCount; omega⟩
  -- index k - 2 is good: every element but l is below 2k - 4
  have hgood_top : k - 2 + 1 ≤ lowCount A (k - 2) := by
    unfold lowCount
    have hsub : A.erase l ⊆ A.filter (· < 2 * (k - 2)) := by
      intro a ha
      have := hsec a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
      exact mem_filter.2 ⟨mem_of_mem_erase ha, by omega⟩
    have := card_le_card hsub; rw [card_erase_of_mem hl] at this; omega
  -- the last bad index
  let bad := (range (k - 1)).filter (fun i => 1 ≤ i ∧ lowCount A i ≤ i)
  have hbadne : bad.Nonempty := by
    obtain ⟨i, h1, h2, h3⟩ := hbadex
    exact ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), h1, h3⟩⟩
  set t := bad.max' hbadne with ht
  have htmem : t ∈ bad := max'_mem bad hbadne
  simp only [bad, mem_filter, mem_range] at htmem
  obtain ⟨htk, ht1, htbad⟩ := htmem
  have hlast : ∀ i, t < i → i + 2 ≤ k → i + 1 ≤ lowCount A i := by
    intro i hti hik
    by_contra hc; push Not at hc
    have : i ∈ bad := mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩
    have := le_max' bad i this; omega
  have htk3 : t + 3 ≤ k := by
    by_contra hc
    have : t = k - 2 := by omega
    rw [this] at htbad; omega
  -- step t → t+1
  have hstep := lowCount_succ A t
  have hgood1 := hlast (t + 1) (by omega) (by omega)
  have hw := window_card_le A t
  have htt : lowCount A t = t := by omega
  obtain ⟨h2t, h2t1⟩ := window_mem A t (by omega)
  refine ⟨t, ht1, htk3, h2t, h2t1, htt, ?_, ?_, ?_⟩
  · intro hlt
    have hgood2 := hlast (t + 2) (by omega) (by omega)
    have hstep2 := lowCount_succ A (t + 1)
    rw [show t + 1 + 1 = t + 2 from rfl] at hstep2
    have := window_pos A (t + 1) (by omega)
    simpa [show 2 * (t + 1) = 2 * t + 2 by ring] using this
  · -- the suffix has k - t elements
    have hsplit : (A.filter (· < 2 * t)).card + (A.filter (2 * t ≤ ·)).card = k := by
      rw [← card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA : a ∈ A <;> simp [hA] <;> omega
      · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
    unfold lowCount at htt; omega
  · -- the shifted suffix is locally dense
    intro i hi1 hi2
    have hinj : Set.InjOn (· - 2 * t) (A.filter (2 * t ≤ ·) : Set ℕ) := by
      intro x hx y hy hxy; simp only [coe_filter, Set.mem_setOf_eq] at hx hy; simp only at hxy; omega
    have hcardS : ((A.filter (2 * t ≤ ·)).image (· - 2 * t)).card = (A.filter (2 * t ≤ ·)).card :=
      card_image_of_injOn hinj
    have hsplit : (A.filter (· < 2 * t)).card + (A.filter (2 * t ≤ ·)).card = k := by
      rw [← card_union_of_disjoint]
      · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA : a ∈ A <;> simp [hA] <;> omega
      · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
    have hSk : (A.filter (2 * t ≤ ·)).card = k - t := by unfold lowCount at htt; omega
    rw [hcardS, hSk] at hi2
    -- elements of the shifted suffix below 2i ↔ elements of A in [2t, 2(t+i))
    have heq : ((A.filter (2 * t ≤ ·)).image (· - 2 * t)).filter (· < 2 * i) =
        ((A.filter (fun a => 2 * t ≤ a ∧ a < 2 * (t + i))).image (· - 2 * t)) := by
      ext x; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨a, ⟨ha, hta⟩, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hta, by omega⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hta, hat⟩, rfl⟩; exact ⟨⟨a, ⟨ha, hta⟩, rfl⟩, by omega⟩
    rw [heq, card_image_of_injOn]
    · have hgood := hlast (t + i) (by omega) (by omega)
      have hdiff : lowCount A (t + i) = lowCount A t +
          (A.filter (fun a => 2 * t ≤ a ∧ a < 2 * (t + i))).card := by
        unfold lowCount; rw [← card_union_of_disjoint]
        · congr 1; ext a; simp only [mem_union, mem_filter]; by_cases hA : a ∈ A <;> simp [hA] <;> omega
        · rw [disjoint_left]; intro a ha hb; simp only [mem_filter] at ha hb; omega
      omega
    · intro x hx y hy hxy; simp only [coe_filter, Set.mem_setOf_eq] at hx hy; simp only at hxy; omega

end OMA.FL

-- Source B3_T1Count

namespace OMA.FL
open Finset

theorem overlap_bounded {P S O : Finset ℕ} {u w : ℕ}
    (hP : ∀ p ∈ P, p ≤ w) (hS : ∀ s ∈ S, u ≤ s)
    (hPoutside : ∀ p ∈ P, p ∉ O → p < u)
    (hSoutside : ∀ s ∈ S, s ∉ O → w < s) :
    R P ∩ R S ⊆ R O := by
  intro n hn
  by_contra hnO
  obtain ⟨⟨p,hp,q,hq,hpq,heP⟩, ⟨s,hs,t,ht,hst,heS⟩⟩ :=
    (mem_inter.mp hn).imp mem_R.mp mem_R.mp
  have hPsmall : n < u + w := by
    by_cases ho : p ∈ O
    · have hqo : q ∉ O := fun hqo => hnO (mem_R.mpr ⟨p,ho,q,hqo,hpq,heP⟩)
      have := hP p hp
      have := hPoutside q hq hqo
      omega
    · have := hP q hq
      have := hPoutside p hp ho
      omega
  by_cases ho : s ∈ O
  · have hto : t ∉ O := fun hto => hnO (mem_R.mpr ⟨s,ho,t,hto,hst,heS⟩)
    have := hS s hs
    have := hSoutside t ht hto
    omega
  · have := hS t ht
    have := hSoutside s hs ho
    omega

theorem overlap_three_sums (u v w : ℕ) :
    (R {u,v,w}).card ≤ 3 := by
  have hs : R {u,v,w} ⊆ {u+v,u+w,v+w} := by
    intro n hn
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_R.mp hn
    simp only [mem_insert, mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [Nat.add_comm]
  exact (card_le_card hs).trans (card_insert_le _ _ |>.trans (by
    have h := card_insert_le (u+w) ({v+w} : Finset ℕ)
    simp only [card_singleton] at h
    omega))

theorem union_sum_count {A P S : Finset ℕ}
    (hP : P ⊆ A) (hS : S ⊆ A) (hmax : (R P ∩ R S).card ≤ 3) :
    (R P).card + (R S).card ≤ (R A).card + 3 := by
  have h := card_union_add_card_inter (R P) (R S)
  have hsub := card_le_card (union_subset (R_mono hP) (R_mono hS))
  omega

theorem union_sum_count_extra {A P S : Finset ℕ}
    (hP : P ⊆ A) (hS : S ⊆ A) (hmax : (R P ∩ R S).card ≤ 3)
    {x : ℕ} (hx : x ∈ R A) (hxP : x ∉ R P) (hxS : x ∉ R S) :
    (R P).card + (R S).card ≤ (R A).card + 2 := by
  have h := card_union_add_card_inter (R P) (R S)
  have hsub : insert x (R P ∪ R S) ⊆ R A :=
    insert_subset hx (union_subset (R_mono hP) (R_mono hS))
  have hn : x ∉ R P ∪ R S := by simp [hxP,hxS]
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hn] at hle
  omega

theorem cross_sum_not_left {P : Finset ℕ} {u : ℕ}
    (hP : ∀ a ∈ P, a ≤ u + 3)
    (hsmall : ∀ a ∈ P, a < u → a + 2 ≤ u)
    (hno : u + 2 ∉ P) :
    2 * u + 2 ∉ R P := by
  intro h
  obtain ⟨a,ha,b,hb,hn,he⟩ := mem_R.mp h
  have hla := hP a ha
  have hlb := hP b hb
  have hsa := hsmall a ha
  have hsb := hsmall b hb
  have hna : a ≠ u + 2 := fun h => hno (h ▸ ha)
  have hnb : b ≠ u + 2 := fun h => hno (h ▸ hb)
  omega

end OMA.FL

-- Source B3_T1Split

namespace OMA.FL
open Finset

theorem gcd_one_of_consecutive {A : Finset ℕ} {u : ℕ}
    (hu : u ∈ A) (hv : u + 1 ∈ A) : A.gcd id = 1 := by
  have h₁ : A.gcd id ∣ u := gcd_dvd (f := id) hu
  have h₂ : A.gcd id ∣ u + 1 := gcd_dvd (f := id) hv
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub h₂ h₁)

theorem shifted_back_eq {S : Finset ℕ} {u : ℕ} (hu : ∀ s ∈ S, u ≤ s) :
    (S.image (· - u)).image (· + u) = S := by
  ext s
  simp only [image_image, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [Nat.sub_add_cancel (hu x hx)] using hx
  · intro hx
    exact ⟨s,hx,Nat.sub_add_cancel (hu s hx)⟩

theorem translated_sum_card {S : Finset ℕ} {u : ℕ} (hu : ∀ s ∈ S, u ≤ s) :
    (R S).card = (R (S.image (· - u))).card := by
  conv_lhs => rw [← shifted_back_eq hu, R_add_const]
  exact card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

theorem shifted_sum_not_mem {S : Finset ℕ} {u x : ℕ} (hu : ∀ s ∈ S, u ≤ s)
    (hx : x ∉ R (S.image (· - u))) : x + 2*u ∉ R S := by
  intro h
  rw [← shifted_back_eq hu, R_add_const] at h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  have : y = x := Nat.add_right_cancel he
  exact hx (this ▸ hy)

theorem T1_prefix_window {A : Finset ℕ} {t w : ℕ}
    (ht : lowCount A t = t) (hu : 2*t ∈ A) (hv : 2*t+1 ∈ A) (hw : w ∈ A)
    (hwcase : w = 2*t+2 ∨ w = 2*t+3 ∧ 2*t+2 ∉ A) :
    (A.filter (· ≤ w)).card = t+3 ∧
    ∀ p ∈ A, 2*t ≤ p → p ≤ w → p ∈ ({2*t,2*t+1,w} : Finset ℕ) := by
  have hwlo : 2*t+2 ≤ w := by omega
  have hclass : ∀ p ∈ A, 2*t ≤ p → p ≤ w → p ∈ ({2*t,2*t+1,w} : Finset ℕ) := by
    intro p hp hlo hhi
    simp only [mem_insert, mem_singleton]
    rcases hwcase with h | ⟨h,hn⟩
    · omega
    · have hne : p ≠ 2*t+2 := fun e => hn (e ▸ hp)
      omega
  refine ⟨?_,hclass⟩
  have heq : A.filter (· ≤ w) = A.filter (· < 2*t) ∪ {2*t,2*t+1,w} := by
    ext p
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hp,hp'⟩
      by_cases h : p < 2*t
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr (hclass p hp (by omega) hp')
    · rintro (⟨hp,hp'⟩ | hp)
      · exact ⟨hp,by omega⟩
      · simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨hu,by omega⟩
        · exact ⟨hv,by omega⟩
        · exact ⟨hw,by omega⟩
  have hdis : Disjoint (A.filter (· < 2*t)) ({2*t,2*t+1,w} : Finset ℕ) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxl := (mem_filter.mp hx).2
    simp only [mem_insert,mem_singleton] at hy
    omega
  have hcard : ({2*t,2*t+1,w} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (by omega)]
    simp only [mem_insert,mem_singleton,not_or]
    omega
  rw [heq, card_union_of_disjoint hdis, hcard]
  exact congrArg (· + 3) ht

end OMA.FL

-- Source B3_LocalCore

namespace OMA.FL

open Finset

def foldAt (b x : ℕ) : ℕ := min x (b - x)

theorem foldAt_le_half {b x : ℕ} (hx : x ≤ b) : foldAt b x ≤ b / 2 := by
  unfold foldAt
  rcases le_total x (b - x) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

theorem foldAt_eq_or_sum {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b)
    (h : foldAt b x = foldAt b y) : x = y ∨ x + y = b := by
  unfold foldAt at h
  rcases le_total x (b - x) with h₁ | h₁ <;>
    rcases le_total y (b - y) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_left h₁, min_eq_right h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_right h₂] at h
    omega

theorem foldAt_injOn {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    Set.InjOn (foldAt b) (↑(A.filter (· ≤ b)) : Set ℕ) := by
  intro x hx y hy heq
  have hx' := mem_filter.mp (show x ∈ A.filter (· ≤ b) from hx)
  have hy' := mem_filter.mp (show y ∈ A.filter (· ≤ b) from hy)
  rcases foldAt_eq_or_sum hx'.2 hy'.2 heq with h | h
  · exact h
  · by_contra hne
    exact hb (mem_R.mpr ⟨x, hx'.1, y, hy'.1, hne, h⟩)

theorem card_le_half_of_missing {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    (A.filter (· ≤ b)).card ≤ b / 2 + 1 := by
  have hsub : (A.filter (· ≤ b)).image (foldAt b) ⊆ range (b / 2 + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  simpa [card_image_of_injOn (foldAt_injOn (A := A) hb)] using card_le_card hsub

theorem card_subset_card {A : Finset ℕ} {x y : ℕ} (h : x ≤ y) :
    (A.filter (· < x)).card ≤ (A.filter (· ≤ y)).card :=
  card_le_card (fun _ hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.le.trans h⟩)

def DensePrefix (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

theorem densePrefix_erase {A : Finset ℕ} {l : ℕ} (hl : l ∈ A)
    (hlarge : 2 * A.card ≤ l + 2) (hd : LocallyDense A) :
    DensePrefix (A.erase l) := by
  intro i hi hic
  rw [card_erase_of_mem hl] at hic
  have hcount := hd i hi (by omega)
  have heq : (A.erase l).filter (· < 2 * i) = A.filter (· < 2 * i) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, hx⟩
      exact ⟨ha, hx⟩
    · rintro ⟨ha, hx⟩
      exact ⟨⟨by omega, ha⟩, hx⟩
  rwa [heq]


theorem missing_even {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ} (hb : b ∉ R A)
    (htop : b + 2 ≤ 2 * A.card) : b % 2 = 0 := by
  by_contra hodd
  have hc := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    have he : 2 * (b / 2 + 1) = b + 1 := by omega
    simp only [he, Nat.lt_succ_iff]
  rw [heq] at hc
  have hupper := card_le_half_of_missing hb
  omega

theorem missing_card_eq {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).card = b / 2 + 1 := by
  have hEven := missing_even hd hb htop
  have hcount := hd (b / 2) (by omega) (by omega)
  have hle : 2 * (b / 2) ≤ b := by omega
  exact le_antisymm (card_le_half_of_missing hb)
    (hcount.trans (card_subset_card (A := A) hle))

theorem missing_fold_image {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).image (foldAt b) = range (b / 2 + 1) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  · rw [card_range, card_image_of_injOn (foldAt_injOn (A := A) hb),
      missing_card_eq hd hb hpos htop]

theorem missing_pair_hit {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) : x ∈ A ∨ b - x ∈ A := by
  have hm : foldAt b x ∈ range (b / 2 + 1) :=
    mem_range.mpr (by have := foldAt_le_half hx; omega)
  rw [← missing_fold_image hd hb hpos htop] at hm
  obtain ⟨y, hy, heq⟩ := mem_image.mp hm
  have hya := mem_filter.mp hy
  rcases foldAt_eq_or_sum hx hya.2 heq.symm with h | h
  · exact Or.inl (h ▸ hya.1)
  · have : b - x = y := by omega
    exact Or.inr (this ▸ hya.1)

theorem missing_pair_iff {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) (hne : 2 * x ≠ b) : x ∈ A ↔ b - x ∉ A := by
  constructor
  · intro hxa hba
    apply hb
    exact mem_R.mpr ⟨x, hxa, b - x, hba, by omega, by omega⟩
  · intro h
    exact (missing_pair_hit hd hb hpos htop hx).resolve_right h

theorem missing_half_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    b / 2 ∈ A := by
  have he := missing_even hd hb htop
  have hh : b - b / 2 = b / 2 := by omega
  simpa [hh] using missing_pair_hit hd hb hpos htop (x := b / 2) (by omega)

theorem missing_succ_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 4 ≤ 2 * A.card) :
    b + 1 ∈ A := by
  by_contra h
  have he := missing_even hd hb (by omega)
  have hcount := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    by_cases hh : x = b + 1
    · subst x
      simp [h]
    · exact and_congr_right (fun _ => by omega)
  rw [heq, missing_card_eq hd hb hpos (by omega)] at hcount
  omega


theorem missing_gap {A : Finset ℕ} (hd : DensePrefix A) {b c : ℕ}
    (hb : b ∉ R A) (hc : c ∉ R A) (hb0 : 0 < b)
    (hbc : b < c) (htop : c + 2 ≤ 2 * A.card) :
    2 * b + 2 ≤ c := by
  have hbe := missing_even hd hb (by omega)
  have hce := missing_even hd hc htop
  by_contra hh
  have hmid : c / 2 ≤ b := by omega
  have hcm := missing_half_mem hd hc (by omega) htop
  let holes := (range (b + 1)).filter (· ∉ A)
  have hholes : holes.card = b / 2 := by
    have hsplit := card_filter_add_card_filter_not (s := range (b + 1)) (p := (· ∈ A))
    have heq : (range (b + 1)).filter (· ∈ A) = A.filter (· ≤ b) := by
      ext x
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      exact and_comm
    rw [heq, missing_card_eq hd hb hb0 (by omega), card_range] at hsplit
    change b / 2 + 1 + holes.card = b + 1 at hsplit
    omega
  let right := (A.filter (· ≤ c)).filter (c - b ≤ ·)
  have himage : (insert (c / 2) holes).image (c - ·) = right := by
    ext x
    simp only [mem_image, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff, holes, right]
    constructor
    · rintro ⟨y, hy | ⟨hy, hyn⟩, rfl⟩
      · subst y
        have heq : c - c / 2 = c / 2 := by omega
        change (c - c / 2 ∈ A ∧ c - c / 2 ≤ c) ∧ c - b ≤ c - c / 2
        rw [heq]
        exact ⟨⟨hcm, by omega⟩, by omega⟩
      · have hneq : 2 * (c - y) ≠ c := by
          intro he
          exact hyn (show y ∈ A from (show y = c / 2 by omega) ▸ hcm)
        have hmem := (missing_pair_iff hd hc (by omega) htop (x := c - y)
          (by omega) hneq).mpr (by simpa [Nat.sub_sub_self (show y ≤ c by omega)] using hyn)
        change (c - y ∈ A ∧ c - y ≤ c) ∧ c - b ≤ c - y
        exact ⟨⟨hmem, by omega⟩, by omega⟩
    · rintro ⟨⟨hx, hxc⟩, hxlow⟩
      refine ⟨c - x, ?_, Nat.sub_sub_self hxc⟩
      by_cases h : 2 * x = c
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, (missing_pair_iff hd hc (by omega) htop hxc h).mp hx⟩
  have hinj : Set.InjOn (c - ·) (↑(insert (c / 2) holes) : Set ℕ) := by
    intro x hx y hy he
    change c - x = c - y at he
    change x ∈ insert (c / 2) holes at hx
    change y ∈ insert (c / 2) holes at hy
    simp only [mem_insert, holes, mem_filter, mem_range] at hx hy
    rcases hx with rfl | ⟨hx, _⟩ <;> rcases hy with rfl | ⟨hy, _⟩ <;> omega
  have hright : right.card = b / 2 + 1 := by
    rw [← himage, card_image_of_injOn hinj, card_insert_of_notMem, hholes]
    simp [holes, hcm]
  have hsplit := card_filter_add_card_filter_not (s := A.filter (· ≤ c)) (p := (c - b ≤ ·))
  have hleft : (A.filter (· ≤ c)).filter (fun x => ¬ c - b ≤ x) =
      A.filter (· < c - b) := by
    ext x
    simp only [mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, _⟩, hxl⟩
      exact ⟨hx, hxl⟩
    · rintro ⟨hx, hxl⟩
      exact ⟨⟨hx, by omega⟩, hxl⟩
  rw [hleft, missing_card_eq hd hc (by omega) htop] at hsplit
  change right.card + (A.filter (· < c - b)).card = c / 2 + 1 at hsplit
  rw [hright] at hsplit
  have hstrict := hd ((c - b) / 2) (by omega) (by omega)
  have he : 2 * ((c - b) / 2) = c - b := by omega
  rw [he] at hstrict
  omega

end OMA.FL

-- Source B3_LocalMiddle

namespace OMA.FL
open Finset

def middle (A : Finset ℕ) (b c : ℕ) : Finset ℕ :=
  A.filter (fun x => b < x ∧ x + b < c)

theorem foldAt_middle_image {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).image (foldAt c) = Icc (b + 1) (c / 2) := by
  have hbe := missing_even hd hb hbtop
  have hcardb := missing_card_eq hd hb hb0 hbtop
  have hsub : (middle A b c).image (foldAt c) ⊆ Icc (b + 1) (c / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hx₁, hx₂⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa, _, hx₂⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa, by omega⟩
  have hs := card_filter_add_card_filter_not (s := A.filter (fun x => x < c - b))
    (p := (· ≤ b))
  have hleft : (A.filter (fun x => x < c - b)).filter (· ≤ b) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hxb⟩
      exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨hx, by omega⟩, hxb⟩
  have hright : (A.filter (fun x => x < c - b)).filter (fun x => ¬ x ≤ b) =
      middle A b c := by
    ext x
    simp only [middle, mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, hxc⟩, hxb⟩
      exact ⟨hx,hxb,by omega⟩
    · rintro ⟨hx,hxb,hxc⟩
      exact ⟨⟨hx,by omega⟩,hxb⟩
  rw [hleft, hright, hcardb] at hs
  have hdensity := hd ((c - b) / 2) (by omega) (by omega)
  have hbound : (A.filter (fun x => x < 2 * ((c - b) / 2))).card ≤
      (A.filter (fun x => x < c - b)).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
  apply eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc, card_image_of_injOn hinj]
  omega

theorem missing_middle_pair_hit {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) : x ∈ A ∨ c - x ∈ A := by
  have hmem : foldAt c x ∈ Icc (b + 1) (c / 2) :=
    mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  rw [← foldAt_middle_image hd hb hc hb0 hbtop hbc hctop] at hmem
  obtain ⟨y, hy, he⟩ := mem_image.mp hmem
  obtain ⟨hya, _, hyc⟩ := mem_filter.mp hy
  rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with h | h
  · exact Or.inl (h ▸ hya)
  · have : c - x = y := by omega
    exact Or.inr (this ▸ hya)

theorem missing_middle_pair_iff {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) (hne : 2 * x ≠ c) :
    x ∈ A ↔ c - x ∉ A := by
  constructor
  · intro hx hc'
    exact hc (mem_R.mpr ⟨x,hx,c-x,hc',by omega,by omega⟩)
  · intro h
    exact (missing_middle_pair_hit hd hb hc hb0 hbtop hbc hctop hx₁ hx₂).resolve_right h

end OMA.FL

-- Source B3_LocalCount

namespace OMA.FL

open Finset

theorem R_insert_eq (A : Finset ℕ) (l : ℕ) (hl : l ∉ A) :
    R (insert l A) = R A ∪ A.image (l + ·) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_R.mp hs
    rcases mem_insert.mp ha with h | ha
    · subst a
      have hba := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact mem_union_right _ (mem_image.mpr ⟨b,hba,rfl⟩)
    · rcases mem_insert.mp hb with h | hb
      · subst b
        exact mem_union_right _ (mem_image.mpr ⟨a,ha,Nat.add_comm l a⟩)
      · exact mem_union_left _ (mem_R.mpr ⟨a,ha,b,hb,hab,rfl⟩)
  · intro hs
    rcases mem_union.mp hs with hs | hs
    · exact R_mono (subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      exact mem_R.mpr ⟨l, mem_insert_self _ _, a, mem_insert_of_mem ha,
        fun h => hl (h ▸ ha), rfl⟩

def lowSums (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) ∩ R A

def lowMissing (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) \ R A

theorem lowSums_card_add_missing (A : Finset ℕ) :
    (lowSums A).card + (lowMissing A).card = 2 * A.card - 2 := by
  have h := card_filter_add_card_filter_not (s := Icc 1 (2 * A.card - 2)) (p := (· ∈ R A))
  simp only [filter_mem_eq_inter, filter_notMem_eq_sdiff, Nat.card_Icc] at h
  simpa [lowSums, lowMissing] using h

theorem low_disjoint_top {A : Finset ℕ} {l : ℕ} (hl : 2 * A.card ≤ l) :
    Disjoint (lowSums A) (A.image (l + ·)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hlo : 1 ≤ x := (mem_Icc.mp (mem_inter.mp hx).1).1
  have hlow : x ≤ 2 * A.card - 2 := (mem_Icc.mp (mem_inter.mp hx).1).2
  obtain ⟨y, _, hxy⟩ := mem_image.mp hy
  change l + y = x at hxy
  omega

theorem low_upper_count {A : Finset ℕ} {l : ℕ} (hl : 2 * A.card ≤ l) (hn : l ∉ A) :
    (lowSums A).card + A.card ≤ (R (insert l A)).card := by
  rw [← card_image_of_injective A (show Function.Injective (l + ·) from fun _ _ h => Nat.add_left_cancel h),
    ← card_union_of_disjoint (low_disjoint_top hl), R_insert_eq A l hn]
  exact card_le_card (union_subset_union (inter_subset_right) (Subset.refl _))

theorem local_at_most_two {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2) :
    3 * (insert l A).card - 7 ≤ (R (insert l A)).card := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_at_most_one_strict {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 1) :
    3 * (insert l A).card - 6 ≤ (R (insert l A)).card := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_two_eq_imp {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2) (heq : (R (insert l A)).card = 3 * (insert l A).card - 7) :
    (lowMissing A).card = 2 ∧ R (insert l A) = lowSums A ∪ A.image (l + ·) := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn] at heq
  refine ⟨by omega, (eq_of_subset_of_card_le (s := lowSums A ∪ A.image (l + ·)) ?_ ?_).symm⟩
  · rw [R_insert_eq A l hn]
    exact union_subset_union inter_subset_right (Subset.refl _)
  · rw [card_union_of_disjoint (low_disjoint_top hl),
      card_image_of_injective A (show Function.Injective (l + ·) from fun _ _ h => Nat.add_left_cancel h)]
    omega

def localEqualityShape (A : Finset ℕ) : Prop :=
  6 ≤ A.card ∧
      ((A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (3 ∣ ·) ∪
          (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
       (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (3 ∣ ·) ∪
          (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

instance (A : Finset ℕ) : Decidable (localEqualityShape A) := by
  unfold localEqualityShape
  infer_instance

end OMA.FL

-- Source B3_T1Assembly

namespace OMA.FL
open Finset

def DenseBound : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → LocallyDense A → 2 * A.card ≤ l + 2 →
    3 * A.card - 7 ≤ (R A).card

def DenseEquality : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → LocallyDense A → 2 * A.card ≤ l + 2 →
    (R A).card = 3 * A.card - 7 → localEqualityShape A

def OneMaxExtension : Prop :=
  ∀ (A : Finset ℕ) (n : ℕ), 7 ≤ A.card → 0 ∈ A →
    2 * A.card - 4 ∈ A → 2 * A.card - 3 ∈ A → (∀ a ∈ A, a ≤ 2 * A.card - 3) →
    2 * A.card ≤ n → 3 * A.card - 4 ≤ (R (insert n A)).card

def PrefixFourthLargest : Prop :=
  ∀ (A : Finset ℕ), 4 ≤ A.card → 0 ∈ A → A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A → 2 * A.card - 3 ∈ A → 2 * A.card - 4 ∉ A →
    (∀ a ∈ A, a ≤ 2 * A.card - 3) → (R A).card = 3 * A.card - 7 →
    2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∉ A

def CriticalBoundWithPair : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 4 ≤ A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card

theorem shape_first_values {A : Finset ℕ} (h : localEqualityShape A) :
    3 ∈ A ∧ 4 ∈ A ∧ 2 ∉ R A := by
  obtain ⟨hk, hcases⟩ := h
  have hmem : 3 ∈ A ∧ 4 ∈ A ∧ 2 ∉ A := by
    rcases hcases with ⟨hm, he⟩ | ⟨hm, he⟩ <;>
      rw [he] <;>
      simp only [mem_union,mem_filter,mem_range,mem_Icc] <;>
      norm_num <;> omega
  refine ⟨hmem.1,hmem.2.1,?_⟩
  intro h2
  obtain ⟨x,hx,y,hy,hxy,he⟩ := mem_R.mp h2
  by_cases hx2 : x = 2
  · exact hmem.2.2 (hx2 ▸ hx)
  · have hy2 : y ≠ 2 := fun h => hmem.2.2 (h ▸ hy)
    omega

theorem T1_of_sublemmas (bound : DenseBound) (equality : DenseEquality)
    (extend : OneMaxExtension) (fourth : PrefixFourthLargest) (critical : CriticalBoundWithPair)
    (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2 * A.card ≤ l + 2)
    (hsec : SecondMaxLt A l (2 * A.card - 4)) : 3 * A.card - 7 ≤ (R A).card := by
  by_cases hd : LocallyDense A
  · exact bound A l (by omega) h0 hl hle hg hd hlarge
  obtain ⟨t,ht,hkt,hu,hv,hlow,hw,hs_card,hdS⟩ := descent A l hl hle (by omega) hsec hd
  by_cases htop : t+3 = A.card
  · let P := A.erase l
    have hp : P.card = A.card-1 := card_erase_of_mem hl
    have huP : 2*t ∈ P := mem_erase.mpr ⟨by omega,hu⟩
    have hvP : 2*t+1 ∈ P := mem_erase.mpr ⟨by omega,hv⟩
    have haP : ∀ a ∈ P, a ≤ 2*P.card-3 := by
      intro a ha
      have ha' := hsec a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
      omega
    have h0P : 0 ∈ P := mem_erase.mpr ⟨by omega,h0⟩
    have h := extend P l (by omega) h0P (by convert huP using 1 <;> omega)
      (by convert hvP using 1 <;> omega) haP (by omega)
    have hi : insert l P = A := insert_erase hl
    rw [hi] at h
    omega
  · have hh := hw (by omega)
    let u := 2*t
    let w := if u+2 ∈ A then u+2 else u+3
    have hwcase : w = u+2 ∨ w = u+3 ∧ u+2 ∉ A := by
      by_cases h : u+2 ∈ A <;> simp [w,h]
    have hwA : w ∈ A := by
      dsimp [w]
      split
      · assumption
      · exact hh.resolve_left (by assumption)
    have hwlo : u+2 ≤ w := by omega
    have hwhi : w ≤ u+3 := by omega
    let P := A.filter (· ≤ w)
    let S := A.filter (u ≤ ·)
    let B := S.image (· - u)
    have hpFacts := T1_prefix_window hlow hu hv hwA hwcase
    have hp : P.card = t+3 := hpFacts.1
    have hPS : P ⊆ A := filter_subset _ _
    have hSS : S ⊆ A := filter_subset _ _
    have hlo : ∀ a ∈ S, u ≤ a := fun _ h => (mem_filter.mp h).2
    have hhi : ∀ a ∈ P, a ≤ w := fun _ h => (mem_filter.mp h).2
    have hclass := hpFacts.2
    have hcommon : (R P ∩ R S).card ≤ 3 :=
      (card_le_card (overlap_bounded hhi hlo
        (fun p hm hno => by
          by_contra! h
          exact hno (hclass p (hPS hm) h (hhi p hm)))
        (fun s hm hno => by
          by_contra! h
          exact hno (hclass s (hSS hm) (hlo s hm) h)))).trans
        (overlap_three_sums u (u+1) w)
    have hbcard : B.card = A.card-t := by
      rw [card_image_of_injOn (show Set.InjOn (· - u) (S : Set ℕ) from by
        intro a ha b hb he
        have haa := hlo a ha
        have hbb := hlo b hb
        change a-u = b-u at he
        omega)]
      exact hs_card
    have huS : u ∈ S := mem_filter.mpr ⟨hu,by omega⟩
    have hvS : u+1 ∈ S := mem_filter.mpr ⟨hv,by omega⟩
    have hlS : l ∈ S := mem_filter.mpr ⟨hl,by dsimp [u]; omega⟩
    have hb0 : 0 ∈ B := mem_image.mpr ⟨u,huS,by simp⟩
    have hb1 : 1 ∈ B := mem_image.mpr ⟨u+1,hvS,by omega⟩
    have hbmax : l-u ∈ B := mem_image.mpr ⟨l,hlS,rfl⟩
    have hble : ∀ a ∈ B, a ≤ l-u := by
      intro a ha
      obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
      exact Nat.sub_le_sub_right (hle _ (hSS ha')) _
    have hbg : B.gcd id = 1 := gcd_one_of_consecutive hb0 hb1
    have hbs : 3 ≤ B.card := by omega
    have hblarge : 2 * B.card ≤ l-u+2 := by dsimp [u]; omega
    have hbR := bound B (l-u) hbs hb0 hbmax hble hbg hdS hblarge
    have hsR : (R S).card = (R B).card := translated_sum_card hlo
    have h0P : 0 ∈ P := mem_filter.mpr ⟨h0,by omega⟩
    have huP : u ∈ P := mem_filter.mpr ⟨hu,by omega⟩
    have hvP : u+1 ∈ P := mem_filter.mpr ⟨hv,by omega⟩
    have hwP : w ∈ P := mem_filter.mpr ⟨hwA,by omega⟩
    have hgP := gcd_one_of_consecutive huP hvP
    have hqp₀ : 2*P.card-6 = u := by dsimp [u]; omega
    have hqp₁ : 2*P.card-5 = u+1 := by dsimp [u]; omega
    have hwc : w+4 = 2*P.card ∨ w+3 = 2*P.card := by dsimp [u] at *; omega
    have hpR := critical P w (by omega) h0P hwP hhi hgP
      (hqp₀.symm ▸ huP) (hqp₁.symm ▸ hvP) hwc
    have hc := union_sum_count hPS hSS hcommon
    by_cases hpe : (R P).card = 3*P.card-7
    · by_cases hbe : (R B).card = 3*B.card-7
      · obtain ⟨_,hb4,hbr2⟩ := shape_first_values
          (equality B (l-u) hbs hb0 hbmax hble hbg hdS hblarge hbe)
        have hw' : w = u+3 := by
          rcases hwcase with h | h
          · exfalso
            have h2 : u+2 ∈ S := mem_filter.mpr ⟨h ▸ hwA,by omega⟩
            have hb2 : 2 ∈ B := mem_image.mpr ⟨u+2,h2,by omega⟩
            exact hbr2 (mem_R.mpr ⟨0,hb0,2,hb2,by omega,by omega⟩)
          · exact h.1
        have hnoP : u+2 ∉ P := fun hm => by
          rcases hwcase with h | h
          · omega
          · exact h.2 (hPS hm)
        have hwidx : 2*P.card-3 = w := by dsimp [u] at *; omega
        have hmidx : 2*P.card-4 = u+2 := by dsimp [u] at *; omega
        obtain ⟨hfour,hnfour⟩ := fourth P (by omega) h0P hgP
          (hqp₀.symm ▸ huP) (hqp₁.symm ▸ hvP) (hwidx.symm ▸ hwP)
          (hmidx.symm ▸ hnoP) (by simpa [hwidx] using hhi) hpe
        have hfidx : 2*P.card-8 = u-2 := by dsimp [u] at *; omega
        have hnidx : 2*P.card-7 = u-1 := by dsimp [u] at *; omega
        rw [hfidx] at hfour
        rw [hnidx] at hnfour
        have hsma : ∀ a ∈ P, a < u → a+2 ≤ u := by
          intro a ha hua
          have hn : a ≠ u-1 := fun h => hnfour (h ▸ ha)
          omega
        have hlno : 2*u+2 ∉ R P := cross_sum_not_left
          (by simpa [hw'] using hhi) hsma hnoP
        have hrno : 2*u+2 ∉ R S := by
          simpa [Nat.add_comm] using shifted_sum_not_mem hlo hbr2
        obtain ⟨y,hys,hy⟩ := mem_image.mp hb4
        have heu := hlo y hys
        change y-u = 4 at hy
        have hr : 2*u+2 ∈ R A := mem_R.mpr
          ⟨u-2,hPS hfour,y,hSS hys,by omega,by dsimp [u]; omega⟩
        have hcount := union_sum_count_extra hPS hSS hcommon hr hlno hrno
        omega
      · omega
    · omega

end OMA.FL

-- Source B3_T1Bridge

namespace OMA.FL
open Finset

def CriticalLarge : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (R A).card

def CriticalSmall : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A →
    l ∈ A → (∀ a ∈ A, a ≤ l) → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

theorem critical_bound_with_pair (large : CriticalLarge) (small : CriticalSmall) :
    CriticalBoundWithPair := by
  intro A l hc h0 hl hle hg h₁ h₂ hcrit
  by_cases hh : 7 < A.card
  · exact large A l hh h0 hl hle hg hcrit
  · rcases small A l (by omega) (by omega) h0 hl hle hcrit with h | h | h
    · exact h
    · have hc : A.card=7 := by rw [h]; decide
      rw [show 2*A.card-6=8 by omega,h] at h₁
      simp at h₁
    · have hc : A.card=7 := by rw [h]; decide
      rw [show 2*A.card-5=9 by omega,h] at h₂
      simp at h₂

def ExtensionSeven : Prop :=
  ∀ (A : Finset ℕ) (n : ℕ), A.card = 7 → 0 ∈ A → 10 ∈ A → 11 ∈ A →
      (∀ a ∈ A, a ≤ 11) → 14 ≤ n → 17 ≤ (R (insert n A)).card

def ExtensionLarge : Prop :=
  ∀ (A : Finset ℕ) (n : ℕ), 8 ≤ A.card → 0 ∈ A →
    2 * A.card - 4 ∈ A → 2 * A.card - 3 ∈ A → (∀ a ∈ A, a ≤ 2 * A.card - 3) →
    2 * A.card ≤ n → 3 * A.card - 4 ≤ (R (insert n A)).card

 theorem extension_all (large : ExtensionLarge) (seven : ExtensionSeven) : OneMaxExtension := by
  intro A n hA h0 h10 h11 hle hn
  by_cases hh : 8 ≤ A.card
  · exact large A n hh h0 h10 h11 hle hn
  · have hc : A.card = 7 := by omega
    have hs := seven A n hc h0 (by simpa [hc] using h10)
      (by simpa [hc] using h11) (by simpa [hc] using hle) (by omega)
    simpa [hc] using hs

def FourthLarge : Prop :=
  ∀ (A : Finset ℕ), 8 ≤ A.card → 0 ∈ A → A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A → 2 * A.card - 3 ∈ A → 2 * A.card - 4 ∉ A →
    (∀ a ∈ A, a ≤ 2 * A.card - 3) → (R A).card = 3 * A.card - 7 →
    2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∉ A

def FourthSmall : Prop :=
  ∀ (A : Finset ℕ), 4 ≤ A.card → A.card ≤ 7 → 0 ∈ A → A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A → 2 * A.card - 3 ∈ A → 2 * A.card - 4 ∉ A →
    (∀ a ∈ A, a ≤ 2 * A.card - 3) → (R A).card = 3 * A.card - 7 →
    2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∉ A

theorem fourth_all (large : FourthLarge) (small : FourthSmall) : PrefixFourthLargest := by
  intro A hk h0 hg h₁ h₂ h₃ h₄ hmax hR
  by_cases h : 8≤A.card
  · exact large A h h0 hg h₁ h₂ h₃ h₄ hmax hR
  · exact small A hk (by omega) h0 hg h₁ h₂ h₃ h₄ hmax hR

theorem T1_from_stage_parts (dense : DenseBound) (shape : DenseEquality)
    (largeCritical : CriticalLarge) (smallCritical : CriticalSmall)
    (largeExtension : ExtensionLarge) (sevenExtension : ExtensionSeven)
    (largeFourth : FourthLarge) (smallFourth : FourthSmall) :
    ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → SecondMaxLt A l (2 * A.card - 4) →
    3 * A.card - 7 ≤ (R A).card :=
  T1_of_sublemmas dense shape (extension_all largeExtension sevenExtension)
    (fourth_all largeFourth smallFourth) (critical_bound_with_pair largeCritical smallCritical)

end OMA.FL

-- Source B2_Gap

/-!
B2 (critical diameters), part 1: the gap set `W` and the bound `|W| ≤ 2`
(Wang–Tang, Contrib. Discrete Math. 20 (2025), Lemmas 2.1, 2.2 and Theorem 1.1),
proved modulo `l`: the paper's parity case analysis and reflection are replaced by a
three-line group argument.
-/

namespace OMA.FL.B2
open Finset OMA.FL

/-- Three distinct gap elements are impossible (pure group lemma).
`AI w`: two elements of `P` summing to `w` are equal halves; `CV w`: `P` meets every pair
`{x, w - x}`. -/
theorem three_gaps_false {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ w₃ : G}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
    (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
    (AI₃ : ∀ x, x ∈ P → w₃ - x ∈ P → x + x = w₃)
    (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
    (CV₃ : ∀ x, x ∈ P ∨ w₃ - x ∈ P)
    {c₁ c₂ : G} (hc₁ : c₁ + c₁ = w₁) (hc₂ : c₂ + c₂ = w₂) : False := by
  have half_mem : ∀ {c w : G}, c + c = w → (∀ x, x ∈ P ∨ w - x ∈ P) → c ∈ P := by
    intro c w hc CV
    rcases CV c with h | h
    · exact h
    · rwa [show w - c = c by rw [← hc]; abel] at h
  have hc₁P := half_mem hc₁ CV₁
  have n2 : w₂ - c₁ ∉ P := fun h => h12 (by rw [← hc₁, AI₂ c₁ hc₁P h])
  have n3 : w₃ - c₁ ∉ P := fun h => h13 (by rw [← hc₁, AI₃ c₁ hc₁P h])
  have y3 : w₃ - (w₂ - c₁) ∈ P := (CV₃ _).resolve_left n2
  have y2 : w₂ - (w₃ - c₁) ∈ P := (CV₂ _).resolve_left n3
  have e1 : w₁ - (w₃ - (w₂ - c₁)) = w₂ - (w₃ - c₁) := by rw [← hc₁]; abel
  have h2 := AI₁ _ y3 (by rw [e1]; exact y2)
  -- so t := w₃ - w₂ has order two
  have ht : (w₃ - w₂) + (w₃ - w₂) = 0 := by
    have : (w₃ - (w₂ - c₁)) + (w₃ - (w₂ - c₁)) - (c₁ + c₁) = (w₃ - w₂) + (w₃ - w₂) := by abel
    rw [← this, h2, hc₁, sub_self]
  have hc₂P := half_mem hc₂ CV₂
  have hc₂t : c₂ + (w₃ - w₂) ∈ P := by
    rcases CV₂ (c₂ + (w₃ - w₂)) with h | h
    · exact h
    · have : w₂ - (c₂ + (w₃ - w₂)) = c₂ + (w₃ - w₂) := by
        rw [← sub_eq_zero, show w₂ - (c₂ + (w₃ - w₂)) - (c₂ + (w₃ - w₂)) =
          (w₂ - (c₂ + c₂)) - ((w₃ - w₂) + (w₃ - w₂)) by abel, hc₂, ht]
        abel
      rwa [this] at h
  have e3 : w₃ - c₂ = c₂ + (w₃ - w₂) := by rw [← sub_eq_zero, show w₃ - c₂ - (c₂ + (w₃ - w₂)) = w₂ - (c₂ + c₂) by abel, hc₂, sub_self]
  have := AI₃ c₂ hc₂P (by rw [e3]; exact hc₂t)
  exact h23 (by rw [← hc₂, this])

/-- In `ZMod l`, an element of order dividing two is `0` or has `2 * val = l`. -/
lemma zmod_two_torsion {l : ℕ} [NeZero l] (z : ZMod l) (hz : z + z = 0) :
    z.val = 0 ∨ 2 * z.val = l := by
  have hlt := ZMod.val_lt z
  have h := congrArg ZMod.val hz
  rw [ZMod.val_add, ZMod.val_zero] at h
  have hd : l ∣ z.val + z.val := Nat.dvd_of_mod_eq_zero h
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra hge
    push Not at hge
    have : l * 2 ≤ l * c := Nat.mul_le_mul_left l hge
    omega
  interval_cases c <;> omega

/-- The halves of `w` in `ZMod l`: at most two, and at most one when `l` is odd. -/
lemma card_halves_le {l : ℕ} [NeZero l] (w : ZMod l) :
    (univ.filter (fun x : ZMod l => x + x = w)).card ≤ (if l % 2 = 0 then 2 else 1) := by
  set F := univ.filter (fun x : ZMod l => x + x = w)
  rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
  · rw [hF]; split_ifs <;> simp
  · have hx₀' : x₀ + x₀ = w := (mem_filter.mp hx₀).2
    -- F ⊆ x₀ + {0, h} where h = (l/2 : ℕ)
    have hsub : F ⊆ (if l % 2 = 0 then ({x₀, x₀ + ((l / 2 : ℕ) : ZMod l)} : Finset (ZMod l))
        else {x₀}) := by
      intro y hy
      have hy' : y + y = w := (mem_filter.mp hy).2
      have htor : (y - x₀) + (y - x₀) = 0 := by
        rw [show (y - x₀) + (y - x₀) = (y + y) - (x₀ + x₀) by abel, hy', hx₀', sub_self]
      have hval : (y - x₀) = ((y - x₀).val : ZMod l) := (ZMod.natCast_zmod_val _).symm
      rcases zmod_two_torsion _ htor with h0 | h2
      · have : y - x₀ = 0 := by rw [hval, h0, Nat.cast_zero]
        have hy0 : y = x₀ := sub_eq_zero.mp this
        split_ifs <;> simp [hy0]
      · have hev : l % 2 = 0 := by omega
        have hl2 : (y - x₀).val = l / 2 := by omega
        have : y = x₀ + ((l / 2 : ℕ) : ZMod l) := by
          rw [← hl2, ZMod.natCast_zmod_val]; abel
        simp [hev, this]
    refine (card_le_card hsub).trans ?_
    split_ifs
    · exact card_le_two
    · simp

/-! ### The gap set and its properties modulo `l` -/

/-- The gap set `W`: non-elements `w < l` with neither `w` nor `w + l` a restricted sum. -/
def Wset (A : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)

/-- `A` reduced modulo `l`. -/
def Pmod (A : Finset ℕ) (l : ℕ) : Finset (ZMod l) := A.image (fun a : ℕ => (a : ZMod l))

section
variable {A : Finset ℕ} {l : ℕ}

lemma mem_Wset {w : ℕ} : w ∈ Wset A l ↔ w < l ∧ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A := by
  simp [Wset]

/-- (Lemma 2.2, half 1) Two elements of `A` mod `l` adding to a gap are equal halves. -/
theorem gap_AI [NeZero l] (hA : ∀ a ∈ A, a ≤ l) {w : ℕ} (hw : w ∈ Wset A l) :
    ∀ x : ZMod l, x ∈ Pmod A l → (w : ZMod l) - x ∈ Pmod A l → x + x = w := by
  obtain ⟨hwl, hwA, hwR, hwR'⟩ := mem_Wset.mp hw
  intro x hx hy
  simp only [Pmod, mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hbw⟩ := hy
  have hsum : ((a + b : ℕ) : ZMod l) = (w : ZMod l) := by push_cast; rw [hbw]; ring
  by_cases hab : a = b
  · subst hab; rw [← hsum]; push_cast; ring
  · exfalso
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hwl] at hsum
    have hal := hA a ha; have hbl := hA b hb
    have hlt : a + b < 2 * l := by omega
    have hq : (a + b) / l < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by have := NeZero.ne l; omega)]; omega
    have hdm := Nat.div_add_mod (a + b) l
    have hR : a + b ∈ R A := mem_R.mpr ⟨a, ha, b, hb, hab, rfl⟩
    interval_cases hqv : (a + b) / l
    · apply hwR; rw [show w = a + b by rw [hsum] at hdm; omega]; exact hR
    · apply hwR'; rw [show w + l = a + b by rw [hsum] at hdm; omega]; exact hR

/-- `A` mod `l` has at least `|A| - 1` elements (only `0` and `l` collide). -/
lemma card_Pmod_ge [NeZero l] (hA : ∀ a ∈ A, a ≤ l) : A.card - 1 ≤ (Pmod A l).card := by
  have hsub : (A.erase l).image (fun a : ℕ => (a : ZMod l)) ⊆ Pmod A l :=
    image_subset_image (erase_subset _ _)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod l)) ↑(A.erase l) := by
    intro a ha b hb h
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at ha hb
    have ha' : a < l := lt_of_le_of_ne (hA a ha.1) ha.2
    have hb' : b < l := lt_of_le_of_ne (hA b hb.1) hb.2
    simp only at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
    exact h
  have := card_le_card hsub
  rw [card_image_of_injOn hinj] at this
  have := card_erase_le (s := A) (a := l)
  have h2 : (A.erase l).card ≥ A.card - 1 := by
    rw [card_erase_eq_ite]; split_ifs <;> omega
  omega

/-- (Lemmas 2.1, 2.2) For a gap `w` and `l ≤ 2|A| - 3`: `A` mod `l` meets every pair
`{x, w - x}`, and `w` has a half in `A` mod `l`. -/
theorem gap_CV_half [NeZero l] (hA : ∀ a ∈ A, a ≤ l) (hl : l + 3 ≤ 2 * A.card)
    {w : ℕ} (hw : w ∈ Wset A l) :
    (∀ x : ZMod l, x ∈ Pmod A l ∨ (w : ZMod l) - x ∈ Pmod A l) ∧
      ∃ c ∈ Pmod A l, c + c = (w : ZMod l) := by
  set P := Pmod A l
  set Q := P.image (fun x => (w : ZMod l) - x)
  set F := univ.filter (fun x : ZMod l => x + x = (w : ZMod l))
  have hQ : Q.card = P.card := card_image_of_injective _ (fun x y h => by simpa using h)
  have hPQ : P ∩ Q ⊆ F := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx.2
    rw [mem_filter]
    refine ⟨mem_univ _, gap_AI hA hw x hx.1 ?_⟩
    rw [← hyx, sub_sub_cancel]; exact hy
  have hU : (P ∪ Q).card ≤ l := by
    have := card_le_univ (P ∪ Q); rwa [ZMod.card] at this
  have hIE := card_union_add_card_inter P Q
  have hF : F.card ≤ (if l % 2 = 0 then 2 else 1) := card_halves_le (w : ZMod l)
  have hPc : A.card - 1 ≤ P.card := card_Pmod_ge hA
  have hFc := card_le_card hPQ
  have hcov : (P ∪ Q).card = l := by
    clear_value P Q F
    split_ifs at hF with hpar <;> omega
  refine ⟨?_, ?_⟩
  · intro x
    have hfull : P ∪ Q = univ := by
      apply eq_univ_of_card; rw [hcov, ZMod.card]
    have hx : x ∈ P ∪ Q := by rw [hfull]; exact mem_univ x
    rcases mem_union.mp hx with h | h
    · exact Or.inl h
    · right
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [sub_sub_cancel]
  · have hne : (P ∩ Q).Nonempty := by
      rw [← card_pos]; clear_value P Q F; split_ifs at hF <;> omega
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_inter.mp hx).1, (mem_filter.mp (hPQ hx)).2⟩

/-- **Theorem 1.1** (Wang–Tang): for `l ≤ 2|A| - 3`, there are at most two gaps. -/
theorem Wset_card_le_two (hA : ∀ a ∈ A, a ≤ l) (hl0 : 0 < l) (hl : l + 3 ≤ 2 * A.card) :
    (Wset A l).card ≤ 2 := by
  have : NeZero l := ⟨by omega⟩
  by_contra hc
  push Not at hc
  obtain ⟨w₁, w₂, w₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp hc
  have cast_ne : ∀ {u v : ℕ}, u ∈ Wset A l → v ∈ Wset A l → u ≠ v → (u : ZMod l) ≠ v := by
    intro u v hu hv huv h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp hu).1,
      Nat.mod_eq_of_lt (mem_Wset.mp hv).1] at h
    exact huv h
  obtain ⟨cv1, c1, -, hc1⟩ := gap_CV_half hA hl h1
  obtain ⟨cv2, c2, -, hc2⟩ := gap_CV_half hA hl h2
  obtain ⟨cv3, -⟩ := gap_CV_half hA hl h3
  exact three_gaps_false (↑(Pmod A l) : Set (ZMod l)) (cast_ne h1 h2 h12) (cast_ne h1 h3 h13)
    (cast_ne h2 h3 h23) (gap_AI hA h1) (gap_AI hA h2) (gap_AI hA h3) cv1 cv2 cv3 hc1 hc2

end

end OMA.FL.B2

namespace OMA.FL
open Finset
def gapSet (A : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A

def TwoGapBound : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 5 ≤ A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → l + 3 ≤ 2 * A.card → (gapSet A l).card ≤ 2

def TwoGapDecomp : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    l + 3 = 2 * A.card → (gapSet A l).card = 2 →
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l))

end OMA.FL

-- Source B2_Count

/-!
B2 part 2: the counting `|R A| ≥ l + |A| - 2 - |W| + |D|` (Wang–Tang CDM 2025, start of §4),
where `D` is any set of non-elements `x < l` with both `x` and `x + l` restricted sums.
Consequences: the critical bound for `l = 2k - 3`, and for `l = 2k - 4` when `|W| ≤ 1`
or when one doubly-covered non-element exists.
-/

namespace OMA.FL.B2
open Finset OMA.FL

section
variable {A : Finset ℕ} {l : ℕ}

/-- The general counting bound. -/
theorem card_R_ge_count (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A) (hl0 : 0 < l)
    (D : Finset ℕ) (hD : ∀ x ∈ D, x < l ∧ x ∉ A ∧ x ∈ R A ∧ x + l ∈ R A) :
    l + A.card + D.card ≤ (R A).card + 2 + (Wset A l).card := by
  classical
  set B := (range l) \ A with hB
  set W := Wset A l
  let s : ℕ → ℕ := fun x => if x ∈ R A then x else x + l
  set T1 := (A.erase 0).erase l
  set T2 := (A.erase l).image (· + l)
  set T3 := (B \ W).image s
  set T4 := D.image (· + l)
  -- membership facts
  have hT1 : ∀ x ∈ T1, x ∈ A ∧ 0 < x ∧ x < l := by
    intro x hx
    simp only [T1, mem_erase] at hx
    exact ⟨hx.2.2, Nat.pos_of_ne_zero hx.2.1, lt_of_le_of_ne (hA x hx.2.2) hx.1⟩
  have hT2 : ∀ y ∈ T2, ∃ a ∈ A, a < l ∧ y = a + l := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [mem_erase] at ha
    exact ⟨a, ha.2, lt_of_le_of_ne (hA a ha.2) ha.1, rfl⟩
  have hBW : ∀ x ∈ B \ W, x < l ∧ x ∉ A ∧ (x ∈ R A ∨ x + l ∈ R A) := by
    intro x hx
    simp only [hB, W, mem_sdiff, mem_range, mem_Wset] at hx
    refine ⟨hx.1.1, hx.1.2, ?_⟩
    by_contra hc
    push Not at hc
    exact hx.2 ⟨hx.1.1, hx.1.2, hc.1, hc.2⟩
  have hs : ∀ x, s x = x ∨ s x = x + l := by
    intro x; by_cases h : x ∈ R A <;> simp [s, h]
  -- subsets of R
  have sub1 : T1 ⊆ R A := fun x hx => mem_R.mpr ⟨0, h0, x, (hT1 x hx).1,
    by have := (hT1 x hx).2.1; omega, by omega⟩
  have sub2 : T2 ⊆ R A := by
    intro y hy
    obtain ⟨a, ha, hal, rfl⟩ := hT2 y hy
    exact mem_R.mpr ⟨a, ha, l, hl, by omega, rfl⟩
  have sub3 : T3 ⊆ R A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_cases h : x ∈ R A
    · simp [s, h]
    · simp only [s, h, if_false]
      exact ((hBW x hx).2.2).resolve_left h
  have sub4 : T4 ⊆ R A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hD x hx).2.2.2
  -- disjointness
  have d12 : Disjoint T1 T2 := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨a, -, -, rfl⟩ := hT2 x hx2
    have := (hT1 _ hx1).2.2; omega
  have d123 : Disjoint (T1 ∪ T2) T3 := by
    rw [disjoint_left]; intro y hy hy3
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy3
    obtain ⟨hxl, hxA, -⟩ := hBW x hx
    rcases mem_union.mp hy with h1 | h2
    · rcases hs x with e | e
      · rw [e] at h1; exact hxA (hT1 _ h1).1
      · rw [e] at h1; have := (hT1 _ h1).2.2; omega
    · obtain ⟨a, ha, hal, hae⟩ := hT2 _ h2
      rcases hs x with e | e
      · rw [e] at hae; omega
      · rw [e] at hae; exact hxA (by rw [show x = a by omega]; exact ha)
  have d1234 : Disjoint (T1 ∪ T2 ∪ T3) T4 := by
    rw [disjoint_left]; intro y hy hy4
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy4
    obtain ⟨hzl, hzA, hzR, -⟩ := hD z hz
    rcases mem_union.mp hy with h | h3
    · rcases mem_union.mp h with h1 | h2
      · have := (hT1 _ h1).2.2; omega
      · obtain ⟨a, ha, hal, hae⟩ := hT2 _ h2
        exact hzA (by rw [show z = a by omega]; exact ha)
    · obtain ⟨x, hx, hxe⟩ := mem_image.mp h3
      have hxl := (hBW x hx).1
      rcases hs x with e | e
      · rw [e] at hxe; omega
      · rw [e] at hxe
        have hxz : x = z := by omega
        subst hxz
        simp only [s, hzR, if_true] at e
        omega
  -- cardinalities
  have c1 : T1.card + 2 = A.card := by
    have h0l : (0 : ℕ) ≠ l := by omega
    rw [card_erase_of_mem (mem_erase.mpr ⟨h0l.symm, hl⟩), card_erase_of_mem h0]
    have : 2 ≤ A.card := by
      have : ({0, l} : Finset ℕ) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have := card_le_card this; rw [card_pair h0l] at this; exact this
    omega
  have c2 : T2.card + 1 = A.card := by
    rw [card_image_of_injective _ (add_left_injective l), card_erase_of_mem hl]
    have := card_pos.mpr ⟨l, hl⟩; omega
  have c3 : T3.card = (B \ W).card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have hxl := (hBW x hx).1; have hyl := (hBW y hy).1
    rcases hs x with e1 | e1 <;> rcases hs y with e2 | e2 <;> rw [e1, e2] at h <;> omega
  have c4 : T4.card = D.card := card_image_of_injective _ (add_left_injective l)
  have cB : B.card + A.card = l + 1 := by
    have hsub : A.erase l ⊆ range l := by
      intro x hx; rw [mem_erase] at hx; rw [mem_range]; exact lt_of_le_of_ne (hA x hx.2) hx.1
    have hBeq : B = range l \ A.erase l := by
      ext x; simp only [hB, mem_sdiff, mem_range, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨by omega, h⟩⟩
    rw [hBeq, card_sdiff_of_subset hsub, card_range, card_erase_of_mem hl]
    have h1 := card_le_card hsub
    rw [card_range, card_erase_of_mem hl] at h1
    have h2 := card_pos.mpr ⟨l, hl⟩
    omega
  have cBW : (B \ W).card + W.card = B.card := by
    have hWB : W ⊆ B := by
      intro w hw; have := mem_Wset.mp hw
      simp only [hB, mem_sdiff, mem_range]; exact ⟨this.1, this.2.1⟩
    rw [card_sdiff_of_subset hWB]; have := card_le_card hWB; omega
  have hall : T1 ∪ T2 ∪ T3 ∪ T4 ⊆ R A :=
    union_subset (union_subset (union_subset sub1 sub2) sub3) sub4
  have hcard := card_le_card hall
  rw [card_union_of_disjoint d1234, card_union_of_disjoint d123, card_union_of_disjoint d12]
    at hcard
  omega

/-- **Critical bound, `l = 2k - 3`** (Theorem 1.5, odd case; no gcd needed). -/
theorem critical_bound_odd (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A) (hk : 3 ≤ A.card)
    (hlk : l + 3 = 2 * A.card) : 3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have hW := Wset_card_le_two hA hl0 (by omega)
  have := card_R_ge_count hA h0 hl hl0 ∅ (by simp)
  simp only [card_empty] at this
  omega

/-- **Critical bound, `l = 2k - 4`, at most one gap.** -/
theorem critical_bound_even_of_W_le_one (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hk : 3 ≤ A.card) (hlk : l + 4 = 2 * A.card) (hW : (Wset A l).card ≤ 1) :
    3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have := card_R_ge_count hA h0 hl hl0 ∅ (by simp)
  simp only [card_empty] at this
  omega

/-- **Critical bound, `l = 2k - 4`, from one doubly-covered non-element.** This is what each
two-gap case of Theorem 1.5 produces. -/
theorem critical_bound_even_of_double (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hk : 3 ≤ A.card) (hlk : l + 4 = 2 * A.card) {x : ℕ} (hxl : x < l) (hxA : x ∉ A)
    (hxR : x ∈ R A) (hxR' : x + l ∈ R A) : 3 * A.card - 7 ≤ (R A).card := by
  have hl0 : 0 < l := by omega
  have hW := Wset_card_le_two hA hl0 (by omega)
  have := card_R_ge_count hA h0 hl hl0 {x} (by simpa using ⟨hxl, hxA, hxR, hxR'⟩)
  simp only [card_singleton] at this
  omega

end

end OMA.FL.B2

-- Source B2_Orbit

/-!
B2 part 3: the two-gap orbit structure (Wang–Tang CDM 2025, Lemma 3.1, Props 1.2–1.4),
proved for an abstract set `P` in an additive group from the gap properties `AI`, `CV`.
Membership in `P` changes along `x ↦ x + d` (`d = w₂ - w₁`) only at halves, so `P` is a union
of arcs from the halves of `w₂` to the halves of `w₁`, of length `(n+1)/2` with `n = ord d`
odd, plus full cosets of `⟨d⟩`.
-/

namespace OMA.FL.B2
open Finset

section Abstract
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)

include AI₁ CV₂ in
/-- (S1) A member that is not a half of `w₁` steps to a member. -/
lemma step_in {x : G} (hx : x ∈ P) (hne : x + x ≠ w₁) : x + (w₂ - w₁) ∈ P := by
  have h1 : w₁ - x ∉ P := fun h => hne (AI₁ x hx h)
  rcases CV₂ (w₁ - x) with h | h
  · exact absurd h h1
  · rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel] at h

include AI₂ CV₁ in
/-- (S2) A non-member steps to a non-member unless `w₁ - x` is a half of `w₂`. -/
lemma step_out {x : G} (hx : x ∉ P) (hne : (w₁ - x) + (w₁ - x) ≠ w₂) :
    x + (w₂ - w₁) ∉ P := by
  intro h
  have h1 : w₁ - x ∈ P := (CV₁ x).resolve_left hx
  exact hne (AI₂ _ h1 (by rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel]))

lemma half_mem_of_CV {c w : G} (hc : c + c = w) (CV : ∀ x, x ∈ P ∨ w - x ∈ P) : c ∈ P := by
  rcases CV c with h | h
  · exact h
  · rwa [show w - c = c by rw [← hc]; abel] at h

include AI₂ CV₁ in
/-- (S3) The successor of a half of `w₁` is not a member. -/
lemma end_out (h12 : w₁ ≠ w₂) {c : G} (hc : c + c = w₁) : c + (w₂ - w₁) ∉ P := by
  intro h
  have hcP := half_mem_of_CV P hc CV₁
  exact h12 (by rw [← hc]; exact AI₂ c hcP (by rwa [show w₂ - c = c + (w₂ - w₁) by rw [← hc]; abel]))

include AI₁ CV₂ in
/-- (S4) The predecessor of a half of `w₂` is not a member. -/
lemma start_out (h12 : w₁ ≠ w₂) {v : G} (hv : v + v = w₂) : v - (w₂ - w₁) ∉ P := by
  intro h
  have hvP := half_mem_of_CV P hv CV₂
  exact h12 (by rw [← hv]; exact (AI₁ v hvP (by rwa [show w₁ - v = v - (w₂ - w₁) by rw [← hv]; abel])).symm)

/-- `v + t•d` is a half of `w₁` iff `(2t+1)•d = 0`, when `v` is a half of `w₂`. -/
lemma half_iff {v : G} (hv : v + v = w₂) (t : ℕ) :
    (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ ↔ (2 * t + 1) • (w₂ - w₁) = 0 := by
  constructor
  · intro h
    have : (2 * t + 1) • (w₂ - w₁) = (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) - w₁ - (v + v - w₂) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel
  · intro h
    have : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ + (v + v - w₂) + (2 * t + 1) • (w₂ - w₁) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel

end Abstract

section Arcs
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
  (h12 : w₁ ≠ w₂) (hn : 0 < addOrderOf (w₂ - w₁))


lemma nsmul_d_eq_zero_iff (k : ℕ) : k • (w₂ - w₁) = 0 ↔ (addOrderOf (w₂ - w₁)) ∣ k :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

include AI₁ CV₂ in
/-- Forward closure from a half `v` of `w₂` while `2t+1` is not a multiple of `(addOrderOf (w₂ - w₁))`. -/
lemma arc_mem_upto {v : G} (hv : v + v = w₂) (T : ℕ)
    (hT : ∀ t < T, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1) : ∀ t ≤ T, v + t • (w₂ - w₁) ∈ P := by
  intro t ht
  induction t with
  | zero => simpa using half_mem_of_CV P hv CV₂
  | succ t ih =>
    have hmem := ih (by omega)
    have hne : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) ≠ w₁ := by
      rw [Ne, half_iff hv t, nsmul_d_eq_zero_iff]; exact hT t (by omega)
    have := step_in P AI₁ CV₂ hmem hne
    rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in
/-- **Lemma 3.1**: the order of `d = w₂ - w₁` is odd. -/
theorem order_odd {v : G} (hv : v + v = w₂) : Odd (addOrderOf (w₂ - w₁)) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have hT : ∀ t < (addOrderOf (w₂ - w₁)) - 1, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1 := by
    intro t _ hdvd
    have := (even_iff_two_dvd.mp hodd).trans hdvd
    omega
  have hmem := arc_mem_upto P AI₁ CV₂ hv ((addOrderOf (w₂ - w₁)) - 1) hT ((addOrderOf (w₂ - w₁)) - 1) le_rfl
  have hstart := start_out P AI₁ CV₂ h12 hv
  apply hstart
  have : ((addOrderOf (w₂ - w₁)) - 1) • (w₂ - w₁) = -(w₂ - w₁) := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hn, addOrderOf_nsmul_eq_zero]
  rwa [this, ← sub_eq_add_neg] at hmem

include AI₁ CV₂ h12 hn in
/-- **Prop 1.2(1)**: the arc `D⁻(v) = {v + t•d : t ≤ ((addOrderOf (w₂ - w₁))-1)/2}` lies in `P`. -/
theorem arc_mem {v : G} (hv : v + v = w₂) : ∀ t ≤ ((addOrderOf (w₂ - w₁)) - 1) / 2, v + t • (w₂ - w₁) ∈ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  apply arc_mem_upto P AI₁ CV₂ hv
  intro t ht hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨j, hj⟩ := hodd
  omega

include AI₁ AI₂ CV₁ CV₂ h12 hn in
/-- **Prop 1.2(2)**: the rest of the orbit, `D⁺(v)`, misses `P`. -/
theorem arc_out {v : G} (hv : v + v = w₂) :
    ∀ t, ((addOrderOf (w₂ - w₁)) - 1) / 2 < t → t < (addOrderOf (w₂ - w₁)) → v + t • (w₂ - w₁) ∉ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  obtain ⟨j, hj⟩ := hodd
  intro t ht1 ht2
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t = ((addOrderOf (w₂ - w₁)) - 1) / 2
    · subst hbase
      have hc : (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) + (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) = w₁ := by
        rw [half_iff hv, nsmul_d_eq_zero_iff]
        rw [show 2 * (((addOrderOf (w₂ - w₁)) - 1) / 2) + 1 = (addOrderOf (w₂ - w₁)) by omega]
      have := end_out P AI₂ CV₁ h12 hc
      rw [succ_nsmul, ← add_assoc]; exact this
    · have hprev := ih (by omega) (by omega)
      have hne : (w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁))) ≠ w₂ := by
        intro h
        have h2 : (2 * t + 2) • (w₂ - w₁) = 0 := by
          have : (2 * t + 2) • (w₂ - w₁) = -(((w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁)))) - w₂) - ((v + v) - w₂) := by
            rw [add_smul, mul_smul, two_smul, two_smul]; abel
          rw [this, h, hv]; abel
        rw [nsmul_d_eq_zero_iff] at h2
        -- (addOrderOf (w₂ - w₁)) odd and (addOrderOf (w₂ - w₁)) ∣ 2(t+1) gives (addOrderOf (w₂ - w₁)) ∣ t+1, impossible for 0 < t+1 < (addOrderOf (w₂ - w₁))
        have hcop : Nat.Coprime (addOrderOf (w₂ - w₁)) 2 :=
          Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
        have : (addOrderOf (w₂ - w₁)) ∣ t + 1 := hcop.dvd_of_dvd_mul_right (by rw [show (t + 1) * 2 = 2 * t + 2 by ring]; exact h2)
        have := Nat.le_of_dvd (by omega) this
        omega
      have := step_out P AI₂ CV₁ hprev hne
      rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in
/-- **Props 1.3/1.4**: a member off every arc lies in a full coset of `⟨d⟩` inside `P`. -/
theorem coset_mem {v₀ : G} (hv₀ : v₀ + v₀ = w₂) {x : G} (hx : x ∈ P)
    (hoff : ∀ v, v + v = w₂ → ∀ t : ℕ, x ≠ v + t • (w₂ - w₁)) :
    ∀ t : ℕ, x + t • (w₂ - w₁) ∈ P := by
  obtain ⟨j, hj⟩ := order_odd P AI₁ CV₂ h12 hn hv₀
  have hnd : (addOrderOf (w₂ - w₁)) • (w₂ - w₁) = 0 := addOrderOf_nsmul_eq_zero _
  intro t
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    have hne : (x + t • (w₂ - w₁)) + (x + t • (w₂ - w₁)) ≠ w₁ := by
      intro hc
      set c := x + t • (w₂ - w₁) with hcdef
      set s := ((addOrderOf (w₂ - w₁)) - 1) / 2
      have h2s : (2 * s + 1) • (w₂ - w₁) = 0 := by
        rw [show 2 * s + 1 = (addOrderOf (w₂ - w₁)) by omega]; exact hnd
      have hv : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = w₂ := by
        have : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = (c + c) - w₁ + w₂ - (2 * s + 1) • (w₂ - w₁) := by
          rw [add_smul, mul_smul, two_smul, one_smul]; abel
        rw [this, hc, h2s]; abel
      apply hoff _ hv (s + ((addOrderOf (w₂ - w₁)) - 1) * t)
      have hnt : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = 0 := by rw [mul_comm, mul_smul, hnd, smul_zero]
      have : c - s • (w₂ - w₁) + (s + ((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) = x + ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) := by
        rw [hcdef, add_smul]
        have : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = (((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) + t • (w₂ - w₁) := by
          rw [← add_smul]; congr 1
          rcases Nat.eq_zero_or_pos t with h | h
          · subst h; simp
          · have : 1 ≤ (addOrderOf (w₂ - w₁)) := hn
            nlinarith [Nat.sub_add_cancel this]
        rw [this]; abel
      rw [this, hnt, add_zero]
    have := step_in P AI₁ CV₂ ih hne
    rwa [succ_nsmul, ← add_assoc]

end Arcs

/-! ### The fixed interface (Skeleton v3): primitives for `A ⊆ [0, l]` with two gaps -/

section Interface
variable {A : Finset ℕ} {l : ℕ}

/-- Shared setup: the abstract hypotheses hold for `Pmod A l` and two distinct gaps. -/
lemma two_gap_setup (hA : ∀ a ∈ A, a ≤ l) (hlk : l + 3 ≤ 2 * A.card) (hl0 : 0 < l)
    {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l) (h12 : w₁ ≠ w₂) :
    haveI : NeZero l := ⟨by omega⟩
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₁) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₂) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (w₁ : ZMod l) ≠ w₂ ∧ 0 < addOrderOf ((w₂ : ZMod l) - w₁) ∧ ∃ v : ZMod l, v + v = w₂ := by
  haveI : NeZero l := ⟨by omega⟩
  obtain ⟨cv1, -⟩ := gap_CV_half hA hlk h1
  obtain ⟨cv2, v, -, hv⟩ := gap_CV_half hA hlk h2
  refine ⟨fun x hx hy => gap_AI hA h1 x hx hy, fun x hx hy => gap_AI hA h2 x hx hy,
    fun x => cv1 x, fun x => cv2 x, ?_, addOrderOf_pos _, v, hv⟩
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp h1).1,
    Nat.mod_eq_of_lt (mem_Wset.mp h2).1] at h
  exact h12 h

/-- **two_gap_order_odd** (CDM Lemma 3.1). -/
theorem two_gap_order_odd (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) : Odd (addOrderOf ((w₂ : ZMod l) - w₁)) := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  exact order_odd _ AI1 CV2 hne hn hv

/-- **two_gap_arc_mem** (CDM Prop 1.2(1): `D⁻(v) ⊆ A`). -/
theorem two_gap_arc_mem (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, t ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 →
      v + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht
  exact arc_mem _ AI1 CV2 hne hn hv t ht

/-- **two_gap_arc_out** (CDM Prop 1.2(2): `D⁺(v) ∩ A = ∅`). -/
theorem two_gap_arc_out (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂ : ZMod l) - w₁) →
      v + t • ((w₂ : ZMod l) - w₁) ∉ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht1 ht2
  exact arc_out _ AI1 AI2 CV1 CV2 hne hn hv t ht1 ht2

/-- **two_gap_coset** (CDM Props 1.3/1.4: off the arcs, full cosets of `⟨d⟩`). -/
theorem two_gap_coset (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ x ∈ Pmod A l, (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁)) → ∀ t : ℕ, x + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro x hx hoff t
  exact coset_mem _ AI1 CV2 hne hn hv hx hoff t

end Interface

end OMA.FL.B2

-- Source Bridge

/-! Freiman–Lev: the bridge from B2's ZMod orbit primitives to `two_gap_decomp` (lead). -/

namespace OMA.FL
open Finset

/-- The four B2 primitives used (211925's `B2_Orbit`, as fixed in Skeleton v3). -/
def OrbitPrims (A : Finset ℕ) (l w₁ w₂ : ℕ) : Prop :=
  Odd (addOrderOf ((w₂ : ZMod l) - w₁)) ∧
  (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, t ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 →
      v + t • ((w₂ : ZMod l) - w₁) ∈ B2.Pmod A l) ∧
  (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂ : ZMod l) - w₁) →
      v + t • ((w₂ : ZMod l) - w₁) ∉ B2.Pmod A l) ∧
  (∀ x ∈ B2.Pmod A l, (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁)) → ∀ t : ℕ, x + t • ((w₂ : ZMod l) - w₁) ∈ B2.Pmod A l)

/-- Membership transport: a natural `x < l` whose residue is in `Pmod A l` is in `A`. -/
lemma mem_of_pmod (A : Finset ℕ) (l x : ℕ) (h0 : 0 ∈ A) (hle : ∀ a ∈ A, a ≤ l) (hx : x < l)
    (hP : (x : ZMod l) ∈ B2.Pmod A l) : x ∈ A := by
  simp only [B2.Pmod, mem_image] at hP
  obtain ⟨a, ha, hax⟩ := hP
  rw [ZMod.natCast_eq_natCast_iff'] at hax
  have hal := hle a ha
  rcases lt_or_eq_of_le hal with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx] at hax; rwa [← hax]
  · subst h; rw [Nat.mod_self, Nat.mod_eq_of_lt hx] at hax; rw [← hax]; exact h0

lemma pmod_of_mem (A : Finset ℕ) (l x : ℕ) (hx : x ∈ A) : (x : ZMod l) ∈ B2.Pmod A l := by
  simp only [B2.Pmod, mem_image]; exact ⟨x, hx, rfl⟩

/-- For odd `l`, `v + v = w` has exactly one solution. -/
lemma half_unique {l : ℕ} (hl : Odd l) {v v' w : ZMod l} (hv : v + v = w) (hv' : v' + v' = w) :
    v = v' := by
  have h2 : IsUnit (2 : ZMod l) := by
    rw [show (2 : ZMod l) = ((2 : ℕ) : ZMod l) by norm_num, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_two_left.2 hl
  have : (2 : ZMod l) * v = 2 * v' := by rw [two_mul, two_mul, hv, hv']
  exact h2.mul_left_cancel this

/-- `m = gcd(d, l)` lies in the subgroup generated by `d` (as a natural multiple). -/
lemma gcd_mem_multiples {l : ℕ} [NeZero l] (dn : ℕ) :
    ∃ s : ℕ, ((Nat.gcd dn l : ℕ) : ZMod l) = s • (dn : ZMod l) := by
  have hg : ((Nat.gcd dn l : ℕ) : ℤ) = dn * Nat.gcdA dn l + l * Nat.gcdB dn l := Nat.gcd_eq_gcd_ab dn l
  refine ⟨(Nat.gcdA dn l : ZMod l).val, ?_⟩
  have hcast : ((Nat.gcd dn l : ℕ) : ZMod l) = (dn : ZMod l) * (Nat.gcdA dn l : ZMod l) := by
    have := congrArg (fun z : ℤ => (z : ZMod l)) hg
    push_cast at this; rw [this, ZMod.natCast_self, zero_mul, add_zero]
  rw [hcast, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- **The bridge**: B2's primitives give the decomposition of Skeleton `two_gap_decomp`. -/
theorem decomp_of_prims (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ a ∈ A, a ≤ l)
    (hlk : l + 3 = 2 * A.card) (hW : (gapSet A l).card = 2)
    (hprims : ∀ w₁ w₂, w₁ ∈ gapSet A l → w₂ ∈ gapSet A l → w₁ < w₂ → OrbitPrims A l w₁ w₂) :
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) := by
  classical
  -- the two gaps, ordered
  obtain ⟨x, y, hxy, hxyW⟩ := card_eq_two.1 hW
  obtain ⟨w₁, w₂, h12, hWeq⟩ : ∃ w₁ w₂, w₁ < w₂ ∧ gapSet A l = {w₁, w₂} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hxyW⟩
    · exact ⟨y, x, h, by rw [hxyW, pair_comm]⟩
  have hw₁ : w₁ ∈ gapSet A l := by rw [hWeq]; simp
  have hw₂ : w₂ ∈ gapSet A l := by rw [hWeq]; simp
  have hw₂l : w₂ < l := by
    have := (mem_filter.1 hw₂).1; exact mem_range.1 this
  obtain ⟨hodd, harc, hout, hcos⟩ := hprims w₁ w₂ hw₁ hw₂ h12
  have hlpos : 0 < l := by omega
  haveI : NeZero l := ⟨by omega⟩
  have hlodd : Odd l := ⟨A.card - 2, by omega⟩
  -- d, m, h, n
  set dn := w₂ - w₁ with hdn
  have hdnpos : 0 < dn := by omega
  have hdnl : dn < l := by omega
  have hd : ((w₂ : ZMod l) - w₁) = (dn : ZMod l) := by rw [hdn, Nat.cast_sub h12.le]
  set m := Nat.gcd dn l with hm
  have hmpos : 0 < m := Nat.gcd_pos_of_pos_left _ hdnpos
  have hmdl : m ∣ l := Nat.gcd_dvd_right dn l
  have hmdd : m ∣ dn := Nat.gcd_dvd_left dn l
  set h := l / m with hh
  have hlmh : l = m * h := (Nat.mul_div_cancel' hmdl).symm
  have hn : addOrderOf ((w₂ : ZMod l) - w₁) = h := by
    rw [hd, ZMod.addOrderOf_coe dn (by omega), Nat.gcd_comm]
  rw [hn] at hodd harc hout
  simp only [hd] at harc hout hcos
  have hh3 : 3 ≤ h := by
    obtain ⟨j, hj⟩ := hodd
    have hne1 : h ≠ 1 := by
      intro h1
      have : addOrderOf (dn : ZMod l) = 1 := by rw [← hd, hn, h1]
      rw [AddMonoid.addOrderOf_eq_one_iff, ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd hdnpos this) (by omega)
    omega
  -- the half v
  set vn := (w₂ * ((l + 1) / 2)) % l with hvn
  have hvnl : vn < l := Nat.mod_lt _ hlpos
  have h2v : ((2 * vn : ℕ) : ZMod l) = (w₂ : ZMod l) := by
    have : 2 * ((l + 1) / 2) = l + 1 := by obtain ⟨j, hj⟩ := hlodd; omega
    rw [ZMod.natCast_eq_natCast_iff', hvn, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * (w₂ * ((l + 1) / 2)) = w₂ * l + w₂ by rw [mul_left_comm, this]; ring]
    simp [Nat.add_mod]
  have hvhalf : (vn : ZMod l) + (vn : ZMod l) = (w₂ : ZMod l) := by
    rw [← h2v]; push_cast; ring
  have h2vmod : (2 * vn) % l = w₂ := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2v
    rwa [Nat.mod_eq_of_lt hw₂l] at this
  -- membership transports
  have toA : ∀ z, z < l → (z : ZMod l) ∈ B2.Pmod A l → z ∈ A := fun z hz hP =>
    mem_of_pmod A l z h0 hle hz hP
  -- m is a multiple of d
  obtain ⟨s, hs⟩ := gcd_mem_multiples (l := l) dn
  -- coset lemma
  have coset : ∀ a, a < l → (∀ t : ℕ, (a : ZMod l) + t • (dn : ZMod l) ∈ B2.Pmod A l) →
      ∀ i, i < h → a % m + i * m ∈ A := by
    intro a ha hall i hi
    have hamh : a / m < h := by
      rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at ha; linarith [mul_comm h m]
    have hlt : a % m + i * m < l := by
      have := Nat.mod_lt a hmpos
      rw [hlmh]; nlinarith
    apply toA _ hlt
    have hkey : ((a % m + i * m : ℕ) : ZMod l) = (a : ZMod l) + ((i + h - a / m) * s) • (dn : ZMod l) := by
      rw [mul_nsmul', ← hs, nsmul_eq_mul]
      have e1 : a % m + a / m * m = a := Nat.mod_add_div' a m
      have e3 : (i + h - a / m) * m + (a / m) * m = (i + h) * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have e4 : (i + h) * m = i * m + h * m := Nat.add_mul i h m
      have enat : a % m + i * m + h * m = a + (i + h - a / m) * m := by omega
      have e2 : ((h * m : ℕ) : ZMod l) = 0 := by rw [mul_comm, ← hlmh, ZMod.natCast_self]
      have := congrArg (fun z : ℕ => (z : ZMod l)) enat
      simp only [Nat.cast_add, Nat.cast_mul] at this
      rw [show ((h : ZMod l) * (m : ZMod l)) = ((h * m : ℕ) : ZMod l) by push_cast; ring, e2, add_zero] at this
      push_cast
      rw [this]
      try (congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring)
    rw [hkey]; exact hall _
  -- arc lemma
  have arcmem : ∀ i, i < (h + 1) / 2 → (vn + i * dn) % l ∈ A := by
    intro i hi
    apply toA _ (Nat.mod_lt _ hlpos)
    have : (((vn + i * dn) % l : ℕ) : ZMod l) = (vn : ZMod l) + i • (dn : ZMod l) := by
      rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
    rw [this]; exact harc _ hvhalf i (by obtain ⟨j, hj⟩ := hodd; omega)
  set U := (range m).filter (fun u => ∀ i, i < h → u + i * m ∈ A) with hU
  -- residues mod m are preserved along the orbit
  have hmodl : ∀ z, z % l % m = z % m := fun z => Nat.mod_mod_of_dvd z hmdl
  have arcres : ∀ i, (vn + i * dn) % l % m = vn % m := by
    intro i; rw [hmodl]
    obtain ⟨c, hc⟩ := hmdd
    rw [hc, show vn + i * (m * c) = vn + m * (i * c) by ring, Nat.add_mul_mod_self_left]
  have hcosI : ∀ u ∈ U, ∀ i, i < h → u + i * m ∈ A := fun u hu => (mem_filter.1 hu).2
  -- v mod m ∉ U
  have hvU : vn % m ∉ U := by
    intro hv
    set t₀ := (h + 1) / 2
    have ht₀ : t₀ < h := by omega
    set y := (vn + t₀ * dn) % l
    have hyl : y < l := Nat.mod_lt _ hlpos
    have hyA : y ∈ A := by
      have e : y = y % m + (y / m) * m := (Nat.mod_add_div' y m).symm
      rw [e, show y % m = vn % m from arcres t₀]
      apply hcosI _ hv
      rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hyl; linarith [mul_comm h m]
    have hyP := pmod_of_mem A l y hyA
    have : ((y : ℕ) : ZMod l) = (vn : ZMod l) + t₀ • (dn : ZMod l) := by
      simp only [y]; rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
    rw [this] at hyP
    exact hout _ hvhalf t₀ (by obtain ⟨j, hj⟩ := hodd; omega) ht₀ hyP
  -- the decomposition
  set C := (U ×ˢ range h).image fun p : ℕ × ℕ => p.1 + p.2 * m with hC
  set Arc := (range ((h + 1) / 2)).image fun i => (vn + i * dn) % l with hArc
  have hAeq : A = insert l (C ∪ Arc) := by
    ext a
    simp only [mem_insert, mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · intro ha
      by_cases hal : a = l
      · exact Or.inl hal
      right
      have hal' : a < l := lt_of_le_of_ne (hle a ha) hal
      have haP := pmod_of_mem A l a ha
      by_cases hon : ∃ v' : ZMod l, v' + v' = (w₂ : ZMod l) ∧ ∃ t : ℕ, (a : ZMod l) = v' + t • (dn : ZMod l)
      · obtain ⟨v', hv', t, hat⟩ := hon
        have hvv : v' = (vn : ZMod l) := half_unique hlodd hv' hvhalf
        subst hvv
        have hnord : addOrderOf (dn : ZMod l) = h := by rw [← hd, hn]
        set t' := t % h
        have ht' : (a : ZMod l) = (vn : ZMod l) + t' • (dn : ZMod l) := by
          rw [hat, show t' = t % addOrderOf (dn : ZMod l) by rw [hnord], mod_addOrderOf_nsmul]
        have ht'h : t' < h := Nat.mod_lt _ (by omega)
        by_cases hsmall : t' < (h + 1) / 2
        · right
          refine ⟨t', hsmall, ?_⟩
          have : (((vn + t' * dn) % l : ℕ) : ZMod l) = (a : ZMod l) := by
            rw [ht', ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hal'] at this
          exact this
        · exfalso
          rw [ht'] at haP
          exact hout _ hvhalf t' (by obtain ⟨j, hj⟩ := hodd; omega) ht'h haP
      · push Not at hon
        have hall := hcos _ haP (fun v' hv' t h' => hon v' hv' t h')
        left
        refine ⟨a % m, a / m, ⟨?_, ?_⟩, Nat.mod_add_div' a m⟩
        · exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hmpos), coset a hal' hall⟩
        · rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hal'; linarith [mul_comm h m]
    · rintro (rfl | ⟨u, i, ⟨hu, hi⟩, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hl
      · exact hcosI u hu i hi
      · exact arcmem i hi
  -- cardinality
  have hCcard : C.card = U.card * h := by
    rw [hC, card_image_of_injOn, card_product, card_range]
    intro p hp q hq hpq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hq
    have hpu : p.1 < m := mem_range.1 (mem_filter.1 hp.1).1
    have hqu : q.1 < m := mem_range.1 (mem_filter.1 hq.1).1
    simp only at hpq
    have h1 : p.1 = q.1 := by
      have := congrArg (· % m) hpq; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpu,
        Nat.mod_eq_of_lt hqu] at this; exact this
    have h2 : p.2 = q.2 := by
      rw [h1] at hpq; exact Nat.eq_of_mul_eq_mul_right hmpos (by omega)
    exact Prod.ext h1 h2
  have hArccard : Arc.card = (h + 1) / 2 := by
    rw [hArc, card_image_of_injOn, card_range]
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only at hij
    have hc := congrArg (fun z : ℕ => (z : ZMod l)) hij
    simp only [ZMod.natCast_mod] at hc
    push_cast at hc
    have : i • (dn : ZMod l) = j • (dn : ZMod l) := by
      rw [nsmul_eq_mul, nsmul_eq_mul]; linear_combination hc
    have hnord : addOrderOf (dn : ZMod l) = h := by rw [← hd, hn]
    exact nsmul_injOn_Iio_addOrderOf (by rw [hnord]; simp; omega) (by rw [hnord]; simp; omega) this
  have hdisj : Disjoint C Arc := by
    rw [disjoint_left]
    intro z hz hz'
    simp only [hC, hArc, mem_image, mem_product, mem_range, Prod.exists] at hz hz'
    obtain ⟨u, i, ⟨hu, hi⟩, rfl⟩ := hz
    obtain ⟨j, hj, hj'⟩ := hz'
    have hum : u < m := mem_range.1 (mem_filter.1 hu).1
    have := congrArg (· % m) hj'
    simp only [arcres, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hum] at this
    exact hvU (this ▸ hu)
  have hlnot : l ∉ C ∪ Arc := by
    simp only [mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists, not_or]
    constructor
    · rintro ⟨u, i, ⟨hu, hi⟩, he⟩
      have hum : u < m := mem_range.1 (mem_filter.1 hu).1
      rw [hlmh] at he; nlinarith
    · rintro ⟨j, -, he⟩
      have := Nat.mod_lt (vn + j * dn) hlpos; omega
  have hcardA : A.card = 1 + U.card * h + (h + 1) / 2 := by
    conv_lhs => rw [hAeq]
    rw [card_insert_of_notMem hlnot, card_union_of_disjoint hdisj, hCcard, hArccard]; ring
  have hUcard : U.card = (m - 1) / 2 := by
    obtain ⟨j, hj⟩ := hodd
    have h2 : (h + 1) / 2 = j + 1 := by omega
    rw [h2] at hcardA
    have e : (2 * U.card + 1) * h = m * h := by
      have : l + 3 = 2 * (1 + U.card * h + (j + 1)) := by rw [← hcardA]; exact hlk
      rw [hlmh] at this; nlinarith
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < h) e
    omega
  refine ⟨w₁, w₂, vn, U, h12, hw₂l, hWeq, hvnl, h2vmod, filter_subset _ _, hUcard, hvU, ?_⟩
  exact hAeq

/-- **`two_gap_decomp`, proved** (Skeleton v3 statement), from B2's primitives via the bridge. -/
theorem two_gap_decomp_proved : ∀ (A : Finset ℕ) (l : ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    l + 3 = 2 * A.card → (gapSet A l).card = 2 →
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) := by
  intro A l h0 hl hle hlk hW
  apply decomp_of_prims A l h0 hl hle hlk hW
  intro w₁ w₂ h1 h2 h12
  have hlk' : l + 3 ≤ 2 * A.card := le_of_eq hlk
  exact ⟨B2.two_gap_order_odd hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_arc_mem hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_arc_out hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_coset hle h0 hl hlk' h1 h2 h12.ne⟩

end OMA.FL

-- Source B3_T3FiniteDefs

namespace OMA.FL
open Finset

def T3_oddPattern (l d m v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
    ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))

def T3_finiteCheck (q : ℕ) : Prop :=
  let l := 2 * q - 3
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → (R A).card = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (R (insert n A)).card) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (R A).card = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

end OMA.FL

-- Source B3_T3Shapes

namespace OMA.FL
open Finset

/-- The union of the two arithmetic progressions starting at the endpoints. -/
def T3_ends (l e a b : ℕ) : Finset ℕ :=
  (range (a + 1)).image (· * e) ∪ (range (b + 1)).image (l - · * e)

theorem T3_mem_ends {l e a b x : ℕ} :
    x ∈ T3_ends l e a b ↔ (∃ i ≤ a, x = i * e) ∨ (∃ i ≤ b, x = l - i * e) := by
  simp only [T3_ends, mem_union, mem_image, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

theorem T3_ends_r2 {l e a b : ℕ} (hl : l = 2 * (a + b) + 1) (hlab : 11 ≤ a + b)
    (he : 1 ≤ e) (he4 : e ≤ 4) (ha : a * e < l) (hb : b * e < l)
    (h3 : l - 3 ∈ T3_ends l e a b) (h2 : l - 2 ∈ T3_ends l e a b)
    (h1 : l - 1 ∉ T3_ends l e a b) :
    l - 5 ∈ T3_ends l e a b ∧ l - 4 ∉ T3_ends l e a b := by
  interval_cases e
  · have hb0 : b = 0 := by
      by_contra! h
      exact h1 (T3_mem_ends.mpr (Or.inr ⟨1, by omega, by simp⟩))
    rcases T3_mem_ends.mp h2 with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> simp only [mul_one] at * <;> omega
  · have hx : ∃ i ≤ a, l - 3 = i * 2 := by
      rcases T3_mem_ends.mp h3 with h | ⟨i, hi, ei⟩
      · exact h
      · omega
    obtain ⟨i, hi, ei⟩ := hx
    have hb1 : b ≤ 1 := by omega
    refine ⟨T3_mem_ends.mpr (Or.inl ⟨i - 1, by omega, by omega⟩), ?_⟩
    intro h
    rcases T3_mem_ends.mp h with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩ <;> omega
  · have hx : ∃ i ≤ a, l - 2 = i * 3 := by
      rcases T3_mem_ends.mp h2 with h | ⟨i, hi, ei⟩
      · exact h
      · omega
    obtain ⟨i, hi, ei⟩ := hx
    refine ⟨T3_mem_ends.mpr (Or.inl ⟨i - 1, by omega, by omega⟩), ?_⟩
    intro h
    rcases T3_mem_ends.mp h with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩ <;> omega
  · exact False.elim (h1 (T3_mem_ends.mpr (Or.inl ⟨a, le_rfl, by omega⟩)))

/-- A normalized odd extremal set has at most one lift of the sum of two
distinct members at any missing residue. -/
def T3_no_double (A : Finset ℕ) (l : ℕ) : Prop :=
  ∀ w < l, w ∉ A → w ∈ R A → w + l ∉ R A

theorem T3_full_class_zero {A : Finset ℕ} {l c t : ℕ} (hl : 27 ≤ l) (hl3 : l % 3 = 0)
    (hc : c < 3) (hct : c ≠ t) (h₀ : 0 ∈ A)
    (honly : ∀ x ∈ A, x % 3 = c ∨ x % 3 = t)
    (hfull : ∀ x < l, x % 3 = c → x ∈ A) (hdbl : T3_no_double A l) : c = 0 := by
  by_contra h
  have ht : t = 0 := by
    have h0 := honly 0 h₀
    omega
  interval_cases c
  · exact h rfl
  · have h5 : 5 ∉ A := fun hx ↦ by have := honly 5 hx; omega
    have h1 := hfull 1 (by omega) (by decide)
    have h4 := hfull 4 (by omega) (by decide)
    have h7 := hfull 7 (by omega) (by decide)
    have he := hfull (l - 2) (by omega) (by omega)
    have hz : 5 ∈ R A := mem_R.mpr ⟨1, h1, 4, h4, by decide, by decide⟩
    exact hdbl 5 (by omega) h5 hz (mem_R.mpr ⟨7, h7, l - 2, he, by omega, by omega⟩)
  · have h7 : 7 ∉ A := fun hx ↦ by have := honly 7 hx; omega
    have h2 := hfull 2 (by omega) (by decide)
    have h5 := hfull 5 (by omega) (by decide)
    have h8 := hfull 8 (by omega) (by decide)
    have he := hfull (l - 1) (by omega) (by omega)
    have hz : 7 ∈ R A := mem_R.mpr ⟨2, h2, 5, h5, by decide, by decide⟩
    exact hdbl 7 (by omega) h7 hz (mem_R.mpr ⟨8, h8, l - 1, he, by omega, by omega⟩)

theorem T3_three_classes_r2 {A : Finset ℕ} {l t : ℕ} (hl : 27 ≤ l) (hl3 : l % 3 = 0)
    (hbound : ∀ x ∈ A, x ≤ l) (h2 : l - 2 ∈ A)
    (honly : ∀ x ∈ A, x % 3 = 0 ∨ x % 3 = t)
    (hfull : ∀ x < l, x % 3 = 0 → x ∈ A)
    (hthin : ∃ x ∈ A, x % 3 = t ∧ x ≠ l - 2) (hdbl : T3_no_double A l) :
    l - 5 ∈ A ∧ l - 4 ∉ A := by
  have ht : t = 1 := by
    have hh := honly _ h2
    omega
  constructor
  · by_contra hm
    obtain ⟨x, hxA, hx, hxne⟩ := hthin
    have hxb := hbound x hxA
    have hx' : x ≠ l - 5 := fun e ↦ hm (e ▸ hxA)
    have hxl : x < l - 5 := by omega
    have hy := hfull (l - 5 - x) (by omega) (by omega)
    have h3 := hfull (l - 3) (by omega) (by omega)
    exact hdbl (l - 5) (by omega) hm
      (mem_R.mpr ⟨x, hxA, l - 5 - x, hy, by omega, by omega⟩)
      (mem_R.mpr ⟨l - 2, h2, l - 3, h3, by omega, by omega⟩)
  · intro h
    have := honly _ h
    omega

end OMA.FL

-- Source B3_T3Fibers

namespace OMA.FL
open Finset

structure T3FiberCtx (A : Finset ℕ) (l m : ℕ) (U : Finset ℕ) (t : ℕ) : Prop where
  mpos : 0 < m
  multiple : m ∣ l
  lower : 3 * m ≤ l
  tlt : t < m
  texcluded : t ∉ U
  ul : U ⊆ range m
  full : ∀ x < l, x % m ∈ U → x ∈ A
  only : ∀ x ∈ A, x < l → x % m ∈ U ∨ x % m = t
  bound : ∀ x ∈ A, x ≤ l
  pair : ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x % m = t ∧ y % m = t
  covered : ∀ w < l, w % m ≠ (t + t) % m → w ∈ A ∨ w ∈ R A ∨ w + l ∈ R A
  nodouble : T3_no_double A l

namespace T3FiberCtx

variable {A : Finset ℕ} {l m : ℕ} {U : Finset ℕ} {t : ℕ}

private theorem lift_full (H : T3FiberCtx A l m U t) {u j : ℕ}
    (hu : u ∈ U) (hj : m ∣ j) (hb : u + j < l) : u + j ∈ A := by
  apply H.full _ hb
  have h : u + j ≡ u [MOD m] := Nat.add_modEq_left_iff.mpr hj
  have hr : (u+j) % m = u := (show (u+j) % m = u % m from h).trans
    (Nat.mod_eq_of_lt (mem_range.mp (H.ul hu)))
  rwa [hr]

private theorem nonmem_of_residue (H : T3FiberCtx A l m U t) {x : ℕ}
    (hxl : x < l) (hxU : x % m ∉ U) (hxt : x % m ≠ t) : x ∉ A := by
  intro hx
  exact (H.only x hx hxl).elim hxU hxt

theorem cross_residues (H : T3FiberCtx A l m U t) {u v : ℕ}
    (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) : (u + v) % m ∈ U ∨ (u + v) % m = t := by
  have hul := mem_range.mp (H.ul hu)
  have hvl := mem_range.mp (H.ul hv)
  have hl := H.lower
  have huv : u+v < l := by omega
  by_contra! h
  have huA := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have hvA := H.full v (by omega) (by rwa [Nat.mod_eq_of_lt hvl])
  have h₁ := H.lift_full hu (dvd_refl m) (by omega : u+m < l)
  have h₂ := H.lift_full hv (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega : v+(l-m) < l)
  have hdiff : u+m ≠ v+(l-m) := by omega
  exact H.nodouble (u+v) huv (H.nonmem_of_residue huv h.1 h.2)
    (mem_R.mpr ⟨u,huA,v,hvA,hne,rfl⟩) (mem_R.mpr ⟨_,h₁,_,h₂,hdiff,by omega⟩)

theorem cross_thin (H : T3FiberCtx A l m U t) {u : ℕ}
    (hu : u ∈ U) : (u+t) % m ∈ U ∨ (u+t) % m = t := by
  obtain ⟨x,hx,y,hy,hxy,hyl,hxr,hyr⟩ := H.pair
  have hul := mem_range.mp (H.ul hu)
  have hl := H.lower
  have hm := H.mpos
  have hmod : x ≡ y [MOD m] := hxr.trans hyr.symm
  have hdiv := hmod.dvd'
  have hgap : m ≤ y-x := Nat.le_of_dvd (by omega) hdiv
  have hs : u+x < l := by omega
  have hres : (u+x)%m = (u+t)%m := by
    have hxt : x ≡ t [MOD m] := hxr.trans (Nat.mod_eq_of_lt H.tlt).symm
    exact (Nat.ModEq.refl u).add hxt
  by_contra! h
  have hn : u+x ∉ A := H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
  have huA := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have hi := H.lift_full hu (Nat.dvd_sub H.multiple hdiv)
    (by omega : u+(l-(y-x)) < l)
  have hu_ne : u ≠ x := by
    intro eq
    have h' : u = t := by
      rw [← eq, Nat.mod_eq_of_lt hul] at hxr
      exact hxr
    exact H.texcluded (h' ▸ hu)
  have hi_ne : u+(l-(y-x)) ≠ y := by
    intro he
    have r : (u+(l-(y-x)))%m = u := by
      have hh : u+(l-(y-x)) ≡ u [MOD m] := Nat.add_modEq_left_iff.mpr (Nat.dvd_sub H.multiple hdiv)
      exact (show (u+(l-(y-x)))%m = u%m from hh).trans (Nat.mod_eq_of_lt hul)
    rw [he, hyr] at r
    exact H.texcluded (r.symm ▸ hu)
  exact H.nodouble (u+x) hs hn (mem_R.mpr ⟨u,huA,x,hx,hu_ne,rfl⟩)
    (mem_R.mpr ⟨_,hi,y,hy,hi_ne,by omega⟩)

theorem double_residues (H : T3FiberCtx A l m U t) (h5 : 5 * m ≤ l) {u : ℕ}
    (hu : u ∈ U) : (u+u) % m ∈ U ∨ (u+u) % m = t := by
  have hul := mem_range.mp (H.ul hu)
  have hm := H.mpos
  have hs : u+u+m < l := by omega
  have hres : (u+u+m) % m = (u+u) % m := Nat.add_modEq_left_iff.mpr (dvd_refl _)
  by_contra! h
  have hn := H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
  have h₀ := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have h₁ := H.lift_full hu (dvd_refl m) (by omega : u+m < l)
  have h₂ := H.lift_full hu (dvd_mul_left m 2) (by omega : u+2*m < l)
  have h₃ := H.lift_full hu (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega : u+(l-m) < l)
  exact H.nodouble (u+u+m) hs hn (mem_R.mpr ⟨_,h₀,_,h₁,by omega,by omega⟩)
    (mem_R.mpr ⟨_,h₂,_,h₃,by omega,by omega⟩)

theorem diagonal_cover (H : T3FiberCtx A l m U t) {w : ℕ}
    (hwl : w < m) (hwU : w ∉ U) (hwt : w ≠ t) (hw2t : w ≠ (t+t)%m) :
    ∃ u ∈ U, (u+u)%m = w := by
  have hl := H.lower
  have hwmod := Nat.mod_eq_of_lt hwl
  have hwl' : w < l := by omega
  have hc := H.covered w hwl' (by rwa [hwmod])
  have hnot : w ∉ A := H.nonmem_of_residue hwl' (hwmod.symm ▸ hwU) (hwmod.symm ▸ hwt)
  have hs : ∃ s ∈ R A, s % m = w := by
    rcases hc with h | h | h
    · exact (hnot h).elim
    · exact ⟨w,h,hwmod⟩
    · refine ⟨w+l,h,?_⟩
      exact (show (w+l)%m=w%m from Nat.add_modEq_left_iff.mpr H.multiple).trans hwmod
  obtain ⟨s,hs,hsm⟩ := hs
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_R.mp hs
  have hx' := H.bound x hx
  have hy' := H.bound y hy
  have hxlt : x < l := by
    by_contra! h
    have hxEq : x=l := by omega
    have hyl : y < l := by omega
    have hm0 : (l+y)%m=y%m := Nat.add_modEq_right_iff.mpr H.multiple
    rw [hxEq,hm0] at hsm
    exact (H.only y hy hyl).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
  have hylt : y < l := by
    by_contra! h
    have hyEq : y=l := by omega
    have hm0 : (x+l)%m=x%m := Nat.add_modEq_left_iff.mpr H.multiple
    rw [hyEq,hm0] at hsm
    exact (H.only x hx hxlt).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
  have he : (x%m+y%m)%m=w := by rw [← Nat.add_mod, hsm]
  rcases H.only x hx hxlt with hxU | hxt <;> rcases H.only y hy hylt with hyU | hyt
  · by_cases hh : x%m=y%m
    · exact ⟨_,hxU,by rwa [← hh] at he⟩
    · exact ((H.cross_residues hxU hyU hh).elim (fun h ↦ hwU (he ▸ h))
        (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hyt] at he
    exact ((H.cross_thin hxU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hxt,add_comm] at he
    exact ((H.cross_thin hyU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hxt,hyt] at he
    exact (hw2t he.symm).elim

theorem ratio_lt_five (H : T3FiberCtx A l m U t) (hm : 5 ≤ m)
    (hU : U.card = (m-1)/2) : l < 5*m := by
  by_contra! h
  let E := U ∪ {t,(t+t)%m}
  have hcard : E.card < m := by
    have hle : E.card ≤ U.card + 2 := by
      refine (card_union_le ..).trans (add_le_add_right ?_ _)
      exact (card_insert_le ..).trans (by simp)
    omega
  have hnot : ¬ range m ⊆ E := by
    intro hsub
    have hh := card_le_card hsub
    rw [card_range] at hh
    omega
  obtain ⟨w,hw,hwE⟩ := not_subset.mp hnot
  simp only [E,mem_union,mem_insert,mem_singleton,not_or] at hwE
  obtain ⟨u,hu,rfl⟩ := H.diagonal_cover (mem_range.mp hw) hwE.1 hwE.2.1 hwE.2.2
  exact (H.double_residues h hu).elim hwE.1 hwE.2.1

end T3FiberCtx
end OMA.FL

-- Source B3_T3Residues

namespace OMA.FL

open Finset

/-- Closure under translation and restricted addition on the full residue classes
in the odd two-gap extremal case. -/
theorem T3_residue_classes_small {m : ℕ} [NeZero m] (hm : Odd m)
    (U : Finset (ZMod m)) {v : ZMod m} (hv : v ≠ 0)
    (hshift : ∀ u ∈ U, u ≠ 0 → u + v ∈ U)
    (hdouble : ∀ u ∈ U, u ≠ 0 → u + u ∉ U)
    (hadd : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → u + w ∈ U ∨ u + w = v) :
    U.card ≤ 2 := by
  classical
  let H : AddSubgroup (ZMod m) := AddSubgroup.zmultiples v
  have hvH : v ∈ H := AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
  have hnH (j : ℕ) : j • v ∈ H := H.nsmul_mem hvH j
  have hperiod (x : ZMod m) : m • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have fwd {x : ZMod m} (hx : x ∈ U) (n : ℕ)
      (havoid : ∀ i < n, x + i • v ≠ 0) : x + n • v ∈ U := by
    induction n with
    | zero => simpa using hx
    | succ i ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hshift _ (ih (fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)))
        (havoid i (Nat.lt_succ_self i))
  have avoids {x : ZMod m} (hx : x ∉ H) (j : ℕ) : x + j • v ≠ 0 := by
    intro h
    apply hx
    have hn := H.neg_mem (hnH j)
    convert hn using 1
    exact eq_neg_of_add_eq_zero_left h
  have backwards {x : ZMod m} (hx : x ∉ H) (hnext : x + v ∈ U) : x ∈ U := by
    have hnext' : x + v ∉ H := fun h ↦ hx (by simpa using H.sub_mem h hvH)
    have hf := fwd hnext (m - 1) (fun j _ ↦ avoids hnext' j)
    have hsum : v + (m - 1) • v = 0 := by
      rw [← succ_nsmul', show m - 1 + 1 = m by have := NeZero.ne m; omega, hperiod]
    rw [add_assoc, hsum, add_zero] at hf
    exact hf
  have half_in {x : ZMod m} (hx : x + x ∈ H) : x ∈ H := by
    obtain ⟨r, hr⟩ := hm
    have hm' : m = r + r + 1 := by omega
    have hp : (r + r + 1) • x = 0 := (congrArg (fun t : ℕ ↦ t • x) hm').symm.trans (hperiod x)
    rw [add_nsmul, add_nsmul, one_nsmul] at hp
    have haux : x = -(r • (x + x)) := by
      rw [nsmul_add]
      exact eq_neg_of_add_eq_zero_right hp
    rw [haux]
    exact H.neg_mem (H.nsmul_mem hx r)
  have hinside : ∀ u ∈ U, u ∈ H := by
    intro u hu
    by_contra huH
    have hu0 : u ≠ 0 := by intro h; exact huH (h ▸ H.zero_mem)
    have hu2H : u + u ∉ H := fun h ↦ huH (half_in h)
    have huneq : u ≠ u + v := by
      intro h
      apply hv
      exact add_left_cancel (h.symm.trans (add_zero u).symm)
    have hsum := hadd u hu (u + v) (hshift u hu hu0) huneq
    rw [← add_assoc] at hsum
    rcases hsum with hs | hs
    · exact hdouble u hu hu0 (backwards hu2H hs)
    · apply hu2H
      have he : u + u = 0 := add_right_cancel (hs.trans (zero_add v).symm)
      exact he ▸ H.zero_mem
  have hreach {x : ZMod m} (hx : x ∈ H) : ∃ j : ℕ, x + j • v = 0 := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine ⟨((-z : ℤ) : ZMod m).val, ?_⟩
    rw [← hz, zsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, Int.cast_neg, neg_mul,
      add_neg_cancel]
  have hsub : U ⊆ ({0, -v} : Finset (ZMod m)) := by
    intro x hx
    let j := Nat.find (hreach (hinside x hx))
    have hj : x + j • v = 0 := Nat.find_spec (hreach (hinside x hx))
    by_cases hj' : j < 2
    · have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with h | h
      · simp only [h, zero_nsmul, add_zero] at hj
        simp [hj]
      · simp only [h, one_nsmul] at hj
        simp [eq_neg_of_add_eq_zero_left hj]
    · have hav : ∀ i < j, x + i • v ≠ 0 := fun i hi h ↦
        (not_le_of_gt hi) (Nat.find_min' (hreach (hinside x hx)) h)
      have h1 := fwd hx (j - 1) (fun i hi ↦ hav i (by omega))
      have h2 := fwd hx (j - 2) (fun i hi ↦ hav i (by omega))
      have hj1 : x + (j - 1) • v = -v := by
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc, ← succ_nsmul, show j - 1 + 1 = j by omega, hj]
      have hj2 : x + (j - 2) • v = -v + -v := by
        rw [← neg_add]
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc, ← two_nsmul, ← add_nsmul, show j - 2 + 2 = j by omega, hj]
      rw [hj1] at h1
      rw [hj2] at h2
      exact (hdouble (-v) h1 (neg_ne_zero.mpr hv) h2).elim
  exact (card_le_card hsub).trans (card_insert_le .. |>.trans (by simp))

end OMA.FL

-- Source B3_T3Closure

namespace OMA.FL
open Finset

namespace T3FiberCtx
variable {A : Finset ℕ} {l m : ℕ} {U : Finset ℕ} {t : ℕ}

private theorem mod_two_cases {m x : ℕ} (hx : x < 2*m) :
    x % m = x ∨ x % m + m = x := by
  by_cases h : x < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem card_full_le_two (H : T3FiberCtx A l m U t) (hm : Odd m) (h₀ : 0 ∈ U)
    (ht : 0 < t) (h2t : (t+t)%m ∉ U) (hU : U.card = (m-1)/2) : U.card ≤ 2 := by
  let t₂ := (t+t)%m
  let E := insert t (insert t₂ U)
  let D := range m \ E
  let P := (U.erase 0).image (fun u ↦ (u+u)%m)
  have hmp := H.mpos
  have htm := H.tlt
  have ht₂ : t₂ < m := Nat.mod_lt _ hmp
  have htt : t ≠ t₂ := by
    have h := mod_two_cases (m := m) (x := t+t) (by omega)
    change t₂ = t + t ∨ t₂ + m = t + t at h
    omega
  have hE : E ⊆ range m := by
    intro u hu
    simp only [E, mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact mem_range.mpr htm
    · exact mem_range.mpr ht₂
    · exact H.ul hu
  have hEc : E.card = U.card + 2 := by
    dsimp [E]
    rw [card_insert_of_notMem, card_insert_of_notMem h2t]
    simp [mem_insert, htt, H.texcluded]
  have hDc : D.card = U.card - 1 := by
    dsimp [D]
    rw [card_sdiff_of_subset hE, card_range, hEc]
    obtain ⟨r,hr⟩ := hm
    omega
  have hP : P.card = U.card - 1 := by
    dsimp [P]
    rw [card_image_of_injOn, card_erase_of_mem h₀]
    intro x hx y hy e
    have hx' := mem_range.mp (H.ul (mem_of_mem_erase hx))
    have hy' := mem_range.mp (H.ul (mem_of_mem_erase hy))
    have ex := mod_two_cases (m := m) (x := x+x) (by omega)
    have ey := mod_two_cases (m := m) (x := y+y) (by omega)
    change (x+x)%m = (y+y)%m at e
    obtain ⟨r,hr⟩ := hm
    omega
  have hDsub : D ⊆ P := by
    intro w hw
    obtain ⟨hwl,hwn⟩ := mem_sdiff.mp hw
    simp only [E, mem_insert, not_or] at hwn
    obtain ⟨u,hu,he⟩ := H.diagonal_cover (mem_range.mp hwl) hwn.2.2 hwn.1 hwn.2.1
    have hu0 : u ≠ 0 := by
      intro e
      subst u
      have hw0 : w = 0 := by simpa using he.symm
      exact hwn.2.2 (hw0 ▸ h₀)
    exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hu0,hu⟩, he⟩
  have hDP : D = P := eq_of_subset_of_card_le hDsub (by omega)
  have hnot (u : ℕ) (hu : u ∈ U) (hu0 : u ≠ 0) : (u+u)%m ∉ U := by
    have hp : (u+u)%m ∈ P := mem_image.mpr ⟨u,mem_erase.mpr ⟨hu0,hu⟩,rfl⟩
    rw [← hDP] at hp
    have hh := (mem_sdiff.mp hp).2
    simp only [E, mem_insert, not_or] at hh
    exact hh.2.2
  let : NeZero m := ⟨by omega⟩
  let V := U.image (Nat.cast : ℕ → ZMod m)
  let v : ZMod m := t
  have hv : v ≠ 0 := by
    intro hv0
    have := congrArg ZMod.val hv0
    change (t : ZMod m).val = (0 : ZMod m).val at this
    rw [ZMod.val_natCast_of_lt htm, ZMod.val_zero] at this
    omega
  have hV (z : ZMod m) : z ∈ V ↔ z.val ∈ U := by
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (H.ul hu))]
    · intro h
      exact mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val z⟩
  have valadd (x y : ZMod m) : (x+y).val = (x.val+y.val)%m := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hvval : v.val = t := ZMod.val_natCast_of_lt htm
  have hshift : ∀ u ∈ V, u ≠ 0 → u + v ∈ V := by
    intro u hu hu0
    have hui := (hV u).mp hu
    have hult := mem_range.mp (H.ul hui)
    have hp : u.val ≠ 0 := by
      intro h
      apply hu0
      have := ZMod.natCast_zmod_val u
      simp [h] at this
      exact this.symm
    apply (hV (u+v)).mpr
    rw [valadd, hvval]
    rcases H.cross_thin hui with h | h
    · exact h
    · have hcases := mod_two_cases (m := m) (x := u.val+t) (by omega)
      omega
  have hdouble : ∀ u ∈ V, u ≠ 0 → u + u ∉ V := by
    intro u hu hu0 ht'
    have huval : u.val ≠ 0 := by
      intro he
      apply hu0
      have := ZMod.natCast_zmod_val u
      simp [he] at this
      exact this.symm
    have := (hV (u+u)).mp ht'
    rw [valadd] at this
    exact hnot _ ((hV u).1 hu) huval this
  have hadd : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → u+w ∈ V ∨ u+w = v := by
    intro u hu w hw hne
    have hneval : u.val ≠ w.val := by
      intro h
      apply hne
      simpa using congrArg (Nat.cast : ℕ → ZMod m) h
    rcases H.cross_residues ((hV u).1 hu) ((hV w).1 hw) hneval with h | h
    · exact Or.inl ((hV _).2 (by rwa [valadd]))
    · right
      have hh : (u+w).val = v.val := by rw [valadd, hvval, h]
      simpa using congrArg (Nat.cast : ℕ → ZMod m) hh
  have hvc : V.card = U.card := by
    dsimp [V]
    apply card_image_of_injOn
    intro x hx y hy h
    have h₁ := mem_range.mp (H.ul hx)
    have h₂ := mem_range.mp (H.ul hy)
    exact (ZMod.val_natCast_of_lt h₁).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt h₂))
  rw [← hvc]
  exact T3_residue_classes_small hm V hv hshift hdouble hadd

end T3FiberCtx
end OMA.FL

-- Source B3_T3Pattern

namespace OMA.FL
open Finset

private theorem reduction_mod {a n m : ℕ} (h : m ∣ n) : (a%n)%m = a%m :=
  (Nat.mod_modEq a n).of_dvd h

theorem T3_fiber_pattern {A : Finset ℕ} {l w₁ w₂ v m : ℕ} {U : Finset ℕ}
    (hw : w₁ < w₂) (hwl : w₂ < l) (hW : gapSet A l = {w₁,w₂})
    (hv : v < l) (hhalf : (2*v)%l = w₂)
    (hm : 0 < m) (hlm : m ∣ l) (hdm : m ∣ w₂-w₁) (hl3 : 3*m ≤ l)
    (hU : U ⊆ range m) (ht : v%m ∉ U)
    (hbound : ∀ x ∈ A, x ≤ l)
    (hA : A = T3_oddPattern l (w₂-w₁) m v U) (hdbl : T3_no_double A l) :
    T3FiberCtx A l m U (v%m) ∧ ((v%m)+(v%m))%m ∉ U := by
  let d := w₂-w₁
  have hlo : 0 < l := by omega
  have hmod (i : ℕ) : ((v+i*d)%l)%m = v%m := by
    rw [reduction_mod hlm]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hdm i) : v+i*d ≡ v [MOD m])
  have hfull (x : ℕ) (hx : x < l) (hxu : x%m ∈ U) : x ∈ A := by
    rw [hA,T3_oddPattern]
    apply mem_insert_of_mem
    apply mem_union_left
    refine mem_image.mpr ⟨(x%m,x/m),mem_product.mpr ⟨hxu,mem_range.mpr ?_⟩,?_⟩
    · rwa [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hlm]
    · simpa only [Nat.mul_comm (x / m) m] using Nat.mod_add_div x m
  have honly (x : ℕ) (hx : x ∈ A) (hxl : x < l) : x%m ∈ U ∨ x%m = v%m := by
    rw [hA,T3_oddPattern,mem_insert] at hx
    rcases mem_union.mp (hx.resolve_left hxl.ne) with hx | hx
    · obtain ⟨⟨u,j⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hu,_⟩ := mem_product.mp h
      left
      change (u+j*m)%m ∈ U
      have he : (u+j*m)%m = u%m := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
      rwa [he,Nat.mod_eq_of_lt (mem_range.mp (hU hu))]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Or.inr (hmod i)
  have hratio : 3 ≤ l/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  have thin_mem (i : ℕ) (hi : i < (l/m+1)/2) : (v+i*d)%l ∈ A := by
    rw [hA,T3_oddPattern]
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have h0 := thin_mem 0 (by omega)
  rw [zero_mul,add_zero,Nat.mod_eq_of_lt hv] at h0
  have h1 := thin_mem 1 (by omega)
  rw [one_mul] at h1
  have hne : (v+d)%l ≠ v := by
    intro he
    have hm' : v+d ≡ v [MOD l] := he.trans (Nat.mod_eq_of_lt hv).symm
    have hdv := Nat.add_modEq_left_iff.mp hm'
    have := Nat.le_of_dvd (show 0 < d by dsimp [d]; omega) hdv
    dsimp [d] at this
    omega
  have hlo₁ : (v+d)%l < l := Nat.mod_lt _ hlo
  have h1mod : ((v+d)%l)%m = v%m := by simpa using hmod 1
  have hpair : ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x%m = v%m ∧ y%m = v%m := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_,h1,v,h0,h,hv,h1mod,rfl⟩
    · exact ⟨v,h0,_,h1,h,hlo₁,rfl,h1mod⟩
  have hw₂ : w₂%m = ((v%m)+(v%m))%m := by
    rw [← hhalf,reduction_mod hlm,← Nat.add_mod,two_mul]
  have hw₁ : w₁%m = w₂%m := by
    have hh : w₁+(w₂-w₁) ≡ w₁ [MOD m] := Nat.add_modEq_left_iff.mpr hdm
    rw [show w₁+(w₂-w₁) = w₂ by omega] at hh
    exact hh.symm
  have hw₂W : w₂ ∈ gapSet A l := by rw [hW]; simp
  have hw₂A : w₂ ∉ A := (mem_filter.mp hw₂W).2.1
  refine ⟨⟨hm,hlm,hl3,Nat.mod_lt _ hm,ht,hU,hfull,honly,hbound,hpair,?_,hdbl⟩,?_⟩
  · intro w hwl hwmod
    by_contra! h
    have hmem : w ∈ gapSet A l := mem_filter.mpr ⟨mem_range.mpr hwl,h⟩
    rw [hW] at hmem
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hwmod (hw₁.trans hw₂)
    · exact hwmod hw₂
  · intro h
    exact hw₂A (hfull _ hwl (hw₂.symm ▸ h))

theorem T3_pattern_zero_full {A : Finset ℕ} {l w₁ w₂ v m : ℕ} {U : Finset ℕ}
    (hm : 0 < m) (hlm : l = 3*m) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hwl : w₂ < l)
    (hdm : m ∣ w₂-w₁) (hv : v < l) (hhalf : (2*v)%l = w₂)
    (h0 : 0 ∈ A) (hA : A = T3_oddPattern l (w₂-w₁) m v U) : 0 ∈ U := by
  by_contra h
  let d := w₂-w₁
  have hlo : 0 < l := by omega
  have hr : l/m = 3 := by rw [hlm, mul_comm, Nat.mul_div_cancel_left _ hm]
  rw [hA,T3_oddPattern,hr,mem_insert] at h0
  rcases mem_union.mp (h0.resolve_left (by omega)) with hf | ht
  · obtain ⟨⟨u,j⟩,hu,he⟩ := mem_image.mp hf
    have hU := (mem_product.mp hu).1
    change u+j*m = 0 at he
    have hu0 : u = 0 := by omega
    exact h (hu0 ▸ hU)
  · obtain ⟨i,hi,he⟩ := mem_image.mp ht
    change (v+i*d)%l = 0 at he
    have hil : i < 2 := by simpa using mem_range.mp hi
    have hv0 : v≠0 := by
      intro h
      rw [h, mul_zero, Nat.zero_mod] at hhalf
      omega
    have hi1 : i = 1 := by
      have hi0 : i≠0 := by
        intro hi0
        rw [hi0, zero_mul, add_zero, Nat.mod_eq_of_lt hv] at he
        exact hv0 he
      omega
    rw [hi1,one_mul] at he
    have hvd : v+d = l := by
      have hdl : d < l := by dsimp [d]; omega
      by_cases hr' : v+d < l
      · rw [Nat.mod_eq_of_lt hr'] at he
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
        omega
    have hmv : m ∣ v := by
      have hml : m ∣ l := by rw [hlm]; exact dvd_mul_left _ _
      have := Nat.dvd_sub hml hdm
      rwa [show l-d = v by omega] at this
    obtain ⟨j,hj⟩ := hmv
    have hj' : j < 3 := by
      apply (Nat.lt_of_mul_lt_mul_left (a := m))
      rw [← hj, mul_comm m 3, ← hlm]
      exact hv
    have hvCases : v = m ∨ v = 2*m := by
      interval_cases j <;> simp_all [mul_two, two_mul] <;> omega
    have hsum : d = w₂ := by
      rcases hvCases with he' | he'
      · rw [he',Nat.mod_eq_of_lt (by omega)] at hhalf
        omega
      · rw [he',Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hhalf
        omega
    dsimp [d] at hsum
    omega

end OMA.FL

-- Source B3_T3Saturation

namespace OMA.FL
open Finset

/-- Exact count in the odd critical case forces at most one of a hole and its
translate by the diameter to occur among the restricted sums. -/
theorem T3_eq_no_double {A : Finset ℕ} {l : ℕ} (hcard : 3 ≤ A.card)
    (hl : l + 3 = 2 * A.card) (h0 : 0 ∈ A) (htop : l ∈ A)
    (hbound : ∀ a ∈ A, a ≤ l)
    (hW : ((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card ≤ 2)
    (hR : (R A).card = 3 * A.card - 7) :
    ((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card = 2 ∧ T3_no_double A l := by
  let D := range l \ A
  let L := D.filter (· ∈ R A)
  let U := D.filter (fun w ↦ w + l ∈ R A)
  let W := (range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)
  let B := A.erase 0
  let C := A.erase l
  let E := C.erase 0
  have hl0 : 0 < l := by omega
  have hC : range l ∩ A = C := by
    ext x
    simp only [mem_inter, mem_range, mem_erase, C]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨h.ne, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨lt_of_le_of_ne (hbound x hx) h, hx⟩
  have hDcard : D.card = l + 1 - A.card := by
    have h := card_sdiff_add_card_inter (s := range l) (t := A)
    change D.card + (range l ∩ A).card = (range l).card at h
    rw [hC, card_range, show C.card = A.card - 1 by exact card_erase_of_mem htop] at h
    omega
  have hW_eq : W = D \ (L ∪ U) := by
    ext w
    simp [W, D, L, U, mem_sdiff, mem_filter, mem_range, not_or]
    tauto
  have hDU := card_sdiff_add_card_eq_card
    (show L ∪ U ⊆ D from union_subset (filter_subset ..) (filter_subset ..))
  rw [← hW_eq, hDcard] at hDU
  have hLU := card_union_add_card_inter L U
  let S := B ∪ L
  let T := (E ∪ U).image (· + l)
  have hSB : Disjoint B L := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase hx)
  have hTE : Disjoint E U := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase (mem_of_mem_erase hx))
  have hS : S ⊆ R A := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hn, hx⟩ := mem_erase.mp h
      exact mem_R.mpr ⟨0, h0, x, hx, hn.symm, by simp⟩
    · exact (mem_filter.mp h).2
  have hT : T ⊆ R A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hy with h | h
    · obtain ⟨_, hy⟩ := mem_erase.mp h
      obtain ⟨hn, hy⟩ := mem_erase.mp hy
      exact mem_R.mpr ⟨y, hy, l, htop, hn, rfl⟩
    · exact (mem_filter.mp h).2
  have hST : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyt, hxy⟩ := mem_image.mp hy
    have hy0 : y ≠ 0 := by
      intro hyz
      subst y
      rcases mem_union.mp hyt with he | hu
      · exact (mem_erase.mp he).1 rfl
      · exact (mem_sdiff.mp (mem_filter.mp hu).1).2 h0
    have hxl : x ≤ l := by
      rcases mem_union.mp hx with hx | hx
      · exact hbound _ (mem_of_mem_erase hx)
      · exact (mem_range.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).le
    omega
  have hBcard : B.card = A.card - 1 := card_erase_of_mem h0
  have hEcard : E.card = A.card - 2 := by
    dsimp [E, C]
    have hh : 0 ∈ A.erase l := mem_erase.mpr ⟨hl0.ne, h0⟩
    rw [card_erase_of_mem hh, card_erase_of_mem htop]
    omega
  have hScard : S.card = A.card - 1 + L.card := by
    rw [show S = B ∪ L from rfl, card_union_of_disjoint hSB, hBcard]
  have hTcard : T.card = A.card - 2 + U.card := by
    rw [show T = (E ∪ U).image (· + l) from rfl,
      card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h),
      card_union_of_disjoint hTE, hEcard]
  have htotal := card_le_card (union_subset hS hT)
  rw [card_union_of_disjoint hST, hScard, hTcard, hR] at htotal
  change W.card ≤ 2 at hW
  have hempty : (L ∩ U).card = 0 := by omega
  refine ⟨show W.card = 2 by omega, ?_⟩
  intro w hwl hwa hw hwu
  have hwd : w ∈ D := mem_sdiff.mpr ⟨mem_range.mpr hwl, hwa⟩
  have hmem : w ∈ L ∩ U := mem_inter.mpr ⟨mem_filter.mpr ⟨hwd, hw⟩, mem_filter.mpr ⟨hwd, hwu⟩⟩
  have := card_pos.mpr ⟨w, hmem⟩
  omega

end OMA.FL

-- Source B3_T3Wrap

namespace OMA.FL

/-- If the upper sums of a wrapped progression have unique integer lifts, all
its positive-index steps have the same sign. -/
theorem T3_wrap_no_change {l d a : ℕ} (hd : 0 < d) (hdl : d < l) (ha : 6 ≤ a)
    (hpair : ∀ (i j u v : ℕ), i ≤ a → j ≤ a → u ≤ a → v ≤ a →
      i ≠ j → u ≠ v → a < i + j → i + j = u + v →
        i * d % l + j * d % l = u * d % l + v * d % l) :
    (∀ i, 1 ≤ i → i ≤ a → i * d % l = i * d) ∨
      (∀ i, 1 ≤ i → i ≤ a → i * d % l + i * (l - d) = l) := by
  let r (i : ℕ) := i * d % l
  have hcompare (j : ℕ) (hj : 1 ≤ j) (hja : j + 3 ≤ a) :
      r a + r j = r (a - 1) + r (j + 1) :=
    hpair a j (a - 1) (j + 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hlast : r (a - 1) + r 2 = r (a - 2) + r 3 :=
    hpair (a - 1) 2 (a - 2) 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hstep (j : ℕ) (hj : 1 ≤ j) (hja : j < a) :
      r (j + 1) + r (a - 1) = r j + r a := by
    by_cases h : j + 3 ≤ a
    · have := hcompare j hj h
      omega
    by_cases h' : j = a - 1
    · subst j
      rw [show a - 1 + 1 = a by omega, add_comm]
    · have hj' : j = a - 2 := by omega
      subst j
      rw [show a - 2 + 1 = a - 1 by omega]
      have h₂ := hcompare 2 (by decide) (by omega)
      change r a + r 2 = r (a - 1) + r 3 at h₂
      omega
  have hr1 : r 1 = d := by simp [r, Nat.mod_eq_of_lt hdl]
  have hmod : r a = r (a - 1) + d ∨ r a + l = r (a - 1) + d := by
    have hlt : r (a - 1) < l := Nat.mod_lt _ (by omega)
    have heq : r a = (r (a - 1) + d) % l := by
      dsimp [r]
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.add_mul, one_mul,
        Nat.add_mod, Nat.mod_eq_of_lt hdl]
    rw [heq]
    by_cases h : r (a - 1) + d < l
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hmod with h | h
  · left
    intro i hi hia
    change r i = i * d
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · simpa [hj] using hr1
      · have hs := hstep j (by omega) (by omega)
        have he := ih (by omega) (by omega)
        rw [Nat.succ_mul]
        omega
  · right
    intro i hi hia
    change r i + i * (l - d) = l
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · rw [hj, zero_add, one_mul, hr1]
        omega
      · have hs := hstep j (by omega) (by omega)
        have he := ih (by omega) (by omega)
        rw [Nat.succ_mul]
        omega

end OMA.FL

-- Source B3_T3ModEnds

namespace OMA.FL
open Finset

def T3_modEnds (l d a b : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i ↦ i * d % l) ∪
  (range (b + 1)).image (fun i ↦ l - i * d % l)

private theorem mem_modEnds {l d a b x : ℕ} :
    x ∈ T3_modEnds l d a b ↔
      (∃ i ≤ a, i * d % l = x) ∨ (∃ i ≤ b, l - i * d % l = x) := by
  simp only [T3_modEnds, mem_union, mem_image, mem_range, Nat.lt_succ_iff]

private theorem mod_compl {l d i : ℕ} (hl : 0 < l) (hd : d ≤ l)
    (hr : i * d % l ≠ 0) : i * (l - d) % l = l - i * d % l := by
  have he : i * (l - d) + i * d = i * l := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  have hs : (i * (l - d) % l + i * d % l) % l = 0 := by
    rw [← Nat.add_mod, he, Nat.mul_mod_left]
  have ha := Nat.mod_lt (i * (l - d)) hl
  have hb := Nat.mod_lt (i * d) hl
  by_cases h : i * (l - d) % l + i * d % l < l
  · rw [Nat.mod_eq_of_lt h] at hs
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
    omega

theorem T3_modEnds_swap {l d a b : ℕ} (_hd : 0 < d) (hdl : d < l)
    (ha : a < l) (hb : b < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l)) :
    T3_modEnds l d a b = T3_modEnds l (l - d) b a := by
  have hlo : 0 < l := by omega
  have hn (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) : i * d % l ≠ 0 := by
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hs (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) :
      i * (l - d) % l = l - i * d % l := mod_compl hlo hdl.le (hn i hi hi0)
  ext x
  simp only [mem_modEnds]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · by_cases h0 : i = 0
      · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inr ⟨i, hi, by rw [hs i (by omega) h0]; have := Nat.mod_lt (i * d) hlo; omega⟩
    · by_cases h0 : i = 0
      · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inl ⟨i, hi, hs i (by omega) h0⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · by_cases h0 : i = 0
      · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inr ⟨i, hi, (hs i (by omega) h0).symm⟩
    · by_cases h0 : i = 0
      · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inl ⟨i, hi, by rw [hs i (by omega) h0]; have := Nat.mod_lt (i * d) hlo; omega⟩

private theorem eq_of_same_residue {l u v : ℕ} (hl : 0 < l) (hu : u < 2 * l) (hv : v < 2 * l)
    (hr : u % l = v % l) : u = v ∨
      (u = u % l ∧ v = u % l + l) ∨ (v = u % l ∧ u = u % l + l) := by
  have split (x : ℕ) (hx : x < 2 * l) : x = x % l ∨ x = x % l + l := by
    by_cases xh : x < l
    · exact Or.inl (Nat.mod_eq_of_lt xh).symm
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have h1 := split u hu
  have h2 := split v hv
  omega

private theorem T3_modEnds_ordered {l d a b : ℕ} (hl : l = 2 * (a + b) + 1)
    (ha : 6 ≤ a) (hab : b ≤ a) (hd : 0 < d) (hdl : d < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l))
    (hn : T3_no_double (T3_modEnds l d a b) l) :
    ∃ e s t : ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
      T3_modEnds l d a b = T3_ends l e s t := by
  have hlo : 0 < l := by omega
  have hnonzero (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) : i * d % l ≠ 0 := by
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hpair (i j u v : ℕ) (hi : i ≤ a) (hj : j ≤ a) (hu : u ≤ a) (hv : v ≤ a)
      (hij : i ≠ j) (huv : u ≠ v) (hs : a < i+j) (he : i+j = u+v) :
      i*d%l + j*d%l = u*d%l + v*d%l := by
    let w := (i+j)*d%l
    have hwlt : w < l := Nat.mod_lt _ hlo
    have hw : w ∉ T3_modEnds l d a b := by
      intro hw
      rcases mem_modEnds.mp hw with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
      · have hh : t = i+j := hinj (by exact show t < l by omega)
          (by exact show i+j < l by omega) ht'
        omega
      · by_cases h0 : t = 0
        · simp [h0] at ht'
          omega
        · have htt : (l - t) * d % l = l - t*d%l := by
            have hm : (l - t) * d + t*d = l*d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hmod : ((l - t)*d%l + t*d%l)%l = 0 := by
              rw [← Nat.add_mod, hm, Nat.mul_mod_right]
            have hlt := Nat.mod_lt ((l - t)*d) hlo
            have hlt' := Nat.mod_lt (t*d) hlo
            have ht0 := hnonzero t (by omega) h0
            by_cases hh : (l - t)*d%l + t*d%l < l
            · rw [Nat.mod_eq_of_lt hh] at hmod
              omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
              omega
          have hh : l - t = i+j := hinj (by exact show l - t < l by omega)
            (by exact show i+j < l by omega) (htt.trans ht')
          omega
    have hmem (p : ℕ) (hp : p ≤ a) :
        p*d%l ∈ T3_modEnds l d a b := mem_modEnds.mpr (Or.inl ⟨p, hp, rfl⟩)
    have hne (p q : ℕ) (hp : p ≤ a) (hq : q ≤ a) (hpq : p ≠ q) : p*d%l ≠ q*d%l :=
      fun hh ↦ hpq (hinj (by exact show p < l by omega) (by exact show q < l by omega) hh)
    have h₁ : i*d%l + j*d%l ∈ R (T3_modEnds l d a b) :=
      mem_R.mpr ⟨_, hmem i hi, _, hmem j hj, hne i j hi hj hij, rfl⟩
    have h₂ : u*d%l + v*d%l ∈ R (T3_modEnds l d a b) :=
      mem_R.mpr ⟨_, hmem u hu, _, hmem v hv, hne u v hu hv huv, rfl⟩
    have hmod₁ : (i*d%l + j*d%l)%l = w := by rw [← Nat.add_mod, ← Nat.add_mul]
    have hmod₂ : (u*d%l + v*d%l)%l = w := by rw [← Nat.add_mod, ← Nat.add_mul, ← he]
    by_contra hneq
    have hs₁ : i*d%l + j*d%l < 2*l := by
      have := Nat.mod_lt (i*d) hlo
      have := Nat.mod_lt (j*d) hlo
      omega
    have hs₂ : u*d%l + v*d%l < 2*l := by
      have := Nat.mod_lt (u*d) hlo
      have := Nat.mod_lt (v*d) hlo
      omega
    have hrepr := eq_of_same_residue hlo hs₁ hs₂ (hmod₁.trans hmod₂.symm)
    rw [hmod₁] at hrepr
    rcases hrepr with e | ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · exact hneq e
    · exact hn w hwlt hw (e₁ ▸ h₁) (e₂ ▸ h₂)
    · exact hn w hwlt hw (e₁ ▸ h₂) (e₂ ▸ h₁)
  rcases T3_wrap_no_change hd hdl ha hpair with h | h
  · have hda : a*d < l := by
      rw [← h a (by omega) le_rfl]
      exact Nat.mod_lt _ hlo
    have hdb : b*d < l := (Nat.mul_le_mul_right _ hab).trans_lt hda
    have hd4 : d ≤ 4 := by
      by_contra! hd'
      have hh : a*5 ≤ a*d := Nat.mul_le_mul_left _ hd'
      omega
    refine ⟨d, a, b, hd, hd4, rfl, hda, hdb, ?_⟩
    have hh (i : ℕ) (hi : i ≤ a) : i*d%l = i*d :=
      Nat.mod_eq_of_lt ((Nat.mul_le_mul_right _ hi).trans_lt hda)
    ext x
    simp only [mem_modEnds, T3_mem_ends]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact Or.inl ⟨i, hi, (he.symm.trans (hh i hi))⟩
      · exact Or.inr ⟨i, hi, by rw [← hh i (hi.trans hab)]; exact he.symm⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact Or.inl ⟨i, hi, (hh i hi).trans he.symm⟩
      · exact Or.inr ⟨i, hi, by rw [hh i (hi.trans hab), he]⟩
  · let e := l-d
    have he : 0 < e := by dsimp [e]; omega
    have hea : a*e < l := by
      have hh := h a (by omega) le_rfl
      have hn0 := hnonzero a (by omega) (by omega)
      change a*d%l + a*e = l at hh
      omega
    have heb : b*e < l := (Nat.mul_le_mul_right _ hab).trans_lt hea
    have he4 : e ≤ 4 := by
      by_contra! he'
      have hh : a*5 ≤ a*e := Nat.mul_le_mul_left _ he'
      omega
    refine ⟨e, b, a, he, he4, by omega, heb, hea, ?_⟩
    have hh (i : ℕ) (hi : i ≤ a) (hi0 : i ≠ 0) : i*d%l = l-i*e := by
      have h' := h i (by omega) hi
      change i*d%l + i*e = l at h'
      omega
    ext x
    simp only [mem_modEnds, T3_mem_ends]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · by_cases h0 : i = 0
        · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · exact Or.inr ⟨i, hi, (he.symm.trans (hh i hi h0))⟩
      · by_cases h0 : i = 0
        · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · rw [hh i (hi.trans hab) h0] at he
          exact Or.inl ⟨i, hi, by have := (Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea; omega⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · by_cases h0 : i = 0
        · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · refine Or.inr ⟨i, hi, ?_⟩
          rw [hh i (hi.trans hab) h0]
          have := (Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea
          omega
      · by_cases h0 : i = 0
        · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · exact Or.inl ⟨i, hi, (hh i hi h0).trans he.symm⟩


theorem T3_modEnds_large {l d a b : ℕ} (hl : l = 2 * (a + b) + 1)
    (hab : 11 ≤ a + b) (hd : 0 < d) (hdl : d < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l))
    (hn : T3_no_double (T3_modEnds l d a b) l) :
    ∃ e s t : ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
      T3_modEnds l d a b = T3_ends l e s t := by
  by_cases h : b ≤ a
  · exact T3_modEnds_ordered hl (by omega) h hd hdl hinj hn
  have hswap := T3_modEnds_swap hd hdl (by omega) (by omega) hinj (a := a) (b := b)
  rw [hswap] at hn ⊢
  have hlo : 0 < l := by omega
  have hc (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) :
      i * (l - d) % l = l - i * d % l := by
    apply mod_compl hlo hdl.le
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hnew : Set.InjOn (fun i : ℕ ↦ i * (l - d) % l) (Set.Iio l) := by
    intro i hi j hj heq
    change i < l at hi
    change j < l at hj
    change i * (l - d) % l = j * (l - d) % l at heq
    by_cases hi0 : i = 0
    · by_contra hne
      have hj0 : j ≠ 0 := by omega
      rw [hi0, zero_mul, Nat.zero_mod, hc j hj hj0] at heq
      have := Nat.mod_lt (j * d) hlo
      omega
    by_cases hj0 : j = 0
    · rw [hj0, zero_mul, Nat.zero_mod, hc i hi hi0] at heq
      have := Nat.mod_lt (i * d) hlo
      omega
    · rw [hc i hi hi0, hc j hj hj0] at heq
      have h₁ := Nat.mod_lt (i * d) hlo
      have h₂ := Nat.mod_lt (j * d) hlo
      apply hinj hi hj
      change i * d % l = j * d % l
      omega
  have h' := T3_modEnds_ordered (show l = 2 * (b + a) + 1 by omega) (by omega)
    (show a ≤ b by omega) (show 0 < l - d by omega) (show l - d < l by omega) hnew hn
  simpa only [Nat.add_comm b a] using h'

end OMA.FL

-- Source B3_T3Orbit

namespace OMA.FL
open Finset

theorem T3_mul_mod_inj {l d : ℕ} (hl : 0 < l) (hc : d.Coprime l) :
    Set.InjOn (fun i : ℕ ↦ i*d%l) (Set.Iio l) := by
  intro x hx y hy h
  change x*d ≡ y*d [MOD l] at h
  have h' := h.cancel_right_div_gcd hl
  rw [Nat.gcd_comm, show d.gcd l = 1 from hc, Nat.div_one] at h'
  change x % l = y % l at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

private theorem mod_add_sub_index {l v d i t : ℕ} (hi : t ≤ i)
    (hz : (v + t*d)%l = 0) : (v+i*d)%l = (i-t)*d%l := by
  calc
    _ = (v+t*d+(i-t)*d)%l := by
      rw [add_assoc, ← Nat.add_mul, show t + (i - t) = i by omega]
    _ = _ := by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod]

private theorem mod_sub_add_index {l v d i t : ℕ} (hl : 0 < l) (hi : i < t)
    (hz : (v + t*d)%l = 0) (hne : (t-i)*d%l ≠ 0) :
    (v+i*d)%l = l - (t-i)*d%l := by
  have he : v+i*d+(t-i)*d = v+t*d := by
    rw [add_assoc, ← Nat.add_mul, show i + (t - i) = t by omega]
  have hm : ((v+i*d)%l + (t-i)*d%l)%l = 0 := by rwa [← Nat.add_mod, he]
  have h₁ := Nat.mod_lt (v+i*d) hl
  have h₂ := Nat.mod_lt ((t-i)*d) hl
  by_cases h : (v+i*d)%l + (t-i)*d%l < l
  · rw [Nat.mod_eq_of_lt h] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem T3_rebase_rotation {A : Finset ℕ} {l q d v : ℕ} (hl : l+3=2*q) (hq : 3 ≤ q)
    (h₀ : 0 ∈ A) (hinj : Set.InjOn (fun i : ℕ ↦ i*d%l) (Set.Iio l))
    (hA : A = T3_oddPattern l d 1 v ∅) :
    ∃ a b, a+b=q-2 ∧ A = T3_modEnds l d a b := by
  have hlo : 0 < l := by omega
  have hrot : A = insert l ((range (q-1)).image (fun i ↦ (v+i*d)%l)) := by
    rw [hA]
    simp [T3_oddPattern, show (l+1)/2 = q-1 by omega]
  have hz : 0 ∈ (range (q-1)).image (fun i ↦ (v+i*d)%l) := by
    rw [hrot,mem_insert] at h₀
    exact h₀.resolve_left (by omega)
  obtain ⟨b,hb,hbz⟩ := mem_image.mp hz
  have hbr : b < q-1 := mem_range.mp hb
  let a := q-2-b
  have hsum : a+b=q-2 := by dsimp [a]; omega
  have hnonzero (z : ℕ) (hz : 0 < z) (hzl : z < l) : z*d%l ≠ 0 := by
    intro h
    have he : z=0 := hinj hzl hlo (by simpa using h)
    omega
  refine ⟨a,b,hsum,?_⟩
  rw [hrot]
  ext x
  simp only [mem_insert, mem_image, mem_range, T3_modEnds, mem_union]
  constructor
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact Or.inr ⟨0,by omega,by simp⟩
    · by_cases hib : b ≤ i
      · exact Or.inl ⟨i-b,by omega,(mod_add_sub_index hib hbz).symm⟩
      · have hj0 := hnonzero (b-i) (by omega) (by omega)
        exact Or.inr ⟨b-i,by omega,(mod_sub_add_index hlo (by omega) hbz hj0).symm⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact Or.inr ⟨b+i,by omega,by simpa using mod_add_sub_index (show b ≤ b+i by omega) hbz⟩
    · by_cases hi0 : i=0
      · exact Or.inl (by simp [hi0])
      · have hj0 := hnonzero i (by omega) (by omega)
        have he := mod_sub_add_index hlo (show b-i < b by omega) hbz
          (by rwa [show b-(b-i)=i by omega])
        rw [show b-(b-i)=i by omega] at he
        exact Or.inr ⟨b-i,by omega,he⟩

end OMA.FL

-- Source B3_T3Extend

namespace OMA.FL
open Finset

theorem T3_append_three_of {A : Finset ℕ} {l n z : ℕ} (hₗ : l ∈ A) (hₗ₁ : l - 1 ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hn : l < n) (hz : z ∈ A) (hz' : z < l - 1)
    (hnew : n + z ∉ R A) :
    (R A).card + 3 ≤ (R (insert n A)).card := by
  let E : Finset ℕ := {n + l, n + (l - 1), n + z}
  have hcard : E.card = 3 := by
    dsimp [E]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  have hdisj : Disjoint (R A) E := by
    rw [disjoint_left]
    intro s hs hE
    obtain ⟨x, hx, y, hy, hne, he⟩ := mem_R.mp hs
    have hxb := hA x hx
    have hyb := hA y hy
    simp only [E, mem_insert, mem_singleton] at hE
    rcases hE with h | h | h
    · omega
    · omega
    · exact hnew (h ▸ hs)
  have hsubset : R A ∪ E ⊆ R (insert n A) := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · exact R_mono (subset_insert _ _) h
    simp only [E, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact mem_R.mpr ⟨n, mem_insert_self .., l, mem_insert_of_mem hₗ, by omega, rfl⟩
    · exact mem_R.mpr ⟨n, mem_insert_self .., l - 1, mem_insert_of_mem hₗ₁, by omega, rfl⟩
    · exact mem_R.mpr ⟨n, mem_insert_self .., z, mem_insert_of_mem hz, by omega, rfl⟩
  have h := card_le_card hsubset
  simpa [card_union_of_disjoint hdisj, hcard] using h

theorem T3_append_three_near {A : Finset ℕ} {l n : ℕ} (hₗ : l ∈ A) (hₗ₁ : l - 1 ∈ A)
    (hₗ₃ : l - 3 ∈ A) (hA : ∀ a ∈ A, a ≤ l) (hl : 3 ≤ l) (hn : l + 3 ≤ n) :
    (R A).card + 3 ≤ (R (insert n A)).card := by
  apply T3_append_three_of hₗ hₗ₁ hA (by omega) hₗ₃ (by omega)
  intro h
  obtain ⟨x, hx, y, hy, hne, he⟩ := mem_R.mp h
  have hxb := hA x hx
  have hyb := hA y hy
  omega

theorem T3_ends_r1 {l e a b n : ℕ} (hl : l = 2 * (a + b) + 1) (hlab : 11 ≤ a + b)
    (he : 1 ≤ e) (he4 : e ≤ 4) (ha : a * e < l) (hb : b * e < l)
    (h1 : l - 1 ∈ T3_ends l e a b) (hn : l + 3 ≤ n) :
    (R (T3_ends l e a b)).card + 3 ≤ (R (insert n (T3_ends l e a b))).card := by
  have htop : l ∈ T3_ends l e a b := T3_mem_ends.mpr (Or.inr ⟨0, by omega, by simp⟩)
  have hbound : ∀ x ∈ T3_ends l e a b, x ≤ l := by
    intro x hx
    rcases T3_mem_ends.mp hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ((Nat.mul_le_mul_right e hi).trans ha.le)
    · exact Nat.sub_le ..
  have near (h : l - 3 ∈ T3_ends l e a b) :=
    T3_append_three_near htop h1 h hbound (by omega) hn
  interval_cases e
  · by_cases hb3 : 3 ≤ b
    · exact near (T3_mem_ends.mpr (Or.inr ⟨3, hb3, by simp⟩))
    have hb1 : 1 ≤ b := by
      rcases T3_mem_ends.mp h1 with ⟨j, hj, h⟩ | ⟨j, hj, h⟩ <;>
        simp only [mul_one] at * <;> omega
    have hlim : ∀ z ∈ R (T3_ends l 1 a b), z ≤ l + a ∨ 2 * (l - b) + 1 ≤ z := by
      intro z hz
      obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp hz
      rcases T3_mem_ends.mp hx with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;>
        rcases T3_mem_ends.mp hy with ⟨j, hj, e'⟩ | ⟨j, hj, e'⟩ <;>
          simp only [mul_one] at * <;> omega
    have fresh (z : ℕ) (hz : z ≤ a) (hfresh : n + z ∉ R (T3_ends l 1 a b)) :=
      T3_append_three_of htop h1 hbound (by omega)
        (T3_mem_ends.mpr (Or.inl ⟨z, hz, by simp⟩)) (by omega) hfresh
    by_cases hna : n ≤ l + a + 1
    · refine fresh (l + a + 1 - n) (by omega) ?_
      intro h
      have := hlim _ h
      omega
    · by_cases h0 : n ∈ R (T3_ends l 1 a b)
      · refine fresh a le_rfl ?_
        intro hh
        have h₀ := hlim _ h0
        have h₁ := hlim _ hh
        obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp hh
        have hx' := hbound _ hx
        have hy' := hbound _ hy
        omega
      · exact fresh 0 (by omega) (by simpa)
  · rcases T3_mem_ends.mp h1 with ⟨i, hi, ei⟩ | ⟨i, hi, ei⟩
    · exact near (T3_mem_ends.mpr (Or.inl ⟨i - 1, by omega, by omega⟩))
    · omega
  · have hb1 : 1 ≤ b := by omega
    exact near (T3_mem_ends.mpr (Or.inr ⟨1, hb1, by simp⟩))
  · have hab : a = b := by omega
    have hl4 : l = 4 * a + 1 := by omega
    have hclass : ∀ x ∈ T3_ends l 4 a b, x % 4 = 0 ∨ x % 4 = 1 := by
      intro x hx
      rcases T3_mem_ends.mp hx with ⟨i, hi, ei⟩ | ⟨i, hi, ei⟩ <;> omega
    have fresh (z : ℕ) (hz : z ∈ T3_ends l 4 a b) (hz' : z < l - 1)
        (hfresh : n + z ∉ R (T3_ends l 4 a b)) :=
      T3_append_three_of htop h1 hbound (by omega) hz hz' hfresh
    have hz0 : 0 ∈ T3_ends l 4 a b := T3_mem_ends.mpr (Or.inl ⟨0, by omega, by simp⟩)
    have hz1 : 1 ∈ T3_ends l 4 a b :=
      T3_mem_ends.mpr (Or.inr ⟨b, le_rfl, by omega⟩)
    have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hn4 with hn0 | hn1 | hn2 | hn3
    · refine fresh (l - 5) (T3_mem_ends.mpr (Or.inl ⟨a - 1, by omega, by omega⟩))
        (by omega) ?_
      intro h
      obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp h
      have hx' := hbound _ hx
      have hy' := hbound _ hy
      have hxc := hclass _ hx
      have hyc := hclass _ hy
      omega
    · refine fresh (l - 4) (T3_mem_ends.mpr (Or.inr ⟨1, by omega, by simp⟩))
        (by omega) ?_
      intro h
      obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp h
      have hx' := hbound _ hx
      have hy' := hbound _ hy
      have hxc := hclass _ hx
      have hyc := hclass _ hy
      omega
    · refine fresh 1 hz1 (by omega) ?_
      intro h
      obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp h
      have hxc := hclass _ hx
      have hyc := hclass _ hy
      omega
    · refine fresh 0 hz0 (by omega) ?_
      intro h
      obtain ⟨x, hx, y, hy, hne, heq⟩ := mem_R.mp h
      have hxc := hclass _ hx
      have hyc := hclass _ hy
      omega

end OMA.FL

-- Source B3_T3Common

namespace OMA.FL

open Finset

theorem T3_append_fresh_card {A : Finset ℕ} {l n : ℕ} (hAn : ∀ x ∈ A, x ≤ l)
    (hn : 2 * l ≤ n) (hl : 0 < l) :
    (R A).card + A.card ≤ (R (insert n A)).card := by
  let E := A.image (n + ·)
  have hcard : E.card = A.card := Finset.card_image_of_injective A (fun x y h ↦
    Nat.add_left_cancel h)
  have hdisj : Disjoint (R A) E := by
    rw [Finset.disjoint_left]
    intro z hz hzE
    obtain ⟨x, hx, y, hy, hxy, hs⟩ := mem_R.mp hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hzE
    have hxl := hAn x hx
    have hyl := hAn y hy
    omega
  have hsub : R A ∪ E ⊆ R (insert n A) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact R_mono (Finset.subset_insert _ _) h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact mem_R.mpr ⟨n, Finset.mem_insert_self .., x, Finset.mem_insert_of_mem hx,
        by have := hAn x hx; omega, rfl⟩
  have h := Finset.card_le_card hsub
  simpa [Finset.card_union_of_disjoint hdisj, hcard] using h

/-- Append n to a prefix with top entries l−1,l. The two largest new sums exceed every old sum. -/
theorem T3_append_at_least_two {A : Finset ℕ} {l n : ℕ} (hl : 0 < l)
    (hlA : l ∈ A) (hl1A : l - 1 ∈ A) (hAn : ∀ x ∈ A, x ≤ l) (hn : l < n) :
    (R A).card + 2 ≤ (R (insert n A)).card := by
  let E : Finset ℕ := {n + l, n + (l - 1)}
  have hcard : E.card = 2 := by
    have h : n + l ≠ n + (l - 1) := by omega
    change (insert (n + l) ({n + (l - 1)} : Finset ℕ)).card = 2
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using h), card_singleton]
  have hd : Disjoint (R A) E := by
    rw [Finset.disjoint_left]
    intro z hz hzE
    obtain ⟨x, hx, y, hy, hxy, hs⟩ := mem_R.mp hz
    have hxl := hAn x hx
    have hyl := hAn y hy
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hzE
    omega
  have hsub : R A ∪ E ⊆ R (insert n A) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact R_mono (Finset.subset_insert _ _) h
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_R.mpr ⟨n, Finset.mem_insert_self .., l,
          Finset.mem_insert_of_mem hlA, by omega, rfl⟩
      · exact mem_R.mpr ⟨n, Finset.mem_insert_self .., l - 1,
          Finset.mem_insert_of_mem hl1A, by omega, rfl⟩
  have h := Finset.card_le_card hsub
  simpa [Finset.card_union_of_disjoint hd, hcard] using h

end OMA.FL

-- Source B3_T3Engine

namespace OMA.FL
open Finset

private def T3_conclusions (A : Finset ℕ) (l : ℕ) : Prop :=
  (l - 1 ∈ A → ∀ n, l + 3 ≤ n → 3 * A.card - 4 ≤ (R (insert n A)).card) ∧
  (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → l - 5 ∈ A ∧ l - 4 ∉ A)

private theorem T3_modular_half {l w v : ℕ} (hl : Odd l) (hv : v < l)
    (h : (2*v)%l = w) : v = if w%2 = 0 then w/2 else (w+l)/2 := by
  obtain ⟨t,ht⟩ := hl
  by_cases hc : 2*v < l
  · rw [Nat.mod_eq_of_lt hc] at h
    simp only [if_pos (show w%2 = 0 by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    simp only [if_neg (show w%2≠0 by omega)]
    omega

private theorem T3_eq_small_pattern (hFinite : ∀ q ∈ Finset.Icc 7 12, T3_finiteCheck q) {A : Finset ℕ} {l w₁ w₂ v : ℕ} {U : Finset ℕ}
    (hq7 : 7 ≤ A.card) (hq12 : A.card ≤ 12) (hl : l + 3 = 2*A.card)
    (h₀ : 0 ∈ A) (htop : l ∈ A) (hbound : ∀ x ∈ A, x ≤ l)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hw₂ : w₂ < l)
    (hv : v < l) (hhalf : (2*v)%l = w₂)
    (hU : U ⊆ range (Nat.gcd (w₂-w₁) l))
    (hcU : U.card = (Nat.gcd (w₂-w₁) l-1)/2)
    (hnU : v%Nat.gcd (w₂-w₁) l ∉ U)
    (hA : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U)
    (hR : (R A).card = 3*A.card-7) :
    T3_conclusions A l := by
  have hfinite := hFinite A.card (Finset.mem_Icc.mpr ⟨hq7, hq12⟩)
  have hOdd : Odd l := ⟨A.card - 2, by omega⟩
  have hcanon := T3_modular_half hOdd hv hhalf
  unfold T3_finiteCheck at hfinite
  dsimp only at hfinite
  rw [show 2 * A.card - 3 = l by omega] at hfinite
  have htab := hfinite w₁ (mem_Ico.mpr ⟨hw₁,by omega⟩) w₂ (mem_Ico.mpr ⟨hw,hw₂⟩)
  rw [← hcanon] at htab
  have hUm : U ⊆ (range (Nat.gcd (w₂-w₁) l)).erase (v%Nat.gcd (w₂-w₁) l) := by
    intro u hu
    exact mem_erase.mpr ⟨fun h ↦ hnU (h ▸ hu), hU hu⟩
  have htab := htab U (mem_powersetCard.mpr ⟨hUm,hcU⟩)
  rw [← hA] at htab
  obtain ⟨h1,h2⟩ := htab rfl h₀
  refine ⟨?_, fun h3 h2' h1' ↦ h2 h3 h2' h1' hR⟩
  intro hp n hn
  by_cases hnear : l-3 ∈ A
  · have h := T3_append_three_near htop hp hnear hbound (by omega) hn
    omega
  by_cases hfar : 2*l ≤ n
  · have h := T3_append_fresh_card hbound hfar (by omega)
    omega
  exact h1 hp hnear hR n (mem_Ico.mpr ⟨hn,by omega⟩)

private theorem T3_eq_large_pattern {A : Finset ℕ} {l w₁ w₂ v : ℕ} {U : Finset ℕ}
    (hq : 13 ≤ A.card) (hl : l + 3 = 2*A.card)
    (h₀ : 0 ∈ A) (htop : l ∈ A) (hbound : ∀ x ∈ A, x ≤ l)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hw₂ : w₂ < l) (hW : gapSet A l = {w₁,w₂})
    (hv : v < l) (hhalf : (2*v)%l = w₂)
    (hU : U ⊆ range (Nat.gcd (w₂-w₁) l))
    (hcU : U.card = (Nat.gcd (w₂-w₁) l-1)/2)
    (hnU : v%Nat.gcd (w₂-w₁) l ∉ U)
    (hA : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U)
    (hR : (R A).card = 3*A.card-7) (hdbl : T3_no_double A l) :
    T3_conclusions A l := by
  let d := w₂-w₁
  let m := Nat.gcd d l
  have hdp : 0 < d := by dsimp [d]; omega
  have hdl : d < l := by dsimp [d]; omega
  have hlp : 0 < l := by omega
  have hm : 0 < m := Nat.gcd_pos_of_pos_right _ hlp
  have hmd : m ∣ d := Nat.gcd_dvd_left ..
  have hml : m ∣ l := Nat.gcd_dvd_right ..
  have hmlt : m < l := (Nat.le_of_dvd hdp hmd).trans_lt hdl
  have hfac : l/m*m = l := Nat.div_mul_cancel hml
  have hlodd : Odd l := ⟨A.card-2, by omega⟩
  obtain ⟨hratioOdd,hmOdd⟩ := Nat.odd_mul.mp (hfac.symm ▸ hlodd)
  have hratio : 3 ≤ l/m := by
    have h2 : 2 ≤ l/m := by
      by_contra! hh
      have hle := Nat.mul_le_mul_right m (show l/m ≤ 1 by omega)
      rw [hfac,one_mul] at hle
      omega
    obtain ⟨x,hx⟩ := hratioOdd
    omega
  have hlm : 3*m ≤ l := (Nat.mul_le_mul_right m hratio).trans_eq hfac
  obtain ⟨H,h2U⟩ := T3_fiber_pattern hw hw₂ hW hv hhalf hm hml hmd hlm hU hnU hbound hA hdbl
  have hmc : m < 5 := by
    by_contra! hh
    have hl5 := H.ratio_lt_five hh hcU
    have hratio5 : l/m < 5 := (Nat.div_lt_iff_lt_mul hm).mpr hl5
    have hr3 : l/m = 3 := by obtain ⟨x,hx⟩ := hratioOdd; omega
    have hlf : l = 3*m := by rw [hr3] at hfac; exact hfac.symm
    have h0U := T3_pattern_zero_full hm hlf hw₁ hw hw₂ hmd hv hhalf h₀ hA
    have htpos : 0 < v%m := by
      by_contra! ht'
      exact hnU (show v%m = 0 by omega ▸ h0U)
    have hhU := H.card_full_le_two hmOdd h0U htpos h2U hcU
    change U.card = (m-1)/2 at hcU
    obtain ⟨x,hx⟩ := hmOdd
    omega
  have hmCases : m = 1 ∨ m = 3 := by obtain ⟨x,hx⟩ := hmOdd; omega
  rcases hmCases with hm1 | hm3
  · have hA' : A = T3_oddPattern l d 1 v ∅ := by
      change U.card = (m-1)/2 at hcU
      rw [hm1] at hcU
      have he : U=∅ := card_eq_zero.mp (by simpa using hcU)
      change A = T3_oddPattern l d m v U at hA
      rw [hA,hm1,he]
    have hinj := T3_mul_mod_inj hlp (show Nat.Coprime d l from hm1)
    obtain ⟨a,b,hab,hmod⟩ := T3_rebase_rotation hl (by omega) h₀ hinj hA'
    have heq : l = 2*(a+b)+1 := by omega
    rw [hmod] at hdbl
    obtain ⟨e,s,t,he,he4,hst,hs,ht,hshape⟩ :=
      T3_modEnds_large heq (by omega) hdp hdl hinj hdbl
    have hA'' := hmod.trans hshape
    have hstl : l = 2*(s+t)+1 := by omega
    refine ⟨?_, ?_⟩
    · intro h1 n hn
      have h1' := hA'' ▸ h1
      have hh := T3_ends_r1 hstl (by omega) he he4 hs ht h1' hn
      rw [← hA''] at hh
      omega
    · rw [hA'']
      exact T3_ends_r2 hstl (by omega) he he4 hs ht
  · change U.card = (m-1)/2 at hcU
    rw [hm3] at hcU
    obtain ⟨c,hc⟩ := card_eq_one.mp (by simpa using hcU)
    have hcU' : c ∈ U := by rw [hc]; simp
    have hcm : c < 3 := by
      have := mem_range.mp (hU hcU')
      change c < m at this
      rwa [hm3] at this
    have hthree : 3 ∣ l := hm3 ▸ hml
    have hl3 : l%3 = 0 := Nat.mod_eq_zero_of_dvd hthree
    have hl27 : 27 ≤ l := by omega
    let t := v%m
    have hct : c ≠ t := by
      intro he
      apply hnU
      change t ∈ U
      simpa only [he] using hcU'
    have honly (x : ℕ) (hx : x ∈ A) : x%3 = c ∨ x%3 = t := by
      by_cases hxl : x < l
      · have hh := H.only x hx hxl
        change x%m ∈ U ∨ x%m = t at hh
        simpa only [hm3,hc,mem_singleton] using hh
      · have hxe : x = l := by have := hbound x hx; omega
        have hh := H.only 0 h₀ hlp
        change 0%m ∈ U ∨ 0%m = t at hh
        simpa only [hxe,hl3,Nat.zero_mod,hc,mem_singleton] using hh
    have hfull (x : ℕ) (hxl : x < l) (hx : x%3 = c) : x ∈ A := by
      apply H.full x hxl
      change x%m ∈ U
      rw [hm3,hx]
      exact hcU'
    have hc0 := T3_full_class_zero hl27 hl3 hcm hct h₀ honly hfull hdbl
    have only0 (x : ℕ) (hx : x ∈ A) : x%3 = 0 ∨ x%3 = t := by simpa only [hc0] using honly x hx
    have full0 (x : ℕ) (hxl : x < l) (hx : x%3 = 0) : x ∈ A := hfull x hxl (hx.trans hc0.symm)
    refine ⟨?_, ?_⟩
    · intro h1 n hn
      have h3 := full0 (l-3) (by omega) (by omega)
      have hh := T3_append_three_near htop h1 h3 hbound (by omega) hn
      omega
    · intro _ h2 _
      have hthin : ∃ x ∈ A, x%3 = t ∧ x≠l-2 := by
        obtain ⟨x,hx,y,hy,hxy,hyl,hxr,hyr⟩ := H.pair
        change x%m = t at hxr
        change y%m = t at hyr
        rw [hm3] at hxr hyr
        by_cases he : x = l-2
        · exact ⟨y,hy,hyr,by omega⟩
        · exact ⟨x,hx,hxr,he⟩
      exact T3_three_classes_r2 hl27 hl3 hbound h2 only0 full0 hthin hdbl

private theorem T3_critical_eq (hFinite : ∀ q ∈ Finset.Icc 7 12, T3_finiteCheck q)
    (hTwoGap : TwoGapBound) (hDecomp : TwoGapDecomp) {A : Finset ℕ} {l : ℕ} (hq : 7 ≤ A.card)
    (hl : l+3 = 2*A.card) (h₀ : 0 ∈ A) (htop : l ∈ A) (hbound : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id = 1) (hR : (R A).card = 3*A.card-7) :
    T3_conclusions A l := by
  have hgap := hTwoGap A l (by omega) h₀ htop hbound hg hl.le
  obtain ⟨hcard,hdbl⟩ := T3_eq_no_double (by omega) hl h₀ htop hbound hgap hR
  obtain ⟨w₁,w₂,v,U,hw,hw₂,hW,hv,hhalf,hU,hUc,hUs,hA⟩ :=
    hDecomp A l h₀ htop hbound hl hcard
  have hw₁ : 0 < w₁ := by
    have hh : w₁ ∈ gapSet A l := by rw [hW]; simp
    have hn : w₁ ∉ A := (mem_filter.mp hh).2.1
    by_contra! h
    have he : w₁ = 0 := by omega
    exact hn (he.symm ▸ h₀)
  have hA' : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U := hA
  by_cases hh : A.card ≤ 12
  · exact T3_eq_small_pattern hFinite hq hh hl h₀ htop hbound hw₁ hw hw₂ hv hhalf hU hUc hUs hA' hR
  · exact T3_eq_large_pattern (by omega) hl h₀ htop hbound hw₁ hw hw₂ hW hv hhalf hU hUc hUs hA' hR hdbl

theorem T3_r1_from_table (hFinite : ∀ q ∈ Finset.Icc 7 12, T3_finiteCheck q) (hCritical : CriticalLarge)
    (hTwoGap : TwoGapBound) (hDecomp : TwoGapDecomp) : ∀ (A : Finset ℕ) (n : ℕ), 8 ≤ A.card → 0 ∈ A →
    2 * A.card - 4 ∈ A → 2 * A.card - 3 ∈ A → (∀ a ∈ A, a ≤ 2 * A.card - 3) →
    2 * A.card ≤ n → 3 * A.card - 4 ≤ (R (insert n A)).card := by
  intro A n hq h₀ hlow htop hbound hn
  let l := 2*A.card-3
  have hl : l+3 = 2*A.card := by dsimp [l]; omega
  have h1 : l-1 ∈ A := by rwa [show l-1 = 2*A.card-4 by omega]
  have htop' : l ∈ A := htop
  have hg : A.gcd id = 1 := by
    have hdiv := Finset.gcd_dvd (f := id) htop'
    have hdiv' := Finset.gcd_dvd (f := id) h1
    have hd : A.gcd id ∣ l-(l-1) := Nat.dvd_sub hdiv hdiv'
    rw [show l-(l-1) = 1 by omega] at hd
    exact Nat.dvd_one.mp hd
  have hR := hCritical A l (by omega) h₀ htop' hbound hg (Or.inr hl)
  by_cases h : (R A).card = 3*A.card-7
  · exact (T3_critical_eq hFinite hTwoGap hDecomp (by omega) hl h₀ htop' hbound hg h).1 h1 n (by omega)
  · have h' := T3_append_at_least_two (by omega) htop' h1 hbound (show l < n by omega)
    omega

/-- The size-seven prefix case of T1. The orbit table suffices after the
repaired small critical estimate. -/
theorem T3_r1_seven_from_table (hFinite : ∀ q ∈ Finset.Icc 7 12, T3_finiteCheck q) (hCritical : CriticalSmall)
    (hTwoGap : TwoGapBound) (hDecomp : TwoGapDecomp) :
    ∀ (A : Finset ℕ) (n : ℕ), A.card = 7 → 0 ∈ A → 10 ∈ A → 11 ∈ A →
      (∀ a ∈ A, a ≤ 11) → 14 ≤ n → 17 ≤ (R (insert n A)).card := by
  intro A n hq h₀ h10 h11 hbound hn
  have hR' := hCritical A 11 (by omega) hq.le h₀ h11 hbound (Or.inr (by omega))
  have hR : 14 ≤ (R A).card := by
    rcases hR' with h | h | h
    · omega
    · subst A
      exact False.elim (by simpa using h11)
    · subst A
      exact False.elim (by simpa using h11)
  have hg : A.gcd id = 1 := by
    have h10' := Finset.gcd_dvd (f := id) h10
    have h11' := Finset.gcd_dvd (f := id) h11
    have hd : A.gcd id ∣ 1 := Nat.dvd_sub h11' h10'
    exact Nat.dvd_one.mp hd
  by_cases h : (R A).card = 14
  · have hh := (T3_critical_eq hFinite hTwoGap hDecomp hq.ge (l := 11)
        (by omega) h₀ h11 hbound hg (by omega)).1 h10 n hn
    omega
  · have hh := T3_append_at_least_two (l := 11) (n := n) (by decide) h11 h10 hbound (by omega)
    omega

theorem T3_r2_from_table (hFinite : ∀ q ∈ Finset.Icc 7 12, T3_finiteCheck q)
    (hTwoGap : TwoGapBound) (hDecomp : TwoGapDecomp) : ∀ (A : Finset ℕ), 8 ≤ A.card → 0 ∈ A → A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A → 2 * A.card - 3 ∈ A → 2 * A.card - 4 ∉ A →
    (∀ a ∈ A, a ≤ 2 * A.card - 3) → (R A).card = 3 * A.card - 7 →
    2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∉ A := by
  intro A hq h₀ hg h3 h2 ht h1 hbound hR
  let l := 2*A.card-3
  have hl : l+3 = 2*A.card := by dsimp [l]; omega
  have h := (T3_critical_eq hFinite hTwoGap hDecomp (by omega) hl h₀ ht hbound hg hR).2
  simp only [show l-3 = 2*A.card-6 by omega,show l-2 = 2*A.card-5 by omega,
    show l-1 = 2*A.card-4 by omega,show l-5 = 2*A.card-8 by omega,
    show l-4 = 2*A.card-7 by omega] at h
  exact h h3 h2 h1

end OMA.FL

-- Source B3_T3SmallR2

namespace OMA.FL
open Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem T3_r2_small : ∀ (A : Finset ℕ), 4 ≤ A.card → A.card ≤ 7 → 0 ∈ A →
    A.gcd id = 1 →
    2 * A.card - 6 ∈ A → 2 * A.card - 5 ∈ A → 2 * A.card - 3 ∈ A → 2 * A.card - 4 ∉ A →
    (∀ a ∈ A, a ≤ 2 * A.card - 3) → (R A).card = 3 * A.card - 7 → 2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∉ A := by
  intro A hq hcut hzero hg hlow hmid htop hmiss hbound heq
  let q := A.card
  let l := 2 * q - 3
  let d := 2 * q - 6
  let e := 2 * q - 5
  let I := (((A.erase l).erase e).erase d).erase 0
  have hdl : d < l := by dsimp [d, l, q]; omega
  have hel : e < l := by dsimp [e, l, q]; omega
  have hde : d < e := by dsimp [d, e, q]; omega
  have hd0 : 0 < d := by dsimp [d, q]; omega
  have he : e ∈ A.erase l := mem_erase.mpr ⟨hel.ne, hmid⟩
  have hd : d ∈ (A.erase l).erase e := mem_erase.mpr ⟨hde.ne, mem_erase.mpr ⟨hdl.ne, hlow⟩⟩
  have h0 : 0 ∈ ((A.erase l).erase e).erase d := by
    simp [mem_erase, show 0 ≠ d by omega, show 0 ≠ e by omega, show 0 ≠ l by omega, hzero]
  have hIcard : I.card = q - 4 := by
    dsimp [I, q]
    rw [card_erase_of_mem h0, card_erase_of_mem hd, card_erase_of_mem he, card_erase_of_mem htop]
    omega
  have hI : I ⊆ Ico 1 d := by
    intro i hi
    obtain ⟨hi0, hi⟩ := mem_erase.mp hi
    obtain ⟨hid, hi⟩ := mem_erase.mp hi
    obtain ⟨hie, hi⟩ := mem_erase.mp hi
    obtain ⟨hil, hi⟩ := mem_erase.mp hi
    have hb := hbound i hi
    have hm : i ≠ 2 * A.card - 4 := fun h ↦ hmiss (h ▸ hi)
    apply mem_Ico.mpr
    dsimp [d, e, l, q] at *
    omega
  have hrec : insert l (insert e (insert d (insert 0 I))) = A := by
    dsimp only [I]
    rw [insert_erase h0, insert_erase hd, insert_erase he, insert_erase htop]
  have table : ∀ k ∈ Icc 4 7, ∀ J ∈ (Ico 1 (2 * k - 6)).powersetCard (k - 4),
      let S := insert (2 * k - 3) (insert (2 * k - 5) (insert (2 * k - 6) (insert 0 J)))
      S.gcd id = 1 → (R S).card = 3 * k - 7 → 2 * k - 8 ∈ S ∧ 2 * k - 7 ∉ S := by decide +kernel
  have ht := table q (mem_Icc.mpr ⟨hq, hcut⟩) I (mem_powersetCard.mpr ⟨hI, hIcard⟩)
  change (insert l (insert e (insert d (insert 0 I)))).gcd id = 1 →
    (R (insert l (insert e (insert d (insert 0 I))))).card = 3 * q - 7 →
      (2 * q - 8 ∈ insert l (insert e (insert d (insert 0 I))) ∧
       2 * q - 7 ∉ insert l (insert e (insert d (insert 0 I)))) at ht
  rw [hrec] at ht
  exact ht hg heq

end OMA.FL

-- Source B3_LocalPacking

namespace OMA.FL
open Finset

def highOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∈ R A)

def missingOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∉ R A)

theorem highOffsets_lower {A : Finset ℕ} {b : ℕ} (hb : b % 2 = 0)
    (hgap : ∀ x ∈ missingOffsets A b, ∀ y ∈ missingOffsets A b, x < y → x + 4 ≤ y) :
    b / 2 + b / 4 ≤ (highOffsets A b).card := by
  have hinj : Set.InjOn (fun x : ℕ => (x-1)/4) (missingOffsets A b : Set ℕ) := by
    intro x hx y hy he
    change (x-1)/4 = (y-1)/4 at he
    change x ∈ missingOffsets A b at hx
    change y ∈ missingOffsets A b at hy
    have hxl := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hyl := (mem_Icc.mp (mem_filter.mp hy).1).1
    rcases lt_trichotomy x y with h | h | h
    · have hh := hgap x hx y hy h
      omega
    · exact h
    · have hh := hgap y hy x hx h
      omega
  have hsub : (missingOffsets A b).image (fun x : ℕ => (x-1)/4) ⊆ range ((b+3)/4) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' : 1 ≤ y ∧ y ≤ b := mem_Icc.mp (mem_filter.mp hy).1
    exact mem_range.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_range,card_image_of_injOn hinj] at hc
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2 * A.card - 2 + d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card + (missingOffsets A b).card = b + 1 - 1 at h
  omega

theorem missing_middle_step {A : Finset ℕ} {b c d x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A) (hd' : c+d ∉ R A)
    (hb0 : 0 < b) (hbtop : b+2 ≤ 2*A.card)
    (hbc : 2*b+2 ≤ c) (hctop : c+d+2 ≤ 2*A.card+b)
    (hx₁ : b < x) (hx₂ : x+b < c) (hn₁ : 2*x ≠ c) (hn₂ : 2*x+d ≠ c) :
    x ∈ A ↔ x+d ∈ A := by
  have h₁ := missing_middle_pair_iff hd hb hc hb0 hbtop hbc (by omega) hx₁ hx₂ hn₁
  have h₂ := missing_middle_pair_iff hd hb hd' hb0 hbtop (by omega) hctop
    (x := x+d) (by omega) (by omega) (by omega)
  have heq : c+d-(x+d) = c-x := by omega
  rw [heq] at h₂
  exact h₁.trans h₂.symm

end OMA.FL

-- Source B3_LocalGapTwo

namespace OMA.FL
open Finset

theorem period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2))) {x : ℕ}
    (ha : a ≤ x) (hz : x ≤ z) : P x ↔ P (a+(x-a)%2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < a+2
    · have hm : a+(x-a)%2=x := by omega
      rw [hm]
    · have he : (x-2)+2=x := by omega
      have hh := h (x-2) (by omega) (by omega)
      rw [he] at hh
      have hh' := ih (x-2) (by omega) (by omega) (by omega)
      have hm : (x-2-a)%2=(x-a)%2 := by omega
      rw [hm] at hh'
      exact hh.symm.trans hh'

theorem parity_of_period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2)))
    (hP : P a) (hnot : ∃ y, a ≤ y ∧ y ≤ z ∧ ¬P y) :
    ∀ x, a ≤ x → x ≤ z → (P x ↔ x%2=a%2) := by
  obtain ⟨y,hy₁,hy₂,hyn⟩ := hnot
  have hp := period_two h hy₁ hy₂
  have hyo : (y-a)%2=1 := by
    by_contra hn
    have he : a+(y-a)%2=a := by omega
    rw [he] at hp
    exact hyn (hp.mpr hP)
  have hnext : ¬P (a+1) := by
    rw [hyo] at hp
    exact fun hP' => hyn (hp.mpr hP')
  intro x hx₁ hx₂
  have hp := period_two h hx₁ hx₂
  by_cases hmod : (x-a)%2=0
  · have he : a+(x-a)%2=a := by omega
    rw [he] at hp
    exact ⟨fun _ => by omega,fun _ => hp.mpr hP⟩
  · have he : a+(x-a)%2=a+1 := by omega
    rw [he] at hp
    exact ⟨fun h => (hnext (hp.mp h)).elim,fun h => by omega⟩

theorem high_missing_no_gap_two {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+4 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+2 ∉ R A) : False := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  let z := if c%2=0 then c/2 else c-b-1
  have hstep : ∀ x, b+1 ≤ x → x+2 ≤ z → (x ∈ A ↔ x+2 ∈ A) := by
    intro x hx₁ hx₂
    have hbtop : b+2 ≤ 2*A.card := by omega
    by_cases hce : c%2=0
    · have hxx : x+2 ≤ c/2 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
    · have hxx : x+2 ≤ c-b-1 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
  have hnP : ∃ y, b+1 ≤ y ∧ y ≤ z ∧ y ∉ A := by
    by_cases hce : c%2=0
    · have he : (c+2)/2 = c/2+1 := by omega
      have hmid := missing_middle_pair_hit (x := c/2+1) hd hb hc' hb0
        (by omega) (by omega) hcmax (by omega) (by omega)
      have hm' : c+2-(c/2+1)=c/2+1 := by omega
      rw [hm'] at hmid
      refine ⟨c/2-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨c/2-1,hy,c/2+1,hmid.elim id id,by omega,by omega⟩)
    · refine ⟨c-b-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨b+1,hs,c-b-1,hy,by omega,by omega⟩)
  have hp := parity_of_period_two hstep hs hnP
  have hzh : r/2 ≤ z := by
    dsimp [z]
    split <;> omega
  have hrpar := (hp (r/2) (by omega) hzh).mp hrh
  by_cases hreq : r/2=b+1
  · have hm := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hbnot : b ∉ A := by
      intro h
      exact hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hnext : b+2 ∈ A := by
      have he : r-b=b+2 := by omega
      rw [he] at hm
      exact hm.resolve_left hbnot
    have hz' : b+2 ≤ z := by
      dsimp [z]
      split <;> omega
    have := (hp (b+2) (by omega) hz').mp hnext
    omega
  · have hright : r/2+2 ≤ z := by
      dsimp [z]
      split
      · rename_i he
        have hq := missing_middle_pair_hit (x := c/2) hd hb hc hb0
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hh : c-c/2=c/2 := by omega
        rw [hh] at hq
        have hcpar := (hp (c/2) (by omega) (by simp [z,he])).mp (hq.elim id id)
        omega
      · omega
    have h₁ := (hp (r/2-2) (by omega) (by omega)).mpr (by omega)
    have h₂ := (hp (r/2+2) (by omega) hright).mpr (by omega)
    exact hr (mem_R.mpr ⟨r/2-2,h₁,r/2+2,h₂,by omega,by omega⟩)

end OMA.FL

-- Source B3_LocalGapOne

namespace OMA.FL
open Finset

theorem middle_card {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).card = c/2-b := by
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa,_,hxc⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa,by omega⟩
  have h := congrArg Finset.card (foldAt_middle_image hd hb hc hb0 hbtop hbc hctop)
  rw [card_image_of_injOn hinj,Nat.card_Icc] at h
  omega

theorem high_missing_gap_one_shape {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+3 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+1 ∉ R A) :
    r=2*b+2 ∧ c=3*b+2 ∧ (∀ x ≤ b, x ∈ A ↔ x ≤ b/2) ∧
      ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  have hnotR : r ∉ A := fun h => hr (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have hce : c%2=0 := by
    by_contra hh
    have hcard := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
    have hcard' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
    have hbound : c-b ∈ A := by
      by_contra hn
      have he : middle A b c = middle A b (c+1) := by
        ext x
        simp only [middle,mem_filter]
        constructor
        · rintro ⟨hx,hxb,hxc⟩
          exact ⟨hx,hxb,by omega⟩
        · rintro ⟨hx,hxb,hxc⟩
          have hne : x ≠ c-b := fun h => hn (h ▸ hx)
          exact ⟨hx,hxb,by omega⟩
      rw [he,hcard'] at hcard
      omega
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b,hbound,by omega,by omega⟩)
  have hlo : ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
    intro x hx hxc
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : x=b+1
      · exact he ▸ hs
      · have hprev := ih (x-1) (by omega) (by omega) (by omega)
        have hstep := missing_middle_step (x := x-1) (d := 1) hd hb hc hc' hb0
          (by omega) (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
        have he' : x-1+1=x := by omega
        rw [he'] at hstep
        exact hstep.mp hprev
  have hhi : ∀ x, c/2 < x → x ≤ c-b → x ∉ A := by
    intro x hx hxc hm
    have hy := hlo (c+1-x) (by omega) (by omega)
    exact hc' (mem_R.mpr ⟨x,hm,c+1-x,hy,by omega,by omega⟩)
  have hr₀ : r=2*b+2 := by
    by_contra h
    have hx := hlo (r/2-1) (by omega) (by omega)
    have hy := hlo (r/2+1) (by omega) (by omega)
    exact hr (mem_R.mpr ⟨r/2-1,hx,r/2+1,hy,by omega,by omega⟩)
  have hrc : c-b ≤ r := by
    by_contra! h
    have hq : c/2 < r := by
      by_contra! hn
      exact hnotR (hlo r (by omega) hn)
    have hnext := missing_succ_mem hd hr (by omega) (by omega)
    exact hhi (r+1) (by omega) (by omega) hnext
  let d := r-(c-b)
  have hdlim : d ≤ b := by dsimp [d]; omega
  have hdform : d+c=r+b := by dsimp [d]; omega
  have hdu : ∀ x, d ≤ x → x ≤ b → (x ∈ A ↔ x < r-c/2) := by
    intro x hx hxb
    have hm := missing_pair_iff (x := x) hd hr (by omega) hrtop (by omega) (by omega)
    constructor
    · intro h
      by_contra! hn
      exact hm.mp h (hlo (r-x) (by omega) (by omega))
    · intro h
      exact hm.mpr (hhi (r-x) (by omega) (by omega))
  have hd₀ : d=0 := by
    by_contra hdz
    have hpart := card_filter_add_card_filter_not (s := A.filter (· ≤ b)) (p := (· < d))
    have he₁ : (A.filter (· ≤ b)).filter (· < d) = A.filter (· < d) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hx,_⟩,hxd⟩
        exact ⟨hx,hxd⟩
      · rintro ⟨hx,hxd⟩
        exact ⟨⟨hx,by omega⟩,hxd⟩
    have he₂ : (A.filter (· ≤ b)).filter (fun x => ¬ x < d) =
        Ico d (r-c/2) := by
      ext x
      simp only [mem_filter,not_lt,mem_Ico]
      constructor
      · rintro ⟨⟨hx,hxb⟩,hxd⟩
        exact ⟨hxd,(hdu x hxd hxb).mp hx⟩
      · rintro ⟨hxd,hxu⟩
        have hxb : x ≤ b := by omega
        exact ⟨⟨(hdu x hxd hxb).mpr hxu,hxb⟩,hxd⟩
    rw [he₁,he₂,Nat.card_Ico,missing_card_eq hd hb hb0 (by omega)] at hpart
    have hstrict := hd (d/2) (by omega) (by omega)
    have hdf : 2*(d/2)=d := by omega
    rw [hdf] at hstrict
    omega
  refine ⟨hr₀,by omega,?_,hlo⟩
  intro x hx
  have h := hdu x (by omega) hx
  have he : r-c/2=b/2+1 := by omega
  rw [he] at h
  exact h.trans Nat.lt_succ_iff

theorem interval_sums {A : Finset ℕ} {a b s : ℕ}
    (h : ∀ x, a ≤ x → x ≤ b → x ∈ A) (hlo : 2*a+1 ≤ s) (hhi : s+1 ≤ 2*b) :
    s ∈ R A := by
  by_cases hs : s ≤ a+b
  · exact mem_R.mpr ⟨a,h a (by omega) (by omega),s-a,
      h (s-a) (by omega) (by omega),by omega,by omega⟩
  · exact mem_R.mpr ⟨s-b,h (s-b) (by omega) (by omega),b,
      h b (by omega) (by omega),by omega,by omega⟩

end OMA.FL

-- Source B3_LocalTotals

namespace OMA.FL
open Finset

theorem local_count_extra {A : Finset ℕ} {l x : ℕ}
    (hlarge : 2*A.card ≤ l) (hn : l ∉ A)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    (lowSums A).card + A.card + 1 ≤ (R (insert l A)).card := by
  let U := lowSums A ∪ A.image (l+·)
  have hsub : insert x U ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    exact insert_subset (mem_union_left _ hx) (union_subset_union inter_subset_right (Subset.refl _))
  have hnx : x ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · have hhi : x ≤ 2*A.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
      omega
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      change l+a=x at ha
      omega
  have h := card_le_card hsub
  rw [card_insert_of_notMem hnx] at h
  dsimp [U] at h
  rw [card_union_of_disjoint (low_disjoint_top hlarge),
    card_image_of_injective A (show Function.Injective (l+·) from fun _ _ he => Nat.add_left_cancel he)] at h
  omega

theorem local_two_strict_of_extra {A : Finset ℕ} {l x : ℕ}
    (hA : 2 ≤ A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    3 * (insert l A).card - 6 ≤ (R (insert l A)).card := by
  have h := local_count_extra hl hn hx hx₁ hx₂
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_count_high {A : Finset ℕ} {l b : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hb₀ : 0 < b)
    (hbtop : b+2 ≤ 2*A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    {E : Finset ℕ} (hE : E ⊆ R A)
    (hElo : ∀ e ∈ E, 2*A.card-2+b < e)
    (hEhi : ∀ e ∈ E, e ≤ 2*A.card+b) :
    (lowSums A).card + (highOffsets A b).card + E.card + (A.card-(b/2+1)) ≤
      (R (insert l A)).card := by
  let H := (highOffsets A b).image (2*A.card-2+·)
  let L := lowSums A
  let T := (A.filter (b < ·)).image (l+·)
  have hLi : ∀ e ∈ L, e ≤ 2*A.card-2 :=
    fun _ h => (mem_Icc.mp (mem_inter.mp h).1).2
  have hHi : ∀ e ∈ H, 2*A.card-2 < e ∧ e ≤ 2*A.card-2+b := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : 1 ≤ x ∧ x ≤ b := mem_Icc.mp (mem_filter.mp hx).1
    change 2*A.card-2+x=e at hex
    omega
  have hTi : ∀ e ∈ T, 2*A.card+b < e := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : b < x := (mem_filter.mp hx).2
    change l+x=e at hex
    omega
  have hdLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro e he hf
    have hi := hLi e he
    have hj := (hHi e hf).1
    omega
  have hdE : Disjoint (L ∪ H) E := by
    apply disjoint_left.mpr
    intro e he hf
    have h₃ := hElo e hf
    rcases mem_union.mp he with h | h
    · have := hLi e h
      omega
    · have := (hHi e h).2
      omega
  have hdT : Disjoint (L ∪ H ∪ E) T := by
    apply disjoint_left.mpr
    intro e he hf
    have ht := hTi e hf
    rcases mem_union.mp he with h | h
    · rcases mem_union.mp h with h | h
      · have := hLi e h
        omega
      · have := (hHi e h).2
        omega
    · exact Nat.not_lt_of_ge (hEhi e h) ht
  have hsubset : L ∪ H ∪ E ∪ T ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    apply union_subset
    · intro e he
      apply mem_union_left
      apply (union_subset (union_subset inter_subset_right ?_) hE) he
      intro x hx
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd').2
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩)
  have h := card_le_card hsubset
  rw [card_union_of_disjoint hdT, card_union_of_disjoint hdE, card_union_of_disjoint hdLH] at h
  have htcard : T.card = A.card-(b/2+1) := by
    dsimp [T]
    rw [card_image_of_injective _ (show Function.Injective (l+·) from
      fun _ _ he => Nat.add_left_cancel he)]
    have ht' := card_filter_add_card_filter_not (s := A) (p := (· ≤ b))
    rw [missing_card_eq hd hb hb₀ hbtop] at ht'
    simp only [not_le] at ht'
    omega
  have hhcard : H.card = (highOffsets A b).card := by
    dsimp [H]
    exact card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
  rwa [htcard,hhcard] at h

end OMA.FL

-- Source B3_LocalLarge

namespace OMA.FL
open Finset

theorem lowMissing_facts {A : Finset ℕ} {b : ℕ} (hb : b ∈ lowMissing A) :
    0 < b ∧ b+2 ≤ 2*A.card ∧ b ∉ R A := by
  obtain ⟨h,hb⟩ := mem_sdiff.mp hb
  obtain ⟨hl,hh⟩ := mem_Icc.mp h
  exact ⟨by omega,by omega,hb⟩

theorem missingOffsets_facts {A : Finset ℕ} {b x : ℕ} (hx : x ∈ missingOffsets A b) :
    0 < x ∧ x ≤ b ∧ 2*A.card-2+x ∉ R A := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact ⟨by omega,h₂,h⟩

theorem local_gap_one_strict {A : Finset ℕ} {l b r x : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hb : b ∈ lowMissing A) (hr : r ∈ lowMissing A) (hbr : b < r)
    (hpen : ∀ z ∈ lowMissing A, b < z → z = r)
    (hx : x ∈ missingOffsets A b) (hx' : x+1 ∈ missingOffsets A b) :
    3*(insert l A).card-6 ≤ (R (insert l A)).card := by
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hxl',hxt',hxn'⟩ := missingOffsets_facts hx'
  have hk : 2 ≤ A.card := by omega
  let c := 2*A.card-2+x
  have hc' : c+1 = 2*A.card-2+(x+1) := by dsimp [c]; omega
  have hcn' : c+1 ∉ R A := hc'.symm ▸ hxn'
  obtain ⟨hrform,hcform,hbelow,habove⟩ := high_missing_gap_one_shape hd h0 hbn hrn
    hb₀ hbr hrtop (c := c) (by dsimp [c]; omega) (by dsimp [c]; omega) hxn hcn'
  have heven := missing_even hd hbn hbtop
  have hlow : (lowMissing A).card ≤ 2 := by
    apply (card_le_card (t := ({b,r} : Finset ℕ)) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz₀,_,hzn⟩ := lowMissing_facts hz
    by_cases hzb : z < b
    · exact (hzn (interval_sums (a := 0) (b := b/2) (s := z)
        (fun y _ hy => (hbelow y (by omega)).mpr hy) (by omega) (by omega))).elim
    · by_cases hz' : z=b
      · simp [hz']
      · simp [hpen z hz (by omega)]
  have hcmod : c%2=0 := by omega
  have hsum : 2*A.card-1 ∈ R A := interval_sums habove (by omega) (by dsimp [c] at *; omega)
  exact local_two_strict_of_extra hk hl hn hlow hsum (by omega) (by omega)

theorem highOffsets_lower_three {A : Finset ℕ} {b : ℕ}
    (hgap : ∀ x ∈ missingOffsets A b, ∀ y ∈ missingOffsets A b, x < y → x + 3 ≤ y) :
    b - (b+2)/3 ≤ (highOffsets A b).card := by
  have hinj : Set.InjOn (fun x : ℕ => (x-1)/3) (missingOffsets A b : Set ℕ) := by
    intro x hx y hy he
    change (x-1)/3 = (y-1)/3 at he
    change x ∈ missingOffsets A b at hx
    change y ∈ missingOffsets A b at hy
    have hxl := (missingOffsets_facts hx).1
    have hyl := (missingOffsets_facts hy).1
    rcases lt_trichotomy x y with h | h | h
    · have hh := hgap x hx y hy h
      omega
    · exact h
    · have hh := hgap y hy x hx h
      omega
  have hsub : (missingOffsets A b).image (fun x : ℕ => (x-1)/3) ⊆ range ((b+2)/3) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy₁,hy₂,_⟩ := missingOffsets_facts hy
    exact mem_range.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_range,card_image_of_injOn hinj] at hc
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2 * A.card - 2 + d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card + (missingOffsets A b).card = b + 1 - 1 at h
  omega

theorem local_large_penultimate {A : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hb : b ∈ lowMissing A) (hr : r ∈ lowMissing A) (hbr : b < r)
    (hpen : ∀ z ∈ lowMissing A, b < z → z = r)
    (hbig : 6*(lowMissing A).card ≤ b) :
    3*(insert l A).card-6 ≤ (R (insert l A)).card := by
  by_cases ha : ∃ x ∈ missingOffsets A b, x+1 ∈ missingOffsets A b
  · obtain ⟨x,hx,hx'⟩ := ha
    exact local_gap_one_strict hd h0 hl hn hb hr hbr hpen hx hx'
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  have hbe := missing_even hd hbn hbtop
  have hk : 2 ≤ A.card := by omega
  have hgap : ∀ x ∈ missingOffsets A b, ∀ y ∈ missingOffsets A b, x<y → x+3 ≤ y := by
    intro x hx y hy hxy
    by_contra! h
    have hcases : y=x+1 ∨ y=x+2 := by omega
    rcases hcases with rfl | rfl
    · exact ha ⟨x,hx,hy⟩
    · obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
      obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
      exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrtop
        (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
          rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
  have hh := highOffsets_lower_three hgap
  have hc := local_count_high hd hbn hb₀ hbtop hl hn
    (E := ∅) (empty_subset _) (by simp) (by simp)
  have hp := lowSums_card_add_missing A
  simp only [card_empty,add_zero] at hc
  rw [card_insert_of_notMem hn]
  omega

end OMA.FL

-- Source B3_LocalEndpoint

namespace OMA.FL

open Finset

theorem initial_interval_of_pred {P : ℕ → Prop} {a q : ℕ}
    (h : ∀ x, a ≤ x → x < q → P (x+1) → P x) {x y : ℕ}
    (hxa : a ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) (hy : P y) : P x := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases he : x=y
    · exact he ▸ hy
    · have hdec : y-1+1=y := by omega
      apply ih (y-1) (by omega) (by omega) (by omega)
      exact h (y-1) (by omega) (by omega) (hdec.symm ▸ hy)

theorem endpoint_tail_shape {P : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix P) (hb : b ∉ R P) (hb₀ : 0<b) (hbtop : b+4≤2*P.card)
    (hcb : c=2*P.card-1+b) (hbound : ∀ x∈P, x<2*P.card-2)
    (hc : c∉R P) (hc' : c+1∉R P) :
    ∃ j, b+1≤j ∧ j≤c/2 ∧
      ∀ x, b+1≤x → x≤2*P.card-2 →
        (x∈P ↔ x≤j ∨ c/2<x ∧ x≤c-j-1) := by
  have hbe := missing_even hd hb (by omega)
  have hhead := missing_succ_mem hd hb hb₀ hbtop
  have hq : c%2=1 := by omega
  let F := P.filter (b<·)
  have hF : F.card=P.card-(b/2+1) := by
    have h := card_filter_add_card_filter_not (s := P) (p := (·≤b))
    rw [missing_card_eq hd hb hb₀ (by omega)] at h
    simp only [not_le] at h
    change b/2+1+F.card=P.card at h
    omega
  have hloc : ∀ x∈F, x∈P ∧ b+1≤x ∧ x≤c-b-1 := by
    intro x hx
    obtain ⟨hm,hxl⟩ := mem_filter.mp hx
    have := hbound x hm
    exact ⟨hm,by omega,by omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhigh⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have hsurj : F.image (foldAt c) = Icc (b+1) (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hy₁,hy₂⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hy₁ (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      omega
  have hflip : ∀ x, b+1≤x → x≤2*P.card-2 → (x∈P ↔ c-x∉P) := by
    intro x hx₁ hx₂
    constructor
    · intro hx hy
      exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by omega,by omega⟩)
    · intro hn
      have hx : foldAt c x ∈ Icc (b+1) (c/2) :=
        mem_Icc.mpr ⟨le_min hx₁ (by omega),foldAt_le_half (by omega)⟩
      rw [← hsurj] at hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hx
      obtain ⟨hyP,hy₁,hy₂⟩ := hloc y hy
      rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with hp | hp
      · exact hp ▸ hyP
      · exact (hn ((show c-x=y by omega) ▸ hyP)).elim
  have hd₀ : ∀ x, b+1≤x → x<c/2 → x+1∈P → x∈P := by
    intro x hx₁ hx₂ hp
    apply (hflip x hx₁ (by omega)).mpr
    intro hrefl
    exact hc' (mem_R.mpr ⟨x+1,hp,c-x,hrefl,by omega,by omega⟩)
  let C := P.filter (fun x => b+1≤x ∧ x≤c/2)
  have hCne : C.Nonempty := ⟨b+1,mem_filter.mpr ⟨hhead,by omega,by omega⟩⟩
  let j := C.max' hCne
  obtain ⟨hj,hjlo,hjhi⟩ := mem_filter.mp (max'_mem C hCne)
  have Hlow : ∀ x, b+1≤x → x≤c/2 → (x∈P ↔ x≤j) := by
    intro x hxl hxu
    constructor
    · intro hx
      exact le_max' C x (mem_filter.mpr ⟨hx,hxl,hxu⟩)
    · intro hx
      exact initial_interval_of_pred hd₀ hxl hx hjhi hj
  refine ⟨j,hjlo,hjhi,?_⟩
  intro x hx₁ hx₂
  by_cases hxc : x≤c/2
  · rw [Hlow x hx₁ hxc]
    omega
  · rw [hflip x hx₁ hx₂,Hlow (c-x) (by omega) (by omega)]
    omega

theorem endpoint_both_strict {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hmax : ∀ x∈P, x<2*P.card-2)
    (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hpen : ∀ x∈lowMissing P, b<x → x=r)
    (he₁ : 2*P.card-1+b∉R P) (he₂ : 2*P.card+b∉R P) :
    (lowMissing P).card=2 ∧ 3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  have hbe := missing_even hd hbn hbtop
  have hre := missing_even hd hrn hrtop
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrtop
  let L := 2*P.card-2
  let c := 2*P.card-1+b
  let q := c/2
  let t := r/2
  have hL : L+2=2*P.card := by dsimp [L]; omega
  have hc : c=L+b+1 := by dsimp [c,L]; omega
  have hq : 2*q+1=c := by dsimp [q,c]; omega
  have ht : r=2*t := by dsimp [t]; omega
  have htq : t≤q := by omega
  have hnotB : b∉P := fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
  have hnotR : r∉P := fun h => hrn (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have htP : t∈P := missing_half_mem hd hrn hr₀ hrtop
  have he₂' : c+1∉R P := by rwa [show c+1=2*P.card+b by omega]
  obtain ⟨j,hjl,hjq,hshape⟩ := endpoint_tail_shape hd hbn hb₀ (by omega)
    (c := c) rfl hmax he₁ he₂'
  change j≤q at hjq
  change ∀ x, b+1≤x → x≤L → (x∈P ↔ x≤j ∨ q<x ∧ x≤c-j-1) at hshape
  have htj : t≤j := by
    rcases (hshape t (by omega) (by omega)).mp htP with h | ⟨h,_⟩ <;> omega
  have hlast : t=b+1 ∨ j=t := by
    by_contra! h
    have hf : t-1∈P := (hshape (t-1) (by omega) (by omega)).mpr (Or.inl (by omega))
    have hf' : t+1∈P := (hshape (t+1) (by omega) (by omega)).mpr (Or.inl (by omega))
    exact hrn (mem_R.mpr ⟨t-1,hf,t+1,hf',by omega,by omega⟩)
  have hreflect : ∀ x, x≤b → (x∈P ↔ r-x∉P) := by
    intro x hx
    exact missing_pair_iff hd hrn hr₀ hrtop (by omega) (by omega)
  suffices H : (∀ x≤b, x∈P ↔ x≤b/2) ∧ L+1∈R P by
    have hsub : lowMissing P ⊆ {b,r} := by
      intro x hx
      obtain ⟨hxp,_,hxn⟩ := lowMissing_facts hx
      by_cases hxb : x<b
      · exact (hxn (interval_sums (a := 0) (b := b/2)
          (fun y _ hy => (H.1 y (by omega)).mpr hy) (by omega) (by omega))).elim
      · by_cases he : x=b
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hpen x hx (by omega))))
    have hrev : ({b,r} : Finset ℕ) ⊆ lowMissing P := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hb
      · exact (mem_singleton.mp h) ▸ hr
    have heq : lowMissing P={b,r} := Subset.antisymm hsub hrev
    have h₂ : (lowMissing P).card=2 := by rw [heq,card_pair (by omega)]
    exact ⟨h₂,local_two_strict_of_extra (by omega) hl hn (by omega) H.2
      (by omega) (by omega)⟩
  by_cases hrL : r=L
  · by_cases htb : t=b+1
    · have hjform : j=q := by
        by_contra! h
        let p := j-b
        have hp : 1≤p := by dsimp [p]; omega
        have hp₂ : p≤b/2 := by dsimp [p]; omega
        have ha : p-1∈P := (hreflect (p-1) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(p-1)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        have hb' : b+1-p∈P := (hreflect (b+1-p) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(b+1-p)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        exact hbn (mem_R.mpr ⟨p-1,ha,b+1-p,hb',by omega,by omega⟩)
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
        exact mem_R.mpr ⟨b+1,ha,b+2,ha',by omega,by omega⟩
    · have hjt := hlast.resolve_left htb
      have hp : ∀ x≤b, (x∈P ↔ ¬ (t-b≤x ∧ x<t-b/2)) := by
        intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      have hbmem : t-b≤b ∧ b<t-b/2 := by
        by_contra h
        exact hnotB ((hp b (by omega)).mpr h)
      have hI : (range (b+1)).filter (·∉P) = Icc (t-b) b := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc]
        constructor
        · rintro ⟨hx,hnx⟩
          exact ⟨by
            by_contra! h
            exact hnx ((hp x hx).mpr (by omega)),hx⟩
        · rintro ⟨hx₁,hx₂⟩
          exact ⟨hx₂,fun h => (hp x hx₂).mp h ⟨hx₁,by omega⟩⟩
      have hfilter : (range (b+1)).filter (·∈P) = P.filter (·≤b) := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff]
        exact and_comm
      have hcards := card_filter_add_card_filter_not (s := range (b+1)) (p := (·∈P))
      rw [hfilter,hI,missing_card_eq hd hbn hb₀ hbtop,card_range,Nat.card_Icc] at hcards
      have htf : t=b+b/2+1 := by omega
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hp x hx]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
        exact mem_R.mpr ⟨b+1,ha,q+1,ha',by omega,by omega⟩
  · have hnext := missing_succ_mem hd hrn hr₀ (by omega)
    have hqr : r=q := by
      have h₁ := (hshape (r+1) (by omega) (by omega)).mp hnext
      have h₂ : ¬(r≤j ∨ q<r ∧ r≤c-j-1) := fun h => hnotR
        ((hshape r (by omega) (by omega)).mpr h)
      omega
    have htb : t=b+1 := by
      by_contra h
      have hjt := hlast.resolve_left h
      exact hnotB ((hreflect b (by omega)).mpr (by
        intro h
        have hf := (hshape (r-b) (by omega) (by omega)).mp h
        omega))
    have hp : ∀ x≤b, (x∈P ↔ x<r-j) := by
      intro x hx
      rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
      omega
    have hI : P.filter (·≤b) = range (r-j) := by
      ext x
      simp only [mem_filter,mem_range]
      constructor
      · rintro ⟨h,hx⟩
        exact (hp x hx).mp h
      · intro hx
        have hxb : x≤b := by
          have hn : ¬ b<r-j := fun h => hnotB ((hp b (by omega)).mpr h)
          omega
        exact ⟨(hp x hxb).mpr hx,hxb⟩
    have hcard := missing_card_eq hd hbn hb₀ hbtop
    rw [hI,card_range] at hcard
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hp x hx]
      omega
    · have ha := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
      have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
      exact mem_R.mpr ⟨b+2,ha,q+1,ha',by omega,by omega⟩

end OMA.FL

-- Source B3_LocalEqualityTwo

namespace OMA.FL
open Finset

theorem local_two_top_closed {P : Finset ℕ} {l r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (h2 : 2 ∉ R P) (hr : r ∉ R P) (h2r : 2 < r) (hrt : r+2 ≤ 2*P.card)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    l=2*P.card ∧ 0 ∈ insert l P ∧ 1 ∈ insert l P ∧ 2 ∉ insert l P ∧
      (∀ x ∈ insert l P, 3 ≤ x → x-3 ∈ insert l P) := by
  obtain ⟨_,hR⟩ := local_two_eq_imp (by omega) hl hn hm he
  have hnoj : ∀ x ∈ R P, 2*P.card-2 < x → x ∈ P.image (l+·) := by
    intro x hx hxlo
    have hxa := R_mono (subset_insert l P) hx
    rw [hR] at hxa
    refine (mem_union.mp hxa).resolve_left ?_
    intro h
    have hhi : x ≤ 2*P.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
    omega
  have hl' : l=2*P.card := by
    by_contra hh
    have hn₁ : 2*P.card-1 ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by omega))
      change l+a=2*P.card-1 at ha
      omega
    have hn₂ : 2*P.card ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by omega))
      change l+a=2*P.card at ha
      omega
    have hne : 2*P.card-1+1=2*P.card := by omega
    have hn₂' : 2*P.card-1+1 ∉ R P := hne.symm ▸ hn₂
    obtain ⟨_,ho,_,_⟩ := high_missing_gap_one_shape hd h0 h2 hr
      (b := 2) (r := r) (c := 2*P.card-1) (by decide) h2r hrt
      (by omega) (by omega) hn₁ hn₂'
    omega
  let c := 2*P.card-1
  let m := 2*P.card-3
  have hc : c ∉ R P := by
    intro hx
    obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by dsimp [c]; omega))
    change l+a=c at ha
    dsimp [c] at ha
    omega
  have hpcard : (P.filter (· ≤ 2)).card = 2 := missing_card_eq hd h2 (by decide) (by omega)
  have hMcard : (middle P 2 c).card = P.card-3 := by
    rw [middle_card hd h2 hc (by decide) (by omega) (by dsimp [c]; omega)
      (by dsimp [c]; omega)]
    dsimp [c]
    omega
  have hPtop : m ∈ P := by
    by_contra h
    have hsub : P ⊆ (P.filter (· ≤ 2)) ∪ middle P 2 c := by
      intro x hx
      by_cases hxl : x ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hxl⟩)
      · have hh := hmax x hx
        have hn' : x ≠ m := fun e => h (e ▸ hx)
        exact mem_union_right _
          (mem_filter.mpr ⟨hx,by omega,by dsimp [c,m] at *; omega⟩)
    have hdis : Disjoint (P.filter (· ≤ 2)) (middle P 2 c) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hi : x≤2 := (mem_filter.mp hx).2
      obtain ⟨_,hj,_⟩ := mem_filter.mp hy
      omega
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis,hpcard,hMcard] at hcard
    omega
  have hn2 : 2 ∉ P := fun h => h2 (mem_R.mpr ⟨0,h0,2,h,by decide,by decide⟩)
  have hstep : ∀ x ∈ P, 3 ≤ x → x ≠ m → x-3 ∈ P := by
    intro x hx hxl hxnm
    have hs : m+x ∈ R P := mem_R.mpr ⟨m,hPtop,x,hx,Ne.symm hxnm,rfl⟩
    have h : 2*P.card-2 < m+x := by dsimp [m]; omega
    obtain ⟨y,hy,hey⟩ := mem_image.mp (hnoj _ hs h)
    change l+y=m+x at hey
    have hxy : x-3=y := by dsimp [m] at hey; omega
    exact hxy ▸ hy
  have h5n : 5 ∉ P := by
    intro h5
    exact hn2 (hstep 5 h5 (by decide) (by dsimp [m]; omega))
  have hmt : m-3 ∈ P := by
    have hh := missing_middle_pair_hit (x := 5) hd h2 hc (by decide) (by omega)
      (by dsimp [c]; omega) (by dsimp [c]; omega) (by decide) (by dsimp [c]; omega)
    have heq : c-5=m-3 := by dsimp [c,m]; omega
    rw [heq] at hh
    exact hh.resolve_left h5n
  refine ⟨hl',mem_insert_of_mem h0,?_,?_,?_⟩
  · have h1 := missing_half_mem hd h2 (by decide) (by omega)
    exact mem_insert_of_mem h1
  · intro h
    rcases mem_insert.mp h with h' | h'
    · omega
    · exact hn2 h'
  · intro x hx hx₃
    rcases mem_insert.mp hx with h | h
    · have h' : x-3=m := by dsimp [m]; omega
      exact mem_insert_of_mem (h'.symm ▸ hPtop)
    · by_cases hx : x=m
      · exact mem_insert_of_mem (by simpa [hx] using hmt)
      · exact mem_insert_of_mem (hstep x h hx₃ hx)

end OMA.FL

-- Source B3_LocalShape

namespace OMA.FL
open Finset

theorem three_descend {A : Finset ℕ} (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A)
    {x y : ℕ} (hy : y ∈ A) (hxy : x ≤ y) (hmod : x%3=y%3) : x ∈ A := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : x=y
    · exact h ▸ hy
    · exact ih (y-3) (by omega) (hd y hy (by omega)) (by omega) (by omega)

theorem mem_class_image {h r x : ℕ} (hr : r<3) :
    x ∈ (range h).image (fun i => 3*i+r) ↔ x%3=r ∧ x/3<h := by
  constructor
  · intro hh
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    have hi' : i<h := mem_range.mp hi
    change 3*i+r=x at he
    omega
  · rintro ⟨hm,hx⟩
    exact mem_image.mpr ⟨x/3,mem_range.mpr hx,by omega⟩

theorem three_class_cutoff {A : Finset ℕ} (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A)
    {r : ℕ} (hr : r<3) (hm : r ∈ A) :
    ∃ h, 0<h ∧ (A.filter (·%3=r))=(range h).image (fun i => 3*i+r) := by
  let C := A.filter (·%3=r)
  have hrC : r∈C := mem_filter.mpr ⟨hm,by omega⟩
  have hne : C.Nonempty := ⟨r,hrC⟩
  let m := C.max' hne
  have hmC : m ∈ C := max'_mem _ _
  have hmA : m∈A := (mem_filter.mp hmC).1
  have hmr : m%3=r := (mem_filter.mp hmC).2
  refine ⟨m/3+1,by omega,?_⟩
  ext x
  rw [mem_class_image hr]
  change x∈C ↔ _
  constructor
  · intro hx
    have hle : x ≤ m := le_max' _ _ hx
    exact ⟨(mem_filter.mp hx).2,by omega⟩
  · rintro ⟨hx,hy⟩
    exact mem_filter.mpr ⟨three_descend hd hmA (by omega) (by omega),hx⟩

theorem local_shape_of_closed {A : Finset ℕ} {l : ℕ} (h6 : 6≤A.card)
    (hl : l ∈ A) (hle : ∀ x ∈ A, x≤l) (hlf : l=2*A.card-2)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (h2 : 2 ∉ A)
    (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A) : localEqualityShape A := by
  obtain ⟨m0,hm0,hC0⟩ := three_class_cutoff hd (r := 0) (by decide) h0
  obtain ⟨m1,hm1,hC1⟩ := three_class_cutoff hd (r := 1) (by decide) h1
  have hn2 : ∀ x ∈ A, x%3 ≠ 2 := by
    intro x hx h
    exact h2 (three_descend (x := 2) hd hx (by omega) (by omega))
  have hA : A=(A.filter (·%3=0)) ∪ (A.filter (·%3=1)) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · intro hx
      have hx2 := hn2 x hx
      have hx01 : x%3=0 ∨ x%3=1 := by omega
      exact hx01.imp (fun hm => ⟨hx,hm⟩) (fun hm => ⟨hx,hm⟩)
    · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  have hdis : Disjoint (A.filter (·%3=0)) (A.filter (·%3=1)) := by
    apply disjoint_left.mpr
    intro x hx₀ hx₁
    have h₀ : x%3=0 := (mem_filter.mp hx₀).2
    have h₁ : x%3=1 := (mem_filter.mp hx₁).2
    omega
  have hc : A.card=m0+m1 := by
    conv_lhs =>
      rw [hA,card_union_of_disjoint hdis,hC0,hC1,
        card_image_of_injective _ (show Function.Injective (fun i : ℕ => 3*i+0) from by
          intro x y h; change 3*x+0=3*y+0 at h; omega),
        card_image_of_injective _ (show Function.Injective (fun i : ℕ => 3*i+1) from by
          intro x y h; change 3*x+1=3*y+1 at h; omega),
        card_range,card_range]
  have hfull : ∀ x, x ∈ A ↔ (x%3=0 ∧ x / 3 < m0) ∨ (x%3=1 ∧ x / 3 < m1) := by
    intro x
    conv_lhs => rw [hA,hC0,hC1,mem_union,mem_class_image (by decide),mem_class_image (by decide)]
  have hmax0 := hle (3*(m0-1)) ((hfull _).mpr (Or.inl (by omega)))
  have hmax1 := hle (3*(m1-1)+1) ((hfull _).mpr (Or.inr (by omega)))
  refine ⟨h6,?_⟩
  have hl0 := (hfull l).mp hl
  rcases hl0 with ⟨hmod,hcut⟩ | ⟨hmod,hcut⟩
  · right
    refine ⟨by omega,?_⟩
    ext x
    rw [hfull]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    have hdvd : 3 ∣ x ↔ x%3=0 := Nat.dvd_iff_mod_eq_zero
    rw [hdvd]
    omega
  · left
    refine ⟨by omega,?_⟩
    ext x
    rw [hfull]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    have hdvd : 3 ∣ x ↔ x%3=0 := Nat.dvd_iff_mod_eq_zero
    rw [hdvd]
    omega

theorem local_first_two_equality {P : Finset ℕ} {l r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (h2 : 2 ∉ R P) (hr : r ∉ R P) (h2r : 2 < r) (hrt : r+2 ≤ 2*P.card)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    localEqualityShape (insert l P) := by
  obtain ⟨hform,h0',h1',h2',hd'⟩ := local_two_top_closed hd h0 hn hN hl hmax h2 hr h2r hrt hm he
  apply local_shape_of_closed (l := l) (by rw [card_insert_of_notMem hn]; omega)
    (mem_insert_self _ _) ?_ (by rw [card_insert_of_notMem hn]; omega) h0' h1' h2' hd'
  intro a ha
  rcases mem_insert.mp ha with h | h
  · omega
  · have := hmax a h
    omega

end OMA.FL

-- Source B3_LocalEqualityCore

namespace OMA.FL
open Finset

theorem densePrefix_one {P : Finset ℕ} (hd : DensePrefix P) (hP : 2 ≤ P.card) : 1 ∈ P := by
  by_contra h
  have hcount := hd 1 (by decide) hP
  change 2 ≤ (P.filter (· < 2)).card at hcount
  have hsub : P.filter (· < 2) ⊆ {0} := by
    intro x hx
    obtain ⟨hm,hxl⟩ := mem_filter.mp hx
    have hx1 : x ≠ 1 := fun e => h (e ▸ hm)
    exact mem_singleton.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_singleton] at hc
  omega

theorem high_odd_flip_full {P : Finset ℕ} (hP : 3 ≤ P.card) (h0 : 0 ∈ P) (h1 : 1 ∈ P)
    (hmax : ∀ x ∈ P, x < 2*P.card-2) (hc : 2*P.card-1 ∉ R P) :
    ∀ x, 2 ≤ x → x ≤ 2*P.card-3 → (x ∈ P ↔ 2*P.card-1-x ∉ P) := by
  let c := 2*P.card-1
  let F := P.erase 0 |>.erase 1
  have hF : F.card=P.card-2 := by
    dsimp [F]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
    omega
  have hloc : ∀ y ∈ F, y∈P ∧ 2≤y ∧ y≤c-2 := by
    intro y hy
    change y ∈ (P.erase 0).erase 1 at hy
    obtain ⟨hyn1,hy⟩ := mem_erase.mp hy
    obtain ⟨hyn0,hy⟩ := mem_erase.mp hy
    have hm := hmax y hy
    exact ⟨hy,by omega,by dsimp [c]; omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhi⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have heq : F.image (foldAt c) = Icc 2 (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hl,hhi⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hl (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      dsimp [c]
      omega
  intro x hxl hxh
  have hp : x ∈ P ∨ c-x ∈ P := by
    have hxm : foldAt c x ∈ Icc 2 (c/2) :=
      mem_Icc.mpr ⟨le_min hxl (by dsimp [c]; omega),foldAt_le_half (by dsimp [c]; omega)⟩
    rw [← heq] at hxm
    obtain ⟨y,hy,he⟩ := mem_image.mp hxm
    obtain ⟨hyP,_,hh⟩ := hloc y hy
    rcases foldAt_eq_or_sum (by dsimp [c]; omega) (by omega) he.symm with hi | hi
    · exact Or.inl (hi ▸ hyP)
    · exact Or.inr ((show c-x=y by dsimp [c] at *; omega) ▸ hyP)
  constructor
  · intro hx hy
    exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by dsimp [c]; omega,by dsimp [c]; omega⟩)
  · exact hp.resolve_right

theorem shift_modEq {g y : ℕ} (hgy : g ≤ y) : y-g ≡ y [MOD g] := by
  have hg : 0 ≡ g [MOD g] := by simp [Nat.ModEq]
  have h := (Nat.ModEq.refl (y-g)).add hg
  simpa [Nat.sub_add_cancel hgy] using h

theorem class_descend {P : Finset ℕ} {g : ℕ} (hg : 0 < g)
    (hd : ∀ x ∈ P, g ≤ x → x-g ∈ P) {x y : ℕ} (hy : y ∈ P) (hxy : x≤y)
    (hmod : x ≡ y [MOD g]) : x ∈ P := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : x=y
    · exact h ▸ hy
    · have hp : 0 < y-x := by omega
      have hdiv := (Nat.modEq_iff_dvd' hxy).mp hmod
      have hb := Nat.le_of_dvd hp hdiv
      exact ih (y-g) (by omega) (hd y hy (by omega)) (by omega)
        (hmod.trans (shift_modEq (by omega)).symm)

theorem pick_addend {g b t : ℕ} (hg : 0 < g) (ht : t < g) (hb : g-1 ≤ b) :
    ∃ a x, a < g ∧ a+x=b ∧ x ≡ t [MOD g] := by
  let a := (b+g-t)%g
  have ha : a<g := Nat.mod_lt _ hg
  let x := b-a
  have hax : a+x=b := by dsimp [x]; omega
  have hmod : a ≡ b+g-t [MOD g] := Nat.mod_modEq _ _
  have hsum : a+t ≡ b [MOD g] := by
    have h := hmod.add (Nat.ModEq.refl t)
    rw [Nat.sub_add_cancel (show t ≤ b+g by omega)] at h
    exact h.trans (by simp [Nat.ModEq])
  refine ⟨a,x,ha,hax,?_⟩
  apply Nat.ModEq.add_right_cancel' a
  rw [Nat.add_comm x a,hax,Nat.add_comm t a]
  exact hsum.symm

end OMA.FL

-- Source B3_LocalEqualityGeneral

namespace OMA.FL
open Finset

theorem local_equality_two_holes {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (hb : b ∈ lowMissing P) (hr : r ∈ lowMissing P) (hbr : b < r)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    localEqualityShape (insert l P) := by
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  have hb_even := missing_even hd hbn hbt
  have hr_even := missing_even hd hrn hrt
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  by_cases hb₂ : b=2
  · subst b
    exact local_first_two_equality hd h0 hn hN hl hmax hbn hrn hbr hrt hm he
  obtain ⟨_,hR⟩ := local_two_eq_imp (by omega) hl hn hm he
  have hnew : ∀ x ∈ R P, 2*P.card-2 < x → ∃ a ∈ P, l+a=x := by
    intro x hx hxlo
    have hxa := R_mono (subset_insert l P) hx
    rw [hR] at hxa
    rcases mem_union.mp hxa with h | h
    · have hh : x≤2*P.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
      omega
    · exact mem_image.mp h
  let c := 2*P.card-1
  have hcn : c ∉ R P := by
    intro h
    obtain ⟨a,_,ha⟩ := hnew c h (by dsimp [c]; omega)
    dsimp [c] at ha
    omega
  have hlform : l=2*P.card := by
    by_contra h
    have hcn' : c+1 ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := hnew (c+1) hx (by dsimp [c]; omega)
      dsimp [c] at ha
      omega
    obtain ⟨_,hh,_,_⟩ := high_missing_gap_one_shape hd h0 hbn hrn hb₀ hbr hrt
      (c := c) (by dsimp [c]; omega) (by dsimp [c]; omega) hcn hcn'
    dsimp [c] at hh
    omega
  have h1 := densePrefix_one hd (by omega)
  have hflip : ∀ x, 2≤x → x≤c-2 → (x∈P ↔ c-x∉P) := by
    intro x hx hx'
    exact high_odd_flip_full (by omega) h0 h1 hmax hcn x hx (by dsimp [c] at hx'; omega)
  have hbx : b ∉ P := fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
  have hex : ∃ s, s ∉ P := ⟨b,hbx⟩
  let s := Nat.find hex
  have hs : s ∉ P := Nat.find_spec hex
  have hsle : s ≤ b := Nat.find_min' hex hbx
  have hs₀ : ∀ x<s, x∈P := by
    intro x hx
    by_contra h
    have := Nat.find_min' hex h
    change s≤x at this
    omega
  have h2 : 2 ∈ P := by
    by_contra h
    have hn2 : 2 ∉ R P := by
      intro hx
      obtain ⟨x,hx,y,hy,hxy,heq⟩ := mem_R.mp hx
      by_cases hh : x=2
      · exact h (hh ▸ hx)
      · have hh' : y≠2 := fun ey => h (ey ▸ hy)
        omega
    have h2m : 2 ∈ lowMissing P := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,hn2⟩
    have hd3 : ({2,b,r} : Finset ℕ) ⊆ lowMissing P := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({2,b,r} : Finset ℕ).card=3 := by
      rw [card_insert_of_notMem,card_pair (by omega)]
      simp only [mem_insert,mem_singleton,not_or]
      omega
    have hcount := card_le_card hd3
    rw [hc3] at hcount
    omega
  have hslo : 3 ≤ s := by
    by_contra! h
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h | h | h
    · exact hs (h.symm ▸ h0)
    · exact hs (h.symm ▸ h1)
    · exact hs (h.symm ▸ h2)
  have hbsmall : 2*s-2 ≤ b := by
    by_contra! h
    have hx : b ∈ R P := interval_sums (a := 0) (b := s-1)
      (fun x _ hxs => hs₀ x (by omega)) (by omega) (by omega)
    exact hbn hx
  let m := c-s
  let g := s+1
  have hcform : m+s=c := by dsimp [m,c]; omega
  have hmP : m ∈ P := by
    have hi := hflip m (by dsimp [m,c]; omega) (by dsimp [m,c]; omega)
    have h : c-m=s := by dsimp [m,c]; omega
    exact hi.mpr (h.symm ▸ hs)
  have hmmax : ∀ x∈P, x ≤ m := by
    intro x hx
    by_contra! h
    have hxs := hmax x hx
    have hxs' : c-x<s := by dsimp [c] at *; omega
    exact (hflip x (by dsimp [m,c] at *; omega) (by dsimp [c]; omega)).mp hx (hs₀ _ hxs')
  have hgP : ∀ x∈P, g≤x → x≠m → x-g∈P := by
    intro x hx hxg hxm
    have hsum : m+x ∈ R P := mem_R.mpr ⟨m,hmP,x,hx,Ne.symm hxm,rfl⟩
    obtain ⟨a,ha,hea⟩ := hnew _ hsum (by dsimp [g,c] at *; omega)
    have hh : x-g=a := by dsimp [g,c] at *; omega
    exact hh ▸ ha
  have hmf : m-g∈P := by
    have hn : s+g∉P := by
      intro h
      have hn' := hgP (s+g) h (by omega) (by dsimp [m,g,c] at *; omega)
      exact hs (by simpa using hn')
    have hmx : c-(s+g)=m-g := by dsimp [m]; omega
    have hh := (hflip (m-g) (by dsimp [m,g,c]; omega)
      (by dsimp [m,g,c]; omega)).mpr (by
        have h : c-(m-g)=s+g := by dsimp [m,g,c]; omega
        rwa [h])
    exact hh
  have hdown : ∀ x∈P, g≤x → x-g∈P := by
    intro x hx hxg
    by_cases h : x=m
    · exact h ▸ hmf
    · exact hgP x hx hxg h
  have hg : 0<g := by dsimp [g]; omega
  have hmres : m%g < g := Nat.mod_lt _ hg
  have hmres' : m%g ≡ m [MOD g] := Nat.mod_modEq _ _
  have Hres : m%g≠s := by
    intro h
    have hh : s ≡ m [MOD g] := h ▸ hmres'
    exact hs (class_descend hg hdown hmP (by dsimp [m,c]; omega) hh)
  have emit : ∀ a x, a<s → a+x=b → a≠x → x∈P → False := by
    intro a x ha hx hne hmem
    exact hbn (mem_R.mpr ⟨a,hs₀ _ ha,x,hmem,hne,hx⟩)
  exfalso
  obtain ⟨a,x,ha,hax,hxt⟩ := pick_addend (b := b) hg hmres (by dsimp [g]; omega)
  have hmxP : x∈P := class_descend hg hdown hmP (by dsimp [m,c]; omega) (hxt.trans hmres')
  by_cases has : a=s
  · have hbc : b ≡ c [MOD g] := by
      rw [← hax,has,← hcform,Nat.add_comm m s]
      exact (Nat.ModEq.refl s).add (hxt.trans hmres')
    have ht : ∃ t<g, t≠s ∧ t≠m%g ∧ t≠s-1 := by
      by_contra h
      have hh : ∀ t<g, t=s ∨ t=m%g ∨ t=s-1 := by
        intro t ht
        by_contra! ht'
        exact h ⟨t,ht,ht'.1,ht'.2.1,ht'.2.2⟩
      have e₀ := hh 0 (by dsimp [g]; omega)
      have e₁ := hh 1 (by dsimp [g]; omega)
      have e₂ := hh 2 (by dsimp [g]; omega)
      have e₃ := hh 3 (by dsimp [g]; omega)
      omega
    obtain ⟨t,ht,htn,htm,htp⟩ := ht
    obtain ⟨a,x,ha,hax,hxt⟩ := pick_addend (b := b) hg ht (by dsimp [g]; omega)
    have hsa : a<s := by
      by_contra! h
      have hae : a=s := by dsimp [g] at ha; omega
      have he : x ≡ m [MOD g] := by
        apply Nat.ModEq.add_left_cancel' s
        rwa [← hae,hax,hae,Nat.add_comm s m,hcform]
      exact htm (by
        have hh := hxt.symm.trans he
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht] using hh)
    have hne : a≠x := by
      intro hh
      have hxe : x=s-1 := by omega
      exact htp (by
        have hmod : x%g=t%g := hxt
        rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show x<g by dsimp [g]; omega),hxe] at hmod
        exact hmod.symm)
    have hxnot : x∉P := emit a x hsa hax hne
    let y := c-x
    have hy : y ∈ P := by
      by_contra h
      exact hxnot ((hflip x (by omega) (by dsimp [c]; omega)).mpr h)
    have hyx : x+y=c := by dsimp [y,c]; omega
    have hyb : b≤y := by dsimp [y,c]; omega
    obtain ⟨a',x',ha',hax',hx'⟩ := pick_addend (b := b) hg (Nat.mod_lt y hg)
      (by dsimp [g]; omega)
    have hx'y := hx'.trans (Nat.mod_modEq y g)
    have heq : x'∈P := class_descend hg hdown hy (by omega) hx'y
    have hsa' : a'<s := by
      by_contra! h
      have hae : a'=s := by dsimp [g] at ha'; omega
      have hxs : s ≡ x [MOD g] := by
        apply Nat.ModEq.add_right_cancel hx'y
        rwa [← hae,hax',hyx]
      have hts := hxs.trans hxt
      exact htn (by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show s<g by dsimp [g]; omega)]
          using hts.symm)
    have hne' : a'≠x' := by
      intro h
      have hae : a'=s-1 := by omega
      have hxx : s-1 ≡ x [MOD g] := by
        apply Nat.ModEq.add_right_cancel hx'y
        rwa [← hae,hax',hyx]
      have hh := hxt.symm.trans hxx.symm
      exact htp (by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht,
          Nat.mod_eq_of_lt (show s-1<g by dsimp [g]; omega)] using hh)
    exact emit a' x' hsa' hax' hne' heq
  · have hsa : a<s := by dsimp [g] at ha; omega
    by_cases hne : a=x
    · have hbform : b=2*s-2 := by omega
      have haform : x=s-1 := by omega
      have hmod : m%g=s-1 := by
        have hxx : x%g=m%g := hxt.trans hmres'
        rw [Nat.mod_eq_of_lt (show x<g by dsimp [g]; omega),haform] at hxx
        exact hxx.symm
      by_cases hs₃ : s=3
      · have hg4 : g=4 := by dsimp [g]; omega
        have hmodm : m%4=2 := by simpa [hg4,hs₃] using hmod
        by_cases hrr : r%4=2
        · have hmR : r ≡ m [MOD g] := by simpa [Nat.ModEq,hg4,hmodm] using hrr
          have hrP := class_descend hg hdown hmP (x := r) (by dsimp [m,c] at *; omega) hmR
          exact hrn (mem_R.mpr ⟨0,h0,r,hrP,by omega,by omega⟩)
        · have hrr' : (r-2)%4=2 := by omega
          have hmR : r-2 ≡ m [MOD g] := by simpa [Nat.ModEq,hg4,hmodm] using hrr'
          have hrP := class_descend hg hdown hmP (x := r-2) (by dsimp [m,c] at *; omega) hmR
          exact hrn (mem_R.mpr ⟨2,h2,r-2,hrP,by omega,by omega⟩)
      · have hx' : s+2∉P := emit (s-4) (s+2) (by omega) (by omega) (by omega)
        have hy : c-(s+2)∈P := by
          by_contra hn'
          exact hx' ((hflip (s+2) (by omega) (by dsimp [c]; omega)).mpr hn')
        have hyb : b ≤ c-(s+2) := by dsimp [c]; omega
        have hB : b+2 ≡ s-1 [MOD g] := by
          have hbb : b+2=(s-1)+g := by dsimp [g]; omega
          rw [hbb]
          simpa [Nat.ModEq] using (Nat.ModEq.refl (s-1)).add
            (show g ≡ 0 [MOD g] by simp [Nat.ModEq])
        have hM : s-1 ≡ m [MOD g] := hmod ▸ hmres'
        have hcong : b ≡ c-(s+2) [MOD g] := by
          apply Nat.ModEq.add_right_cancel' 2
          rw [show c-(s+2)+2=m by dsimp [c,m]; omega]
          exact hB.trans hM
        exact hbx (class_descend hg hdown hy hyb hcong)
    · exact emit a x hsa hax hne hmxP

end OMA.FL

-- Source B3_LocalGrowth

namespace OMA.FL
open Finset

theorem lowMissing_pow_bound {A : Finset ℕ} (hd : DensePrefix A) (B : Finset ℕ)
    (hB : B ⊆ lowMissing A) {x : ℕ} (hx : ∀ y ∈ B, y ≤ x) :
    2^(B.card+1) ≤ x+2 := by
  induction B using Finset.strongInductionOn generalizing x
  rename_i B ih
  by_cases hB' : B.Nonempty
  · let z := B.max' hB'
    have hz : z ∈ B := max'_mem _ _
    have hzx := hx z hz
    obtain ⟨hz₀,hzt,hzn⟩ := lowMissing_facts (hB hz)
    have hze := missing_even hd hzn hzt
    let C := B.erase z
    have hCcard : C.card = B.card-1 := card_erase_of_mem hz
    by_cases hc : C.Nonempty
    · let y := C.max' hc
      have hy : y ∈ C := max'_mem _ _
      have hy' : y ∈ B := mem_of_mem_erase hy
      have hyl : y < z := lt_of_le_of_ne (le_max' _ _ hy') (ne_of_mem_erase hy)
      obtain ⟨hy₀,hyt,hyn⟩ := lowMissing_facts (hB hy')
      have hgap := missing_gap hd hyn hzn hy₀ hyl hzt
      have hs : C ⊂ B := erase_ssubset hz
      have hind := ih C hs (fun _ hm => hB (mem_of_mem_erase hm))
        (x := y) (fun _ hm => le_max' _ _ hm)
      have hcount : B.card+1=(C.card+1)+1 := by have := card_pos.mpr hB'; omega
      rw [hcount,pow_succ]
      omega
    · have hC : C = ∅ := not_nonempty_iff_eq_empty.mp hc
      rw [hC,card_empty] at hCcard
      have hcard : B.card=1 := by have := card_pos.mpr hB'; omega
      rw [hcard]
      change 4 ≤ x+2
      omega
  · rw [not_nonempty_iff_eq_empty.mp hB',card_empty]
    norm_num

theorem pow_two_large {m : ℕ} (hm : 5 ≤ m) : 6*m+2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem local_strict_five_holes {P : Finset ℕ} {l : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hl : 2*P.card≤l) (hn : l∉P)
    (hm : 5≤(lowMissing P).card) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  let B := lowMissing P
  have hBn : B.Nonempty := card_pos.mp (by dsimp [B]; omega)
  let r := B.max' hBn
  have hr : r∈B := max'_mem _ _
  let C := B.erase r
  have hc : C.card=B.card-1 := card_erase_of_mem hr
  have hCn : C.Nonempty := card_pos.mp (by dsimp [B] at hc; omega)
  let b := C.max' hCn
  have hbC : b∈C := max'_mem _ _
  have hb : b∈B := mem_of_mem_erase hbC
  have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
  have hpen : ∀ z∈B, b<z → z=r := by
    intro z hz hzb
    by_contra hne
    exact Nat.not_lt_of_ge (le_max' C z (mem_erase.mpr ⟨hne,hz⟩)) hzb
  have hpow := lowMissing_pow_bound hd C (fun _ hx => mem_of_mem_erase hx)
    (x := b) (fun _ hx => le_max' _ _ hx)
  have hexp : C.card+1=B.card := by
    have hmB : 5≤B.card := hm
    omega
  rw [hexp] at hpow
  have hbig : 6*B.card+2 ≤ 2^B.card := pow_two_large hm
  exact local_large_penultimate hd h0 hl hn hb hr hbr hpen (by change 6*B.card ≤ b; omega)

end OMA.FL

-- Source B3_LocalGapThree

namespace OMA.FL
open Finset

theorem period_three {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+3 ≤ z → (P x ↔ P (x+3))) {x : ℕ}
    (ha : a ≤ x) (hz : x ≤ z) : P x ↔ P (a+(x-a)%3) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < a+3
    · have hm : a+(x-a)%3=x := by omega
      rw [hm]
    · have he : x-3+3=x := by omega
      have hh := h (x-3) (by omega) (by omega)
      rw [he] at hh
      have hh' := ih (x-3) (by omega) (by omega) (by omega)
      have hm : (x-3-a)%3=(x-a)%3 := by omega
      rw [hm] at hh'
      exact hh.symm.trans hh'

theorem period_three_same {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+3 ≤ z → (P x ↔ P (x+3))) {x y : ℕ}
    (hxa : a ≤ x) (hxz : x ≤ z) (hya : a ≤ y) (hyz : y ≤ z)
    (hm : x%3=y%3) : P x ↔ P y := by
  have h₁ := period_three h hxa hxz
  have h₂ := period_three h hya hyz
  have he : (x-a)%3=(y-a)%3 := by omega
  rw [he] at h₁
  exact h₁.trans h₂.symm

theorem high_missing_gap_three_even {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+5 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+3 ∉ R A) : c%2=0 := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hs := missing_succ_mem hd hb hb0 (by omega)
  by_contra hco
  have hcc := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
  have hcc' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
  have ht : c-b+2 ∉ A := by
    intro h
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b+2,h,by omega,by omega⟩)
  have hcut : middle A b (c+3) =
      middle A b c ∪ (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    ext x
    simp only [middle,mem_filter,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hxb,hxc⟩
      have hne : x ≠ c-b+2 := fun e => ht (e ▸ hx)
      by_cases h : x+b<c
      · exact Or.inl ⟨hx,hxb,h⟩
      · exact Or.inr ⟨by omega,hx⟩
    · rintro (⟨hx,hxb,hxc⟩ | ⟨hx | hx, hm⟩)
      · exact ⟨hx,hxb,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
  have hdis : Disjoint (middle A b c) (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,hxc⟩ := mem_filter.mp hx
    simp only [mem_filter,mem_insert,mem_singleton] at hy
    omega
  rw [hcut,card_union_of_disjoint hdis,hcc] at hcc'
  have hcrit : (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)).card = 2 := by
    omega
  have heq : ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) = {c-b,c-b+1} := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_pair (by omega),hcrit]
  have hx : c-b ∈ A := (mem_filter.mp (show c-b ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hy : c-b+1 ∈ A := (mem_filter.mp (show c-b+1 ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hn2 : b+2 ∉ A := by
    intro hz
    exact hc' (mem_R.mpr ⟨b+2,hz,c-b+1,hy,by omega,by omega⟩)
  by_cases he : c=2*b+3
  · have hre : r=2*b+2 := by omega
    have hbn : b ∉ A := fun h => hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hp := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hrb : r-b=b+2 := by omega
    rw [hrb] at hp
    exact hn2 (hp.resolve_left hbn)
  · have hn3 : b+3 ∉ A := by
      intro hz
      exact hc' (mem_R.mpr ⟨b+3,hz,c-b,hx,by omega,by omega⟩)
    have hcount := hd (b/2+2) (by omega) (by omega)
    have hsub : A.filter (· < 2*(b/2+2)) ⊆ insert (b+1) (A.filter (· ≤ b)) := by
      intro x hx
      obtain ⟨hxm,hxl⟩ := mem_filter.mp hx
      have hne₂ : x ≠ b+2 := fun e => hn2 (e ▸ hxm)
      have hne₃ : x ≠ b+3 := fun e => hn3 (e ▸ hxm)
      by_cases h : x = b+1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hxm,by omega⟩)
    have hbcard := missing_card_eq hd hb hb0 (by omega)
    have htotal := (card_le_card hsub).trans (card_insert_le _ _)
    omega

theorem high_missing_gap_three_local {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+5 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+3 ∉ R A) :
    c%2=0 ∧ r≤2*b+6 ∧
      (∀ x, b+1 ≤ x → x ≤ c/2 → (x ∈ A ↔ b+1+(x-(b+1))%3 ∈ A)) := by
  have hce := high_missing_gap_three_even hd h0 hb hr hb0 hbr hrtop hcmin hcmax hc hc'
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hre := missing_even hd hr hrtop
  have hrh := missing_half_mem hd hr (by omega) hrtop
  let q := c/2
  have hq : c=2*q := by dsimp [q]; omega
  have hlow : ∀ x, b+1 ≤ x → x+3 ≤ q+2 → (x ∈ A ↔ x+3 ∈ A) := by
    intro x hx hxl
    exact missing_middle_step (d := 3) hd hb hc hc' hb0 (by omega)
      (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
  refine ⟨hce,?_,fun x hx hxx => period_three hlow hx (by omega)⟩
  by_contra h
  let t := r/2
  have ht : r=2*t := by dsimp [t]; omega
  have htl : b+4 ≤ t := by omega
  have htq : t < q := by omega
  have hx := period_three_same hlow (x := t-3) (y := t)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy := hlow t (by omega) (by omega)
  exact hr (mem_R.mpr ⟨t-3,hx.mpr hrh,t+3,hy.mp hrh,by omega,by omega⟩)

end OMA.FL

-- Source B3_LocalPackingParity

namespace OMA.FL
open Finset

theorem alternating_span (B : Finset ℕ) {b : ℕ}
    (hB : B.Nonempty) (hr : ∀ x ∈ B, 0 < x ∧ x ≤ b)
    (hgap : ∀ x ∈ B, ∀ y ∈ B, x<y → x+3≤y)
    (hpar : ∀ x ∈ B, x+3∈B → x%2=0) :
    7*((B.card-1)/2)+4*((B.card-1)%2)+1≤b := by
  induction B using Finset.strongInductionOn generalizing b
  rename_i B ih
  let z := B.max' hB
  have hz : z∈B := max'_mem _ _
  have hzrange : 0<z ∧ z≤b := hr z hz
  let C := B.erase z
  have hcc : C.card=B.card-1 := card_erase_of_mem hz
  by_cases hC : C.Nonempty
  · let y := C.max' hC
    have hy : y∈C := max'_mem _ _
    have hya : y∈B := mem_of_mem_erase hy
    have hyz : y<z := lt_of_le_of_ne (le_max' _ _ hya) (ne_of_mem_erase hy)
    have hyr := hr y hya
    have hgap₁ := hgap y hya z hz hyz
    let D := C.erase y
    have hdd : D.card=C.card-1 := card_erase_of_mem hy
    by_cases hD : D.Nonempty
    · let x := D.max' hD
      have hx : x∈D := max'_mem _ _
      have hxC := mem_of_mem_erase hx
      have hxB := mem_of_mem_erase hxC
      have hxy : x<y := lt_of_le_of_ne (le_max' _ _ hxC) (ne_of_mem_erase hx)
      have hgap₂ := hgap x hxB y hya hxy
      have hspan : x+7≤z := by
        by_contra! h
        have h₁ : y=x+3 := by omega
        have h₂ : z=y+3 := by omega
        have hp₁ := hpar x hxB (h₁ ▸ hya)
        have hp₂ := hpar y hya (h₂ ▸ hz)
        omega
      have hsub : D ⊂ B := Finset.ssubset_of_subset_of_ssubset (erase_subset y C) (erase_ssubset hz)
      have hm : ∀ a∈D, a∈B := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
      have hi := ih D hsub (b:=x) hD
        (fun a ha => ⟨(hr a (hm a ha)).1,le_max' _ _ ha⟩)
        (fun u hu v hv h => hgap u (hm u hu) v (hm v hv) h)
        (fun u hu hv => hpar u (hm u hu) (hm _ hv))
      have hDpos := card_pos.mpr hD
      omega
    · have he : D=∅ := not_nonempty_iff_eq_empty.mp hD
      rw [he,card_empty] at hdd
      have hp := card_pos.mpr hC
      have hc₂ : B.card=2 := by omega
      have hz₅ : 5≤z := by
        by_contra! h
        have hy₁ : y=1 := by omega
        have hz₄ : z=y+3 := by omega
        have hv := hpar y hya (hz₄ ▸ hz)
        omega
      rw [hc₂]
      omega
  · have he : C=∅ := not_nonempty_iff_eq_empty.mp hC
    rw [he,card_empty] at hcc
    have hp := card_pos.mpr hB
    have hc₁ : B.card=1 := by omega
    rw [hc₁]
    omega

theorem low_missing_offsets_gap {A : Finset ℕ} {b r : ℕ}
    (hd : DensePrefix A) (h0 : 0∈A)
    (hb : b∈lowMissing A) (hr : r∈lowMissing A) (hbr : b<r)
    (hnoc : ∀ x∈missingOffsets A b, x+1∉missingOffsets A b) :
    (∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y) ∧
    (∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0) := by
  obtain ⟨hb₀,_,hbn⟩ := lowMissing_facts hb
  obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
  constructor
  · intro x hx y hy hxy
    by_contra! h
    have he : y=x+1 ∨ y=x+2 := by omega
    rcases he with rfl | rfl
    · exact hnoc x hx hy
    · obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
      obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
      exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrt
        (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
          rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
  · intro x hx hy
    obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
    obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
    have he := high_missing_gap_three_even hd h0 hbn hrn hb₀ hbr hrt
      (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
        rwa [show 2*A.card-2+x+3=2*A.card-2+(x+3) by omega])
    omega

theorem offset_complement_card {A : Finset ℕ} {b : ℕ} :
    (highOffsets A b).card + (missingOffsets A b).card = b := by
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2*A.card-2+d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card+(missingOffsets A b).card=b+1-1 at h
  omega

theorem highOffsets_count_parity {A : Finset ℕ} {b : ℕ}
    (hgap : ∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y)
    (hpar : ∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0)
    (hneed : ∀ d, 0<d → 7*((d-1)/2)+4*((d-1)%2)+1≤b → d≤b/2-2) :
    b/2+2≤(highOffsets A b).card ∨ (missingOffsets A b).card=0 := by
  by_cases he : (missingOffsets A b).Nonempty
  · left
    have hspan := alternating_span (missingOffsets A b) he
      (fun _ h => ⟨(missingOffsets_facts h).1,(missingOffsets_facts h).2.1⟩) hgap hpar
    have hd := hneed _ (card_pos.mpr he) hspan
    have h := offset_complement_card (A := A) (b := b)
    have h₂ : 2≤b/2 := by have := card_pos.mpr he; omega
    omega
  · right
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)

end OMA.FL

-- Source B3_LocalMain

namespace OMA.FL
open Finset

theorem offsets_at_most_two_at_eight {C : Finset ℕ}
    (hr : ∀ x∈C, 0<x ∧ x≤8)
    (hg : ∀ x∈C, ∀ y∈C, x<y → x+3≤y)
    (hp : ∀ x∈C, x+3∈C → x%2=0) : C.card≤2 := by
  by_contra! h
  have hn : C.Nonempty := card_pos.mp (by omega)
  let z := C.max' hn
  have hz : z∈C := max'_mem _ _
  let D := C.erase z
  have hd : D.card=C.card-1 := card_erase_of_mem hz
  have hDn : D.Nonempty := card_pos.mp (by omega)
  let y := D.max' hDn
  have hy : y∈D := max'_mem _ _
  have hyC := mem_of_mem_erase hy
  let E := D.erase y
  have he : E.card=D.card-1 := card_erase_of_mem hy
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<E.card by omega)
  have hxD := mem_of_mem_erase hx
  have hxC := mem_of_mem_erase hxD
  have hxy : x<y := lt_of_le_of_ne (le_max' _ _ hxD) (ne_of_mem_erase hx)
  have hyz : y<z := lt_of_le_of_ne (le_max' _ _ hyC) (ne_of_mem_erase hy)
  have hgap₁ := hg x hxC y hyC hxy
  have hgap₂ := hg y hyC z hz hyz
  have hx₁ := (hr x hxC).1
  have hz₈ := (hr z hz).2
  by_cases hyform : y=x+3
  · have h0 := hp x hxC (hyform ▸ hyC)
    by_cases hzform : z=y+3
    · have h1 := hp y hyC (hzform ▸ hz)
      omega
    · omega
  · have hzform : z=y+3 := by omega
    have h1 := hp y hyC (hzform ▸ hz)
    omega

theorem highOffsets_for_three_or_four {P : Finset ℕ} {b : ℕ} {m : ℕ}
    (hbe : b%2=0)
    (hm : (m=3 ∧ 8≤b) ∨ (m=4 ∧ 14≤b))
    (hgap : ∀ x∈missingOffsets P b, ∀ y∈missingOffsets P b, x<y → x+3≤y)
    (hpar : ∀ x∈missingOffsets P b, x+3∈missingOffsets P b → x%2=0) :
    b/2+m-1 ≤ (highOffsets P b).card := by
  have H := offset_complement_card (A := P) (b := b)
  have hthree := highOffsets_lower_three hgap
  by_cases he : (missingOffsets P b).Nonempty
  · have hh := alternating_span (missingOffsets P b) he
      (fun _ hx => ⟨(missingOffsets_facts hx).1,(missingOffsets_facts hx).2.1⟩) hgap hpar
    rcases hm with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · by_cases h₈ : b=8
      · subst b
        have hsmall := offsets_at_most_two_at_eight
          (fun _ hx => ⟨(missingOffsets_facts hx).1,(missingOffsets_facts hx).2.1⟩) hgap hpar
        omega
      · omega
    · omega
  · have he0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    omega

def LocalSix : Prop :=
  ∀ (P : Finset ℕ) (r : ℕ), 8≤P.card → DensePrefix P → 0∈P →
    (∀ x∈P, x<2*P.card-2) → 6<r → lowMissing P={2,6,r} →
    5≤(highOffsets P 6).card

theorem dense_prefix_upper {P : Finset ℕ} (hd : DensePrefix P) (hP : 2≤P.card) :
    ∀ x∈P, x<2*P.card-2 := by
  have hc := hd (P.card-1) (by omega) (by omega)
  have he : P.filter (· < 2*(P.card-1))=P :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro x hx
  have hh : x < 2*(P.card-1) := (mem_filter.mp (show x∈P.filter (· < 2*(P.card-1)) by rwa [he])).2
  omega

theorem local_three_or_four (six : LocalSix) {P : Finset ℕ} {l : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hm : (lowMissing P).card=3 ∨ (lowMissing P).card=4) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  let B := lowMissing P
  have hmB : B.card=3 ∨ B.card=4 := hm
  have hBn : B.Nonempty := card_pos.mp (by omega)
  let r := B.max' hBn
  have hr : r∈B := max'_mem _ _
  let C := B.erase r
  have hc : C.card=B.card-1 := card_erase_of_mem hr
  have hCn : C.Nonempty := card_pos.mp (by omega)
  let b := C.max' hCn
  have hbC : b∈C := max'_mem _ _
  have hb : b∈B := mem_of_mem_erase hbC
  have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
  have hpen : ∀ z∈B, b<z → z=r := by
    intro z hz hz'
    by_contra h
    exact Nat.not_lt_of_ge (le_max' C z (mem_erase.mpr ⟨h,hz⟩)) hz'
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  have hbe := missing_even hd hbn hbt
  have hpow := lowMissing_pow_bound hd C (fun _ hx => mem_of_mem_erase hx)
    (x := b) (fun _ hx => le_max' _ _ hx)
  have hexp : C.card+1=B.card := by omega
  rw [hexp] at hpow
  have hb₆ : 6≤b := by
    rcases hmB with hmB | hmB <;> rw [hmB] at hpow <;> norm_num at hpow <;> omega
  have hb₁₄ : B.card=4 → 14≤b := by
    intro h
    rw [h] at hpow
    norm_num at hpow
    omega
  by_cases hcon : ∃ x∈missingOffsets P b, x+1∈missingOffsets P b
  · obtain ⟨x,hx,hx'⟩ := hcon
    exact local_gap_one_strict hd h0 hl hn hb hr hbr hpen hx hx'
  have hcon' : ∀ x∈missingOffsets P b, x+1∉missingOffsets P b :=
    fun x hx hx' => hcon ⟨x,hx,hx'⟩
  obtain ⟨hgap,hpar⟩ := low_missing_offsets_gap hd h0 hb hr hbr hcon'
  have hhit : ∃ e, 2*P.card-2+b<e ∧ e≤2*P.card+b ∧ e∈R P := by
    by_cases h₁ : 2*P.card-1+b∈R P
    · exact ⟨_,by omega,by omega,h₁⟩
    by_cases h₂ : 2*P.card+b∈R P
    · exact ⟨_,by omega,by omega,h₂⟩
    have hh := endpoint_both_strict hd h0 hl hn (dense_prefix_upper hd (by omega)) hb hr
      hbr hpen h₁ h₂
    have hh' : B.card=2 := hh.1
    omega
  obtain ⟨e,he₁,he₂,he⟩ := hhit
  have hD : b/2+B.card-1≤(highOffsets P b).card := by
    by_cases hb6 : b=6
    · have hm3 : B.card=3 := by omega
      let D := C.erase b
      have hDc : D.card=1 := by
        change (C.erase b).card=1
        rw [card_erase_of_mem hbC,hc,hm3]
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<D.card by omega)
      have haC : a∈C := mem_of_mem_erase ha
      have haB : a∈B := mem_of_mem_erase haC
      have hab : a<b := lt_of_le_of_ne (le_max' _ _ haC) (ne_of_mem_erase ha)
      obtain ⟨ha₀,hat,han⟩ := lowMissing_facts haB
      have hpa := missing_even hd han hat
      have hsize := missing_gap hd han hbn ha₀ hab hbt
      have heq : a=2 := by omega
      have hbEq : B={2,6,r} := by
        symm
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with h | h | h
          · exact h ▸ heq ▸ haB
          · exact h ▸ hb6 ▸ hb
          · exact h ▸ hr
        · rw [hm3,card_insert_of_notMem,card_pair (by omega)]
          simp only [mem_insert,mem_singleton,not_or]
          omega
      have hP : 8≤P.card := by
        obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
        have hgap₀ := missing_gap hd hbn hrn hb₀ hbr hrt
        omega
      have hh := six P r hP hd h0 (dense_prefix_upper hd (by omega)) (by omega) hbEq
      rwa [hb6,hm3]
    · exact highOffsets_for_three_or_four hbe (by
        rcases hmB with h | h
        · exact Or.inl ⟨h,by omega⟩
        · exact Or.inr ⟨h,hb₁₄ h⟩) hgap hpar
  have hcount := local_count_high hd hbn hb₀ hbt hl hn
    (E := {e}) (by simpa using he) (by simpa using he₁) (by simpa using he₂)
  rw [card_singleton] at hcount
  have hpart : (lowSums P).card+B.card=2*P.card-2 := lowSums_card_add_missing P
  rw [card_insert_of_notMem hn]
  omega

end OMA.FL

-- Source B3_LocalSixCert

namespace OMA.FL
open Finset

theorem high_pair_bounds_last {P : Finset ℕ} {b r x y : ℕ}
    (hd : DensePrefix P) (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hx : x∈missingOffsets P b) (hy : y∈missingOffsets P b) (hxy : x<y) :
    r≤2*b+2*(y-x) := by
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  have hre := missing_even hd hrn hrt
  let c := 2*P.card-2+x
  let d := y-x
  let t := r/2
  have ht : r=2*t := by dsimp [t]; omega
  have hc : c=2*P.card-2+x := rfl
  have hd' : x+d=y := by dsimp [d]; omega
  have hcn : c∉R P := hxn
  have hcn' : c+d∉R P := by rwa [hc,Nat.add_assoc,hd']
  by_contra! h
  have htP : t∈P := missing_half_mem hd hrn hr₀ hrt
  have hf : t-d∈P := by
    have hi := missing_middle_step (x := t-d) hd hbn hcn hcn' hb₀ hbt
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have he : t-d+d=t := by omega
    rw [he] at hi
    exact hi.mpr htP
  have hf' : t+d∈P := by
    by_cases hmid : 2*t+d=c
    · have hh := missing_middle_pair_hit (x := t+d) hd hbn hcn' hb₀ hbt
        (by omega) (by omega) (by omega) (by omega)
      have he : c+d-(t+d)=t+d := by omega
      rw [he] at hh
      exact hh.elim id id
    · exact (missing_middle_step (x := t) hd hbn hcn hcn' hb₀ hbt
        (by omega) (by omega) (by omega) (by omega) (by omega) hmid).mp htP
  exact hrn (mem_R.mpr ⟨t-d,hf,t+d,hf',by dsimp [d] at *; omega,by omega⟩)

def sixPrefix (r : ℕ) (W : Finset ℕ) (next : Bool) : Finset ℕ :=
  let D := ({0,1,3,4} : Finset ℕ) ∪ W
  insert (r/2) (D ∪ ((range (r/2)).filter (· ∉ D)).image (r-·)) ∪
    if next then {r+1} else ∅

def sixProfile (r n x y : ℕ) (W : Finset ℕ) : Prop :=
  let S := sixPrefix r W (decide (r<2*n-2))
  let c := 2*n-2+x
  let e := 2*n-2+y
  let d := y-x
  7∈S ∧
  (∀ j∈Icc 1 (r/2), j+1≤(S.filter (· < 2*j)).card) ∧
  (∀ z∈S, z<2*n-2) ∧
  (∀ z∈Ico 1 r, z≠2 → z≠6 → z∈R S) ∧
  c∉R S ∧ e∉R S ∧
  (∀ a∈Icc 7 (r+1), a+d≤r+1 → a+6<c → 2*a≠c → 2*a+d≠c →
    (a∈S ↔ a+d∈S)) ∧
  (∀ t∈Icc 7 (r+1), 7≤c-t → c-t≤r+1 → t+6<c → (t∈S ∨ c-t∈S)) ∧
  (∀ t∈Icc 7 (r+1), 7≤e-t → e-t≤r+1 → t+6<e → (t∈S ∨ e-t∈S))

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance (r n x y : ℕ) (W : Finset ℕ) : Decidable (sixProfile r n x y W) := by
  dsimp only [sixProfile]
  infer_instance

def sixTable (x y : ℕ) : Prop :=
  ∀ r∈Icc 14 (12+2*(y-x)), r%2=0 →
    ∀ n∈Icc 8 (r+2), r+2≤2*n →
    ∀ W∈(Icc 7 (r/2-1)).powerset,
      sixProfile r n x y W → (r=18 ∧ n=12 ∧ x=2 ∧ y=5 ∧ W={7})

instance (x y : ℕ) : Decidable (sixTable x y) := by
  unfold sixTable
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable15 : sixTable 1 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable16 : sixTable 1 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable25 : sixTable 2 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable26 : sixTable 2 6 := by decide +kernel

end OMA.FL

-- Source B3_LocalSix

namespace OMA.FL
open Finset

theorem sixPrefix_actual {P : Finset ℕ} {r : ℕ} (hd : DensePrefix P) (h0 : 0∈P)
    (hmax : ∀ x∈P, x<2*P.card-2) (hrn : r∉R P) (hrb : 14≤r)
    (hrt : r+2≤2*P.card) (hre : r%2=0)
    (hsmall : ∀ x≤6, x∈P ↔ x∈({0,1,3,4} : Finset ℕ)) :
    let W := P.filter (fun x => 7≤x ∧ x<r/2)
    sixPrefix r W (decide (r<2*P.card-2)) = P.filter (·≤r+1) := by
  dsimp only
  let W := P.filter (fun x => 7≤x ∧ x<r/2)
  let D := ({0,1,3,4} : Finset ℕ) ∪ W
  change insert (r/2) (D ∪ ((range (r/2)).filter (·∉D)).image (r-·)) ∪
    (if decide (r<2*P.card-2) then {r+1} else ∅) = _
  have hD : ∀ x, x∈D ↔ x∈P ∧ x<r/2 := by
    intro x
    dsimp [D,W]
    simp only [mem_union,mem_filter,mem_insert,mem_singleton]
    by_cases hx : x≤6
    · have hsmall' := hsmall x hx
      simp only [mem_insert,mem_singleton] at hsmall'
      constructor
      · rintro (h | ⟨h,hdl,hdh⟩)
        · exact ⟨hsmall'.mpr h,by omega⟩
        · omega
      · rintro ⟨hP,_⟩
        exact Or.inl (hsmall'.mp hP)
    · constructor
      · rintro (h | ⟨hP,_,hx₀⟩)
        · omega
        · exact ⟨hP,hx₀⟩
      · rintro ⟨hP,hx₀⟩
        exact Or.inr ⟨hP,by omega,hx₀⟩
  have hcenter : r/2∈P := missing_half_mem hd hrn (by omega) hrt
  have hhigh : ∀ x, r/2<x → x≤r →
      (x∈((range (r/2)).filter (·∉D)).image (r-·) ↔ x∈P) := by
    intro x hx hxr
    have hf := missing_pair_iff hd hrn (by omega) hrt hxr (by omega)
    constructor
    · intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      obtain ⟨hyl,hyn⟩ := mem_filter.mp hy
      have hyl' := mem_range.mp hyl
      change r-y=x at he
      apply hf.mpr
      intro hm
      have he' : r-x=y := by omega
      exact hyn ((hD y).mpr ⟨he' ▸ hm,hyl'⟩)
    · intro hm
      refine mem_image.mpr ⟨r-x,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      intro hy
      exact hf.mp hm ((hD _).mp hy).1
  have hIm : ∀ x∈((range (r/2)).filter (·∉D)).image (r-·), r/2<x ∧ x≤r := by
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have hy' := mem_range.mp (mem_filter.mp hy).1
    change r-y=x at he
    omega
  have hs : ∀ x, x ∈ (if decide (r<2*P.card-2) then {r+1} else ∅ : Finset ℕ) ↔
      x=r+1 ∧ x∈P := by
    intro x
    by_cases h : r<2*P.card-2
    · have hnext := missing_succ_mem hd hrn (by omega) (by omega)
      simp only [h,decide_true,if_true,mem_singleton]
      exact ⟨fun hx => ⟨hx,hx ▸ hnext⟩,And.left⟩
    · have hn : r+1∉P := fun hh => by have := hmax _ hh; omega
      simp [h]
      intro hx
      exact hx ▸ hn
  ext x
  simp only [mem_union,mem_insert,mem_filter,hs]
  constructor
  · rintro ((h | h | h) | ⟨h,hm⟩)
    · exact ⟨h ▸ hcenter,by omega⟩
    · have hh := (hD x).mp h
      exact ⟨hh.1,by omega⟩
    · have hb := hIm x h
      exact ⟨(hhigh x hb.1 hb.2).mp h,by omega⟩
    · exact ⟨hm,by omega⟩
  · rintro ⟨hx,hxr⟩
    by_cases h' : x=r+1
    · exact Or.inr ⟨h',hx⟩
    by_cases h : x<r/2
    · exact Or.inl (Or.inr (Or.inl ((hD x).mpr ⟨hx,h⟩)))
    by_cases he : x=r/2
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr (Or.inr ((hhigh x (by omega) (by omega)).mpr hx)))

theorem local_six_checked : LocalSix := by
  intro P r hN hd h0 hmax hbr hbshape
  have hb : 6∈lowMissing P := by simp [hbshape]
  have hr : r∈lowMissing P := by simp [hbshape]
  have h₂ : 2∈lowMissing P := by simp [hbshape]
  obtain ⟨_,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  obtain ⟨_,h₂t,h₂n⟩ := lowMissing_facts h₂
  have hr₁ : 14≤r := missing_gap hd hbn hrn (by decide) hbr hrt
  have hre := missing_even hd hrn hrt
  have h1 := missing_half_mem hd h₂n (by decide) h₂t
  have h3 := missing_half_mem hd hbn (by decide) hbt
  have h₂nP : 2∉P := fun h => h₂n (mem_R.mpr ⟨0,h0,2,h,by decide,by decide⟩)
  have h5nP : 5∉P := fun h => hbn (mem_R.mpr ⟨1,h1,5,h,by decide,by decide⟩)
  have h6nP : 6∉P := fun h => hbn (mem_R.mpr ⟨0,h0,6,h,by decide,by decide⟩)
  have h4 : 4∈P := (missing_pair_hit (x := 2) hd hbn (by decide) hbt (by decide)).resolve_left h₂nP
  have hsmall : ∀ z≤6, z∈P ↔ z∈({0,1,3,4} : Finset ℕ) := by
    intro z hz
    interval_cases z <;> simp [h0,h1,h3,h4,h₂nP,h5nP,h6nP]
  have hno : ∀ x∈missingOffsets P 6, x+1∉missingOffsets P 6 := by
    intro x hx hx'
    obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
    obtain ⟨hxl',hxt',hxn'⟩ := missingOffsets_facts hx'
    have hh := high_missing_gap_one_shape hd h0 hbn hrn (by decide) hbr hrt
      (c := 2*P.card-2+x) (by omega) (by omega) hxn (by
        rwa [show 2*P.card-2+x+1=2*P.card-2+(x+1) by omega])
    exact h₂nP ((hh.2.2.1 2 (by decide)).mpr (by decide))
  obtain ⟨hgap,hpar⟩ := low_missing_offsets_gap hd h0 hb hr hbr hno
  by_contra! hD
  have hc := offset_complement_card (A := P) (b := 6)
  have hcnt : 1<(missingOffsets P 6).card := by omega
  obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp hcnt
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x∈missingOffsets P 6, ∃ y∈missingOffsets P 6, x<y := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,ha,b,hb',h⟩
    · exact ⟨b,hb',a,ha,h⟩
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
  have hgap' := hgap x hx y hy hxy
  have hpar' : y=x+3 → x%2=0 := fun h => hpar x hx (h ▸ hy)
  have hpairs : (x=1 ∧ y=5) ∨ (x=1 ∧ y=6) ∨ (x=2 ∧ y=5) ∨ (x=2 ∧ y=6) := by omega
  have htable : sixTable x y := by
    rcases hpairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact sixTable15
    · exact sixTable16
    · exact sixTable25
    · exact sixTable26
  have hrhi := high_pair_bounds_last hd hb hr hbr hx hy hxy
  let n := min P.card (r+2)
  let W := P.filter (fun z => 7≤z ∧ z<r/2)
  let S := P.filter (·≤r+1)
  have hnlo : 8≤n := le_min hN (by omega)
  have hnhi : n≤r+2 := min_le_right _ _
  have hnt : r+2≤2*n := by
    dsimp [n]
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] <;> omega
  have hW : W∈(Icc 7 (r/2-1)).powerset := by
    apply mem_powerset.mpr
    intro z hz
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨hlo,by omega⟩
  have hnext : (r<2*n-2) ↔ r<2*P.card-2 := by
    dsimp [n]
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] <;> omega
  have hnext' : decide (r<2*n-2)=decide (r<2*P.card-2) := by simp [hnext]
  have hS : sixPrefix r W (decide (r<2*n-2)) = S := by
    rw [hnext']
    exact sixPrefix_actual hd h0 hmax hrn hr₁ hrt hre hsmall
  have hsub : S⊆P := filter_subset _ _
  have hSwide : ∀ z∈P, z≤r+1 → z∈S := fun _ hz hzr => mem_filter.mpr ⟨hz,hzr⟩
  have hSlim : ∀ z∈S, z≤r+1 := fun _ hz => (mem_filter.mp hz).2
  have hprofile : sixProfile r n x y W := by
    unfold sixProfile
    rw [hS]
    refine ⟨hSwide _ (missing_succ_mem hd hbn (by decide) (by omega)) (by omega),?_,?_,
      ?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hh := hd j hj₁ (by omega)
      have hf : P.filter (·<2*j)=S.filter (·<2*j) := by
        dsimp [S]
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨hz₁,hz₂⟩
          exact ⟨⟨hz₁,by omega⟩,hz₂⟩
        · rintro ⟨⟨hz₁,_⟩,hz₂⟩
          exact ⟨hz₁,hz₂⟩
      rwa [← hf]
    · intro z hz
      have hzP := hmax z (hsub hz)
      have hz' := hSlim z hz
      dsimp [n]
      rcases le_total P.card (r+2) with h | h <;>
        simp [min_eq_left,min_eq_right,h] <;> omega
    · intro z hz hne₂ hne₆
      have he : z∈R P := by
        by_contra hn
        have hz' := mem_Ico.mp hz
        have hm : z∈lowMissing P := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz'.1,by omega⟩,hn⟩
        simp [hbshape] at hm
        omega
      obtain ⟨a,ha,b,hb,hne,heq⟩ := mem_R.mp he
      have hz' := (mem_Ico.mp hz).2
      exact mem_R.mpr ⟨a,hSwide _ ha (by omega),b,hSwide _ hb (by omega),hne,heq⟩
    · intro h
      rcases le_total P.card (r+2) with hle | hle
      · exact hxn (R_mono hsub (by simpa [n,min_eq_left hle] using h))
      · obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_R.mp h
        have ha' := hSlim a ha
        have hb' := hSlim b hb
        simp [n,min_eq_right hle] at hs
        omega
    · intro h
      rcases le_total P.card (r+2) with hle | hle
      · exact hyn (R_mono hsub (by simpa [n,min_eq_left hle] using h))
      · obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_R.mp h
        have ha' := hSlim a ha
        have hb' := hSlim b hb
        simp [n,min_eq_right hle] at hs
        omega
    · intro a ha had hac hne hne'
      obtain ⟨hal,hau⟩ := mem_Icc.mp ha
      have hcond : a+6<2*P.card-2+x ∧ 2*a≠2*P.card-2+x ∧
          2*a+(y-x)≠2*P.card-2+x := by
        rcases le_total P.card (r+2) with hle | hle
        · simp [n,min_eq_left hle] at hac hne hne'
          exact ⟨hac,hne,hne'⟩
        · omega
      have hyeq : 2*P.card-2+x+(y-x)=2*P.card-2+y := by omega
      have h' := missing_middle_step (x := a) (d := y-x) hd hbn hxn
        (hyeq.symm ▸ hyn) (by decide) hbt (by omega) (by omega) (by omega)
        hcond.1 hcond.2.1 hcond.2.2
      exact ⟨fun hh => hSwide _ (h'.mp (hsub hh)) had,
        fun hh => hSwide _ (h'.mpr (hsub hh)) hau⟩
    · intro z hz hzlo hzhi hzsum
      obtain ⟨hz₀,hz₁⟩ := mem_Icc.mp hz
      rcases le_total P.card (r+2) with hle | hle
      · simp [n,min_eq_left hle] at hzlo hzhi hzsum ⊢
        have h := missing_middle_pair_hit (x := z) hd hbn hxn (by decide) hbt
          (by omega) (by omega) (by omega) hzsum
        exact h.imp (fun h => hSwide _ h hz₁) (fun h => hSwide _ h (by omega))
      · exfalso
        simp [n,min_eq_right hle] at hzhi
        omega
    · intro z hz hzlo hzhi hzsum
      obtain ⟨hz₀,hz₁⟩ := mem_Icc.mp hz
      rcases le_total P.card (r+2) with hle | hle
      · simp [n,min_eq_left hle] at hzlo hzhi hzsum ⊢
        have h := missing_middle_pair_hit (x := z) hd hbn hyn (by decide) hbt
          (by omega) (by omega) (by omega) hzsum
        exact h.imp (fun h => hSwide _ h hz₁) (fun h => hSwide _ h (by omega))
      · exfalso
        simp [n,min_eq_right hle] at hzhi
        omega
  obtain ⟨hr18,hn12,hx2,hy5,hW7⟩ := htable r (mem_Icc.mpr ⟨hr₁,hrhi⟩) hre
    n (mem_Icc.mpr ⟨hnlo,hnhi⟩) hnt W hW hprofile
  have hNc : P.card=12 := by
    dsimp [n] at hn12
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] at hn12 <;> omega
  have h20 : 20∉P := fun h => hxn (mem_R.mpr ⟨4,h4,20,h,by decide,by omega⟩)
  have h21 : 21∉P := fun h => hxn (mem_R.mpr ⟨3,h3,21,h,by decide,by omega⟩)
  have hPs : P⊆S := by
    intro a ha
    have hM := hmax a ha
    have h₁ : a≠20 := fun h => h20 (h ▸ ha)
    have h₂ : a≠21 := fun h => h21 (h ▸ ha)
    exact hSwide a ha (by omega)
  have hSc : S.card=11 := by
    rw [← hS,hr18,hn12,hW7]
    decide
  have hcard := card_le_card hPs
  omega

end OMA.FL

-- Source B3_LocalTiny

namespace OMA.FL
open Finset

theorem local_tiny_strict {P : Finset ℕ} {l : ℕ} (hP : 2≤P.card) (hP' : P.card≤4)
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  by_cases hm : (lowMissing P).card≤1
  · exact local_at_most_one_strict hP hl hn hm
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1<(lowMissing P).card by omega)
  obtain ⟨b,hb,r,hr,hbr⟩ : ∃ b∈lowMissing P, ∃ r∈lowMissing P, b<r := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  have hbe := missing_even hd hbn hbt
  have hb₂ : b=2 := by omega
  have hr₆ : r=6 := by omega
  have hlow : (lowMissing P).card≤2 := by
    apply (card_le_card (t := ({2,6} : Finset ℕ)) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz₀,hzt,hzn⟩ := lowMissing_facts hz
    have hze := missing_even hd hzn hzt
    by_cases hz4 : z=4
    · have hug := missing_gap hd hzn hrn hz₀ (show z<r by omega) hrt
      omega
    · have hz' : z=2 ∨ z=6 := by omega
      simpa using hz'
  have h₂ : 2∉P := fun h => hbn (mem_R.mpr ⟨0,h0,2,h,by decide,by omega⟩)
  have h₃ : 3∈P := by
    have h := missing_half_mem hd hrn hr₀ hrt
    simpa [hr₆] using h
  have h₄ : 4∈P := by
    have hh := missing_pair_hit (x := 2) hd hrn hr₀ hrt (by omega)
    simpa [hr₆] using hh.resolve_left h₂
  have h₇ : 7∈R P := mem_R.mpr ⟨3,h₃,4,h₄,by decide,by decide⟩
  exact local_two_strict_of_extra hP hl hn hlow h₇ (by omega) (by omega)

end OMA.FL

-- Source B3_T2Engine

namespace OMA.FL
open Finset

theorem local_dense_2024_from (six : LocalSix) (A : Finset ℕ) (l : ℕ) (hk : 3≤A.card)
    (h0 : 0∈A) (hl : l∈A) (hlarge : 2*A.card≤l+2) (hd : LocallyDense A) :
    3*A.card-7 ≤ (R A).card ∧ ((R A).card=3*A.card-7 → localEqualityShape A) := by
  let P := A.erase l
  have hp : P.card=A.card-1 := card_erase_of_mem hl
  have hdP : DensePrefix P := densePrefix_erase hl hlarge hd
  have h0P : 0∈P := mem_erase.mpr ⟨by omega,h0⟩
  have hn : l∉P := notMem_erase l A
  have hi : insert l P=A := insert_erase hl
  have hleft : 2*P.card≤l := by omega
  rw [← hi]
  let B := lowMissing P
  have strict (h : 3*(insert l P).card-6 ≤ (R (insert l P)).card) :
      3*(insert l P).card-7 ≤ (R (insert l P)).card ∧
        ((R (insert l P)).card=3*(insert l P).card-7 → localEqualityShape (insert l P)) := by
    have hk' : 3≤(insert l P).card := by rwa [hi]
    exact ⟨by omega,fun he => by omega⟩
  by_cases hsmall : P.card≤4
  · exact strict (local_tiny_strict (by omega) hsmall hdP h0P hleft hn)
  by_cases hlow : B.card≤1
  · exact strict (local_at_most_one_strict (by omega) hleft hn hlow)
  by_cases hm : B.card=2
  · have hBn : B.Nonempty := card_pos.mp (by omega)
    let r := B.max' hBn
    have hr : r∈B := max'_mem _ _
    let C := B.erase r
    have hc : C.card=B.card-1 := card_erase_of_mem hr
    obtain ⟨b,hbC⟩ := card_pos.mp (show 0<C.card by omega)
    have hb : b∈B := mem_of_mem_erase hbC
    have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
    have hm' : (lowMissing P).card≤2 := hm.le
    exact ⟨local_at_most_two (by omega) hleft hn hm',
      local_equality_two_holes hdP h0P hn (by omega) hleft
        (dense_prefix_upper hdP (by omega)) hb hr hbr hm'⟩
  by_cases hmid : B.card=3 ∨ B.card=4
  · exact strict (local_three_or_four six hdP h0P hleft hn hmid)
  · exact strict (local_strict_five_holes hdP h0P hleft hn (show 5≤B.card by omega))

theorem T2_bound_from (six : LocalSix) : DenseBound := by
  intro A l hk h0 hl _ _ hd hl'
  exact (local_dense_2024_from six A l hk h0 hl hl' hd).1

theorem T2_equality_from (six : LocalSix) : DenseEquality := by
  intro A l hk h0 hl _ _ hd hl' he
  exact (local_dense_2024_from six A l hk h0 hl hl' hd).2 he

end OMA.FL

-- Source B3_T2

namespace OMA.FL

theorem T2_bound_proof : DenseBound :=
  T2_bound_from local_six_checked

theorem T2_equality_proof : DenseEquality :=
  T2_equality_from local_six_checked

end OMA.FL

open OMA.FL

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2.H3 := by
  intro hs hf hl A l hcard h0 htop hbound hg hgap hsecond
  have hTwo : TwoGapBound := by
    intro B d hk hz hd hdmax hgcd hdense
    have hc : B.card ≤ (Finset.range (d + 1)).card :=
      Finset.card_le_card (fun b hb ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hdmax b hb)))
    rw [Finset.card_range] at hc
    exact OMA.FL.B2.Wset_card_le_two hdmax (by omega) hdense
  have hDec : TwoGapDecomp := two_gap_decomp_proved
  apply T1_from_stage_parts T2_bound_proof T2_equality_proof hl hs
    (T3_r1_from_table hf hl hTwo hDec)
    (T3_r1_seven_from_table hf hs hTwo hDec)
    (T3_r2_from_table hf hTwo hDec) T3_r2_small
    A l hcard h0 htop hbound hg hgap
  intro a ha hne
  have := hsecond a ha hne
  omega
