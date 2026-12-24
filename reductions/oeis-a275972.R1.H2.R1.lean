import OMAReductions.R_oeis_a275972_R1

-- Reduction oeis-a275972.R1.H2.R1: missing midpoint, then the first even boundary.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a275972_R1_H2_R1

private def strictSums (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

private def candidates (n : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
    fun s => 4 < s.card)

private def sums (s : Finset ℕ) : Finset ℕ := s.powerset.image (fun A => A.sum id)

private theorem mem_sums {s : Finset ℕ} {a : ℕ} :
    a ∈ sums s ↔ ∃ A ⊆ s, A.sum id = a := by
  simp [sums, Finset.mem_image]

private theorem dataOfMem {n : ℕ} {s : Finset ℕ} (hs : s ∈ candidates n) :
    s ⊆ Finset.Icc 1 n ∧ s.sum id = n ∧ strictSums s ∧ 4 < s.card := by
  rcases Finset.mem_filter.mp hs with ⟨hs, hc⟩
  rcases Finset.mem_filter.mp hs with ⟨hs, ht, hi⟩
  exact ⟨Finset.mem_powerset.mp hs, ht, hi, hc⟩

private theorem sum_le {a b : Finset ℕ} (h : a ⊆ b) : a.sum id ≤ b.sum id :=
  Finset.sum_le_sum_of_subset h

private theorem sumsCard (s : Finset ℕ) (hs : strictSums s) :
    (sums s).card = 2 ^ s.card := by
  unfold sums
  rw [Finset.card_image_iff.mpr hs, Finset.card_powerset]

private theorem trimmed {s : Finset ℕ} {n : ℕ} (ht : s.sum id = n)
    (he : Even n) (hn : 0 < n) (hs : strictSums s) :
    sums s ⊆ (Finset.range (n + 1)).erase (n / 2) := by
  intro a ha
  obtain ⟨A, hA, hsum⟩ := mem_sums.mp ha
  have hale := (sum_le hA).trans_eq ht
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩
  intro heq
  have : A.sum id = (s \ A).sum id := by
    have hsplit : (s \ A).sum id + A.sum id = n := (Finset.sum_sdiff hA).trans ht
    rw [hsum, heq] at hsplit ⊢
    obtain ⟨k, hk⟩ := he
    omega
  have e := hs A (Finset.mem_powerset.mpr hA) (s \ A)
    (Finset.mem_powerset.mpr Finset.sdiff_subset) this
  have hz : A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (Finset.mem_sdiff.mp (e ▸ hx)).2 hx
  simp [hz] at hsum
  obtain ⟨k, hk⟩ := he
  omega

private theorem have32 {n : ℕ} (he : Even n) (hn : 0 < n)
    {s : Finset ℕ} (hs : s ∈ candidates n) : 32 ≤ n := by
  obtain ⟨_, ht, hi, hc⟩ := dataOfMem hs
  have hc' := Finset.card_le_card (trimmed ht he hn hi)
  rw [sumsCard _ hi, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
      Finset.card_range] at hc'
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 5 ≤ s.card)).trans (by omega)

private theorem grow {s T : Finset ℕ} {m : ℕ}
    (hs : strictSums s) (hT : T ⊆ s)
    (hsmall : T.sum id < m) (hprev : ∀ a : Fin m, ∃ B ∈ T.powerset, B.sum id = a.val)
    (hm : m ∈ sums s) : m ∈ s := by
  obtain ⟨A, hA, ha⟩ := mem_sums.mp hm
  by_contra! hnot
  have hsub : A ⊆ T := by
    intro x hx
    have hle : x ≤ m := by
      have := sum_le (Finset.singleton_subset_iff.mpr hx)
      rw [ha] at this
      simpa using this
    have hlt : x < m := lt_of_le_of_ne hle (fun e => hnot (e ▸ hA hx))
    obtain ⟨B, hB, hsum⟩ := hprev ⟨x, hlt⟩
    have hBs := (Finset.mem_powerset.mp hB).trans hT
    have he : ({x} : Finset ℕ) = B := hs _ (Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr (hA hx))) _ (Finset.mem_powerset.mpr hBs)
      (by simpa using hsum.symm)
    exact (Finset.mem_powerset.mp hB) (he ▸ Finset.mem_singleton_self x)
  have hz := sum_le hsub
  omega

private theorem sums32 {s : Finset ℕ} (hs : s ∈ candidates 32) :
    sums s = (Finset.range 33).erase 16 := by
  obtain ⟨_, ht, hi, hc⟩ := dataOfMem hs
  have hinc : sums s ⊆ (Finset.range 33).erase 16 :=
    trimmed (n := 32) ht (by decide) (by decide) hi
  apply Finset.eq_of_subset_of_card_le hinc
  have hcount : ((Finset.range 33).erase 16).card = 32 := by decide
  rw [hcount, sumsCard _ hi]
  exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 5 ≤ s.card)

set_option maxRecDepth 4096 in
private theorem unique32 {s : Finset ℕ} (hs : s ∈ candidates 32) :
    s = {1, 2, 4, 8, 17} := by
  obtain ⟨_, htotal, strict, _⟩ := dataOfMem hs
  have present (a : ℕ) (ha : a < 16) : a ∈ sums s := by
    rw [sums32 hs]
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have one : 1 ∈ s := grow strict (T := ∅) (by simp) (by decide)
    (by decide +kernel) (present 1 (by decide))
  have two : 2 ∈ s := grow strict (T := {1}) (by simpa using one) (by decide)
    (by decide +kernel) (present 2 (by decide))
  have four : 4 ∈ s := grow strict (T := {1,2})
    (Finset.insert_subset one (Finset.singleton_subset_iff.mpr two)) (by decide)
    (by decide +kernel) (present 4 (by decide))
  have eight : 8 ∈ s := grow strict (T := {1,2,4})
    (Finset.insert_subset one (Finset.insert_subset two (Finset.singleton_subset_iff.mpr four)))
    (by decide) (by decide +kernel) (present 8 (by decide))
  let T : Finset ℕ := {1, 2, 4, 8}
  have hT : T ⊆ s := Finset.insert_subset one (Finset.insert_subset two
    (Finset.insert_subset four (Finset.singleton_subset_iff.mpr eight)))
  have hbig : ∀ a ∈ s \ T, 17 ≤ a := by
    intro a ha
    obtain ⟨has, han⟩ := Finset.mem_sdiff.mp ha
    have hsingleton : ({a} : Finset ℕ) ⊆ s := Finset.singleton_subset_iff.mpr has
    have hmid : a ≠ 16 := by
      have hpa : a ∈ sums s := mem_sums.mpr ⟨{a}, hsingleton, by simp⟩
      rw [sums32 hs] at hpa
      exact (Finset.mem_erase.mp hpa).1
    by_contra! hh
    have small : ∀ b : Fin 16, ∃ B ∈ T.powerset, B.sum id = b.val := by
      unfold T
      decide +kernel
    obtain ⟨B, hB, hsum⟩ := small ⟨a, by omega⟩
    have he : ({a} : Finset ℕ) = B := strict _ (Finset.mem_powerset.mpr hsingleton) _
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans hT))
      (by simpa using hsum.symm)
    exact han ((Finset.mem_powerset.mp hB) (he ▸ Finset.mem_singleton_self a))
  have hsum : (s \ T).sum id = 17 := by
    have hsplit : (s \ T).sum id + T.sum id = 32 := (Finset.sum_sdiff hT).trans htotal
    have hval : T.sum id = 15 := by decide
    rw [hval] at hsplit
    omega
  have himp : ∀ a ∈ s \ T, a = 17 := by
    intro a ha
    have hle := sum_le (Finset.singleton_subset_iff.mpr ha)
    rw [hsum] at hle
    have hle' : a ≤ 17 := by simpa using hle
    exact le_antisymm hle' (hbig a ha)
  have heq : s \ T = {17} := by
    apply Finset.Subset.antisymm (fun a ha => Finset.mem_singleton.mpr (himp a ha))
    intro a ha
    have hn : (s \ T).Nonempty := by
      by_contra! he
      rw [he] at hsum
      simp at hsum
    obtain ⟨b,hb⟩ := hn
    rw [(Finset.mem_singleton.mp ha).trans (himp b hb).symm]
    exact hb
  calc
    s = (s \ T) ∪ T := (Finset.sdiff_union_of_subset hT).symm
    _ = {1, 2, 4, 8, 17} := by rw [heq]; decide

set_option maxRecDepth 8192 in
private theorem witness33 : ({1,2,4,8,18} : Finset ℕ) ∈ candidates 33 := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by decide +kernel), by decide,
    by decide +kernel⟩, by decide⟩

private theorem base {n : ℕ} (he : Even n) (hn : 0 < n) (h : n ≤ 32) :
    (candidates n).card ≤ (candidates (n+1)).card := by
  rcases eq_or_lt_of_le h with rfl | hl
  · have hg : (candidates 32).card ≤ 1 := by
      simpa using Finset.card_le_card
        (show candidates 32 ⊆ {{1,2,4,8,17}} from fun _ hs =>
          Finset.mem_singleton.mpr (unique32 hs))
    exact hg.trans (Finset.card_pos.mpr ⟨_, witness33⟩)
  · have hz : candidates n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact (not_le_of_gt hl) (have32 he hn hs)
    simp [hz]

def H1 : Prop := ∀ n : ℕ, 32 < n → n % 4 = 0 →
    (((Finset.Icc 1 n).powerset.filter (fun s =>
      s.sum id = n ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter fun s => 4 < s.card).card ≤
    (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
      s.sum id = n+1 ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter fun s => 4 < s.card).card

def H2 : Prop := ∀ n : ℕ, 32 < n → n % 4 = 2 →
    (((Finset.Icc 1 n).powerset.filter (fun s =>
      s.sum id = n ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter fun s => 4 < s.card).card ≤
    (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
      s.sum id = n+1 ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter fun s => 4 < s.card).card

theorem main : H1 → H2 → OMA.R_oeis_a275972_R1.H2 := by
  intro h0 h2 n hEven hp
  by_cases hl : n ≤ 32
  · exact base hEven hp hl
  · have hm : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨z,hz⟩ := hEven; omega
    exact hm.elim (h0 n (by omega)) (h2 n (by omega))

end OMA.R_oeis_a275972_R1_H2_R1
