import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1

-- Credit: @NathanNT
open Erdos142 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R99.H2.R1.H2.lean#L9-L25 (via LTS Wiki)
private lemma exists_extremal_apfree (k N : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ B.card = r k N := by
  let E : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, card_empty⟩
    intro t ht ⟨a, d, hcard, _⟩
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    rw [ht0, ENat.card_coe_set_eq, Set.encard_empty] at hcard
    have hk0 : k = 0 := by exact_mod_cast hcard.symm
    simp [hk0]
  have hfin : E.Finite := by
    refine (Set.finite_le_nat N).subset ?_
    rintro _ ⟨S, hS, _, rfl⟩
    calc S.card ≤ (Finset.Icc 1 N).card := card_le_card hS
      _ = N := by simp
  rcases Nat.sSup_mem hne hfin.bddAbove with ⟨B, hB, hfree, hcard⟩
  exact ⟨B, hB, hfree, hcard⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R3.H1.lean#L161-L178 (via LTS Wiki)
private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

-- Translate each occupied interval back to [1,N] by subtracting its offset.
private lemma interval_bound {k N : ℕ} {A : Finset ℕ}
    (free : (A : Set ℕ).IsAPOfLengthFree k) (t : ℕ) :
    (A ∩ Icc (t+1) (t+N)).card ≤ r k N := by
  let B := A ∩ Icc (t+1) (t+N)
  let C := B.image (fun x => x - t)
  have incl : C ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (mem_inter.mp hy).2
    exact mem_Icc.mpr (by omega)
  have hf : (C : Set ℕ).IsAPOfLengthFree k := by
    intro U hU h
    apply apFree_translate t free U _ h
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show x ∈ C from hU hx)
    have hyt := (mem_Icc.mp (mem_inter.mp hy).2).1
    change y - t + t ∈ A
    rw [Nat.sub_add_cancel (by omega)]
    exact (mem_inter.mp hy).1
  have he : C.card = B.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have hxt := (mem_Icc.mp (mem_inter.mp (show x ∈ B from hx)).2).1
    have hyt := (mem_Icc.mp (mem_inter.mp (show y ∈ B from hy)).2).1
    change x - t = y - t at h
    omega
  change B.card ≤ r k N
  rw [← he]
  exact le_csSup (s := {Finset.card S | (S) (_ : S ⊆ Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}) (by
      refine ⟨(Icc 1 N).card, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      exact card_le_card hS) ⟨C, incl, hf, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H1 := by
  intro k N _ hN
  obtain ⟨A, hA, free, size⟩ := exists_extremal_apfree k (N ^ 2)
  refine ⟨A, free, ?_, ?_⟩
  · let block := fun x : ℕ => (x - 1) / N
    have maps : (A : Set ℕ).MapsTo block (range N) := by
      intro x hx
      obtain ⟨lo, hi⟩ := mem_Icc.mp (hA hx)
      rw [pow_two] at hi
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr (by omega))
    rw [← size, card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro i _
    congr 1
    ext x
    simp only [mem_filter, mem_inter, mem_Icc]
    apply and_congr_right
    intro hx
    have lo : 1 ≤ x := (mem_Icc.mp (hA hx)).1
    have eq : block x = i ↔ i ≤ block x ∧ block x < i + 1 := by omega
    rw [eq, show block x = (x - 1) / N from rfl, Nat.le_div_iff_mul_le hN,
      Nat.div_lt_iff_lt_mul hN]
    omega
  · intro i _
    rw [Nat.add_mul, one_mul]
    exact interval_bound free (i*N)
