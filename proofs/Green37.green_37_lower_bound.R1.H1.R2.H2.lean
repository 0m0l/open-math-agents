import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R2

/-!
Projection lemma: for `2 ≤ q ≤ N + 1` there is a set `S ⊆ ZMod q` of size at most `m(N, k)`
containing, for each nonzero `d`, a `k`-term progression with difference `d`.
Proof: take an optimal AP-cover `A ⊆ ℕ` (the set of cover sizes is nonempty, so `Nat.sInf_mem`
applies) and project it to `ZMod q`; a nonzero `d` has `d.val ∈ [1, N]`, and the cast of the
progression with difference `d.val` in `A` is a progression with difference `d` in the image.
-/

namespace Green37ProjH2

theorem cover_exists (N k : ℕ) :
    ∃ A : Finset ℕ, A.card = Green37.m N k ∧ Green37.IsAPCover (A : Set ℕ) N k := by
  have hne : { m | ∃ A : Finset ℕ, A.card = m ∧ Green37.IsAPCover (A : Set ℕ) N k }.Nonempty := by
    refine ⟨_, Finset.range (k * N + 1), rfl, ?_⟩
    intro d hd
    refine ⟨0, ((Finset.range k).image (fun i ↦ i * d) : Set ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt hi) hd.2)
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _
          (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd.1 h), Finset.card_range]
    · ext x; simp
  exact Nat.sInf_mem hne

end Green37ProjH2

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R2.H2 := by
  intro N q k hq hqN
  have : NeZero q := ⟨by omega⟩
  obtain ⟨A, hAcard, hA⟩ := Green37ProjH2.cover_exists N k
  refine ⟨A.image (fun n : ℕ ↦ (n : ZMod q)), ?_, ?_⟩
  · exact hAcard ▸ Finset.card_image_le
  · intro d hd
    have hv0 : d.val ≠ 0 := fun h ↦ hd ((ZMod.val_eq_zero d).mp h)
    have hvq : d.val < q := ZMod.val_lt d
    obtain ⟨a, s, hsA, hs⟩ := hA d.val ⟨by omega, by omega⟩
    refine ⟨(a : ZMod q), fun j hj ↦ ?_⟩
    have hmem : a + j • d.val ∈ s := by
      rw [hs.eq]
      exact ⟨j, by exact_mod_cast hj, rfl⟩
    refine Finset.mem_image.mpr ⟨a + j • d.val, hsA hmem, ?_⟩
    simp
