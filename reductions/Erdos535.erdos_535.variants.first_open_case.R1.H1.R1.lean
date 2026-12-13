import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R1

/-!
Rainbow restriction and the word sunflower problem, following OpenAI,
"An exponential bound for sunflowers" (2026), Lean files ColorCount,
Transfer and FixedBase in https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/Sunflower.
We use natural letters directly and recover the core by intersecting all three sets.
-/

namespace OMA.R_Erdos535_erdos_535_variants_first_open_case_R1_H1_R1

/-- Random coloring makes a given set rainbow with probability k! / k^k ≥ 3⁻ᵏ. -/
def H1 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) →
    ∃ (c : ℕ → Fin k) (G : Finset (Finset ℕ)), G ⊆ F ∧
      (∀ A ∈ G, Function.Bijective (fun x : A => c x)) ∧ F.card ≤ 3 ^ k * G.card

/-- The alphabet-independent word bound. Each column of the three rows
must be constant or injective. -/
def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ (k : ℕ) (W : Finset (Fin k → ℕ)), D ^ k < W.card →
    ∃ w : Fin 3 → Fin k → ℕ, Function.Injective w ∧ (∀ i, w i ∈ W) ∧
      ∀ j, (∀ i t, w i j = w t j) ∨ Function.Injective (fun i => w i j)

theorem main : H1 → H2 → OMA.R_Erdos535_erdos_535_variants_first_open_case_R1.H1 := by
  classical
  rintro hcolor ⟨D, hD, hword⟩
  refine ⟨3 * D, by omega, ?_⟩
  intro k F hunif hlarge
  by_cases hk : k = 0
  · subst k
    have hsub : F ⊆ {∅} := by
      intro A hA
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hunif A hA))
    exact (hlarge.not_ge (by simpa using Finset.card_le_card hsub)).elim
  obtain ⟨c, G, hsub, hc, hsize⟩ := hcolor k (Nat.pos_of_ne_zero hk) F hunif
  let e (A : G) : (A.val : Type) ≃ Fin k := Equiv.ofBijective _ (hc A.val A.property)
  let code (A : G) (j : Fin k) : ℕ := ((e A).symm j).val
  have mem (A : G) (x : ℕ) : x ∈ A.val ↔ code A (c x) = x := by
    constructor
    · intro hx
      change ((e A).symm (e A ⟨x, hx⟩)).val = x
      rw [Equiv.symm_apply_apply]
    · intro hx
      exact hx ▸ ((e A).symm (c x)).property
  have hinj : Function.Injective code := by
    intro A B hab
    apply Subtype.ext
    ext x
    rw [mem, mem, hab]
  have hbig : D ^ k < (Finset.univ.image code).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    rw [mul_pow] at hlarge
    exact lt_of_mul_lt_mul_left (hlarge.trans_le hsize) (by positivity)
  obtain ⟨w, hw, hwmem, hcol⟩ := hword k _ hbig
  have liftWord (i : Fin 3) : ∃ A : G, code A = w i := by
    obtain ⟨A, _, hA⟩ := Finset.mem_image.mp (hwmem i)
    exact ⟨A, hA⟩
  choose A hA using liftWord
  let S (i : Fin 3) := (A i).val
  have hs (i : Fin 3) (x : ℕ) : x ∈ S i ↔ w i (c x) = x := by
    rw [← hA]
    exact mem _ _
  have hi : Function.Injective S := by
    intro i j hij
    apply hw
    rw [← hA, ← hA, show A i = A j from Subtype.ext hij]
  refine ⟨Finset.univ.image S, ?_, ?_, (S 0).filter (fun x => ∀ i, x ∈ S i), ?_⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact hsub (A i).property
  · simp [Finset.card_image_of_injective _ hi]
  · intro B hB C hC hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    ext x
    rw [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hy⟩
      have hx' := (hs i x).mp hx
      rcases hcol (c x) with hall | hd
      · have h (t : Fin 3) := (hs t x).mpr ((hall t i).trans hx')
        exact ⟨h 0, h⟩
      · exact (hne (congrArg S (hd (hx'.trans ((hs j x).mp hy).symm)))).elim
    · exact fun h => ⟨h.2 i, h.2 j⟩

end OMA.R_Erdos535_erdos_535_variants_first_open_case_R1_H1_R1
