import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R1

open Nat Erdos141

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_eleven_R1.H1 := by
  rintro ⟨p, k, _, hk, hprime, hgap⟩
  let d := 2310 * k
  have hd : 0 < d := by positivity
  have hcount : ∀ n < 11, Nat.count Nat.Prime (p + n * d) = Nat.count Nat.Prime p + n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : p + n * d < p + (n + 1) * d := by nlinarith
      have h1 : Nat.count Nat.Prime (p + n * d + 1) = Nat.count Nat.Prime (p + n * d) + 1 := by
        rw [Nat.count_succ, if_pos (hprime n (by omega))]
      have h2 : Nat.count Nat.Prime (p + (n + 1) * d) = Nat.count Nat.Prime (p + n * d + 1) +
          Nat.count (fun m => Nat.Prime (p + n * d + 1 + m)) (p + (n + 1) * d - (p + n * d + 1)) := by
        rw [← Nat.count_add]
        congr 1
        omega
      have h3 : Nat.count (fun m => Nat.Prime (p + n * d + 1 + m)) (p + (n + 1) * d - (p + n * d + 1)) = 0 := by
        rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm
        rw [Finset.mem_range] at hm
        exact hgap n (by omega) _ (by dsimp [d]; omega) (by dsimp [d] at hm ⊢; rw [add_mul, one_mul] at hm ⊢; omega)
      rw [h2, h1, h3, ih (by omega)]
      omega
  set s : Set ℕ := {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (11 : ℕ∞), p + n • d = x} with hs
  have hinj : Function.Injective (fun n : ℕ => p + n * d) := by
    intro a b hab
    have : a * d = b * d := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hsF : s = ((Finset.range 11).image (fun n : ℕ => p + n * d) : Set ℕ) := by
    ext x
    simp only [hs, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hcard : ENat.card s = (11 : ℕ∞) := by
    rw [hsF]
    change Set.encard _ = _
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
    simp
  refine ⟨s, ⟨p, d, hcard, rfl⟩, ⟨Nat.count Nat.Prime p, hcard, ?_⟩⟩
  ext x
  simp only [hs, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < 11 := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < 11 := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]
