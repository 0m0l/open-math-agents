import OMAStatements.S_oeis_a398720

-- Problem: A398720, T(n, n(n-1)/2) = n! for odd n (complements are permutation matrices).
-- Andrew R. Epstein gave the complement argument. The original Lean proof is by @bnb9001.
-- OpenAI Codex and @follperson simplified the bijection using finite surjectivity.

namespace OMA_A398720_Proof

open Finset OMA.S_oeis_a398720

theorem totOnes_eq_sum {n : ℕ} (M : Fin n → Fin n → Bool) : totOnes M = ∑ i, rowOnes M i := by
  unfold totOnes rowOnes
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter]

/-- the matrix of a permutation's complement -/
def pm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → Bool := fun i j => decide (σ i ≠ j)

theorem row_pm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : rowOnes (pm σ) i = n - 1 := by
  unfold rowOnes pm
  have : (univ.filter fun j => decide (σ i ≠ j) = true) = univ.erase (σ i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_erase, ne_eq, and_true]
    constructor <;> intro h h' <;> exact h h'.symm
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem col_pm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : colOnes (pm σ) j = n - 1 := by
  unfold colOnes pm
  have : (univ.filter fun i => decide (σ i ≠ j) = true) = univ.erase (σ.symm j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_erase, ne_eq, and_true]
    constructor
    · intro h hi; apply h; rw [hi]; simp
    · intro h hi; apply h; rw [← hi]; simp
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem pm_injective {n : ℕ} : Function.Injective (pm (n := n)) := by
  intro σ τ h
  ext i
  have := congrFun (congrFun h i) (σ i)
  simp only [pm, ne_eq, not_true_eq_false, decide_false] at this
  have h2 : ¬ (τ i ≠ σ i) := by simpa using this.symm
  push Not at h2
  rw [h2]

theorem even_sub_one {n : ℕ} (hn : Odd n) : Even (n - 1) := by
  rcases hn with ⟨t, rfl⟩; exact ⟨t, by omega⟩

/-- In a line of odd length, even parity leaves at least one zero. -/
private lemma line_bound {n : ℕ} (hn : Odd n) (f : Fin n → Bool)
    (he : Even (univ.filter fun j => f j = true).card) :
    (univ.filter fun j => f j = true).card ≤ n-1 := by
  have h : (univ.filter fun j => f j = true).card ≤ n := by
    simpa using card_filter_le univ (fun j => f j = true)
  obtain ⟨t, ht⟩ := he
  obtain ⟨k, hk⟩ := hn
  omega

theorem surj {n : ℕ} (hn : Odd n) (M : Fin n → Fin n → Bool)
    (htot : totOnes M = n * (n - 1)) (hr : ∀ i, Even (rowOnes M i))
    (hc : ∀ j, Even (colOnes M j)) : ∃ σ : Equiv.Perm (Fin n), pm σ = M := by
  have row_bound (i : Fin n) : rowOnes M i ≤ n-1 := line_bound hn (M i) (hr i)
  have hs : ∑ i, rowOnes M i = ∑ _ : Fin n, (n-1) := by
    simpa [← totOnes_eq_sum] using htot
  have row_full (i : Fin n) : rowOnes M i = n-1 :=
    (sum_eq_sum_iff_of_le fun j _ => row_bound j).mp hs i (mem_univ i)
  have hn0 : 0 < n := hn.pos
  have unique_missing (i : Fin n) : (univ.filter fun j => M i j = false).card = 1 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => M i j = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    change rowOnes M i + _ = n at h
    rw [row_full] at h
    omega
  choose f hf using fun i => card_eq_one.mp (unique_missing i)
  have zero_iff (i j : Fin n) : M i j = false ↔ j = f i := by
    simpa using congrArg (fun s => j ∈ s) (hf i)
  -- Every column is hit, since an all-one column would have odd weight.
  have onto : Function.Surjective f := by
    intro j
    by_contra! h
    have hcol : colOnes M j = n := by
      have hall (i : Fin n) : M i j = true := by
        have hf : M i j ≠ false := fun e => h i ((zero_iff i j).mp e).symm
        simpa only [Bool.not_eq_false] using hf
      simp [colOnes, hall]
    have hp := hcol ▸ hc j
    obtain ⟨s, hs⟩ := hp
    obtain ⟨r, hr⟩ := hn
    omega
  let σ := Equiv.ofBijective f onto.bijective_of_finite
  refine ⟨σ, ?_⟩
  funext i j
  change decide (f i ≠ j) = M i j
  by_cases hj : j = f i
  · simp [hj, (zero_iff i (f i)).mpr rfl]
  · have hval : M i j = true := by
      simpa only [Bool.not_eq_false] using (zero_iff i j).not.mpr hj
    simp [hval, Ne.symm hj]

end OMA_A398720_Proof

open Finset OMA.S_oeis_a398720 OMA_A398720_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a398720.main := by
  intro n hn
  unfold T
  have hev : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have : Even (n * (n - 1)) := (even_sub_one hn).mul_left n
    obtain ⟨t, ht⟩ := this; omega
  have hset : (univ.filter fun M : Fin n → Fin n → Bool =>
      totOnes M = 2 * (n * (n - 1) / 2) ∧ (∀ i, Even (rowOnes M i)) ∧ ∀ j, Even (colOnes M j)) =
      (univ : Finset (Equiv.Perm (Fin n))).image pm := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact surj hn M (h1.trans hev) h2 h3
    · rintro ⟨σ, rfl⟩
      refine ⟨?_, fun i => by rw [row_pm]; exact even_sub_one hn,
        fun j => by rw [col_pm]; exact even_sub_one hn⟩
      rw [hev, totOnes_eq_sum]
      simp [row_pm]
  rw [hset, card_image_of_injective _ pm_injective, card_univ, Fintype.card_perm, Fintype.card_fin]
