import OMAStatements.S_oeis_a152009
import Mathlib

namespace OMA.S_oeis_a152009
open Classical Finset

theorem ss (f) (hi : (Set.range f)ᶜ.Infinite) : StrictMono (sieve f) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_of_le (Nat.nth_strictMono hi).le_apply

theorem sc (f) (hi : (Set.range f)ᶜ.Infinite) : (Set.range (sieve f))ᶜ.Infinite := by
  have he := Nat.nth_strictMono hi
  have h0 : f 0 < Nat.nth (· ∉ Set.range f) (f 0) :=
    he.le_apply.lt_of_ne fun h => Nat.nth_mem_of_infinite hi (f 0) ⟨0, h⟩
  have hs := ss f hi
  refine Set.infinite_of_forall_exists_gt fun a => ⟨sieve f (max a (f 0)) + 1, fun ⟨m, hm⟩ => ?_, ?_⟩
  · have := hs.le_apply (x := max a (f 0))
    rcases le_or_gt m (max a (f 0)) with h | h
    · have := hs.monotone h; omega
    · have := hs.monotone h
      have := he.add_le_nat (sieve f (max a (f 0)) - f 0) (f 0)
      rw [Nat.sub_add_cancel (by omega)] at this
      change _ + 1 ≤ _ at *
      omega
  · have := hs.le_apply (x := max a (f 0)); omega

theorem rp (f : ℕ → ℕ) (x) : #{n ∈ range x | n ∈ Set.range f} + Nat.count (· ∉ Set.range f) x = x := by
  simpa [Nat.count_eq_card_filter_range] using card_filter_add_card_filter_not (s := range x) (· ∈ Set.range f)

theorem rl (f) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite) (k) (hp : ∀ i ≤ k, f i = tri i) :
    tri (k+1) ≤ Nat.nth (· ∉ Set.range f) (tri k) + 1 := by
  have := card_le_card (show (range (k+1)).image f ⊆ {n ∈ range (tri k + k + 1) | n ∈ Set.range f} by
    intro z; simp; rintro i hi rfl; exact ⟨by have := hf.monotone hi; have := hp k le_rfl; omega, i, rfl⟩)
  rw [card_image_of_injective _ hf.injective, card_range] at this
  have := (Nat.count_le_iff_le_nth hi).1 (show Nat.count _ (tri k + k + 1) ≤ tri k by have := rp f (tri k + k + 1); omega)
  change _ + 2 ≤ _; omega

theorem re (f) (hf : StrictMono f) (hi : (Set.range f)ᶜ.Infinite) (k) (hp : ∀ i ≤ k, f i = tri i)
    (hn : tri (k+1) ≤ f (k+1)) : Nat.nth (· ∉ Set.range f) (tri k) + 1 = tri (k+1) := by
  have := card_le_card (show {n ∈ range (tri (k+1)) | n ∈ Set.range f} ⊆ (range (k+1)).image f by
    intro z; simp; rintro h i rfl; exact ⟨i, Nat.lt_succ_iff.1 (hf.lt_iff_lt.1 (h.trans_le hn)), rfl⟩)
  rw [card_image_of_injective _ hf.injective, card_range] at this
  have := rp f (tri (k+1))
  have : tri (k+1) = tri k + k + 2 := rfl
  exact le_antisymm (Nat.nth_lt_of_lt_count (by omega)) (rl f hf hi k hp)

theorem pp {f} (hf : StrictMono f) (hc : (Set.range f)ᶜ.Infinite) {k} (h : ∀ i ≤ k, f i = tri i) :
    ∀ i ≤ k, sieve f i = tri i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change Nat.nth _ (sieve f i) + 1 = _
    rw [ih (by omega)]
    exact re f hf hc i (fun j hj => h j (by omega)) (h (i+1) hi).ge

theorem sp (f) (hc : (Set.range f)ᶜ.Infinite) (k m) (hm : 2*k+1 ≤ m) : ∀ i ≤ k, (sieve^[m] f) i = tri i := by
  induction k generalizing m with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q+1 := ⟨m-1, by omega⟩
    rw [Function.iterate_succ_apply']
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    obtain ⟨q, rfl⟩ : ∃ q, m = q+2 := ⟨m-2, by omega⟩
    have h := ih q (by omega)
    have v : StrictMono (sieve^[q] f) ∧ (Set.range (sieve^[q] f))ᶜ.Infinite := by
      obtain ⟨q, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
      rw [Function.iterate_succ_apply']
      clear h ih hm
      induction q with
      | zero => exact ⟨ss _ hc, sc _ hc⟩
      | succ q ih => rw [Function.iterate_succ_apply']; exact ⟨ss _ ih.2, sc _ ih.2⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hf, hc⟩ := v
    have a := pp hf hc h
    have b := pp (ss _ hc) (sc _ hc) a
    intro i hle
    rcases hle.lt_or_eq with hlt | rfl
    · exact b i (by omega)
    · change Nat.nth _ (sieve _ k) + 1 = _
      rw [b k le_rfl]
      refine re _ (ss _ hc) (sc _ hc) k a ?_
      change _ ≤ Nat.nth _ (sieve (sieve^[q] f) k) + 1
      rw [a k le_rfl]
      exact rl _ hf hc k h

end OMA.S_oeis_a152009

open OMA.S_oeis_a152009 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152009.main := fun f hc k => ⟨2*k+1, fun m hm => by
  rw [sp f hc k m hm k le_rfl]
  have : ∀ k, (tri k + 1)*2 = (k+1)*(k+2) := fun k => by induction k <;> simp [tri] <;> linarith
  have := this k
  omega⟩
