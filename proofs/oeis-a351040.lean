import OMAStatements.S_oeis_a351040
import Mathlib

/-!
Shorter version of the merged disproof (same counterexample x, y and certificate lemma). The
first-occurrence lemma uses `Finset.ssubset_iff_of_subset` in one step, the prime lists are certified with
`norm_num`, and the triple comparisons rewrite in one `rw`.
-/

namespace Counter
open OMA.S_oeis_a351040 Finset

private lemma same_label {α : Type} [DecidableEq α] (f : ℕ → α) (i j : ℕ) :
    rgs f (i+1) = rgs f (j+1) ↔ f (i+1) = f (j+1) := by
  let g := fun k => f (k+1)
  change ((range (first g i+1)).image g).card=((range (first g j+1)).image g).card ↔ g i=g j
  have spec (n : ℕ) : g (first g n)=g n := Nat.find_spec (p := fun k => g k=g n) _
  have least (m n : ℕ) (h : g m=g n) : first g n ≤ m := Nat.find_min' (p := fun k => g k=g n) _ h
  have growth (u v : ℕ) (h : first g u<first g v) :
      ((range (first g u+1)).image g).card < ((range (first g v+1)).image g).card := by
    refine card_lt_card ((ssubset_iff_of_subset (image_subset_image (range_mono (by omega)))).2
      ⟨g v, by simp; exact ⟨_, by omega, spec v⟩, by simp; intro m hm he; have := least m v he; omega⟩)
  refine ⟨fun h => ?_, fun e => by rw [Nat.le_antisymm (least _ i ((spec j).trans e.symm)) (least _ j ((spec i).trans e))]⟩
  rcases lt_trichotomy (first g i) (first g j) with h'|h'|h'
  · exact absurd h (growth _ _ h').ne
  · exact (spec i).symm.trans (h' ▸ spec j)
  · exact absurd h.symm (growth _ _ h').ne

private abbrev x : ℕ := 1575773496518793
private abbrev y : ℕ := 1689439791457775
private def L : List ℕ := [3,11,11,11,11,11,13,13,23,23,191,191]
private def M : List ℕ := [5,5,7,7,23,23,23,23,23,47,47,97]

private lemma cert (n : ℕ) (l : List ℕ) (hp : l.prod=n) (hpr : ∀ p ∈ l, Nat.Prime p)
    (hs : l.Pairwise (· ≤ ·)) (ho : l.filter (fun p => p≠2)=l) : primes n=l := by
  have he := List.Perm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted n).pairwise
    (Nat.primeFactorsList_unique hp hpr)
  simpa only [primes,←he] using ho

private lemma lx : primes x=L := cert _ _ (by decide) (by norm_num [L]) (by decide) (by decide)
private lemma my : primes y=M := cert _ _ (by decide) (by norm_num [M]) (by decide) (by decide)

private lemma raw_original : original x=original y := by
  rw [original, original, lx, my, show exponents L = exponents M by decide +kernel,
    show oddSigma L = oddSigma M by decide, show fullProduct L = fullProduct M by decide +kernel]

private lemma raw_current : current x≠current y := fun h =>
  (by decide : plusProduct L≠plusProduct M) (by simpa [current, lx, my] using congrArg (·.2.1) h)

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351040.main) := by
  intro h
  have hs := (Counter.same_label OMA.S_oeis_a351040.original
    (Counter.x-1) (Counter.y-1)).mpr Counter.raw_original
  rw [←h _ (by decide), ←h _ (by decide)] at hs
  exact Counter.raw_current ((Counter.same_label _ _ _).mp hs)
