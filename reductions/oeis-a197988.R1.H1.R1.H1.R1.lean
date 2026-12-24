-- Credit: @MBimrose
import OMAReductions.R_oeis_a197988_R1_H1_R1
import Mathlib
/-!
# A197988: the finiteness step `R1.H1.R1.H1`, reduced to a dart bound and existence

`OMA.R_oeis_a197988_R1_H1_R1.H1` asks, for every `n > 0`, for both
`Nonempty (Classes (boundary n))` and `Finite (Classes (boundary n))`.

This file separates the two, and replaces finiteness by the geometric input that
actually forces it:

* `H1` — a **uniform dart bound**: for each `n > 0` there is `N` with
  `M.size ≤ N` for every rotation system `M` that is a patch with rim `boundary n`;
* `H2` — **existence**: for each `n > 0` at least one marked class exists.

The substantive construction proved here is `size bound → Finite (Classes word)`:
a `MapData` of size `≤ N` is the dependent sum of the frames
`Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Fin k` over the finitely many `k ≤ N`
(`frameEquiv`), `IsPatch` cuts a finite type down to a finite subtype
(`finite_patches`), and `Classes` is the image of that subtype under `Quot.mk`
(`finite_of_size_bound`, via `Finite.of_surjective`).  So the geometric dart bound
is sufficient on its own; nothing about the patch count is used.
-/
namespace OMA.R_oeis_a197988_R1_H1_R1_H1_R1
open OMA.S_oeis_a197988
noncomputable section

/-- `MapData` with `size ≤ N` is the dependent sum of the frames of size `k ≤ N`. -/
private def frameEquiv (N : ℕ) :
    {M : MapData // M.size ≤ N} ≃
      Σ k : {k : ℕ // k ≤ N}, Equiv.Perm (Fin k.1) × Equiv.Perm (Fin k.1) × Fin k.1 where
  toFun M := ⟨⟨M.1.size, M.2⟩, M.1.flip, M.1.turn, M.1.root⟩
  invFun x := ⟨⟨x.1.1, x.2.1, x.2.2.1, x.2.2.2⟩, x.1.2⟩
  left_inv := by rintro ⟨⟨s, f, t, r⟩, h⟩; simp
  right_inv := by rintro ⟨⟨s, h⟩, f, t, r⟩; simp

private instance finite_index (N : ℕ) : Finite {k : ℕ // k ≤ N} :=
  Finite.of_injective (fun k => (⟨k.1, by omega⟩ : Fin (N + 1)))
    (fun a b h => Subtype.ext (by simpa using congrArg (fun x : Fin (N + 1) => x.1) h))

private theorem finite_size_le (N : ℕ) : Finite {M : MapData // M.size ≤ N} :=
  Finite.of_injective (frameEquiv N) (frameEquiv N).injective

private theorem finite_patches (word : List ℕ) (N : ℕ)
    (h : ∀ M : MapData, IsPatch word M → M.size ≤ N) :
    Finite {M : MapData // IsPatch word M} := by
  haveI := finite_size_le N
  exact Finite.of_injective (fun P : {M : MapData // IsPatch word M} =>
      (⟨P.1, h P.1 P.2⟩ : {M : MapData // M.size ≤ N}))
    (fun a b hab => by
      have h' : a.1 = b.1 := congrArg (fun x : {M : MapData // M.size ≤ N} => x.1) hab
      exact Subtype.ext h')

/-- A uniform dart-count bound implies finiteness of the marked classes. -/
theorem finite_of_size_bound (word : List ℕ) (N : ℕ)
    (h : ∀ M : MapData, IsPatch word M → M.size ≤ N) : Finite (Classes word) := by
  haveI := finite_patches word N h
  refine Finite.of_surjective
    (Quot.mk (fun P Q : {M : MapData // IsPatch word M} => Isomorphic P.val Q.val)) ?_
  intro q
  exact Quot.inductionOn q (fun P => ⟨⟨P.1, P.2⟩, rfl⟩)

/-- H1: a uniform bound on the number of darts of a patch with rim `boundary n`
(the geometric content that forces finiteness). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ M : MapData, IsPatch (boundary n) M → M.size ≤ N

/-- H2: at every size at least one marked class exists. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Nonempty (Classes (boundary n))

/-- Reduction of the finiteness step: a dart bound plus existence give `Nonempty ∧ Finite`. -/
theorem main : H1 → H2 → OMA.R_oeis_a197988_R1_H1_R1.H1 := by
  intro hbound hnonempty n hn
  exact ⟨hnonempty n hn,
    finite_of_size_bound (boundary n) (Classical.choose (hbound n hn))
      (Classical.choose_spec (hbound n hn))⟩

end

end OMA.R_oeis_a197988_R1_H1_R1_H1_R1
