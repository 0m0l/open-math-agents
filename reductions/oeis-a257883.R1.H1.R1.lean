import OMAReductions.R_oeis_a257883_R1

/-!
A height-counting reduction for positive differences in Kimberling's walk.
Count a label as a record if all smaller positive labels have already appeared.
A descent is counted at its source. The two proposed bounds are open.

If a positive step h is absent, then each record v > h has an earlier
visit to v - h. From there v would have been admissible. Unless the
walk descends, its step is in [1,h-1], and each such exception occurs at
most once. Thus the record count through X is at most the number of descent sources
through X-h plus 2h-1.

Related argument: Andreas Floros, https://arxiv.org/abs/2610.15860,
pairs ascent and descent vertices for unused absolute differences.
Here -h may already be used, so we instead start from the earlier visit
to v-h guaranteed by a record and only test the forward step +h.

Sources: https://oeis.org/A257883 and KoaOkano's parent reduction
https://github.com/lefttosolve2/open-math-agents/pull/101249
The elementary history and freshness facts are reproved locally since
the analogous lemmas in the parent are private.
-/

namespace OMA.R_oeis_a257883_R1_H1_R1

open OMA.S_oeis_a257883 Finset

private theorem past (f : ℕ → ℤ) (L : ℕ → List ℤ) (h₀ : L 0 = [f 0])
    (hs : ∀ n, L (n+1) = f (n+1) :: L n) (n : ℕ) (z : ℤ) :
    z ∈ L n ↔ ∃ i ≤ n, f i = z := by
  induction n with
  | zero => simp [h₀, eq_comm]
  | succ n ih =>
    rw [hs, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨i, hi, he⟩)
      · exact ⟨_, le_rfl, he.symm⟩
      · exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i = n+1
      · exact Or.inl (h ▸ he.symm)
      · exact Or.inr ⟨i, by omega, he⟩

private theorem greedy (a d : ℤ) (n : ℕ) :
    IsLeast {t : ℤ | -x a d n < t ∧ t ∉ (state a d n).2 ∧
      x a d n + t ∉ (state a d n).1} (y a d (n+1)) := by
  let S := {t : ℤ | -x a d n < t ∧ t ∉ (state a d n).2 ∧
    x a d n + t ∉ (state a d n).1}
  have lo : BddBelow S := ⟨-x a d n, fun _ ht => ht.1.le⟩
  obtain ⟨b, hb⟩ := (state a d n).1.finite_toSet.bddAbove
  obtain ⟨c, hc⟩ := (state a d n).2.finite_toSet.bddAbove
  let t := max c (max 0 b - x a d n) + 1
  have big : -x a d n < t ∧ c < t ∧ b < x a d n + t := by unfold t; omega
  have ne : S.Nonempty := ⟨t, big.1, fun ht => big.2.1.not_ge (hc ht),
    fun ht => big.2.2.not_ge (hb ht)⟩
  change IsLeast S (sInf S)
  exact ⟨Int.csInf_mem ne lo, fun _ ht => csInf_le lo ht⟩

private theorem unique_visit (f : ℕ → ℤ) (L : ℕ → List ℤ) (h₀ : L 0 = [f 0])
    (hs : ∀ n, L (n+1) = f (n+1) :: L n) (fresh : ∀ n, f (n+1) ∉ L n) :
    Function.Injective f := by
  have aux (i j : ℕ) (hlt : i < j) (he : f i = f j) : False := by
    cases j with
    | zero => omega
    | succ j => exact fresh j ((past f L h₀ hs j _).mpr ⟨i, by omega, he⟩)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => aux j i h he.symm) (le_of_not_gt fun h => aux i j h he)

/-- Fewer than h distinct positive labels v can have a nondecreasing
departure from v-h before the visit to v, with h still missing through
that departure. The time cutoffs are local and can vary with v. -/
private theorem early_pairs (a d h : ℤ) (hh : 0 < h) (E : Finset ℤ)
    (hp : ∀ v ∈ E, 0 < v ∧ ∃ j i : ℕ, j < i ∧ x a d j + h = v ∧ x a d i = v ∧
      0 ≤ y a d (j+1) ∧ ∀ k ≤ j+1, y a d k ≠ h) :
    (E.card : ℤ) < h := by
  classical
  have ix := unique_visit (x a d) (fun n => (state a d n).1) rfl (fun _ => rfl)
    (fun n => (greedy a d n).1.2.2)
  have iy := unique_visit (y a d) (fun n => (state a d n).2) rfl (fun _ => rfl)
    (fun n => (greedy a d n).1.2.1)
  let f := fun j : ℕ => y a d (j+1)
  have hf : Function.Injective f := fun _ _ he => Nat.succ.inj (iy he)
  let recover := fun t => x a d (Function.invFun f t) + h
  have sub : E ⊆ (Icc 1 (h-1)).image recover := by
    intro v hv
    obtain ⟨vp, j, i, hj, ej, ei, up, miss⟩ := hp v hv
    have fresh : v ∉ (state a d j).1 := by
      intro hv'
      obtain ⟨k, hk, ek⟩ := (past (x a d) (fun n => (state a d n).1) rfl
        (fun _ => rfl) j v).mp hv'
      have := ix (ek.trans ei.symm)
      omega
    have free : h ∉ (state a d j).2 := by
      intro hm
      obtain ⟨k, hk, ek⟩ := (past (y a d) (fun n => (state a d n).2) rfl
        (fun _ => rfl) j h).mp hm
      exact miss k (by omega) ek
    have yl : y a d (j+1) ≤ h := by
      apply (greedy a d j).2
      exact ⟨by omega, free, by rwa [ej]⟩
    have nz : y a d (j+1) ≠ 0 := by
      intro z
      have he : x a d (j+1) = x a d j + y a d (j+1) := rfl
      rw [z, add_zero] at he
      exact Nat.succ_ne_self j (ix he)
    refine mem_image.mpr ⟨f j, mem_Icc.mpr ?_, ?_⟩
    · have := miss (j+1) le_rfl
      unfold f
      omega
    · unfold recover
      rw [Function.leftInverse_invFun hf j]
      exact ej
  have le : E.card ≤ (Icc 1 (h-1)).card := (card_le_card sub).trans card_image_le
  rw [Int.card_Icc] at le
  omega

/-- The descent sources need only be counted up to X-h. -/
private theorem count_records (a d h X : ℤ) (hh : 0 < h) (miss : ∀ i, y a d i ≠ h)
    (R D : Finset ℤ)
    (hr : ∀ v ∈ R, 0 < v ∧ v ≤ X ∧ ∃ i : ℕ, x a d i = v ∧
      ∀ u : ℤ, 0 < u → u < v → ∃ j < i, x a d j = u)
    (hd : ∀ v : ℤ, 0 < v → v ≤ X-h → ∀ j : ℕ, x a d j = v → y a d (j+1) < 0 → v ∈ D) :
    (R.card : ℤ) ≤ D.card + 2 * h - 1 := by
  classical
  let E := R.filter fun v => h < v ∧ v-h ∉ D
  have few : (E.card : ℤ) < h := by
    apply early_pairs a d h hh
    intro v hv
    obtain ⟨hrv, big, outside⟩ := mem_filter.mp hv
    obtain ⟨vp, vx, i, ei, prior⟩ := hr v hrv
    obtain ⟨j, hj, ej⟩ := prior (v-h) (by omega) (by omega)
    refine ⟨vp, j, i, hj, by omega, ei, le_of_not_gt ?_, fun k _ => miss k⟩
    exact fun dn => outside (hd _ (by omega) (by omega) j ej dn)
  have sub : R ⊆ Icc 1 h ∪ (D.image (fun v => v+h) ∪ E) := by
    intro v hv
    by_cases small : v ≤ h
    · have := (hr v hv).1
      exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨by omega, small⟩))
    refine mem_union.mpr (Or.inr (mem_union.mpr ?_))
    by_cases inside : v-h ∈ D
    · exact Or.inl (mem_image.mpr ⟨v-h, inside, by omega⟩)
    · exact Or.inr (mem_filter.mpr ⟨hv, by omega, inside⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have inner := card_union_le (D.image (fun v => v+h)) E
  have up : (D.image (fun v => v+h)).card ≤ D.card := card_image_le
  rw [Int.card_Icc] at le
  omega

/-- The excess of 18 times the descent-source count over 7X is bounded above. -/
def H1 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∃ C : ℤ, ∀ X : ℤ, 0 ≤ X →
    ∀ D : Finset ℤ, (∀ v ∈ D, 0 < v ∧ v ≤ X ∧
      ∃ j : ℕ, x a d j = v ∧ y a d (j+1) < 0) → 18 * (D.card : ℤ) ≤ 7 * X + C

/-- The excess of 18 times the record count over 7X is unbounded above. -/
def H2 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ B : ℤ, ∃ X : ℤ, 0 ≤ X ∧
    ∃ R : Finset ℤ, (∀ v ∈ R, 0 < v ∧ v ≤ X ∧ ∃ i : ℕ, x a d i = v ∧
      ∀ u : ℤ, 0 < u → u < v → ∃ j < i, x a d j = u) ∧ 7 * X + B < 18 * (R.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a257883_R1.H1 := by
  classical
  intro upper lower a d ha hd h hh
  by_contra! miss
  obtain ⟨C, hc⟩ := upper a d ha hd
  obtain ⟨X, hx, R, hr, large⟩ := lower a d ha hd (C + 18 * (2*h - 1))
  let D := (Icc 1 X).filter fun v => ∃ j : ℕ, x a d j = v ∧ y a d (j+1) < 0
  have small := hc X hx D (by
    intro v hv
    obtain ⟨hmem, rest⟩ := mem_filter.mp hv
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hmem
    exact ⟨by omega, h₂, rest⟩)
  have bound := count_records a d h X hh miss R D hr (by
    intro v vp vx j ej dn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, j, ej, dn⟩)
  omega

end OMA.R_oeis_a257883_R1_H1_R1
