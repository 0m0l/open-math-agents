import OMAReductions.R_oeis_a351413_R1

/-!
The rows index men, the columns index women, and each entry is the man's rank.
Relabel columns so that the first row is in rank order, then relabel rows so
that the first column is in rank order. The chosen first row stays fixed.
The resulting Latin operation has identity 0. Its associative case is a
group table, while its nonassociative case admits a witness of three entries.
-/

namespace OMA.R_oeis_a351413_R1_H2_R1

open OMA.S_oeis_a351413

/-- Relabeling men and women independently preserves the stable matching count. -/
private lemma relabel {n : ℕ} (I : Instance n) (p q : Equiv.Perm (Fin n)) :
    let J : Instance n := (fun m => q.trans (I.1 (p m)), fun w => p.trans (I.2 (q w)))
    numStable J = numStable I := by
  let J : Instance n := (fun m => q.trans (I.1 (p m)), fun w => p.trans (I.2 (q w)))
  let e := p.equivCongr q
  apply Nat.card_congr (e.subtypeEquiv (p := IsStable J) (q := IsStable I) ?_)
  intro μ
  constructor
  · intro h m w
    simpa [J, e, Equiv.equivCongr] using h (p.symm m) (q.symm w)
  · intro h m w
    simpa [J, e, Equiv.equivCongr] using h (p m) (q w)

private lemma normalize (I : Instance 8) (hL : IsLatin I) :
    ∃ J : Instance 8, IsLatin J ∧ (∀ w, J.1 0 w = w) ∧ (∀ m, J.1 m 0 = m) ∧
      numStable J = numStable I := by
  let q := (I.1 0).symm
  let col := (I.2 (q 0)).trans Fin.revPerm
  have col_eq (m : Fin 8) : col m = I.1 m (q 0) := by
    apply Fin.ext
    have h := hL m (q 0)
    change 8 - (I.2 (q 0) m).val - 1 = _
    omega
  have col_zero : col 0 = 0 := (col_eq 0).trans ((I.1 0).apply_symm_apply 0)
  have pzero : col.symm 0 = 0 := (col.symm_apply_eq.mpr col_zero.symm)
  let J : Instance 8 := (fun m => q.trans (I.1 (col.symm m)), fun w => col.symm.trans (I.2 (q w)))
  refine ⟨J, fun m w => hL _ _, ?_, ?_, relabel I col.symm q⟩
  · intro w
    change I.1 (col.symm 0) (q w) = w
    rw [pzero]
    exact (I.1 0).apply_symm_apply w
  · intro m
    exact (col_eq (col.symm m)).symm.trans (col.apply_symm_apply m)

/-- In a Latin table a blocking pair is detected by three ranks in strictly increasing order. -/
private lemma crossing_count (I : Instance 8) (hL : IsLatin I) :
    numStable I = Nat.card {μ : Equiv.Perm (Fin 8) // ∀ i j,
      ¬ (I.1 j (μ j) < I.1 i (μ j) ∧ I.1 i (μ j) < I.1 i (μ i))} := by
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro μ
  constructor
  · intro stable i j ⟨h1, h2⟩
    apply stable i (μ j)
    refine ⟨h2, ?_⟩
    rw [μ.symm_apply_apply]
    have h := hL i (μ j)
    have h' := hL j (μ j)
    exact Fin.lt_def.mpr (by omega)
  · intro across i w ⟨h1, h2⟩
    apply across i (μ.symm w)
    rw [μ.apply_symm_apply]
    have h := hL i w
    have h' := hL (μ.symm w) w
    exact ⟨Fin.lt_def.mpr (by omega), h1⟩

/-- Associative normalized Latin tables, equivalently group multiplication tables. -/
def H1 : Prop := ∀ T : Fin 8 → Fin 8 → Fin 8,
  (∀ i, Function.Bijective (T i)) → (∀ j, Function.Bijective (fun i => T i j)) →
  (∀ i, T 0 i = i) → (∀ i, T i 0 = i) →
  (∀ a b c, T (T a b) c = T a (T b c)) →
  Nat.card {μ : Equiv.Perm (Fin 8) // ∀ i j,
    ¬ (T j (μ j) < T i (μ j) ∧ T i (μ j) < T i (μ i))} ≤ 268

/-- Normalized Latin tables with a witness to failure of associativity. -/
def H2 : Prop := ∀ T : Fin 8 → Fin 8 → Fin 8,
  (∀ i, Function.Bijective (T i)) → (∀ j, Function.Bijective (fun i => T i j)) →
  (∀ i, T 0 i = i) → (∀ i, T i 0 = i) →
  (∃ a b c, T (T a b) c ≠ T a (T b c)) →
  Nat.card {μ : Equiv.Perm (Fin 8) // ∀ i j,
    ¬ (T j (μ j) < T i (μ j) ∧ T i (μ j) < T i (μ i))} ≤ 268

theorem main : H1 → H2 → OMA.R_oeis_a351413_R1.H2 := by
  intro associative nonassoc I hL
  obtain ⟨J, hJ, hrow, hcol, hcard⟩ := normalize I hL
  let T (i j : Fin 8) := J.1 i j
  have rows (i : Fin 8) : Function.Bijective (T i) := (J.1 i).bijective
  have cols (j : Fin 8) : Function.Bijective (fun i => T i j) := by
    apply Finite.injective_iff_bijective.mp
    intro a b h
    apply (J.2 j).injective
    apply Fin.ext
    have ha := hJ a j
    have hb := hJ b j
    change J.1 a j = J.1 b j at h
    rw [h] at ha
    omega
  rw [← hcard, crossing_count J hJ]
  by_cases hassoc : ∀ a b c, T (T a b) c = T a (T b c)
  · exact associative T rows cols hrow hcol hassoc
  · push Not at hassoc
    exact nonassoc T rows cols hrow hcol hassoc

end OMA.R_oeis_a351413_R1_H2_R1
