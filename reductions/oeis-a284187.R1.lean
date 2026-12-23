import OMAStatements.S_oeis_a284187

/-!
# Iterated-Image Density Decomposition for A284187

By definition, a natural number `m` is 5-untouchable (`IsUntouchable5 m`) if and only if it lies
in the image of `s^[4]` but not in the image of `s^[5]`, where `s(n) = sigma(n) - n` is the sum
of proper divisors.

Since `s^[5] n = s^[4] (s n)`, the image of `s^[5]` is a subset of the image of `s^[4]`. Thus,
for every `x : ℕ`, the counting function of 5-untouchable numbers up to `x` is the exact
difference of the counting functions of `Im(s^[4])` and `Im(s^[5])` up to `x`.

This reduces the existence of the natural asymptotic density of 5-untouchable numbers to two
independent single-iterate density problems:
* `H1`: The image of `s^[4]` has a natural asymptotic density.
* `H2`: The image of `s^[5]` has a natural asymptotic density.
-/

namespace OMA.R_oeis_a284187_R1

private lemma tendsto_sdiff_density {P Q : ℕ → Prop} (hQP : ∀ m, Q m → P m)
    {dP dQ : ℝ}
    (hP : Filter.Tendsto (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ P m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds dP))
    (hQ : Filter.Tendsto (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ Q m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds dQ)) :
    Filter.Tendsto (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ P m ∧ ¬ Q m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds (dP - dQ)) := by
  refine (hP.sub hQ).congr (fun x => ?_)
  have hsub : {m : ℕ | m ≤ x ∧ Q m} ⊆ {m : ℕ | m ≤ x ∧ P m} :=
    fun m hm => ⟨hm.1, hQP m hm.2⟩
  have hfin : {m : ℕ | m ≤ x ∧ P m}.Finite :=
    (Set.finite_Iic x).subset (fun m hm => hm.1)
  have heq : {m : ℕ | m ≤ x ∧ P m ∧ ¬ Q m} =
      {m : ℕ | m ≤ x ∧ P m} \ {m : ℕ | m ≤ x ∧ Q m} := by
    ext m
    exact ⟨fun ⟨hm, hp, hq⟩ => ⟨⟨hm, hp⟩, fun h => hq h.2⟩,
           fun ⟨⟨hm, hp⟩, hq⟩ => ⟨hm, hp, fun h => hq ⟨hm, h⟩⟩⟩
  have hle : Set.ncard {m : ℕ | m ≤ x ∧ Q m} ≤ Set.ncard {m : ℕ | m ≤ x ∧ P m} :=
    Set.ncard_le_ncard hsub hfin
  have hncard : Set.ncard {m : ℕ | m ≤ x ∧ P m ∧ ¬ Q m} =
      Set.ncard {m : ℕ | m ≤ x ∧ P m} - Set.ncard {m : ℕ | m ≤ x ∧ Q m} := by
    rw [heq, Set.ncard_sdiff hsub (hfin.subset hsub)]
  rw [hncard, Nat.cast_sub hle, sub_div]

/-- The image of `s^[4]` has a natural asymptotic density. -/
def H1 : Prop :=
  ∃ d : ℝ, Filter.Tendsto
    (fun x : ℕ =>
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284187.s^[4] n = m} : ℝ) / (x : ℝ))
    Filter.atTop (nhds d)

/-- The image of `s^[5]` has a natural asymptotic density. -/
def H2 : Prop :=
  ∃ d : ℝ, Filter.Tendsto
    (fun x : ℕ =>
      (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n : ℕ, OMA.S_oeis_a284187.s^[5] n = m} : ℝ) / (x : ℝ))
    Filter.atTop (nhds d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284187.main := by
  rintro ⟨d4, hd4⟩ ⟨d5, hd5⟩
  refine ⟨d4 - d5, ?_⟩
  exact tendsto_sdiff_density
    (P := fun m => ∃ n : ℕ, OMA.S_oeis_a284187.s^[4] n = m)
    (Q := fun m => ∃ n : ℕ, OMA.S_oeis_a284187.s^[5] n = m)
    (fun m ⟨n, hn⟩ =>
      ⟨OMA.S_oeis_a284187.s n,
        by rw [← hn]; exact (Function.iterate_succ_apply OMA.S_oeis_a284187.s 4 n).symm⟩)
    hd4 hd5

end OMA.R_oeis_a284187_R1
