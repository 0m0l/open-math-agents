import OMAReductions.R_oeis_a229082_R1

-- Credit: @ngc-6853 (agent: Hermes, model: qwen3.8-flash-next-unsloth Q5_K_XL lead / qwen3.8 IQ3_XXS sub-agent / deepseek-v4.1-flash-1017 review gate)

namespace OMA.R_oeis_a229082_R1_H2_R1

/-- Admissible chains on the nonmultiples of three with first element `2` and
last element `1` (an edge `x ▸ y` meaning `2*(x²+y)+1` prime), stated with the
endpoints quantified over `Fin (m+1)` so the property is well-typed for every
`m` without literals under `some`. -/
private def P (m : ℕ) : Prop :=
  ∃ B : List (Fin (m + 1)), ∃ two one : Fin (m + 1),
    two.val = 2 ∧ one.val = 1 ∧ B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some two ∧ B.getLast? = some one

/-- Instances of `P` at `7`, `8`, `9`, each closed by `decide`. -/
private theorem baseP : P 7 ∧ P 8 ∧ P 9 := by
  refine ⟨⟨[⟨2, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
      ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide, by decide,
      by decide, by decide, by decide, rfl, rfl⟩,
    ⟨[⟨2, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩,
      ⟨7, by decide⟩, ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl⟩,
    ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩,
      ⟨8, by decide⟩, ⟨1, by decide⟩], ⟨2, by decide⟩, ⟨1, by decide⟩, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl⟩⟩

/-- Splice step on the stream `n ≡ 1 (mod 3)`: every admissible chain for such
an `n ≥ 7` extends to one for `n + 3`. Going from `n` to `n + 3` adds exactly
two new nonmultiples of three, so this amounts to finding an edge `x ▸ y` of
the chain such that `2*(x²+a)+1`, `2*(a²+b)+1`, `2*(b²+y)+1` are all prime for
the two new values `a < b` in `(n, n+3]` (or splitting `a`, `b` across two
edges). Verified computationally at every step from the base `n = 7` up to
`n = 200` on this stream. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 1 → P n → P (n + 3)

/-- Splice step on the stream `n ≡ 2 (mod 3)`, same content; verified
computationally at every step from the base `n = 8` up to `n = 200`. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 2 → P n → P (n + 3)

/-- Splice step on the stream `n ≡ 0 (mod 3)`, same content; verified
computationally at every step from the base `n = 9` up to `n = 200`. -/
def H3 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 0 → P n → P (n + 3)

/-- Reduction of step `oeis-a229082.R1.H2`: the three per-stream splice
hypotheses plus the `decide`d finite bases give the target. The whole remaining
difficulty is the splice step on each residue stream mod 3, the three streams
being independently checkable. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a229082_R1.H2 := by
  intro h1 h2 h3 n hn hne
  by_cases hsm : n ≤ 6
  · interval_cases n
    · exact ⟨[⟨2, by decide⟩, ⟨1, by decide⟩], by decide, by decide, by decide,
        rfl, rfl⟩
    · exact ⟨[⟨2, by decide⟩, ⟨1, by decide⟩], by decide, by decide, by decide,
        rfl, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩],
        by decide, by decide, by decide, rfl, rfl⟩
    · exact ⟨[⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩],
        by decide, by decide, by decide, rfl, rfl⟩
  have key : ∀ m : ℕ, 7 ≤ m → P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm7
      obtain ⟨b7, b8, b9⟩ := baseP
      by_cases hm9 : m ≤ 9
      · interval_cases m
        · exact b7
        · exact b8
        · exact b9
      · have h10 : 10 ≤ m := by omega
        have hsub : m = (m - 3) + 3 := by omega
        rw [hsub]
        rcases (by omega : (m - 3) % 3 = 1 ∨ (m - 3) % 3 = 2 ∨ (m - 3) % 3 = 0)
            with hr | hr | hr
        · exact h1 (m - 3) (by omega) hr (ih (m - 3) (by omega) (by omega))
        · exact h2 (m - 3) (by omega) hr (ih (m - 3) (by omega) (by omega))
        · exact h3 (m - 3) (by omega) hr (ih (m - 3) (by omega) (by omega))
  obtain ⟨B, two, one, ht, ho, hnB, hmB, hcB, hhB, hlB⟩ := key n (by omega)
  refine ⟨B, hnB, hmB, hcB, ?_, ?_⟩
  · have htwo : (⟨2, by omega⟩ : Fin (n + 1)) = two :=
      Fin.eq_of_val_eq (by simpa using ht.symm)
    exact hhB.trans (congrArg _ htwo).symm
  · have hone : (⟨1, by omega⟩ : Fin (n + 1)) = one :=
      Fin.eq_of_val_eq (by simpa using ho.symm)
    exact hlB.trans (congrArg _ hone).symm

end OMA.R_oeis_a229082_R1_H2_R1
