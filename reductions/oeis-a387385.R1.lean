import OMAStatements.S_oeis_a387385

/-! Every admissible pattern of diameter at most 40 has a prime start at most
1418575498573. The finite claim uses only moduli up to 7 and allows repetitions and
unordered offsets. The unbounded branch concerns compositions of larger total. -/
namespace OMA.R_oeis_a387385_R1
open OMA.S_oeis_a387385

def H1 : Prop := ∀ s : List ℕ, 0 ∈ s → (∀ x ∈ s, x ≤ 40) →
  (∀ q : ℕ, q.Prime → q ≤ 7 → ∃ r < q, ∀ x ∈ s, x % q ≠ r) →
  ∃ p : ℕ, p ≤ 1418575498573 ∧ p.Prime ∧ ∀ x ∈ s, (p+x).Prime

def H2 : Prop :=
  ∀ xs : List ℕ, 40 < xs.sum → (∀ x ∈ xs, 0 < x) → Admissible (cumSums xs) →
    ∃ p : ℕ, p.Prime ∧ ∀ s ∈ cumSums xs, (p+s).Prime

lemma zeroMem (xs : List ℕ) : 0 ∈ cumSums xs := by cases xs <;> simp [cumSums]

private theorem offset_le (xs : List ℕ) : ∀ x ∈ cumSums xs, x ≤ xs.sum := by
  induction xs with
  | nil => simp [cumSums]
  | cons a xs ih =>
    intro x hx
    simp only [cumSums, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y,hy,rfl⟩
    · exact Nat.zero_le _
    · have := ih y hy
      simp only [List.sum_cons]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387385.main := by
  intro finite tail xs pos adm
  by_cases h : xs.sum ≤ 40
  · obtain ⟨p,_,hp,hs⟩ := finite _ (zeroMem xs) (fun x hx => (offset_le xs x hx).trans h)
      (fun q hq _ => adm q hq)
    exact ⟨p,hp,hs⟩
  · exact tail xs (by omega) pos adm
end OMA.R_oeis_a387385_R1
