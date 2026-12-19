import OMAStatements.S_oeis_a293273

/-!
# Reduction oeis-a293273.R2 of A293273 (Recamán divisibility witnesses)

Credit: @hafidh561

The conjecture is `∀ n ≥ 1, ∃ k ≥ 1, k ≠ n, f(n) ∣ f(k)` where `f` is Recamán's sequence.
This reduction proves the finite part `n ≤ 100` outright, by explicit witnesses checked in the
kernel, and leaves two halves of the tail `n > 100`, split by the parity of the index `n`.

`H1` and `H2` together with `finite` cover every case of the target; each is strictly weaker
than the target (a case split of the tail), and neither mentions the target.
-/

namespace OMA.R_oeis_a293273_R2

open OMA.S_oeis_a293273

set_option maxRecDepth 20000 in
/-- Every `1 ≤ n ≤ 100` has a positive `k ≠ n` with `f(n) ∣ f(k)`; witnesses are explicit. -/
theorem finite (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 100) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k := by
  interval_cases n
  · exact ⟨2, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩
  · exact ⟨8, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩
  · exact ⟨9, by decide, by decide, by decide⟩
  · exact ⟨35, by decide, by decide, by decide⟩
  · exact ⟨43, by decide, by decide, by decide⟩
  · exact ⟨15, by decide, by decide, by decide⟩
  · exact ⟨20, by decide, by decide, by decide⟩
  · exact ⟨11, by decide, by decide, by decide⟩
  · exact ⟨28, by decide, by decide, by decide⟩
  · exact ⟨7, by decide, by decide, by decide⟩
  · exact ⟨32, by decide, by decide, by decide⟩
  · exact ⟨21, by decide, by decide, by decide⟩
  · exact ⟨83, by decide, by decide, by decide⟩
  · exact ⟨15, by decide, by decide, by decide⟩
  · exact ⟨69, by decide, by decide, by decide⟩
  · exact ⟨26, by decide, by decide, by decide⟩
  · exact ⟨152, by decide, by decide, by decide⟩
  · exact ⟨24, by decide, by decide, by decide⟩
  · exact ⟨116, by decide, by decide, by decide⟩
  · exact ⟨47, by decide, by decide, by decide⟩
  · exact ⟨44, by decide, by decide, by decide⟩
  · exact ⟨20, by decide, by decide, by decide⟩
  · exact ⟨48, by decide, by decide, by decide⟩
  · exact ⟨18, by decide, by decide, by decide⟩
  · exact ⟨43, by decide, by decide, by decide⟩
  · exact ⟨59, by decide, by decide, by decide⟩
  · exact ⟨30, by decide, by decide, by decide⟩
  · exact ⟨63, by decide, by decide, by decide⟩
  · exact ⟨20, by decide, by decide, by decide⟩
  · exact ⟨104, by decide, by decide, by decide⟩
  · exact ⟨41, by decide, by decide, by decide⟩
  · exact ⟨71, by decide, by decide, by decide⟩
  · exact ⟨39, by decide, by decide, by decide⟩
  · exact ⟨75, by decide, by decide, by decide⟩
  · exact ⟨72, by decide, by decide, by decide⟩
  · exact ⟨35, by decide, by decide, by decide⟩
  · exact ⟨35, by decide, by decide, by decide⟩
  · exact ⟨36, by decide, by decide, by decide⟩
  · exact ⟨33, by decide, by decide, by decide⟩
  · exact ⟨79, by decide, by decide, by decide⟩
  · exact ⟨92, by decide, by decide, by decide⟩
  · exact ⟨83, by decide, by decide, by decide⟩
  · exact ⟨96, by decide, by decide, by decide⟩
  · exact ⟨87, by decide, by decide, by decide⟩
  · exact ⟨100, by decide, by decide, by decide⟩
  · exact ⟨91, by decide, by decide, by decide⟩
  · exact ⟨245, by decide, by decide, by decide⟩
  · exact ⟨95, by decide, by decide, by decide⟩
  · exact ⟨239, by decide, by decide, by decide⟩
  · exact ⟨67, by decide, by decide, by decide⟩
  · exact ⟨276, by decide, by decide, by decide⟩
  · exact ⟨19, by decide, by decide, by decide⟩
  · exact ⟨119, by decide, by decide, by decide⟩
  · exact ⟨63, by decide, by decide, by decide⟩
  · exact ⟨109, by decide, by decide, by decide⟩
  · exact ⟨57, by decide, by decide, by decide⟩
  · exact ⟨103, by decide, by decide, by decide⟩
  · exact ⟨51, by decide, by decide, by decide⟩
  · exact ⟨185, by decide, by decide, by decide⟩
  · exact ⟨45, by decide, by decide, by decide⟩
  · exact ⟨139, by decide, by decide, by decide⟩
  · exact ⟨35, by decide, by decide, by decide⟩
  · exact ⟨145, by decide, by decide, by decide⟩
  · exact ⟨86, by decide, by decide, by decide⟩
  · exact ⟨415, by decide, by decide, by decide⟩
  · exact ⟨84, by decide, by decide, by decide⟩
  · exact ⟨192, by decide, by decide, by decide⟩
  · exact ⟨82, by decide, by decide, by decide⟩
  · exact ⟨184, by decide, by decide, by decide⟩
  · exact ⟨80, by decide, by decide, by decide⟩
  · exact ⟨180, by decide, by decide, by decide⟩
  · exact ⟨78, by decide, by decide, by decide⟩
  · exact ⟨176, by decide, by decide, by decide⟩
  · exact ⟨112, by decide, by decide, by decide⟩
  · exact ⟨69, by decide, by decide, by decide⟩
  · exact ⟨74, by decide, by decide, by decide⟩
  · exact ⟨108, by decide, by decide, by decide⟩
  · exact ⟨72, by decide, by decide, by decide⟩
  · exact ⟨278, by decide, by decide, by decide⟩
  · exact ⟨70, by decide, by decide, by decide⟩
  · exact ⟨227, by decide, by decide, by decide⟩
  · exact ⟨68, by decide, by decide, by decide⟩
  · exact ⟨167, by decide, by decide, by decide⟩
  · exact ⟨66, by decide, by decide, by decide⟩
  · exact ⟨159, by decide, by decide, by decide⟩
  · exact ⟨175, by decide, by decide, by decide⟩
  · exact ⟨120, by decide, by decide, by decide⟩
  · exact ⟨183, by decide, by decide, by decide⟩
  · exact ⟨124, by decide, by decide, by decide⟩
  · exact ⟨291, by decide, by decide, by decide⟩
  · exact ⟨128, by decide, by decide, by decide⟩
  · exact ⟨354, by decide, by decide, by decide⟩
  · exact ⟨103, by decide, by decide, by decide⟩
  · exact ⟨384, by decide, by decide, by decide⟩
  · exact ⟨123, by decide, by decide, by decide⟩
  · exact ⟨234, by decide, by decide, by decide⟩
  · exact ⟨144, by decide, by decide, by decide⟩
  · exact ⟨228, by decide, by decide, by decide⟩

/-- The tail `n > 100` at even `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → Even n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

/-- The tail `n > 100` at odd `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293273.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 100
  · exact finite n hn hN
  · have hN' : 100 < n := by omega
    rcases Nat.even_or_odd n with hpar | hpar
    · exact h1 n hN' hpar
    · exact h2 n hN' hpar

end OMA.R_oeis_a293273_R2
