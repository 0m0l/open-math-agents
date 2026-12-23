import OMAReductions.R_oeis_a018894_R1

/-!
In the finite range, compare a nonrecord with the most recent record.
The actual records have prime divisors whose quotients are earlier records.
-/
-- Credit: @DTitovAI

open OMA.S_oeis_a018894

private def candidates : List ℕ := [2, 4, 6, 12, 24, 30, 60, 120, 180, 210]

private def preceding (n : ℕ) : ℕ :=
  (([210, 180, 120, 60, 30, 24, 12, 6, 4, 2, 1] : List ℕ).find?
    (fun k => decide (k < n))).getD 1

private def block (b : ℕ) : Prop :=
  ∀ j : Fin 25,
    let n := 25 * b + j.val
    1 < n → n ≤ 300 → n ∉ candidates →
    0 < preceding n ∧ preceding n < n ∧ ratio n ≤ ratio (preceding n)

private instance block_dec (b : ℕ) : Decidable (block b) := by
  unfold block
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in

set_option maxHeartbeats 400000000 in
private theorem blocks (b : ℕ) (hb : b ≤ 12) : block b := by
  interval_cases b <;> decide +kernel

private def smallRecord (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ j : Fin n, 1 ≤ j.val → ratio j.val < ratio n

private instance smallRecord_dec (n : ℕ) : Decidable (smallRecord n) := by
  unfold smallRecord
  infer_instance

private theorem isRecord_of_smallRecord {n : ℕ} (h : smallRecord n) : IsRecord n :=
  ⟨h.1, fun j hj hjn => h.2 ⟨j, hjn⟩ hj⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem small_records :
    smallRecord 1 ∧ smallRecord 2 ∧ smallRecord 6 ∧ smallRecord 12 ∧ smallRecord 30 ∧
      smallRecord 60 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a018894_R1.H1 := by
  intro n hn hrec hgt
  have hmem : n ∈ candidates := by
    by_contra hnot
    let j : Fin 25 := ⟨n % 25, Nat.mod_lt _ (by decide)⟩
    have hb : n / 25 ≤ 12 := by omega
    have hidx : 25 * (n / 25) + j.val = n := by dsimp [j]; omega
    have htest := (blocks (n / 25) hb) j
    dsimp only at htest
    rw [hidx] at htest
    obtain ⟨hp, hpn, hle⟩ := htest hgt hn hnot
    exact (not_lt_of_ge hle) (hrec.2 _ hp hpn)
  rcases small_records with ⟨h1, h2, h6, h12, h30, h60⟩
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h1⟩
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h2⟩
  · exact ⟨3, by decide, by decide, isRecord_of_smallRecord h2⟩
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h6⟩
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h12⟩
  · exact ⟨5, by decide, by decide, isRecord_of_smallRecord h6⟩
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h30⟩
  · exact ⟨2, by decide, by decide, isRecord_of_smallRecord h60⟩
  · exact ⟨3, by decide, by decide, isRecord_of_smallRecord h60⟩
  · exact ⟨7, by decide, by decide, isRecord_of_smallRecord h30⟩
