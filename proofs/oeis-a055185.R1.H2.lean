import OMAReductions.R_oeis_a055185_R1

/- The counts of the initial symbol give distinct witnesses in every long
prefix. Compare the analogous seed-three observation on A055179, notes
677880 and 677998 by thehalvo. -/
namespace FiveCounts

open OMA.S_oeis_a055185

private lemma unique (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, unique _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma extends_stage {i j : ℕ} (h : i ≤ j) :
    ∃ tail, stage j = stage i ++ tail := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step j _ ih =>
    obtain ⟨tail, ht⟩ := ih
    exact ⟨tail ++ nextSegment (stage j), by rw [stage, ← List.append_assoc, ← ht]⟩

private lemma seed (i : ℕ) : 5 ∈ (stage i).eraseDups := by
  obtain ⟨tail, h⟩ := extends_stage (Nat.zero_le i)
  rw [List.mem_eraseDups, h, stage]
  simp

private def tally (i : ℕ) := (stage i).count 5

private lemma advancing : StrictMono tally := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : 5 ∈ nextSegment (stage i) :=
    List.mem_flatMap.mpr ⟨5, seed i, by simp⟩
  unfold tally
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr h)

private lemma enough (j : ℕ) : j ≤ (stage j).eraseDups.length := by
  have sub : (Finset.range j).image tally ⊆ (stage j).eraseDups.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨tail, ht⟩ := extends_stage (show i + 1 ≤ j from Finset.mem_range.mp hi)
    have h : tally i ∈ nextSegment (stage i) :=
      List.mem_flatMap.mpr ⟨5, seed i, by simp [tally]⟩
    rw [List.mem_toFinset, List.mem_eraseDups, ht, stage]
    exact List.mem_append_left _ (List.mem_append_right _ h)
  have hc := (Finset.card_le_card sub).trans (stage j).eraseDups.toFinset_card_le
  rwa [Finset.card_image_of_injective _ advancing.injective, Finset.card_range] at hc

private lemma read_at (n j : ℕ) (h : n - 1 < (stage j).eraseDups.length) :
    a n = (stage j).eraseDups[n-1] := by
  let S := {k : ℕ | n - 1 < (stage k).eraseDups.length}
  have hj : j ∈ S := h
  have hl : n - 1 < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨j,hj⟩
  obtain ⟨tail, ht⟩ := extends_stage (Nat.sInf_le hj)
  have eq : (stage j).eraseDups[n-1]? = (stage (sInf S)).eraseDups[n-1]? := by
    rw [ht, List.eraseDups_append, List.getElem?_append_left hl]
  change (stage (sInf S)).eraseDups.getD (n-1) 0 = _
  rw [List.getD_eq_getElem?_getD, ← eq, List.getElem?_eq_getElem h]
  rfl

theorem distinct : OMA.R_oeis_a055185_R1.H2 := by
  intro m hm n hn he
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  have h := enough (m+n)
  rw [read_at m (m+n) (by omega), read_at n (m+n) (by omega)] at he
  have := (unique (stage (m+n))).getElem_inj_iff.mp he
  omega

end FiveCounts

theorem OMA.solution : OMA.R_oeis_a055185_R1.H2 := FiveCounts.distinct
