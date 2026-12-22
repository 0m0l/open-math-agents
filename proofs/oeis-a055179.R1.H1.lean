import OMAReductions.R_oeis_a055179_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace Stage3
open OMA.S_oeis_a055179

private theorem dedup_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  induction l using (measure (fun l : List ℕ => l.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih _ ?_⟩
      · simp [List.mem_eraseDups]
      · change (xs.filter (fun b => !b == x)).length < (x :: xs).length
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem pref_succ (n : ℕ) : stage n <+: stage (n+1) := by
  exact List.prefix_append _ _
private theorem pref {i j : ℕ} (h : i ≤ j) : stage i <+: stage j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih => exact ih.trans (pref_succ j)
private theorem dpref {i j : ℕ} (h : i ≤ j) : (stage i).eraseDups <+: (stage j).eraseDups := by
  obtain ⟨tail, ht⟩ := pref h
  rw [← ht, List.eraseDups_append]
  exact List.prefix_append _ _
private theorem seg_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ∈ nextSegment l ∧ l.count x ∈ nextSegment l := by
  constructor
  · exact List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩
  · exact List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩
private theorem seed_mem (n : ℕ) : 3 ∈ stage n :=
  (pref (Nat.zero_le n)).subset (by simp [stage])
private theorem count_mem (n : ℕ) : (stage n).count 3 ∈ stage (n+1) :=
  List.mem_append_right _ (seg_mem (seed_mem n)).2
private theorem count_mono : StrictMono (fun n => (stage n).count 3) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := List.count_pos_iff.mpr (seg_mem (seed_mem n)).1
  change (stage n).count 3 < (stage n ++ nextSegment (stage n)).count 3
  rw [List.count_append]
  omega
private theorem length_bound (n : ℕ) : n ≤ (stage n).eraseDups.length := by
  let f := fun i => (stage i).count 3
  have hf : Function.Injective f := count_mono.injective
  have hsub : (List.range n).map f ⊆ (stage n).eraseDups := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    apply List.mem_eraseDups.mpr
    exact (pref (show i+1 ≤ n from List.mem_range.mp hi)).subset (count_mem i)
  have h := ((List.nodup_range (n := n)).map hf).length_le_of_subset hsub
  simpa using h
private theorem positive (n : ℕ) : ∀ x ∈ stage n, 0 < x := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      have hy' := List.mem_eraseDups.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with hxy | hxy
      · simpa [hxy] using ih y hy'
      · rw [hxy]
        exact List.count_pos_iff.mpr hy'
private theorem idx_spec {n : ℕ} (hn : 0 < n) :
    n-1 < (stage (sInf {k : ℕ | n-1 < (stage k).eraseDups.length})).eraseDups.length := by
  exact Nat.sInf_mem (s := {k : ℕ | n-1 < (stage k).eraseDups.length})
    ⟨n, lt_of_lt_of_le (by omega) (length_bound n)⟩
private theorem a_at {n k : ℕ} (hn : 0 < n) (hk : n-1 < (stage k).eraseDups.length) :
    a n = (stage k).eraseDups.getD (n-1) 0 := by
  have hi := idx_spec hn
  have hle : sInf {k : ℕ | n-1 < (stage k).eraseDups.length} ≤ k := Nat.sInf_le hk
  have hp := dpref hle
  unfold a
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
  exact hp.getElem hi
private theorem a_pos : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro n hn
  have hn' : 0 < n := hn
  have hi := idx_spec hn'
  change 0 < a n
  unfold a
  rw [List.getD_eq_getElem _ _ hi]
  apply positive
  exact List.mem_eraseDups.mp (List.getElem_mem ..)
private theorem a_inj : Set.InjOn a (Set.Ici 1) := by
  intro n hn m hm he
  have hn' : 0 < n := hn
  have hm' : 0 < m := hm
  let k := max n m
  have hk := length_bound k
  have hn'' : n-1 < (stage k).eraseDups.length := by
    have : n ≤ k := le_max_left ..
    omega
  have hm'' : m-1 < (stage k).eraseDups.length := by
    have : m ≤ k := le_max_right ..
    omega
  rw [a_at hn' hn'', a_at hm' hm''] at he
  rw [List.getD_eq_getElem _ _ hn'', List.getD_eq_getElem _ _ hm''] at he
  have hh := (List.Nodup.getElem_inj_iff (dedup_nodup _) (hi := hn'') (hj := hm'')).mp he
  omega

end Stage3

theorem OMA.solution : OMA.R_oeis_a055179_R1.H1 := Stage3.a_pos
