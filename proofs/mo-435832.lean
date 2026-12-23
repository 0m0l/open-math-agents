import OMAStatements.S_mo_435832

namespace OMA.BanachMazurProof

open OMA.S_mo_435832

private def cylinder (s : List ℕ) : Set (ℕ → ℕ) :=
  {i : ℕ | i < s.length}.pi (fun i => {s.getD i 0})

private theorem isOpen_cylinder (s : List ℕ) : IsOpen (cylinder s) := by
  exact isOpen_set_pi (Set.finite_lt_nat _) (fun _ _ => isOpen_discrete _)

private theorem getD_in_bounds (s : List ℕ) (i : ℕ) (hi : i < s.length) :
    s.getD i 0 = s[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem extend (S : Set (ℕ → ℕ)) (hS : interior (closure S) = ∅)
    (s : List ℕ) :
    ∃ t : {l : List ℕ // l ≠ []}, cylinder (s ++ t.val) ⊆ (closure S)ᶜ := by
  classical
  have hs : (fun i => s.getD i 0) ∈ cylinder s := fun _ _ => rfl
  have hx : ∃ x ∈ cylinder s, x ∈ (closure S)ᶜ := by
    by_contra! h
    have hsub : cylinder s ⊆ closure S := fun x hx => by
      simpa using h x hx
    have hempty := interior_maximal hsub (isOpen_cylinder s) hs
    simpa [hS] using hempty
  obtain ⟨x, hxs, hxS⟩ := hx
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp isClosed_closure.isOpen_compl x hxS
  obtain ⟨m, hm⟩ := I.exists_nat_subset_range
  let t := List.ofFn (fun j : Fin (m + 1) => x (s.length + j))
  have ht : t.length = m + 1 := List.length_ofFn
  have hne : t ≠ [] := by
    intro he
    simp [he] at ht
  refine ⟨⟨t, hne⟩, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  change i ∈ I at hi
  have him := Finset.mem_range.mp (hm hi)
  have hil : i < (s ++ t).length := by
    simp only [List.length_append, ht]
    omega
  have hyi : y i = (s ++ t).getD i 0 := hy i hil
  have heq : y i = x i := by
    rw [hyi, getD_in_bounds _ _ hil]
    by_cases h : i < s.length
    · rw [List.getElem_append_left h, ← getD_in_bounds s i h]
      exact (hxs i h).symm
    · have hle : s.length ≤ i := by omega
      rw [List.getElem_append_right hle]
      change (List.ofFn _)[i - s.length] = _
      rw [List.getElem_ofFn]
      congr 1
      change s.length + (i - s.length) = i
      omega
  rw [heq]
  exact (hu i hi).2

private theorem prefix_length (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (n : ℕ) :
    n ≤ (playPrefix p σ n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hp := List.length_pos_iff_ne_nil.mpr (p n).property
    simp only [playPrefix, List.length_append]
    omega

private theorem prefix_length_mono (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) :
    Monotone (fun n => (playPrefix p σ n).length) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [playPrefix, List.length_append]
  omega

private theorem prefix_agree (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) {n m k : ℕ}
    (hnm : n ≤ m) (hk : k < (playPrefix p σ n).length) :
    (playPrefix p σ m).getD k 0 = (playPrefix p σ n).getD k 0 := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hkm : k < (playPrefix p σ m).length :=
      lt_of_lt_of_le hk (prefix_length_mono p σ hnm)
    have hleft : k < (playPrefix p σ m ++ (p m).val).length := by
      simp only [List.length_append]
      omega
    have hnext : k < (playPrefix p σ (m + 1)).length := by
      simp only [playPrefix, List.length_append]
      simp only [List.length_append] at hleft
      omega
    rw [← ih, getD_in_bounds _ _ hnext, getD_in_bounds _ _ hkm]
    simp only [playPrefix, List.getElem_append_left hleft, List.getElem_append_left hkm]

private theorem outcome_mem (p : ℕ → {l : List ℕ // l ≠ []})
    (σ : ℕ → List ℕ → {l : List ℕ // l ≠ []}) (n : ℕ) :
    playOutcome p σ ∈ cylinder (playPrefix p σ n) := by
  intro k hk
  change k < (playPrefix p σ n).length at hk
  change (playPrefix p σ (k + 1)).getD k 0 = (playPrefix p σ n).getD k 0
  rcases Nat.le_total n (k + 1) with h | h
  · exact prefix_agree p σ h hk
  · have hlen := prefix_length p σ (k + 1)
    exact (prefix_agree p σ h (by omega)).symm

end OMA.BanachMazurProof

open OMA.BanachMazurProof OMA.S_mo_435832 in
theorem OMA.solution : type_of% @OMA.S_mo_435832.main := by
  classical
  intro A hA
  obtain ⟨N, hN, hcover⟩ := hA
  let σ := fun n s => Classical.choose (extend (N n) (hN n) s)
  refine ⟨σ, ?_⟩
  intro p hp
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hp)
  have havoid : cylinder (playPrefix p σ (n + 1)) ⊆ (closure (N n))ᶜ :=
    Classical.choose_spec (extend (N n) (hN n) (playPrefix p σ n ++ (p n).val))
  exact (havoid (outcome_mem p σ (n + 1))) (subset_closure hn)
