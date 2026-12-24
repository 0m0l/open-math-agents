import OMAStatements.S_arxiv_2603_08542

namespace OMA.S_arxiv_2603_08542

variable {π : ℤ → ℤ} {a : ℤ}

@[simp] private lemma mL {i : ℤ} : i ∈ leftSet π a ↔ i ≤ a ∧ a < π i := Iff.rfl

@[simp] private lemma mR {i : ℤ} : i ∈ rightSet π a ↔ a < i ∧ π i ≤ a := Iff.rfl

end OMA.S_arxiv_2603_08542

open OMA.S_arxiv_2603_08542 Set in
theorem OMA.step (π : ℤ → ℤ) (hπ : Function.Bijective π)
    (hL : ∀ a : ℤ, (leftSet π a).Finite) (hR : ∀ a : ℤ, (rightSet π a).Finite) (a : ℤ) :
    (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = (L π a : ℤ) - (R π a : ℤ) := by
  obtain ⟨c, hc⟩ := hπ.2 (a + 1)
  have h1 : ∀ i, π i = a + 1 ↔ i = c := fun i =>
    ⟨fun h => hπ.1 (h.trans hc.symm), fun h => h ▸ hc⟩
  have h2 : ∀ i, i = a + 1 → π i = π (a + 1) := fun i h => by rw [h]
  have h3 := (h1 (a + 1)).symm
  unfold L R
  rcases lt_trichotomy (π (a + 1)) (a + 1) with h | h | h
  · rcases lt_or_gt_of_ne (fun h' : c = a + 1 => by omega) with h' | h'
    · have eA : leftSet π a = insert c (leftSet π (a + 1)) := by
        ext i; simp; grind
      have eB : rightSet π a = insert (a + 1) (rightSet π (a + 1)) := by
        ext i; simp; grind
      rw [eA, eB, ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        ncard_insert_of_notMem (by rw [mR]; omega) (hR _)]
      push_cast; ring
    · have eA : leftSet π (a + 1) = leftSet π a := by
        ext i; simp; grind
      have eB : insert (a + 1) (rightSet π (a + 1)) = insert c (rightSet π a) := by
        ext i; simp; grind
      have := congrArg ncard eB
      rw [ncard_insert_of_notMem (by rw [mR]; omega) (hR _),
        ncard_insert_of_notMem (by rw [mR]; omega) (hR _)] at this
      rw [eA]; omega
  · have eA : leftSet π (a + 1) = leftSet π a := by
      ext i; simp; grind
    have eB : rightSet π (a + 1) = rightSet π a := by
      ext i; simp; grind
    rw [eA, eB]
  · rcases lt_or_gt_of_ne (fun h' : c = a + 1 => by omega) with h' | h'
    · have eA : insert c (leftSet π (a + 1)) = insert (a + 1) (leftSet π a) := by
        ext i; simp; grind
      have eB : rightSet π (a + 1) = rightSet π a := by
        ext i; simp; grind
      have := congrArg ncard eA
      rw [ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        ncard_insert_of_notMem (by rw [mL]; omega) (hL _)] at this
      rw [eB]; omega
    · have eA : leftSet π (a + 1) = insert (a + 1) (leftSet π a) := by
        ext i; simp; grind
      have eB : rightSet π (a + 1) = insert c (rightSet π a) := by
        ext i; simp; grind
      rw [eA, eB, ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        ncard_insert_of_notMem (by rw [mR]; omega) (hR _)]
      push_cast; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR a b
  have key : ∀ a : ℤ, (OMA.S_arxiv_2603_08542.L π a : ℤ) - (OMA.S_arxiv_2603_08542.R π a : ℤ)
      = (OMA.S_arxiv_2603_08542.L π 0 : ℤ) - (OMA.S_arxiv_2603_08542.R π 0 : ℤ) := by
    intro a
    induction a using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [OMA.step π hπ hL hR, ih]
    | pred n ih =>
      have := OMA.step π hπ hL hR (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  rw [key a, key b]