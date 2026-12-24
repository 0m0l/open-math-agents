import OMAStatements.S_mo_446259

namespace OMA.W
open OMA.S_mo_446259

variable {n : ℕ} (p : Finset (Equiv.Perm (Fin n)))

def L (v : Fin n) : ℕ :=
  1 + ((Finset.univ.filter (fun u => before p u v)).attach.sup (fun u => L u.1))
termination_by v.val
decreasing_by exact (Finset.mem_filter.mp u.2).2.1

theorem L_eq (v : Fin n) :
    L p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (L p) := by
  rw [L, Finset.sup_attach]

theorem btrans {u v w : Fin n}
    (h1 : before p u v) (h2 : before p v w) : before p u w :=
  ⟨lt_trans h1.1 h2.1, fun q hq => lt_trans (h1.2 q hq) (h2.2 q hq)⟩

theorem chain (v : Fin n) :
    ∃ s' : List (Fin n), List.Pairwise (fun v u => before p u v) (v :: s') ∧
      (v :: s').length = L p v := by
  rw [L_eq]
  by_cases h : (Finset.univ.filter (fun u => before p u v)).Nonempty
  · obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup _ h (L p)
    have hb : before p u v := (Finset.mem_filter.mp hu).2
    obtain ⟨s', hs, hl⟩ := chain u
    refine ⟨u :: s', ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hs⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw | hw
      · rw [hw]; exact hb
      · exact btrans p ((List.pairwise_cons.mp hs).1 w hw) hb
    · rw [he, ← hl]; simp only [List.length_cons]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨[], by simp, by simp [h]⟩
termination_by v.val
decreasing_by exact hb.1

theorem bound :
    ∀ (t : List (Fin n)) (v : Fin n), List.Pairwise (fun v u => before p u v) (v :: t) →
      (v :: t).length ≤ L p v := by
  intro t
  induction t with
  | nil => intro v _; rw [L_eq]; simp
  | cons u t ih =>
    intro v h
    have hb : before p u v := (List.pairwise_cons.mp h).1 u (List.mem_cons_self ..)
    have h1 := ih u (List.pairwise_cons.mp h).2
    have h2 : L p u ≤ (Finset.univ.filter (fun u => before p u v)).sup (L p) :=
      Finset.le_sup (f := L p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    rw [L_eq p v]
    simp only [List.length_cons] at *
    omega

end OMA.W

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨W.L p, fun v => W.L_eq p v, ?_⟩
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v, -, he⟩ := Finset.exists_mem_eq_sup _ h (W.L p)
    obtain ⟨s', hs, hl⟩ := W.chain p v
    refine ⟨v :: s', hs, by rw [hl, he], ?_⟩
    intro t ht
    rw [hl, ← he]
    cases t with
    | nil => simp
    | cons w t' =>
      exact (W.bound p t' w ht).trans (Finset.le_sup (f := W.L p) (Finset.mem_univ w))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨[], List.Pairwise.nil, by simp [h], ?_⟩
    intro t _
    cases t with
    | nil => simp
    | cons w t' => exact absurd (Finset.mem_univ w) (by simp [h])
