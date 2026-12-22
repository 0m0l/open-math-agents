import OMAStatements.S_mo_446259
import Mathlib

namespace MO446259Aux

open OMA.S_mo_446259

theorem before_lt {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {u v : Fin n} (h : before p u v) :
    u < v := h.1

theorem before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {a b c : Fin n}
    (h1 : before p a b) (h2 : before p b c) : before p a c :=
  ⟨h1.1.trans h2.1, fun q hq => (h1.2 q hq).trans (h2.2 q hq)⟩

def len {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun u => before p u v)).attach.sup
    (fun x => len p x.1)
termination_by v.val
decreasing_by
  have := (Finset.mem_filter.1 x.2).2
  exact this.1

theorem len_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    len p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (len p) := by
  rw [len]
  congr 1
  exact Finset.sup_attach _ (len p)

theorem chain_le {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ (t : List (Fin n)) (v : Fin n), (v :: t).Pairwise (fun v u => before p u v) →
      (v :: t).length ≤ len p v := by
  intro t
  induction t with
  | nil =>
    intro v _
    rw [len_eq]; simp
  | cons w t ih =>
    intro v h
    rw [List.pairwise_cons] at h
    have hw : before p w v := h.1 w (by simp)
    have h2 := ih w h.2
    have h3 : len p w ≤ (Finset.univ.filter (fun u => before p u v)).sup (len p) :=
      Finset.le_sup (f := len p) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
    rw [len_eq p v]
    simp only [List.length_cons] at h2 ⊢
    omega

theorem chain_exists {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ (v : Fin n), ∃ s : List (Fin n), (v :: s).Pairwise (fun v u => before p u v) ∧
      (v :: s).length = len p v := by
  intro v
  induction v using WellFoundedLT.induction with
  | _ v ih =>
  by_cases hS : (Finset.univ.filter (fun u => before p u v)).Nonempty
  · obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup _ hS (len p)
    have hbu : before p u v := (Finset.mem_filter.1 hu).2
    obtain ⟨s, hs, hlen⟩ := ih u hbu.1
    refine ⟨u :: s, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hs⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hbu
      · exact before_trans ((List.pairwise_cons.1 hs).1 x hx') hbu
    · rw [len_eq p v, hmax, ← hlen]
      simp only [List.length_cons]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨[], by simp, ?_⟩
    rw [len_eq p v, hS]
    simp

end MO446259Aux

open MO446259Aux in
theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨len p, len_eq p, ?_⟩
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup _ hn (len p)
    obtain ⟨s, hs, hlen⟩ := chain_exists p v
    refine ⟨v :: s, hs, by rw [hlen, hv], ?_⟩
    intro t ht
    rw [hlen, ← hv]
    cases t with
    | nil => simp
    | cons w t =>
      exact (chain_le p t w ht).trans (Finset.le_sup (f := len p) (Finset.mem_univ w))
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    refine ⟨[], by simp, by rw [hn]; simp, ?_⟩
    intro t _
    cases t with
    | nil => simp
    | cons w t => exact absurd (Finset.mem_univ w) (by rw [hn]; simp)
