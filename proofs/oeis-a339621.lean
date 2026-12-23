import OMAStatements.S_oeis_a339621

-- Problem: oeis-a339621
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a339621.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
import Mathlib
open Finset Nat

namespace A339621

theorem fib_prefix_sum (t : ℕ) :
    (∑ i ∈ range t, fib i) + 1 = fib (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, fib_add_two (n := t)]
    omega

/-- Reserve the single 1 outside the set. All remaining summands are
then strictly smaller than the target, even in the smallest case. -/
private theorem gap (k : ℕ) (s : Finset ℕ)
    (hf : ∀ d ∈ s, 1 < d ∧ ∃ i, fib i = d) :
    (∑ x ∈ s, x) + 1 ≠ fib (2*k+3) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    intro eq
    let t := 2*k+1
    change (∑ x ∈ s, x) + 1 = fib (t+2) at eq
    have prev : fib (t+1) ∈ s := by
      by_contra miss
      have sub : insert 1 s ⊆ (range (t+1)).image fib := by
        intro d hd
        rcases mem_insert.mp hd with rfl|hd
        · exact mem_image.mpr ⟨1,mem_range.mpr (by unfold t; omega),rfl⟩
        obtain ⟨_,i,rfl⟩ := hf d hd
        have le := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hd
        simp only [id_eq] at le
        refine mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩
        by_contra! h
        rcases h.eq_or_lt with he|gt
        · exact miss (he.symm ▸ hd)
        · have := fib_mono (show t+2 ≤ i by omega)
          omega
      have le := (sum_le_sum_of_subset (f:=id) sub).trans
        (sum_image_le_of_nonneg (fun x _ => Nat.zero_le (id x)))
      have no : 1 ∉ s := fun h => lt_irrefl _ (hf 1 h).1
      simp only [id_eq,sum_insert no] at le
      have cap : (∑ i ∈ range (t+1), fib i) + 1 = fib (t+2) := fib_prefix_sum (t+1)
      omega
    have lt := (hf _ prev).1
    have step := sum_erase_add s id prev
    simp only [id_eq] at step
    rw [fib_add_two (n:=t)] at eq
    rcases k with _|k
    · exact (by decide : ¬1 < fib (2*0+1+1)) lt
    · apply ih k (by omega) (s.erase (fib (t+1))) (fun d hd => hf d (mem_of_mem_erase hd))
      rw [show 2*k+3 = t by unfold t; omega]
      omega

end A339621

theorem OMA.solution : type_of% @OMA.S_oeis_a339621.main := by
  intro m ⟨j, hj⟩
  let s := (m ^ 2 + 1).divisors.filter
    (fun d => d ∈ (range (d + 2)).image fib)
  have h1 : 1 ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_divisors.mpr ⟨one_dvd _, by positivity⟩, ?_⟩
    exact mem_image.mpr ⟨1, by decide, rfl⟩
  rcases Nat.even_or_odd' j with ⟨k,rfl|rfl⟩
  · exact ⟨k,hj⟩
  rcases k with _|k
  · exact ⟨1,hj⟩
  exfalso
  refine A339621.gap k (s.erase 1) ?_ ?_
  · intro d h
    obtain ⟨ne,hd⟩ := mem_erase.mp h
    obtain ⟨dv,hf⟩ := mem_filter.mp hd
    obtain ⟨i,_,e⟩ := mem_image.mp hf
    have := Nat.pos_of_mem_divisors dv
    exact ⟨by omega,i,e⟩
  · rw [sum_erase_add _ _ h1, show 2*k+3 = 2*(k+1)+1 by omega]
    exact hj
