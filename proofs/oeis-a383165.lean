import OMAStatements.S_oeis_a383165

/-! Peter Bala's conjecture, with first Lean proof #45501 and the finite-state
argument of shortening #52653. The cutoff below works for every column of the
first-kind Stirling triangle, and the period works for every output weight. -/

namespace StirlingTransform
open Nat Finset

/-- After each block of m rows, one more low column vanishes modulo m. -/
theorem cutoff {m : ℕ} (hm : 0 < m) (r k : ℕ) (hk : r*m < k) :
    (stirlingFirst k r : ZMod m) = 0 := by
  induction r generalizing k with
  | zero => cases k <;> simp_all
  | succ r ih =>
    induction k, hk using Nat.le_induction with
    | base =>
      rw [stirlingFirst_succ_succ]
      push_cast
      simp [ih _ (by rw [Nat.succ_mul]; omega : r*m < (r+1)*m)]
    | succ k hk prev =>
      rw [stirlingFirst_succ_succ]
      push_cast
      rw [prev, ih k (by rw [Nat.succ_mul] at hk; omega)]
      ring

def entry {m : ℕ} (b : ZMod m) (t k : ℕ) := b^(t-k) * stirlingSecond t k

/-- A single eventual period serves every linear combination of the retained columns. -/
theorem periodic {m : ℕ} (hm : 0 < m) (r : ℕ) (b : ZMod m) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, ∀ w : ℕ → ZMod m,
      let row t := ∑ k ∈ range (t+1),
        entry b t k * (w k * stirlingFirst k r)
      row (n+p) = row n := by
  have : NeZero m := ⟨hm.ne'⟩
  let L := r*m
  let V (n : ℕ) (k : Fin (L+1)) : ZMod m := entry b n k
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n => V (L+n)) (fun _ => Set.mem_univ _)
  have step (s : ℕ) (hs : L ≤ s) : V (s+1) = fun k =>
      if k.val = 0 then 0 else b*k*V s k + V s ⟨k-1,by omega⟩ := by
    funext ⟨k,hk⟩
    cases k with
    | zero => simp [V,entry]
    | succ k =>
      simp [V,entry,stirlingSecond_succ_succ,show s-k = s-(k+1)+1 by omega,pow_succ]
      ring
  refine ⟨L+i,j-i,by omega,fun n hn w => ?_⟩
  have cycle : V (n+(j-i)) = V n := by
    induction n, hn using Nat.le_induction with
    | base => rwa [show L+i+(j-i) = L+j by omega,eq_comm]
    | succ n hn ih =>
      rw [Nat.succ_add,step (n+(j-i)) (by omega),step n (by omega),ih]
  have trunc (t : ℕ) (ht : L ≤ t) :
      (∑ k ∈ range (t+1), entry b t k * (w k * stirlingFirst k r)) =
      ∑ k : Fin (L+1), V t k * (w k * stirlingFirst k r) := by
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ ht), sum_eq_zero (s := Ico _ _) (fun k hk => ?_),
      add_zero, ← Fin.sum_univ_eq_sum_range]
    simp [cutoff hm r k (mem_Ico.mp hk).1]
  dsimp only
  rw [trunc _ (by omega),trunc _ (by omega),cycle]

end StirlingTransform

open StirlingTransform OMA.S_oeis_a383165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383165.main := by
  intro m hm
  obtain ⟨N,p,hp,h⟩ := periodic hm 2 2
  refine ⟨N,p,hp,fun n hn => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simpa [a, entry] using h n hn (fun k => (-1)^(k+2))
