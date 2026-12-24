import OMAStatements.S_oeis_a357961

-- Reduction oeis-a357961.R2 of the finite cycles conjecture for A357961.
-- Credit: @treybeathard-jpg
namespace OMA.R_oeis_a357961_R2
open OMA.S_oeis_a357961 Function Set

private theorem unused_infinite (l : List ℕ) : (Set.ofPred (fun m : ℕ => 0 < m ∧ m ∉ l)).Infinite := by
  classical
  have h : (({0} : Set ℕ) ∪ (↑l.toFinset : Set ℕ)).Finite := (Set.finite_singleton 0).union l.toFinset.finite_toSet
  apply h.infinite_compl.mono
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
    List.mem_toFinset, not_or] at hm
  exact ⟨Nat.pos_of_ne_zero hm.1, hm.2⟩

private theorem next_mem_unused (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  Nat.nth_mem_of_infinite (unused_infinite l) _

private theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  cases n - 1 with
  | zero => decide
  | succ k => exact (next_mem_unused _).1

private theorem earlier_mem {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    decide
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp [a, terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem injective_positive : Set.InjOn a (Set.Ioi 0) := by
  have hlt : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hbefore := earlier_mem (by omega : i ≤ k)
    have hfresh := (next_mem_unused (terms k)).2
    intro heq
    rw [heq] at hbefore
    exact hfresh hbefore
  intro x hx y hy heq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hx).ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hy).ne'
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hlt _ _ hl heq).elim
  · rw [he]
  · exact (hlt _ _ hg heq.symm).elim

private theorem positive_map : MapsTo a (Ioi 0) (Ioi 0) := fun x _ => a_pos x

private theorem no_repeat {n : ℕ} (hn : 0 < n) (hc : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] n = n) : Injective (fun i : ℕ => a^[i] n) := by
  have hne : ∀ i j : ℕ, i < j → a^[i] n ≠ a^[j] n := by
    intro i j hlt he
    have hji : j = i + (j-i) := by omega
    rw [hji,Function.iterate_add_apply] at he
    have hsmall := injective_positive.iterate positive_map i hn ((positive_map.iterate (j-i)) hn) he
    exact hc ⟨j-i,by omega,hsmall.symm⟩
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact (hne _ _ hij he).elim
  · exact h
  · exact (hne _ _ hji he.symm).elim

/-- Every large dyadic scale has a nearby cut whose escaping arrows start at
one of at most `log₂((m+3)²)` positions immediately below the cut. -/
def H1 : Prop := ∀ m : ℕ, 7 ≤ m → ∃ N : ℕ,
  2^m < N ∧ N ≤ 2^m+(m+1)*(m+2) ∧
  ∀ i : ℕ, 0 < i → i ≤ N → N < a i → N - Nat.log 2 ((m+3)^2) < i

/-- Weak descent is required only in a sparse band near each power of two.
The iterate can land at a strictly smaller index or return to the start. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ i : ℕ,
  0 < i → 2^m - Nat.log 2 ((m+3)^2) < i → i ≤ 2^m+(m+1)*(m+2) →
  ∃ k : ℕ, 0 < k ∧ a^[k] i ≤ i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357961.main := by
  classical
  intro thin recurrent n hn
  by_contra hc
  let m := max 7 n
  have hm : 7 ≤ m := le_max_left ..
  obtain ⟨N,hN,hr,hs⟩ := thin m hm
  have hnN : n ≤ N := (le_max_right 7 n).trans ((Nat.lt_pow_self (n:=m) (by decide : 1 < 2)).le.trans hN.le)
  let visit := fun t : ℕ => a^[t] n
  let visits : Set ℕ := visit ⁻¹' Iic N
  have hfinite : visits.Finite := (Set.finite_Iic N).preimage (no_repeat hn hc).injOn
  have hzero : 0 ∈ visits := hnN
  let times := hfinite.toFinset
  have htimes : times.Nonempty := ⟨0,hfinite.mem_toFinset.mpr hzero⟩
  let M := times.max' htimes
  have hM : M ∈ times := times.max'_mem htimes
  have hlast : ∀ t, M < t → N < visit t := by
    intro t ht
    by_contra! h
    have htim : t ∈ times := hfinite.mem_toFinset.mpr h
    exact (not_le.mpr ht) (times.le_max' t htim)
  let x := visit M
  have hx : x ≤ N := hfinite.mem_toFinset.mp hM
  have hpx : 0 < x := (positive_map.iterate M) hn
  have hnext : N < a x := by
    have := hlast (M+1) (by omega)
    simpa [x,visit,Function.iterate_succ_apply'] using this
  have hthin := hs x hpx hx hnext
  obtain ⟨k,hk,hback⟩ := recurrent m hm x hpx (by omega) (hx.trans hr)
  have habove := hlast (k+M) (by omega)
  rw [show visit (k+M) = a^[k] x from Function.iterate_add_apply ..] at habove
  exact (not_lt.mpr (hback.trans hx)) habove

end OMA.R_oeis_a357961_R2
