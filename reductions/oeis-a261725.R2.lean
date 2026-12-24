import OMAStatements.S_oeis_a261725

-- Reduction oeis-a261725.R2
-- Credit: @a458312

/-!
## Last digits of first exits and fresh finite scans

For a width B, a scan starts anywhere in [0,B), takes the smallest
unvisited neighbor still in that interval, and stops when stuck. L is
its last index, so L+1 vertices have been visited.

H1: start a k-digit scan at zero. Use the last d digits of its terminal
vertex to start a fresh d-digit scan. Apart from a single set E of
dimensions k, the entire latter scan is copied with 10^k added before
the infinite walk first crosses 10^(k+1). The number of exceptions is
at most the number of unvisited cells of the d-digit scan from zero.

H2: a condition on finite boxes alone. For each target m, find a width
and more successful dimensions than this allowance. The starting points
of the smaller scans need not be arbitrary and the dimensions need not
be consecutive. A sufficient condition is that for each m some box has
m common to all its scans.

The leading-digit observation and suffix idea are due to the prior
work on this problem (desk note 466805, R1, and the fresh scans discussed
by mariebks). Here the exceptions are explicitly counted.
-/

namespace OMA.R_oeis_a261725_R2
open OMA.S_oeis_a261725 Finset
open scoped Classical

def H1 : Prop :=
  let scan := fun (B : ℕ) (u : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, u i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
    (∀ i < L, Adj (u i) (u (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
      i < L ∧ u (i+1) ≤ y
  ∀ d : ℕ, ∃ (E : Finset ℕ) (f : ℕ → ℕ) (L : ℕ),
    scan (10^d) f L ∧ f 0 = 0 ∧ L+1+E.card ≤ 10^d ∧
    ∀ k ≥ d, k ∉ E → ∃ (v : ℕ → ℕ) (P : ℕ) (u : ℕ → ℕ) (T n : ℕ),
      scan (10^k) v P ∧ v 0 = 0 ∧ scan (10^d) u T ∧ u 0 = v P % 10^d ∧
      (∀ j ≤ T, a (n+j) = 10^k+u j) ∧ ∀ j ≤ n+T, a j < 10^(k+1)

def H2 : Prop :=
  let scan := fun (B : ℕ) (u : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, u i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
    (∀ i < L, Adj (u i) (u (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
      i < L ∧ u (i+1) ≤ y
  ∀ m : ℕ, ∃ (d : ℕ) (S : Finset ℕ), m < 10^d ∧
    (∀ f L, scan (10^d) f L → f 0 = 0 → 10^d < L+1+S.card) ∧
    ∀ k ∈ S, d ≤ k ∧ ∀ v P, scan (10^k) v P → v 0 = 0 →
      ∀ u T, scan (10^d) u T → u 0 = v P % 10^d → ∃ i ≤ T, u i = m

lemma history (n x : ℕ) : x ∈ terms n ↔ ∃ j < n+1, a j = x := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    rw [terms,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,h,e⟩)
      · exact ⟨n+1,by omega,e.symm⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,h,e⟩
    rcases (by omega : j = n+1 ∨ j < n+1) with rfl|hl
    · exact Or.inl e.symm
    exact Or.inr ⟨j,hl,e⟩

lemma spec (n : ℕ) : ¬ (∃ i < n+1, a i = a (n+1)) ∧ Adj (a n) (a (n+1)) ∧
    ∀ x, ¬ (∃ i < n+1, a i = x) → Adj (a n) x → a (n+1) ≤ x := by
  let b := max (a n) ((terms n).toFinset.sup id)
  have large : b < 10^(b+1) := by
    exact (Nat.lt_two_pow_self (n:=b)).trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) b).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht : a n < 10^(b+1) := (le_max_left ..).trans_lt large
  let C := {y : ℕ | y ∉ terms n ∧ Adj (a n) y}
  have good : C.Nonempty := by
    refine ⟨a n + 10^(b+1),?_,⟨b+1,Or.inl ⟨rfl,?_⟩⟩⟩
    · intro h
      have hh : a n + 10^(b+1) ≤ (terms n).toFinset.sup id :=
        le_sup (f:=id) (List.mem_toFinset.mpr h)
      have hu : (terms n).toFinset.sup id ≤ b := le_max_right ..
      omega
    rw [Nat.div_eq_of_lt ht]
    decide
  have hc : a (n+1) ∈ C := Nat.sInf_mem good
  refine ⟨fun h => hc.1 ((history n _).mpr h),hc.2,?_⟩
  intro x hx ha
  exact Nat.sInf_le (show x ∈ C from ⟨fun h => hx ((history n _).mp h),ha⟩)

theorem one_to_one : Function.Injective a := by
  have dif {i j : ℕ} (h : i < j) : a i ≠ a j := by
    intro he
    cases j with
    | zero => omega
    | succ k => exact (spec k).1 ⟨i,h,he⟩
  intro i j h
  rcases lt_trichotomy i j with ij|ij|ij
  · exact (dif ij h).elim
  · exact ij
  exact (dif ij h.symm).elim

lemma drop_power {k x n : ℕ} (hx : x < 10^k) (he : a n = 10^k+x) :
    x ∈ Set.range a := by
  by_contra h
  have nf : ¬ ∃ i < n+1, a i = x := by rintro ⟨i,_,e⟩; exact h ⟨i,e⟩
  have ha : Adj (a n) x := by
    rw [he]
    exact ⟨k,Or.inr ⟨add_comm ..,by rw [Nat.div_eq_of_lt hx]; decide⟩⟩
  have hu := (spec n).2.2 _ nf ha
  have step := (spec n).2.1
  rw [he] at step
  obtain ⟨j,⟨h0,_⟩|⟨h0,_⟩⟩ := step
  · have := Nat.zero_le (10^j)
    omega
  have hj : j ≤ k := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show k+1 ≤ j by omega)
    rw [pow_succ] at this
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  exact h ⟨n+1,by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261725.main := by
  intro copies tests
  refine ⟨Set.mapsTo_univ ..,one_to_one.injOn,?_⟩
  intro m _
  obtain ⟨d,S,hm,hl,hs⟩ := tests m
  obtain ⟨E,f,L,hf,zero,small,rep⟩ := copies d
  have big := hl f L hf zero
  have hn : ¬ S ⊆ E := fun h => by have := card_le_card h; omega
  obtain ⟨k,hk,hout⟩ := not_subset.mp hn
  obtain ⟨hd,h⟩ := hs k hk
  obtain ⟨v,P,u,T,n,hv,hv0,hu,hu0,eq,_⟩ := rep k hd hout
  obtain ⟨i,hi,e⟩ := h v P hv hv0 u T hu hu0
  have val := eq i hi
  rw [e] at val
  obtain ⟨j,hj⟩ := drop_power (hm.trans_le (Nat.pow_le_pow_right (by decide) hd)) val
  exact ⟨j,Set.mem_univ _,hj⟩

end OMA.R_oeis_a261725_R2
