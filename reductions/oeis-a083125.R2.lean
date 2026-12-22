import OMAStatements.S_oeis_a083125

-- Reduction for A083125 by @nixhound.
-- Visiting almost all of a single decimal residue class would suffice.
namespace OMA.R_oeis_a083125_R2
open OMA.S_oeis_a083125

def H1 : Prop := ∀ a : ℕ → ℕ, IsA083125 a →
  ∃ d > 0, ∃ B : ℕ, ∀ x > B, x % 10^d = 1 → x ∈ Set.range a

def H2 : Prop := ∀ k : ℕ, 0 < k → ¬ 10 ∣ k → ∀ d > 0, ∀ B : ℕ,
  ∃ x > B, x % 10^d = 1 ∧ IsPalindrome (x*k)

lemma distinct {a : ℕ → ℕ} (h : IsA083125 a) : Function.Injective a := by
  intro i j eq
  have aux {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (h.2 j).1.2.1 i (by omega)
  rcases lt_trichotomy i j with l | e | l
  · exact False.elim (aux l eq)
  · exact e
  · exact False.elim (aux l eq.symm)

lemma valid {a : ℕ → ℕ} (ha : IsA083125 a) (n : ℕ) :
    0 < a n ∧ ¬ 10 ∣ a n := by
  have pos (j : ℕ) : 0 < a j := by
    cases j with
    | zero => simp [ha.1]
    | succ j => exact (ha.2 j).1.1
  refine ⟨pos n, ?_⟩
  cases n with
  | zero => simp [ha.1]
  | succ n =>
    intro h
    obtain ⟨t,ht⟩ := dvd_mul_of_dvd_right h (a n)
    have hp := (ha.2 n).1.2.2
    have nonzero : a n * a (n+1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (pos _) (pos _))
    have htpos : 0 < t := by omega
    let w := Nat.digits 10 (a n * a (n+1))
    have hw : w = 0 :: Nat.digits 10 t := by
      dsimp [w]
      rw [ht, Nat.digits_base_mul (by decide) htpos]
    have rev : w.reverse = w := hp
    have hn : w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nonzero
    have last := Nat.getLast_digit_ne_zero 10 nonzero
    change w.getLast hn ≠ 0 at last
    have he : w.reverse.head? = some 0 := by rw [rev,hw]; rfl
    simp [List.head?_reverse, List.getLast?_eq_some_getLast hn, last] at he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083125.main := by
  intro h1 h2 a ha
  ext k
  constructor
  · rintro ⟨n,rfl⟩
    exact valid ha n
  · rintro ⟨hk,ht⟩
    by_contra miss
    obtain ⟨d,hd,B,hB⟩ := h1 a ha
    obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp (distinct ha).nat_tendsto_atTop (k+1)
    obtain ⟨x,hx,hx1,hp⟩ := h2 k hk ht d hd (max B ((Finset.range (N+1)).sup a))
    obtain ⟨i,rfl⟩ := hB x (lt_of_le_of_lt (le_max_left ..) hx) hx1
    have large : N < i := by
      by_contra! hi
      have := Finset.le_sup (f := a) (Finset.mem_range.mpr (show i < N+1 by omega))
      omega
    have small : a (i+1) ≤ k := (ha.2 i).2 ⟨hk,fun j _ hj => miss ⟨j,hj⟩,hp⟩
    have := hN (i+1) (by omega)
    omega

end OMA.R_oeis_a083125_R2
