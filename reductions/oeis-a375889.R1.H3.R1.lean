import OMAReductions.R_oeis_a375889_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A375889
Compare the long-run criterion discussed by @brennanmceachran
in board note 2510098. Here even sparse representatives suffice.
Use only residue coverage in tails. No bound on the waiting time,
on the size of the representatives, or on the density is required.
-/
namespace OMA.R_oeis_a375889_R1_H3_R1

open OMA.S_oeis_a375889 Finset

def H1 : Prop := ∀ d r N : ℕ, r < d → ∃ n > N, a n % d = r

def H2 : Prop := ∀ m y : ℕ, 1 < m → y % (m * 2^m) = m →
    1 < Nat.gcd m y ∧ m &&& y = min m y

lemma mask : H2 := by
  intro m y hm he
  have h : m ≤ y := he ▸ Nat.mod_le y (m * 2^m)
  have k := Nat.lt_two_pow_self (n := m)
  have ha := Nat.mod_mod_of_dvd y (show m ∣ m * 2^m from dvd_mul_right _ _)
  rw [he, Nat.mod_self] at ha
  have hb := Nat.mod_mod_of_dvd y (show 2^m ∣ m * 2^m from dvd_mul_left _ _)
  rw [he, Nat.mod_eq_of_lt k] at hb
  refine ⟨?_,?_⟩
  · rwa [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero ha.symm)]
  · rw [min_eq_left h, ← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left k),
      Nat.and_mod_two_pow, Nat.mod_eq_of_lt k, ← hb, Nat.and_self]

lemma prev (n x : ℕ) : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i,hi,e⟩ | e)
      · exact ⟨i, by omega,e⟩
      · exact ⟨n,by omega,e.symm⟩
    · rintro ⟨i,hi,e⟩
      by_cases h : i = n
      · subst i
        exact Or.inr e.symm
      exact Or.inl ⟨i,by omega,e⟩

theorem main : H1 → H2 → OMA.R_oeis_a375889_R1.H3 := by
  intro res ok m hm
  by_cases h : m = 1
  · exact ⟨0,by simp [a,pre,OMA.S_oeis_a375889.next,h]⟩
  by_contra miss
  have first (x : ℕ) : ∃ t, (∃ i, a i = x) → a t = x := by
    by_cases hx : ∃ i, a i = x
    · exact ⟨hx.choose, fun _ => hx.choose_spec⟩
    exact ⟨0, fun e => (hx e).elim⟩
  choose t ht using first
  have hlt : m < m*2^m := by
    have p := Nat.lt_two_pow_self (n := m)
    nlinarith
  obtain ⟨n,hn,en⟩ := res _ _ ((range (m+1)).sup t) hlt
  have last : (pre (n+1)).getLastD 0 = a n := by simp [pre,a]
  let C := {x : ℕ | 0 < x ∧ x ∉ pre (n+1) ∧ 1 < Nat.gcd x ((pre (n+1)).getLastD 0) ∧
    x &&& (pre (n+1)).getLastD 0 = min x ((pre (n+1)).getLastD 0)}
  have mem : m ∈ C := by
    refine ⟨hm,fun hh => ?_,?_⟩
    · obtain ⟨i,_,e⟩ := (prev _ _).mp hh
      exact miss ⟨i,e⟩
    · rw [last]
      exact ok m _ (by omega) en
  have len (j : ℕ) : (pre j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [pre,ih]
  have h0 : pre (n+1) ≠ [] := by
    intro e
    have := len (n+1)
    rw [e,List.length_nil] at this
    omega
  have h1 : pre (n+1) ≠ [1] := by
    intro e
    have := len (n+1)
    rw [e,List.length_singleton] at this
    omega
  have e : a (n+1) = sInf C := by
    unfold a OMA.S_oeis_a375889.next
    rw [if_neg h0,if_neg h1]
  have fresh := (Nat.sInf_mem (show C.Nonempty from ⟨m,mem⟩)).2.1
  have sm : a (n+1) ≤ m := e.trans_le (Nat.sInf_le mem)
  have early : t (a (n+1)) < n :=
    lt_of_le_of_lt (le_sup (f := t) (mem_range.mpr (by omega : a (n+1) < m+1))) hn
  apply fresh
  exact (prev _ _).mpr ⟨t (a (n+1)), by omega,(ht _ ⟨n+1,rfl⟩).trans e⟩

end OMA.R_oeis_a375889_R1_H3_R1
