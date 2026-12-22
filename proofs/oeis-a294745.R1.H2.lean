import OMAReductions.R_oeis_a294745_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.A294745Aux
open OMA.S_oeis_a294745

private lemma pick (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let b := l.sum + (diffs l).sum + 1
  let d := b * (2 * b + 1)
  have hb : 0 < b := by dsimp [b]; omega
  have hd : b ≤ d := by dsimp [d]; nlinarith
  have ht : IsTri d := by
    refine ⟨b * 2, ?_⟩
    dsimp [d]
    have he : b * 2 * (b * 2 + 1) = (b * (2*b+1)) * 2 := by ring
    rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  let m := l.headD 0 + d
  have hm : 0 < m := by dsimp [m]; omega
  have hml : m ∉ l := by
    intro h
    have hh := List.le_sum_of_mem h
    dsimp [b, m] at *
    omega
  have hdist : Nat.dist m (l.headD 0) = d := by
    dsimp [m]
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_add_right _ _)]
    omega
  have hdl : d ∉ diffs l := by
    intro h
    have hh := List.le_sum_of_mem h
    dsimp [b] at hd
    omega
  have he : ({m : ℕ | 0 < m ∧ m ∉ l ∧ IsTri (Nat.dist m (l.headD 0)) ∧
      Nat.dist m (l.headD 0) ∉ diffs l} : Set ℕ).Nonempty :=
    ⟨m, hm, hml, by rw [hdist]; exact ht, by rw [hdist]; exact hdl⟩
  exact ⟨(Nat.sInf_mem he).1, (Nat.sInf_mem he).2.1⟩

private lemma inv (k : ℕ) : (terms k).Nodup ∧ (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, (pick _).2, ih.1, ih.2]

private lemma pref {n m : ℕ} (h : n ≤ m) :
    ∃ l, (terms m).reverse = (terms n).reverse ++ l := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m h ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [next (terms m)], by rw [terms, List.reverse_cons, hl, List.append_assoc]⟩

private lemma stable {n m i : ℕ} (h : n ≤ m) (hi : i < (terms n).length) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨l, hl⟩ := pref h
  rw [hl, List.getD_append _ _ _ _ (by simpa using hi)]

theorem injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm hnm
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  let k := max n m
  have hn' : n - 1 < (terms n).length := by rw [(inv n).2]; omega
  have hm' : m - 1 < (terms m).length := by rw [(inv m).2]; omega
  have hnk : n - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, (inv k).2]; dsimp [k]; omega
  have hmk : m - 1 < (terms k).reverse.length := by
    rw [List.length_reverse, (inv k).2]; dsimp [k]; omega
  have he : (terms k).reverse.getD (n-1) 0 = (terms k).reverse.getD (m-1) 0 := by
    rw [stable (le_max_left n m) hn', stable (le_max_right n m) hm']
    simpa [a, show n ≠ 0 by omega, show m ≠ 0 by omega] using hnm
  rw [List.getD_eq_getElem _ _ hnk, List.getD_eq_getElem _ _ hmk] at he
  have hidx := (List.getElem_inj (List.nodup_reverse.mpr (inv k).1)).mp he
  omega

theorem positive : Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  intro n hn
  change 1 ≤ n at hn
  have hi : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, (inv n).2]
    omega
  have hm : (terms n).reverse.getD (n-1) 0 ∈ terms n := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem hi)
  change 1 ≤ a n
  simp only [a, if_neg (show n ≠ 0 by omega)]
  have hp : ∀ k x, x ∈ terms k → 0 < x := by
    intro k
    induction k with
    | zero => simp [terms]
    | succ k ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (pick _).1
      · exact ih x hx
  exact hp n _ hm

end OMA.A294745Aux

theorem OMA.solution : OMA.R_oeis_a294745_R1.H2 := OMA.A294745Aux.injective
