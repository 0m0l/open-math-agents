import OMAReductions.R_oeis_a358444_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

namespace OMA.A358444Aux
open OMA.S_oeis_a358444

private lemma pick_spec (x y : ℕ) (t : List ℕ) (hx : 0 < x) (hy : 0 < y) :
    let m := sInf {m : ℕ | 0 < m ∧ m ∉ (x :: y :: t) ∧ 1 < Nat.gcd m (y ^ 2 + x ^ 2)}
    0 < m ∧ m ∉ (x :: y :: t) := by
  have hd : 1 < y ^ 2 + x ^ 2 := by nlinarith
  let d := y ^ 2 + x ^ 2
  let s := (x :: y :: t).sum + 1
  have hs : 0 < s := by dsimp [s]; omega
  have hm : 0 < d * s := Nat.mul_pos (by dsimp [d]; omega) hs
  have hnot : d * s ∉ (x :: y :: t) := by
    intro h
    have hh := List.le_sum_of_mem h
    have hh' : s ≤ d * s := by
      have : 1 ≤ d := by dsimp [d]; omega
      simpa using Nat.mul_le_mul_right s this
    have hh0 : (x :: y :: t).sum < s := Nat.lt_succ_self _
    omega
  have hg : 1 < Nat.gcd (d * s) d := by
    rw [Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right d s)]
    exact hd
  have he : ({m : ℕ | 0 < m ∧ m ∉ (x :: y :: t) ∧
      1 < Nat.gcd m (y ^ 2 + x ^ 2)} : Set ℕ).Nonempty :=
    ⟨d * s, hm, hnot, hg⟩
  exact ⟨(Nat.sInf_mem he).1, (Nat.sInf_mem he).2.1⟩

private lemma inv (k : ℕ) : (build k).Nodup ∧
    (∀ x ∈ build k, 0 < x) ∧ (build k).length = k + 2 := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    rcases ih with ⟨hn, hp, hl⟩
    cases he : build k with
    | nil => simp [he] at hl
    | cons x l =>
      cases l with
      | nil => simp [he] at hl
      | cons y t =>
        have hx : 0 < x := hp x (by simp [he])
        have hy : 0 < y := hp y (by simp [he])
        obtain ⟨hm, hnot⟩ := pick_spec x y t hx hy
        simp only [build, he]
        refine ⟨List.nodup_cons.mpr ⟨hnot, ?_⟩, ?_, ?_⟩
        · simpa [he] using hn
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hm
          · exact hp z (by simpa [he] using hz)
        · simpa [he] using congrArg Nat.succ hl

private lemma step (k : ℕ) : ∃ v, build (k + 1) = v :: build k := by
  have hl := (inv k).2.2
  cases he : build k with
  | nil => simp [he] at hl
  | cons x l =>
    cases l with
    | nil => simp [he] at hl
    | cons y t =>
      refine ⟨sInf {m : ℕ | 0 < m ∧ m ∉ (x :: y :: t) ∧
        1 < Nat.gcd m (y ^ 2 + x ^ 2)}, ?_⟩
      simp [build, he]

private lemma pref {n m : ℕ} (h : n ≤ m) :
    ∃ l, (build m).reverse = (build n).reverse ++ l := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m h ih =>
    obtain ⟨v, hv⟩ := step m
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [v], by rw [hv, List.reverse_cons, hl, List.append_assoc]⟩

private lemma stable {n m i : ℕ} (h : n ≤ m) (hi : i < (build n).length) :
    (build m).reverse.getD i 0 = (build n).reverse.getD i 0 := by
  obtain ⟨l, hl⟩ := pref h
  rw [hl, List.getD_append _ _ _ _ (by simpa using hi)]

theorem injective : Set.InjOn a (Set.Ici 1) := by
  intro n hn m hm hnm
  let k := max n m
  have hn' : n - 1 < (build n).length := by rw [(inv n).2.2]; omega
  have hm' : m - 1 < (build m).length := by rw [(inv m).2.2]; omega
  have hnk : n - 1 < (build k).reverse.length := by
    rw [List.length_reverse, (inv k).2.2]
    dsimp [k]; omega
  have hmk : m - 1 < (build k).reverse.length := by
    rw [List.length_reverse, (inv k).2.2]
    dsimp [k]; omega
  have he : (build k).reverse.getD (n-1) 0 = (build k).reverse.getD (m-1) 0 := by
    rw [stable (le_max_left n m) hn', stable (le_max_right n m) hm']
    exact hnm
  rw [List.getD_eq_getElem _ _ hnk, List.getD_eq_getElem _ _ hmk] at he
  have hidx := (List.getElem_inj (List.nodup_reverse.mpr (inv k).1)).mp he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  omega

theorem positive : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro n hn
  have hi : n - 1 < (build n).reverse.length := by
    rw [List.length_reverse, (inv n).2.2]
    omega
  have hm : (build n).reverse.getD (n-1) 0 ∈ build n := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem hi)
  exact (inv n).2.1 _ hm

end OMA.A358444Aux

theorem OMA.solution : OMA.R_oeis_a358444_R1.H2 := OMA.A358444Aux.injective
