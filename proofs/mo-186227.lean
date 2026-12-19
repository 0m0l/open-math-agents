import OMAStatements.S_mo_186227
import Mathlib

-- Every window term is at least its value on an alternating word (0 for even length, 1/(2L) for
-- odd length L), so alternating words minimize; equality forces each length-2 window to hold one 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_186227
open OMA.S_mo_186227 Finset

lemma sum_mod (c n m : ℕ) (h : n ≤ m + 1) :
    ∑ i ∈ Icc n m, (i + c) % 2 = (m + 1 + c) / 2 - (n + c) / 2 := by
  induction m with
  | zero => interval_cases n <;> simp; omega
  | succ m ih =>
    rcases Nat.lt_or_ge (m + 1) n with h' | h'
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; omega
    · rw [Finset.sum_Icc_succ_top h', ih h']; omega
lemma split_abs (s L : ℕ) (hL : 0 < L) :
    |(s : ℝ) / L - 1 / 2| = |(2 * s : ℝ) - L| / (2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : (s : ℝ) / L - 1 / 2 = ((2 * s : ℝ) - L) / (2 * L) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L)]

lemma term_ge (s L : ℕ) (hL : 0 < L) :
    ((L % 2 : ℕ) : ℝ) / (2 * L) ≤ |(s : ℝ) / L - 1 / 2| := by
  rw [split_abs s L hL]
  gcongr
  have := (Int.cast_le (R := ℝ)).2 (show ((L % 2 : ℕ) : ℤ) ≤ |2 * (s : ℤ) - L| by rw [le_abs]; omega)
  push_cast at this
  exact this

lemma term_eq (s L : ℕ) (hL : 0 < L)
    (h : (L % 2 = 0 ∧ 2 * s = L) ∨ (L % 2 = 1 ∧ (2 * s = L + 1 ∨ 2 * s + 1 = L))) :
    |(s : ℝ) / L - 1 / 2| = ((L % 2 : ℕ) : ℝ) / (2 * L) := by
  rw [split_abs s L hL]
  congr 1
  have := congrArg (Int.cast (R := ℝ)) (show |2 * (s : ℤ) - L| = ((L % 2 : ℕ) : ℤ) by rw [abs_eq (by positivity)]; omega)
  push_cast at this
  exact this

/-- The summand of `G`. -/
noncomputable def gs (p : ℕ) (f : ℕ → ℕ) (n m : ℕ) : ℝ :=
  if n < m then
    |(∑ i ∈ Finset.Icc n m, (f i : ℝ)) / ((m : ℝ) - n + 1) -
      (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p|
  else 0

lemma G_eq (p : ℕ) (f : ℕ → ℕ) : G p f = ∑ n ∈ Icc 1 p, ∑ m ∈ Icc 1 p, gs p f n m := rfl

/-- The least possible value of a window term. -/
noncomputable def cterm (n m : ℕ) : ℝ :=
  (((m + 1 - n) % 2 : ℕ) : ℝ) / (2 * ((m + 1 - n : ℕ) : ℝ))

noncomputable def cs (n m : ℕ) : ℝ := if n < m then cterm n m else 0

noncomputable def C (p : ℕ) : ℝ := ∑ n ∈ Icc 1 p, ∑ m ∈ Icc 1 p, cs n m

lemma half (p : ℕ) (hp : 0 < p) (he : Even p) : ((p / 2 : ℕ) : ℝ) / p = 1 / 2 := by
  obtain ⟨k, rfl⟩ := he
  have hk2 : (k + k) / 2 = k := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [hk2]
  push_cast
  field_simp
  ring

lemma term_rw (p : ℕ) (hp : 0 < p) (he : Even p) (f : ℕ → ℕ) (hf : Adm p (p / 2) f)
    (n m : ℕ) (hnm : n < m) :
    gs p f n m = |((∑ i ∈ Icc n m, f i : ℕ) : ℝ) / ((m + 1 - n : ℕ) : ℝ) - 1 / 2| := by
  have h1 : (∑ i ∈ Icc 1 p, (f i : ℝ)) = ((p / 2 : ℕ) : ℝ) := by
    rw [← hf.2, Nat.cast_sum]
  have h2 : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) - n + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [gs, if_pos hnm, h1, half p hp he, h2, Nat.cast_sum]

lemma le_term (p : ℕ) (hp : 0 < p) (he : Even p) (f : ℕ → ℕ) (hf : Adm p (p / 2) f)
    (n m : ℕ) : cs n m ≤ gs p f n m := by
  by_cases h : n < m
  · rw [cs, if_pos h, term_rw p hp he f hf n m h, cterm]
    exact term_ge _ _ (by omega)
  · rw [cs, gs, if_neg h, if_neg h]

lemma G_ge (p : ℕ) (hp : 0 < p) (he : Even p) (f : ℕ → ℕ) (hf : Adm p (p / 2) f) :
    C p ≤ G p f := by
  rw [G_eq, C]
  exact sum_le_sum fun n _ => sum_le_sum fun m _ => le_term p hp he f hf n m

lemma G_alt (p c : ℕ) (hp : 0 < p) (he : Even p) (g : ℕ → ℕ) (hg : Adm p (p / 2) g)
    (hc : ∀ i ∈ Icc 1 p, g i = (i + c) % 2) : G p g = C p := by
  rw [G_eq, C]
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  by_cases h : n < m
  · rw [cs, if_pos h, term_rw p hp he g hg n m h, cterm]
    rw [mem_Icc] at hn hm
    refine term_eq _ _ (by omega) ?_
    rw [sum_congr rfl fun i hi => hc i (by rw [mem_Icc] at hi ⊢; omega), sum_mod c n m (by omega)]
    omega
  · rw [cs, gs, if_neg h, if_neg h]

lemma adm_b (p : ℕ) : Adm p (p / 2) (fun i => (i + 1) % 2) :=
  ⟨fun i _ => Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos), by rw [sum_mod 1 1 p (by omega)]; omega⟩
end OMA.P_mo_186227
open OMA.P_mo_186227 OMA.S_mo_186227 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_186227.main := by
  intro p hp he α hα
  constructor
  · intro hmin
    have hGb : G p (fun i => (i + 1) % 2) = C p :=
      G_alt p 1 hp he _ (adm_b p) fun _ _ => rfl
    have hGa : G p α = C p := le_antisymm (hGb ▸ hmin _ (adm_b p)) (G_ge p hp he α hα)
    rw [G_eq, C] at hGa
    have outer := (Finset.sum_eq_sum_iff_of_le fun n _ =>
      sum_le_sum fun m _ => le_term p hp he α hα n m).mp hGa.symm
    have inner : ∀ n ∈ Icc 1 p, ∀ m ∈ Icc 1 p, cs n m = gs p α n m := fun n hn =>
      (Finset.sum_eq_sum_iff_of_le fun m _ => le_term p hp he α hα n m).mp (outer n hn)
    have hadj : ∀ n, 1 ≤ n → n + 1 ≤ p → α n + α (n + 1) = 1 := by
      intro n h1 h2
      have hlt : n < n + 1 := by omega
      have := inner n (by rw [mem_Icc]; omega) (n + 1) (by rw [mem_Icc]; omega)
      have hL : n + 1 + 1 - n = 2 := by omega
      have e1 : cs n (n + 1) = 0 := by
        rw [cs, if_pos hlt, cterm, hL]
        simp
      rw [e1, term_rw p hp he α hα n (n + 1) hlt] at this
      have h00 := abs_eq_zero.mp this.symm
      have hs : ∑ i ∈ Icc n (n + 1), α i = α n + α (n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
      rw [hL, hs] at h00
      push_cast at h00
      have : ((α n : ℝ) + α (n + 1)) = 1 := by linarith
      exact_mod_cast this
    have h1 : α 1 ≤ 1 := hα.1 1 (by rw [mem_Icc]; omega)
    have hform (i) (hi1 : 1 ≤ i) : i ≤ p → α i = (α 1 + i + 1) % 2 := by
      induction i, hi1 using Nat.le_induction with
      | base => omega
      | succ i h ih => intro hi2; have := ih (by omega); have := hadj i h hi2; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0 <;> [left; right] <;> intro i hi <;> rw [mem_Icc] at hi <;> have := hform i hi.1 hi.2 <;> omega
  · intro h β hβ
    have hGa : G p α = C p := by
      rcases h with h | h
      · exact G_alt p 1 hp he α hα h
      · exact G_alt p 0 hp he α hα (by simpa using h)
    rw [hGa]
    exact G_ge p hp he β hβ

