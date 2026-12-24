import OMAStatements.S_oeis_a236269
import Mathlib

namespace OMA.W234

open OMA.S_oeis_a236269

theorem nxt_spec (L : List ℕ) (hL : ∀ x ∈ L, x ≤ L.headD 0) :
    L.headD 0 < nxt L ∧ ∀ x ∈ L, ∀ y ∈ L, x + nxt L ≠ 2 * y := by
  unfold nxt
  cases hf : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    refine ⟨by omega, ?_⟩
    intro x hx y hy
    have := hL y hy
    omega
  | some m =>
    simp only [Option.getD_some]
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [List.mem_range'] at hm
    simp only [List.all_eq_true, decide_eq_true_eq] at hp
    refine ⟨by omega, ?_⟩
    intro x hx y hy
    exact hp x hx y hy

theorem terms_le (n : ℕ) : ∀ x ∈ terms n, x ≤ (terms n).headD 0 := by
  induction n with
  | zero => intro x hx; simp [terms] at hx ⊢; omega
  | succ n ih =>
    intro x hx
    simp only [terms, List.mem_cons, List.headD_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_rfl
    · exact le_trans (ih x hx) (nxt_spec _ ih).1.le

theorem s_succ_succ (n : ℕ) : s (n+2) = nxt (terms n) := by
  simp [s, terms]

theorem s_strict : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simp [s, terms]
  | succ n =>
    rw [s_succ_succ]
    have := (nxt_spec _ (terms_le n)).1
    simpa [s] using this

theorem mem_terms (n i : ℕ) (hi : i ≤ n + 1) : s i ∈ terms n := by
  induction n with
  | zero =>
    interval_cases i <;> simp [s, terms]
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 2) with h | h
    · simp only [terms]
      exact List.mem_cons_of_mem _ (ih (by omega))
    · have : i = n + 2 := by omega
      subst this
      rw [s_succ_succ]
      simp [terms]

theorem ap_free (i j k : ℕ) (hij : i < j) (hjk : j < k) : s i + s k ≠ 2 * s j := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [s_succ_succ]
  exact (nxt_spec _ (terms_le n)).2 _ (mem_terms n i (by omega)) _ (mem_terms n j (by omega))

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_oeis_a236269.main := by
  intro hB
  obtain ⟨B, hB⟩ := hB
  have gap : ∀ m, OMA.S_oeis_a236269.s (m+1) ≤ OMA.S_oeis_a236269.s m + B := by
    intro m
    have h1 : OMA.S_oeis_a236269.a (m+1) ≤ B := hB ⟨m+1, by simp, rfl⟩
    simp only [OMA.S_oeis_a236269.a, Nat.add_sub_cancel] at h1
    omega
  have hex : ∀ x : ℕ, ∃ g : ℕ, g ≤ B ∧ ∃ n, OMA.S_oeis_a236269.s n = x + g := by
    intro x
    have hE : ∃ n, x ≤ OMA.S_oeis_a236269.s n := ⟨x, OMA.W234.s_strict.id_le x⟩
    classical
    have hspec := Nat.find_spec hE
    rcases hn : Nat.find hE with _ | m
    · rw [hn] at hspec
      have : OMA.S_oeis_a236269.s 0 = 0 := rfl
      exact ⟨0, by omega, 0, by omega⟩
    · rw [hn] at hspec
      have hmin := Nat.find_min hE (show m < Nat.find hE by omega)
      have := gap m
      exact ⟨OMA.S_oeis_a236269.s (m+1) - x, by omega, m+1, by omega⟩
  choose g hg using hex
  let C : ℕ → Fin (B+1) := fun x => ⟨g x, Nat.lt_succ_of_le (hg x).1⟩
  obtain ⟨d, hd, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy ({0, 1, 2} : Finset ℕ) C
  have h0 := hc 0 (by simp)
  have h1 := hc 1 (by simp)
  have h2 := hc 2 (by simp)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, C] at h0 h1 h2
  have e1 : g (d + b) = g b := by rw [← h0] at h1; exact congrArg Fin.val h1
  have e2 : g (d * 2 + b) = g b := by rw [← h0] at h2; exact congrArg Fin.val h2
  obtain ⟨p, hp⟩ := (hg b).2
  obtain ⟨q, hq⟩ := (hg (d + b)).2
  obtain ⟨r, hr⟩ := (hg (d * 2 + b)).2
  rw [e1] at hq
  rw [e2] at hr
  have hpq : p < q := OMA.W234.s_strict.lt_iff_lt.mp (by omega)
  have hqr : q < r := OMA.W234.s_strict.lt_iff_lt.mp (by omega)
  exact OMA.W234.ap_free p q r hpq hqr (by omega)
