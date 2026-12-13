import OMAReductions.R_oeis_a186255_R1
import Mathlib

open OMA.S_oeis_a186255

def stp (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 1, if p.1 = 0 then 1 else Int.natAbs ((p.2 : ℤ) - (Nat.gcd p.2 (3 * (p.1 + 1) - 1) : ℤ)))

def Lz : List ℕ := [5, 23, 89, 337, 1335]

def chk : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | f + 1, p => (p.2 != 0 || p.1 ≤ 2 || Lz.contains p.1) && chk f (stp p)

lemma chk_spec : ∀ f p, chk f p = true → ∀ i < f,
    (stp^[i] p).2 ≠ 0 ∨ (stp^[i] p).1 ≤ 2 ∨ (stp^[i] p).1 ∈ Lz := by
  intro f
  induction f with
  | zero => intro p _ i hi; omega
  | succ f ih =>
    intro p h i hi
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have := h.1
      simp only [Function.iterate_zero, id_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
        List.contains_iff_mem] at this ⊢
      tauto
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih _ h.2 i (by omega)

lemma stp_iter : ∀ n, stp^[n] (0, 1) = (n, u n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    cases n with
    | zero => simp [stp, u]
    | succ m => simp [stp, u]

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := by
  intro n h2 h3000 h0
  have hc : chk 3001 (0, 1) = true := by decide +kernel
  have := chk_spec 3001 (0, 1) hc n (by omega)
  rw [stp_iter] at this
  simp only at this
  have hmem : n ∈ Lz := by
    rcases this with h | h | h
    · exact absurd h0 h
    · omega
    · exact h
  simp only [Lz, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h <;> subst h <;> norm_num
