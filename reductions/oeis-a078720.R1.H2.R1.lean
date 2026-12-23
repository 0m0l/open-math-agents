import OMAReductions.R_oeis_a078720_R1

/-! Strict descent in 237 classes modulo 256 via the affine accelerated
Collatz iterate. The finite base replay adapts the checked sibling proof
oeis-a078720.R1.H1, by @gitprivclaude; no sibling import is required. -/
namespace OMA.R_oeis_a078720_R1_H2_R1

open OMA.S_oeis_a078720

private def g (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2
private def rate (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 3

private def walk : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => walk j (g n)

private def coeff : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, n => rate n * coeff j (g n)

private lemma g_shift (n y : ℕ) : g (n + 2*y) = g n + rate n*y := by
  have h : (n+2*y)%2 = n%2 := by omega
  simp only [g, rate, h]
  split <;> omega

private lemma affine (j n q : ℕ) :
    walk j (n + 2^j*q) = walk j n + coeff j n*q := by
  induction j generalizing n q with
  | zero => simp [walk, coeff]
  | succ j ih =>
    simp only [walk, coeff]
    rw [pow_succ, show 2^j*2*q = 2*(2^j*q) by ring, g_shift,
      show rate n*(2^j*q) = 2^j*(rate n*q) by ring, ih]
    ring

private lemma g_positive {n : ℕ} (hn : 0 < n) : 0 < g n := by
  unfold g
  split <;> omega

private lemma walk_positive (j : ℕ) {n : ℕ} (hn : 0 < n) : 0 < walk j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (g_positive hn)

private lemma g_reachable (n : ℕ) : ∃ t, f^[t] n = g n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by simp [f,g,h]⟩
  · refine ⟨2, ?_⟩
    change f (f n) = g n
    have hh : (3*n+1)%2 = 0 := by omega
    conv_lhs => arg 1; rw [f, if_neg h]
    rw [f, if_pos hh, g, if_neg h]

private lemma walk_reachable (j n : ℕ) : ∃ t, f^[t] n = walk j n := by
  induction j generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := g_reachable n
    obtain ⟨v, hv⟩ := ih (g n)
    exact ⟨v+u, by rw [Function.iterate_add_apply, hu, hv]; rfl⟩

private def hit : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel+1, n => n == 1 || hit fuel (f n)

private lemma hit_spec (fuel n : ℕ) (h : hit fuel n = true) : ∃ t, f^[t] n = 1 := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [hit] using h⟩
  | succ fuel ih =>
    simp only [hit, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0,h⟩
    · obtain ⟨t,ht⟩ := ih (f n) h
      exact ⟨t+1, by rw [Function.iterate_succ_apply]; exact ht⟩

private lemma finite_base (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 1000) : ∃ t, f^[t] n = 1 := by
  have key : ∀ r < 1000, 1 ≤ r → hit 200 r = true := by decide +kernel
  exact hit_spec 200 n (key n h2 h1)

private lemma descend_table (r : ℕ) (hr : r < 256) :
    ([27,31,47,63,71,91,103,111,127] : List ℕ).contains r = true ∨
    ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains r = true ∨
    ∃ j : Fin 9, (coeff j.val r * 2^(8-j.val) ≤ 256) ∧
      walk j.val r + coeff j.val r * 2^(8-j.val) < r + 256 := by
  have tab : ∀ i : Fin 256,
    ([27,31,47,63,71,91,103,111,127] : List ℕ).contains i.val = true ∨
    ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains i.val = true ∨
    ∃ j : Fin 9, (coeff j.val i.val * 2^(8-j.val) ≤ 256) ∧
      walk j.val i.val + coeff j.val i.val * 2^(8-j.val) < i.val + 256 := by
    decide +kernel
  exact tab ⟨r,hr⟩

private lemma descent {n j : ℕ} (hn : 1000 ≤ n) (hj : j ≤ 8)
    (hS : coeff j (n % 256) * 2^(8-j) ≤ 256)
    (h0 : walk j (n % 256) + coeff j (n % 256) * 2^(8-j) < n % 256 + 256) :
    walk j n < n := by
  let r := n % 256
  let q := n / 256
  let s := coeff j r * 2^(8-j)
  have hnq : n = r + 256*q := by dsimp [r,q]; omega
  have hpow : (2:ℕ)^j * 2^(8-j) = 256 := by
    rw [← pow_add, show j+(8-j) = 8 by omega]
    decide
  have hwalk : walk j n = walk j r + s*q := by
    calc walk j n = walk j (r + 2^j*(2^(8-j)*q)) := by
          rw [← mul_assoc, hpow, ← hnq]
      _ = walk j r + s*q := by rw [affine]; dsimp [s]; ring
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hmul := Nat.mul_le_mul_right (q-1) hS
  have ha : s*q = s+s*(q-1) := by
    calc s*q = s*((q-1)+1) := congrArg (fun t => s*t) (by omega)
      _ = s+s*(q-1) := by rw [Nat.mul_succ, Nat.add_comm]
  have hb : 256*q = 256+256*(q-1) := by
    calc 256*q = 256*((q-1)+1) := congrArg (fun t : ℕ => 256*t) (by omega)
      _ = 256+256*(q-1) := by rw [Nat.mul_succ, Nat.add_comm]
  change s ≤ 256 at hS
  change walk j r + s < r+256 at h0
  change s*(q-1) ≤ 256*(q-1) at hmul
  omega

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → ([27,31,47,63,71,91,103,111,127] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → ([155,159,167,191,207,223,231,239,251,255] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a078720_R1.H2 := by
  intro h1 h2
  have all : ∀ n : ℕ, 0 < n → ∃ t : ℕ, f^[t] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hpos
      by_cases hn : n < 1000
      · exact finite_base n (by omega) hn
      · rcases descend_table (n%256) (by omega) with h | h | ⟨j, hS,h0⟩
        · exact h1 n (by omega) h
        · exact h2 n (by omega) h
        · have hlt := descent (by omega : 1000 ≤ n) (Nat.le_of_lt_succ j.isLt) hS h0
          obtain ⟨u, hu⟩ := walk_reachable j.val n
          obtain ⟨v, hv⟩ := ih (walk j.val n) hlt (walk_positive j.val hpos)
          exact ⟨v+u, by rw [Function.iterate_add_apply, hu, hv]⟩
  intro n hn
  exact all n (by omega)

end OMA.R_oeis_a078720_R1_H2_R1
