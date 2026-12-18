import OMAReductions.R_OeisA237720_conjecture_2_R1

/-! A pair of primes in one square-root window excludes a singleton
representation in Sun's A237720. The small case n = 123 really needs a
separate check: its two witnesses have different prime square roots.
For the open window condition, the quantitative short-interval estimate
of Baker, Harman and Pintz gives such pairs for all sufficiently large n.
The PR explains the two applications of their theorem and the finite
range verified separately. The Lean file proves the implication for every n.
-/

namespace OMA.R_OeisA237720_conjecture_2_R1_H2_R1
open OeisA237720

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 123 → a n = 1 →
    n = 6 ∨ n = 23 ∨ n = 24 ∨ (111 ≤ n ∧ n ≤ 120)

def H2 : Prop :=
  ∀ n : ℕ, 123 < n → ∃ q p r : ℕ, q.Prime ∧ p.Prime ∧ r.Prime ∧ p < r ∧
    2*r ≤ n+1 ∧ r+q^2 ≤ n ∧ n < p+(q+1)^2

theorem small_counts : H1 := by
  intro n hn
  interval_cases n <;> decide +kernel

theorem two_in_window {n q p r : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hr : r.Prime) (hlt : p<r) (hhalf : 2*r≤n+1)
    (ha : r+q^2≤n) (hb : n<p+(q+1)^2) : 2 ≤ a n := by
  classical
  let pool := (Finset.Icc 1 ((n+1)/2)).filter
    (fun x : ℕ => x.Prime ∧ (Nat.sqrt (n-x)).Prime)
  have hit (x : ℕ) (hx : x.Prime) (lo : p≤x) (hi : x≤r) : x ∈ pool := by
    have he : q = Nat.sqrt (n-x) := Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,by omega⟩,hx,he ▸ hq⟩
    exact hx.one_lt.le
  have inc : ({p,r} : Finset ℕ) ⊆ pool := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hit _ hp le_rfl hlt.le
    · exact hit _ hr hlt.le le_rfl
  have hc := Finset.card_le_card inc
  have hn : ({p,r} : Finset ℕ).card = 2 := by simp [hlt.ne]
  rw [hn] at hc
  simpa [a, pool, Finset.sum_boole] using hc

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hs : n≤123
  · exact h1 n hs hn
  · obtain ⟨q,p,r,hq,hp,hr,hlt,hhalf,ha,hb⟩ := h2 n (by omega)
    have h := two_in_window hq hp hr hlt hhalf ha hb
    omega

end OMA.R_OeisA237720_conjecture_2_R1_H2_R1
