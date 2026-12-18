import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1

/-!
# Eight residue classes in OEIS A336344

For each class we give the continued fractions of a rational number and its
square. Reading their partial quotients from right to left certifies the
numerators, denominators, coprimality and lengths. The numerator is n and
the denominator is n/2 - 4, except in class 62 where it is n/2 + 4.
The finite initial exceptions have separate witnesses.

Credit: @Rhunvan. The continued-fraction terminal and prepend lemmas are
from the first reduction by @chuyeow.
-/

namespace A336344Mod256

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

def Witness (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k

/-- Evaluate a continued fraction with a prescribed final partial quotient. -/
def value (last : ℕ) : List ℕ → ℕ × ℕ
  | [] => (last, 1)
  | q :: qs => let p := value last qs; (q * p.1 + p.2, p.1)

theorem value_spec (last : ℕ) (hlast : 2 ≤ last) (qs : List ℕ) :
    (∀ q ∈ qs, 0 < q) →
    0 < (value last qs).2 ∧ (value last qs).2 < (value last qs).1 ∧
    Nat.gcd (value last qs).1 (value last qs).2 = 1 ∧
    cfLen (value last qs).1 (value last qs).2 = qs.length + 1 := by
  induction qs with
  | nil => intro _; exact terminal last hlast
  | cons q qs ih =>
    intro hq
    exact prepend q (hq q (by simp)) (ih fun t ht => hq t (List.mem_cons_of_mem q ht))

theorem of_words {n k a b : ℕ} (xs ys : List ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : ∀ q ∈ xs, 0 < q) (hy : ∀ q ∈ ys, 0 < q)
    (ex : value a xs = (n, k)) (ey : value b ys = (n^2, k^2))
    (elen : ys.length + 1 = 2 * (xs.length + 1)) : Witness n := by
  obtain ⟨hk, hkn, hg, hlen⟩ :
      0 < k ∧ k < n ∧ Nat.gcd n k = 1 ∧ cfLen n k = xs.length + 1 := by
    simpa only [ex] using value_spec a ha xs hx
  have hlenSq : cfLen (n^2) (k^2) = ys.length + 1 := by
    simpa only [ey] using (value_spec b hb ys hy).2.2.2
  exact ⟨k, hk, hkn.le, hg, hlenSq.trans (elen.trans (congrArg (fun j : ℕ => 2*j) hlen.symm))⟩

theorem family34 (t : ℕ) : Witness (256*t + 546) := by
  apply of_words (k := 128*t + 269) (a := 2) (b := 6)
    [2, 16*t + 33, 1, 1, 1]
    [4, 4*t + 8, 2, 1, 9, 1, t + 1, 4, 1, 2, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family114 (t : ℕ) : Witness (256*t + 370) := by
  apply of_words (k := 128*t + 181) (a := 2) (b := 11)
    [2, 16*t + 22, 1, 1, 1]
    [4, 4*t + 5, 1, 1, 2, 6, t + 1, 3, 1, 1, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family130 (t : ℕ) : Witness (256*t + 386) := by
  apply of_words (k := 128*t + 189) (a := 2) (b := 3)
    [2, 16*t + 23, 1, 1, 1]
    [4, 4*t + 5, 1, 5, 2, 2, t + 1, 11, 1, 1, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family146 (t : ℕ) : Witness (256*t + 658) := by
  apply of_words (k := 128*t + 325) (a := 2) (b := 2)
    [2, 16*t + 40, 1, 1, 1]
    [4, 4*t + 10, 10, 1, 1, 1, t + 1, 1, 8, 1, 5]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family210 (t : ℕ) : Witness (256*t + 466) := by
  apply of_words (k := 128*t + 229) (a := 2) (b := 4)
    [2, 16*t + 28, 1, 1, 1]
    [4, 4*t + 7, 10, 1, 1, 1, t + 1, 6, 1, 2, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family226 (t : ℕ) : Witness (256*t + 738) := by
  apply of_words (k := 128*t + 365) (a := 2) (b := 2)
    [2, 16*t + 45, 1, 1, 1]
    [4, 4*t + 11, 2, 1, 9, 1, t + 1, 1, 24, 1, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family62 (t : ℕ) : Witness (256*t + 574) := by
  apply of_words (k := 128*t + 291) (a := 2) (b := 42)
    [1, 1, 16*t + 35, 2, 1]
    [3, 1, 4*t + 8, 6, 2, 1, 1, t + 1, 1, 1, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem family190 (t : ℕ) : Witness (256*t + 446) := by
  apply of_words (k := 128*t + 219) (a := 2) (b := 128)
    [2, 16*t + 27, 2, 1]
    [4, 4*t + 6, 1, 3, 1, 1, 2, 1, t + 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  · apply Prod.ext <;> dsimp [value] <;> ring
  · apply Prod.ext <;> dsimp [value] <;> ring
  · rfl

theorem initial {n : ℕ}
    (h : n = 114 ∨ n = 130 ∨ n = 146 ∨ n = 190 ∨ n = 210 ∨ n = 226 ∨ n = 290 ∨ n = 318 ∨ n = 402 ∨ n = 482) : Witness n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨37, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨23, by decide +kernel⟩
  · exact ⟨17, by decide +kernel⟩
  · exact ⟨13, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
  · exact ⟨35, by decide +kernel⟩
  · exact ⟨23, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩

theorem cover {r start n : ℕ} (hr : n % 256 = r)
    (initialCase : n < 256*start + r → Witness n)
    (family : ∀ t : ℕ, Witness (256*t + (256*start + r))) : Witness n := by
  by_cases h : n < 256*start + r
  · exact initialCase h
  · have div := Nat.div_add_mod n 256
    have e : n = 256*(n/256 - start) + (256*start + r) := by omega
    exact (congrArg Witness e).mpr (family (n/256 - start))

end A336344Mod256

open A336344Mod256

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1 := by
  rintro n hn ⟨w, hw, hmod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hmod
  · exact cover (start := 2) hmod (fun h => initial (by omega)) family34
  · exact cover (start := 1) hmod (fun h => initial (by omega)) family114
  · exact cover (start := 1) hmod (fun h => initial (by omega)) family130
  · exact cover (start := 2) hmod (fun h => initial (by omega)) family146
  · exact cover (start := 1) hmod (fun h => initial (by omega)) family210
  · exact cover (start := 2) hmod (fun h => initial (by omega)) family226
  · exact cover (start := 2) hmod (fun h => initial (by omega)) family62
  · exact cover (start := 1) hmod (fun h => initial (by omega)) family190
