import OMAReductions.R_OeisA160324_conjecture4_R1_H2_R1

/-!
# Three consecutive triangular levels for Sun's polygonal numbers

Credit: @kumagi

For q > 60 the range q ≤ d + 2 follows from the three triangular numbers
theorem. The interval argument is related to Yi Yu's quadratic range result
(https://zenodo.org/records/24769206). We use only three levels, retaining
explicit bounds on all indices. At a fixed level four permutations suffice
except when two triangular coordinates vanish, where we also use 0 and 1.
-/

namespace OMA.R_OeisA160324_conjecture4_R1_H2_R1_H2_R1

open OeisA160324

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA160324.conjecture4.R1.lean (@yuka30240)
private lemma spread {a c : ℕ} (hc : 6 ≤ c) (hac : a < c) :
    a.choose 2 + 2*c + 2 ≤ c.choose 2 + 2*a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  clear hc
  induction k generalizing a with
  | zero => interval_cases a <;> decide
  | succ k ih =>
    change a.choose 2 + 2*(6+k+1) + 2 ≤ (6+k+1).choose 2 + 2*a
    rw [Nat.choose_succ_succ' (6+k) 1, Nat.choose_one_right]
    change a.choose 2 + 2*(6+k+1) + 2 ≤ 6+k+(6+k).choose 2+2*a
    by_cases h : a = 6+k
    · subst a; omega
    · have := ih (by omega : a < 6+k)
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA160324.conjecture4.R1.lean (@yuka30240)
private lemma top_at_least_six {q a b c : ℕ} (hq : 31 ≤ q) (hab : a ≤ b) (hbc : b ≤ c)
    (h : q = a.choose 2 + b.choose 2 + c.choose 2) : 6 ≤ c := by
  by_contra! hc
  have hc' := Nat.choose_le_choose 2 (show c ≤ 5 by omega)
  have hb' := Nat.choose_le_choose 2 hbc
  have ha' := Nat.choose_le_choose 2 hab
  change c.choose 2 ≤ 10 at hc'
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA160324.conjecture4.R1.lean (@yuka30240)
-- Adapt adjacent_offsets to arbitrary specified sorted triples so that
-- the *same* middle triple can join both neighboring levels.
private lemma adjacent_levels {n a b c i j k : ℕ} (hn : 59 ≤ n)
    (hab : a ≤ b) (hbc : b ≤ c) (hq : n = a.choose 2 + b.choose 2 + c.choose 2)
    (hij : i ≤ j) (hjk : j ≤ k) (hq' : n+1 = i.choose 2 + j.choose 2 + k.choose 2) :
    k+j+i+j.choose 2+2*i.choose 2 < a+b+c+b.choose 2+2*c.choose 2 := by
  have hc := top_at_least_six (by omega) hab hbc hq
  have hk := top_at_least_six (by omega) hij hjk hq'
  have hac := hab.trans hbc
  have hik := hij.trans hjk
  have hic : i ≤ c := by
    by_contra! h
    have inc := Nat.choose_le_choose 2 (show c+1 ≤ i by omega)
    rw [Nat.choose_succ_succ' c 1, Nat.choose_one_right] at inc
    change c + c.choose 2 ≤ i.choose 2 at inc
    have ba := Nat.choose_le_choose 2 hac
    have bb := Nat.choose_le_choose 2 hbc
    have bj := Nat.choose_le_choose 2 hij
    have bk := Nat.choose_le_choose 2 hik
    omega
  by_cases h : a = c
  · have h' : i < k := by
      by_contra! he
      have : b = a := by omega
      have : j = i := by omega
      have : k = i := by omega
      simp_all only
      omega
    have := spread hk h'
    have : b = c := by omega
    subst a; subst b
    omega
  · have h₁ := spread hc (show a < c by omega)
    by_cases h' : i = k
    · have : j = k := by omega
      subst i; subst j
      omega
    · have h₂ := spread hk (show i < k by omega)
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA160324.conjecture4.R1.lean (@yuka30240)
private lemma index_le (x : ℕ) : x ≤ x.choose 2 + 1 := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.choose_succ_succ x 1, Nat.choose_one_right]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA160324.conjecture4.R1.lean (@yuka30240)
private lemma triple_value (d x y z : ℕ) :
    polygonalNumber (d+2) x + polygonalNumber (d+3) y + polygonalNumber (d+4) z =
      d*(x.choose 2 + y.choose 2 + z.choose 2) + (x+y+z+y.choose 2+2*z.choose 2) := by
  simp only [polygonalNumber, ← Nat.choose_two_right]
  rw [show d+2-2 = d by omega, show d+3-2 = d+1 by omega, show d+4-2 = d+2 by omega]
  ring


private lemma place {q d N n x y z : ℕ} (hn : n ≤ q)
    (h : n = x.choose 2 + y.choose 2 + z.choose 2)
    (hl : d*n + (x+y+z+y.choose 2+2*z.choose 2) ≤ N)
    (hr : N ≤ d*n + (x+y+z+y.choose 2+2*z.choose 2) + (d-2)) :
    ∃ x y z : Fin (q+2),
      let s := polygonalNumber (d+2) x.val + polygonalNumber (d+3) y.val +
        polygonalNumber (d+4) z.val
      s ≤ N ∧ N ≤ s+(d-2) := by
  have := index_le x
  have := index_le y
  have := index_le z
  refine ⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, ?_⟩
  dsimp only
  rw [triple_value, ← h]
  exact ⟨hl,hr⟩

/-- Move from cba to bca to bac to abc. The three jumps are C−B, C−A,
and B−A in triangular coordinates, each at most C. When C ≥ d, change
path or use the flexibility in the two zero triangular coordinates. -/
private lemma permutation_chain {q d N n a b c : ℕ} (hn : n ≤ q) (hd : 3 ≤ d)
    (hnd : n ≤ d+1) (hab : a ≤ b) (hbc : b ≤ c)
    (h : n = a.choose 2 + b.choose 2 + c.choose 2)
    (hl : d*n + (c+b+a+b.choose 2+2*a.choose 2) ≤ N)
    (hr : N ≤ d*n + (a+b+c+b.choose 2+2*c.choose 2) + (d-2)) :
    ∃ x y z : Fin (q+2),
      let s := polygonalNumber (d+2) x.val + polygonalNumber (d+3) y.val +
        polygonalNumber (d+4) z.val
      s ≤ N ∧ N ≤ s+(d-2) := by
  have ha := Nat.choose_le_choose 2 hab
  have hb := Nat.choose_le_choose 2 hbc
  by_cases big : d ≤ c.choose 2
  · by_cases zero : b.choose 2 = 0
    · have := index_le a
      have := index_le b
      have h0 : Nat.choose 0 2 = 0 := rfl
      have h1 : Nat.choose 1 2 = 0 := rfl
      by_cases p₅ : d*n + c + 2*c.choose 2 + 2 ≤ N
      · exact place (x := 1) (y := 1) (z := c) hn (by omega) (by omega) (by omega)
      by_cases p₄ : d*n + c + 2*c.choose 2 ≤ N
      · exact place (x := 0) (y := 0) (z := c) hn (by omega) (by omega) (by omega)
      by_cases p₃ : d*n + c + c.choose 2 + 2 ≤ N
      · exact place (x := 1) (y := c) (z := 1) hn (by omega) (by omega) (by omega)
      by_cases p₂ : d*n + c + c.choose 2 ≤ N
      · exact place (x := 0) (y := c) (z := 0) hn (by omega) (by omega) (by omega)
      by_cases p₁ : d*n + c + 2 ≤ N
      · exact place (x := c) (y := 1) (z := 1) hn (by omega) (by omega) (by omega)
      exact place (x := c) (y := 0) (z := 0) hn (by omega) (by omega) (by omega)
    -- Here (A,B,C) = (0,1,d). Switch from bca to acb in the middle.
    by_cases p₃ : d*n + (a+b+c+b.choose 2+2*c.choose 2) ≤ N
    · exact place hn h p₃ hr
    by_cases p₂ : d*n + (a+c+b+c.choose 2+2*b.choose 2) ≤ N
    · exact place (x := a) (y := c) (z := b) hn (by omega) p₂ (by omega)
    by_cases p₁ : d*n + (b+c+a+c.choose 2+2*a.choose 2) ≤ N
    · exact place (x := b) (y := c) (z := a) hn (by omega) p₁ (by omega)
    exact place (x := c) (y := b) (z := a) hn (by omega) hl (by omega)
  by_cases h₃ : d*n + (a+b+c+b.choose 2+2*c.choose 2) ≤ N
  · exact place hn h h₃ hr
  by_cases h₂ : d*n + (b+a+c+a.choose 2+2*c.choose 2) ≤ N
  · exact place (x := b) (y := a) (z := c) hn (by omega) h₂ (by omega)
  by_cases h₁ : d*n + (b+c+a+c.choose 2+2*a.choose 2) ≤ N
  · exact place (x := b) (y := c) (z := a) hn (by omega) h₁ (by omega)
  exact place (x := c) (y := b) (z := a) hn (by omega) hl (by omega)


/-- The first level starts by d*(n+2), since its largest triangular
coordinate absorbs the linear costs of the smaller two indices. -/
private lemma starts_early {a b c n d : ℕ} (hn : 59 ≤ n) (hd : n ≤ d)
    (hab : a ≤ b) (hbc : b ≤ c) (h : n = a.choose 2 + b.choose 2 + c.choose 2) :
    c+b+a+b.choose 2+2*a.choose 2 ≤ 2*d := by
  have hc := top_at_least_six (by omega : 31 ≤ n) hab hbc h
  have hs := spread hc (by omega : 0 < c)
  have := index_le a
  have := index_le b
  have := Nat.choose_le_choose 2 (hab.trans hbc)
  omega

/-- Start at level n, traverse n+1, and finish at the first point of
level n+2. At that last level only the smallest offset is needed. -/
theorem three_levels (gauss : ∀ n : ℕ, 59 ≤ n →
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ n = a.choose 2 + b.choose 2 + c.choose 2) {n d t : ℕ} (hn : 59 ≤ n) (hd : n ≤ d) (ht : t < d) :
    ∃ x y z : Fin (n+2+2),
      let s := polygonalNumber (d+2) x.val + polygonalNumber (d+3) y.val +
        polygonalNumber (d+4) z.val
      s ≤ d*(n+2)+t ∧ d*(n+2)+t ≤ s+(d-2) := by
  obtain ⟨a,b,c,hab,hbc,h₀⟩ := gauss n hn
  obtain ⟨i,j,k,hij,hjk,h₁⟩ := gauss (n+1) (by omega)
  obtain ⟨u,v,w,huv,hvw,h₂⟩ := gauss (n+2) (by omega)
  have prod₁ : d*(n+1) = d*n+d := Nat.mul_succ d n
  have prod₂ : d*(n+2) = d*(n+1)+d := Nat.mul_succ d (n+1)
  by_cases top : d*(n+2)+(w+v+u+v.choose 2+2*u.choose 2) ≤ d*(n+2)+t
  · have hw := top_at_least_six (by omega : 31 ≤ n+2) huv hvw h₂
    exact place (x := w) (y := v) (z := u) (n := n+2) le_rfl (by omega) top (by omega)
  by_cases mid : d*(n+1)+(k+j+i+j.choose 2+2*i.choose 2) ≤ d*(n+2)+t
  · have join₂ := adjacent_levels (by omega : 59 ≤ n+1) hij hjk h₁ huv hvw h₂
    exact permutation_chain (by omega) (by omega) (by omega) hij hjk h₁ mid (by omega)
  have join₁ := adjacent_levels hn hab hbc h₀ hij hjk h₁
  have start := starts_early hn hd hab hbc h₀
  exact permutation_chain (by omega) (by omega) (by omega) hab hbc h₀ (by omega) (by omega)

/-- Gauss's three triangular numbers theorem in sorted form, on the levels used. -/
def H1 : Prop := ∀ n : ℕ, 59 ≤ n →
  ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ n = a.choose 2 + b.choose 2 + c.choose 2

/-- The remaining orders, where q > d + 2. -/
def H2 : Prop := ∀ q : ℕ, 60 < q → ∀ d : Fin (q-2), 3 ≤ d.val → ∀ t : Fin d.val,
  ∃ x y z : Fin (q + 2),
    let s := polygonalNumber (d.val+2) x.val + polygonalNumber (d.val+3) y.val +
      polygonalNumber (d.val+4) z.val
    s ≤ d.val*q+t.val ∧ d.val*q+t.val ≤ s+(d.val-2)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture4_R1_H2_R1.H2 := by
  intro gauss small q hq d hd t
  by_cases h : d.val < q-2
  · exact small q hq ⟨d.val,h⟩ hd t
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
  rw [Nat.add_comm] at hn
  subst q
  exact three_levels gauss (by omega) (by omega) t.isLt

end OMA.R_OeisA160324_conjecture4_R1_H2_R1_H2_R1
