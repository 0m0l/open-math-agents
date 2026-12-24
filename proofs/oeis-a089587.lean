import OMAStatements.S_oeis_a089587

open Finset OMA.S_oeis_a089587

def M := 4294967297

def D (k i : ℕ) := if k^(i+2) % M < k^(i+1) % M then 1 else 0

theorem C (k d r b : ℕ) (hd : k^d % M = 1) (h : b*d+r = M-1) :
    descCount M k = b*∑ i ∈ range d, D k i + ∑ i ∈ range r, D k i := by
  have p (i : ℕ) : D k (d+i) = D k i := by
    have e (j : ℕ) : k^(d+j) % M = k^j % M := by rw [pow_add, Nat.mul_mod, hd, one_mul, Nat.mod_mod]
    simp only [D, add_assoc, e]
  have s (b : ℕ) : ∑ i ∈ range (b*d+r), D k i = b*∑ i ∈ range d, D k i + ∑ i ∈ range r, D k i := by
    induction b with
    | zero => simp
    | succ b ih => rw [show (b+1)*d+r = d+(b*d+r) by ring, sum_range_add]; simp only [p, ih]; ring
  rw [← s, h, descCount, card_filter, show Icc 1 (M-1) = Ico 1 M by ext; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [D, add_comm 1 i, add_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089587.main) := by
  intro h
  have w := (h.1 M (by decide)).2 ⟨5, by decide⟩
  rw [a] at w
  have b := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ w)
  rw [w] at b
  have c := b.2.2 2787373473 (by decide) (by decide)
  rw [C 2 64 0 67108864 (by decide) (by decide), C 2787373473 5 1 858993459 (by decide) (by decide)] at c
  exact absurd c (by decide)
