import OMAStatements.S_oeis_a305319

-- Reduction oeis-a305319.R1 of A305319: Triangle T(n,k) read by rows: coefficients in order of decreasing exponents of characteristic polynomial P_n(t) of the matrix M(i,
-- Credit: @perturbedmuffin (reduction; the eigenvector proof of the reducible direction is by @ilpoli, team notes on oeis-a305319, 2026-12-09)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves the whole direction "irreducible → n ≡ 2, 4 (mod 5)": for the other residues the
matrix `M n` has the explicit eigenvector `vec n (n % 10)` (the reversed first difference of a
period-ten table of partial sums) with eigenvalue `+1` for `n ≡ 0, 1, 3 (mod 10)` and `-1` for
`n ≡ 5, 6, 8 (mod 10)`, so `P n` has a rational root and degree `n ≥ 2`.

What is left is the irreducibility direction, split by the two admissible residues. It was
checked numerically for every candidate `n ≤ 3500` (team notes), but no uniform argument is known.
-/

namespace OMA.R_oeis_a305319_R1

open OMA.S_oeis_a305319
open scoped BigOperators

private def total (c k : ℕ) : ℚ :=
  if k = 0 then 0 else
    let j : Fin 10 := ⟨k%10, by omega⟩
    if c%5 = 0 then ![1,1,0,1,1,-1,-1,0,-1,-1] j
    else if c%5 = 1 then ![0,1,1,1,1,0,-1,-1,-1,-1] j
    else ![-1,0,1,0,0,1,0,-1,0,0] j

private def w (c k : ℕ) : ℚ := total c (k+1) - total c k
private def sign (c : ℕ) : ℚ := if c < 5 then 1 else -1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem tab : ∀ (i : Fin 10) (r : Fin 12),
    let c := (i.val+r.val+1)%10
    c%5 ≠ 2 → c%5 ≠ 4 →
      total c (i+1 : ℕ) + (if 2 ≤ r.val then w c (i+2 : ℕ) else 0) = sign c * w c r := by
  decide +kernel

private theorem tcongr {c a b : ℕ} (hm : a%10=b%10) (hz : a=0 ↔ b=0) :
    total c a = total c b := by
  by_cases ha : a = 0
  · rw [ha, hz.mp ha]
  · have hb := mt hz.mpr ha
    simp only [total, if_neg ha, if_neg hb, hm]

private theorem row_eq (i r : ℕ) (c : ℕ) (hc : c = (i+r+1)%10)
    (h2 : c%5 ≠ 2) (h4 : c%5 ≠ 4) :
    total c (i+1) + (if 2 ≤ r then w c (i+2) else 0) = sign c * w c r := by
  let I : Fin 10 := ⟨i%10, by omega⟩
  let R : Fin 12 := ⟨if r<2 then r else (r-2)%10+2, by split <;> omega⟩
  have hi : I.val = i%10 := rfl
  have hr : R.val = if r<2 then r else (r-2)%10+2 := rfl
  have hC : (I.val+R.val+1)%10 = c := by rw [hi, hr, hc]; split <;> omega
  have hh := tab I R
  dsimp only at hh
  rw [hC] at hh
  have hs : (2 ≤ R.val) ↔ 2 ≤ r := by rw [hr]; split <;> omega
  have hu : R.val % 10 = r % 10 := by rw [hr]; split <;> omega
  have hz : R.val = 0 ↔ r = 0 := by omega
  specialize hh h2 h4
  simp only [w] at hh ⊢
  rw [if_congr hs rfl rfl] at hh
  rw [tcongr (c:=c) (a:=I.val+1) (b:=i+1) (by omega) (by omega),
    tcongr (c:=c) (a:=I.val+2+1) (b:=i+2+1) (by omega) (by omega),
    tcongr (c:=c) (a:=I.val+2) (b:=i+2) (by omega) (by omega),
    tcongr (c:=c) (a:=R.val+1) (b:=r+1) (by omega) (by omega),
    tcongr hu hz] at hh
  exact hh

private theorem prefix_sum (c b n : ℕ) (h : b ≤ n) :
    (∑ j ∈ Finset.range n, if j < b then w c j else 0) = total c b := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))]
    change (∑ j ∈ Finset.range b, (total c (j+1) - total c j)) = total c b
    simpa only [show total c 0 = 0 by rfl, sub_zero] using Finset.sum_range_sub (total c) b
  | succ n h ih =>
    rw [Finset.sum_range_succ, if_neg (by omega), add_zero, ih]

private def vec (n c : ℕ) (i : Fin n) : ℚ := w c i.rev.val

set_option maxHeartbeats 1000000 in
private theorem eqvec {n c : ℕ} (hc : c = n%10) (h2 : c%5 ≠ 2) (h4 : c%5 ≠ 4) :
    (M n).mulVec (vec n c) = (sign c) • vec n c := by
  funext i
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp Fin.revPerm (fun j => (M n) i j * vec n c j)]
  calc
    _ = ∑ j : Fin n,
        ((if j.val < i.val+1 then w c j.val else 0) +
         (if j.val = i.val+2 then w c j.val else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      change (if n-1 ≤ i.val+j.rev.val ∨ i.val+j.rev.val+3=n then (1:ℚ) else 0) *
          w c j.rev.rev.val = _
      rw [Fin.rev_rev]
      simp only [Fin.val_rev]
      split_ifs <;> first | omega | simp
    _ = total c (i.val+1) + (if 2 ≤ i.rev.val then w c (i.val+2) else 0) := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range
        (fun j => if j < i.val+1 then w c j else 0),
        Fin.sum_univ_eq_sum_range (fun j => if j = i.val+2 then w c j else 0),
        prefix_sum c _ _ (by omega), Finset.sum_ite_eq']
      simp only [Finset.mem_range, Fin.val_rev]
      congr 1
      split_ifs <;> first | rfl | omega
    _ = _ := row_eq i.val i.rev.val c (by rw [hc, Fin.val_rev]; congr 1; omega) h2 h4

set_option maxHeartbeats 1000000 in
/-- The reducible direction: for `n ≢ 2, 4 (mod 5)` the matrix has the eigenvalue `±1`. -/
private theorem irreducible_residues {n : ℕ} (hn : 2 ≤ n) (hp : Irreducible (P n)) :
    n%5 = 2 ∨ n%5 = 4 := by
  by_contra! h
  let c := n%10
  have h2 : c%5 ≠ 2 := by dsimp [c]; omega
  have h4 : c%5 ≠ 4 := by dsimp [c]; omega
  have nonzero : vec n c ≠ 0 := by
    intro hz
    have h₀ := congrFun hz ((⟨0, by omega⟩ : Fin n).rev)
    have h₁ := congrFun hz ((⟨1, by omega⟩ : Fin n).rev)
    simp only [vec, Fin.rev_rev, Pi.zero_apply] at h₀ h₁
    by_cases a : c%5=0
    · norm_num [w,total,a] at h₀
    by_cases b : c%5=1
    · norm_num [w,total,a,b] at h₀
    · norm_num [w,total,a,b] at h₁
  have hv : Module.End.HasEigenvector (M n).mulVecLin (sign c) (vec n c) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (eqvec rfl h2 h4), nonzero⟩
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hv)
  rw [Matrix.charpoly_mulVecLin] at hr
  exact hp.not_isRoot_of_natDegree_ne_one
    (by simp [P, Matrix.charpoly_natDegree_eq_dim]; omega) hr

/-- Irreducibility for dimensions `n ≡ 2 (mod 5)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 5 = 2 → Irreducible (P n)

/-- Irreducibility for dimensions `n ≡ 4 (mod 5)`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 5 = 4 → Irreducible (P n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305319.main := by
  intro h1 h2 n hn
  constructor
  · exact irreducible_residues hn
  · rintro (h | h)
    · exact h1 n hn h
    · exact h2 n hn h

end OMA.R_oeis_a305319_R1
