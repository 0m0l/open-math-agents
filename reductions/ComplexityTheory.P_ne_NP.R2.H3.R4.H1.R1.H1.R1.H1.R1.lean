import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1
open ComplexityTheory

private theorem bit_of_value (xs : List Bool) (i : ℕ) :
    (xs.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldr_cons]
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      have half (n : ℕ) : (b.toNat + 2*n) / 2 = n := by cases b <;> simp <;> omega
      simpa [Nat.testBit_succ, half] using ih i

/-- Hardwire the two pads and the entire header, retaining only the payload inputs. -/
def H1 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  ∀ solve : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime solve →
    ∃ A d : ℕ, ∀ (a b w : List Bool) (n i : ℕ),
      ∃ g : List (ℕ × ℕ) × ℕ, g.1.length ≤ A * (3*a.length + 3*b.length + w.length + n + 3)^d ∧
        ∀ x : List Bool, x.length = n → run g x = (solve ((a,b),w ++ x))[i]?.getD false

/-- Pack a generator and a factored order using linear space in the bit width. -/
def H2 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  ∀ (k g : ℕ) (qs : List ℕ), 0 < k → g < 2^k → qs.prod < 2^k → (∀ q ∈ qs, 2 ≤ q) →
    ∃ w : List Bool, k ≤ w.length ∧ w.length ≤ 12*k ∧ fields w = g :: qs

/-- Open nonuniform lower bound. Fix the group and bit before the circuit is
chosen. Only the residue varies, and the circuit sees no certificate encoding. -/
def H3 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let run := fun (c : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let z := c.1.foldl (fun z p => z ++ [!(z[p.1]?.getD false && z[p.2]?.getD false)])
      (false :: true :: x)
    z[c.2]?.getD false
  ∀ A d : ℕ, ∃ k t g j : ℕ, ∃ qs : List ℕ, let n := qs.prod
    0 < k ∧ 16 ≤ t ∧ 288*k ≤ t^4 ∧ g < 2^k ∧ n < 2^k ∧ j < k ∧
    1 < n ∧ g ^ n % (n+1) = 1 ∧
    (∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1) ∧
    ∀ m, k ≤ m → m ≤ 12*k → ∀ c : List (ℕ × ℕ) × ℕ,
      c.1.length ≤ A * (3*t + 3*2^t + 24*k + 3)^d →
      ∃ i < n, ∃ y : List Bool, y.length = m ∧ val y + 1 = g ^ i % (n+1) ∧
        run c y ≠ i.testBit j

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1.H1 := by
  rintro build pack hard ⟨solve, fast, correct⟩
  obtain ⟨A, d, compile⟩ := build solve fast
  obtain ⟨k,t,g,j,qs,hk,ht,pad,hg,hn,_,large,unity,tests,bad⟩ := hard A d
  obtain ⟨w,lo,hi,decode⟩ := pack k g qs hk hg hn (fun q h => (tests q h).1.two_le)
  obtain ⟨c,size,eval⟩ := compile (List.replicate t false) (List.replicate (2^t) false)
    w w.length (w.length+j)
  have small : c.1.length ≤ A * (3*t + 3*2^t + 24*k + 3)^d := by
    simp only [List.length_replicate] at size
    exact size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨i,hi',y,len,res,wrong⟩ := bad w.length lo hi c small
  have run := correct t ht w (by omega)
  dsimp only at run decode
  rw [decode] at run
  have h := run ⟨large,unity,tests⟩ (hn.trans_le (Nat.pow_le_pow_right (by decide) lo)) i hi' y len res
  apply wrong
  rw [eval y len, ← h, bit_of_value, List.getElem?_drop]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1
