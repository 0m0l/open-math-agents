import OMAStatements.S_mo_330620
import Mathlib.Tactic.Ring

/-!
# A bounded number of factors suffices for Alexandersson's q-binomial inequality

Credit: @mariebks. The extension by one in the scale was proposed in the
earlier project note #2330094. This reduction bounds the number of factors
in that extension uniformly, even for arbitrarily large rectangle sides.

Write F(t) for the Gaussian polynomial of the rectangle ta by t(b-a).
Suppress shifts by centering every polynomial at half its degree.
To extend m copies of F(n) to F(n+1) using one F(m), first extend six
copies and retain F(m-6). Repeat until at most five copies remain.
The two hypotheses concern just the last group and the six-copy move.
They involve at most seven Gaussian factors on either side. The necessary
shifts add exactly, including when some of the degrees are odd.

Finally start with j copies of F(j) and apply the extension with m=j
successively for n=j,...,k-1. This consumes the other k-j copies of F(j).
Both iterations below work for an arbitrary family with F(0)=1.
-/

namespace OMA.R_mo_330620_R2
open Polynomial OMA.S_mo_330620

/-- Extend a final group of one to five copies, consuming the whole donor. -/
def H1 : Prop :=
  ∀ a b m n : ℕ, a ≤ b → 1 ≤ m → m ≤ 5 → m ≤ n →
    let F := fun t : ℕ => gaussianBinomial (t*b) (t*a)
    let s := a*(b-a)*(m*(n-m)+m*(m+1)/2)
    ∀ i : ℕ, (X^s * F n^m * F m).coeff i ≤ (F (n+1)^m).coeff i

/-- Extend six copies, leaving the donor with its scale decreased by six. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, a ≤ b → 6 ≤ m → m ≤ n →
    let F := fun t : ℕ => gaussianBinomial (t*b) (t*a)
    let s := a*(b-a)*3*(2*(n-m)+7)
    ∀ i : ℕ, (X^s * F n^6 * F m).coeff i ≤ (F (n+1)^6 * F (m-6)).coeff i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/181b2d328e57339687619e709a9073d366f49157/reductions/mo-330620.R1.lean (via LTS Wiki)
-- @mwiederrecht, coefficientwise multiplication.
lemma coeff_le_mul {p₁ q₁ p₂ q₂ : Polynomial ℕ}
    (h₁ : ∀ i, p₁.coeff i ≤ q₁.coeff i) (h₂ : ∀ i, p₂.coeff i ≤ q₂.coeff i) :
    ∀ i, (p₁ * p₂).coeff i ≤ (q₁ * q₂).coeff i := by
  intro i
  simp only [Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h₁ x.1) (h₂ x.2)

lemma six_shift (A n m : ℕ) (h : 6 ≤ m) (hle : m ≤ n) :
    A*(m*(n-m)+m*(m+1)/2) =
      A*((m-6)*(n-(m-6))+(m-6)*(m-6+1)/2)+A*3*(2*(n-m)+7) := by
  let r := m-6
  let v := n-m
  have he : (r+6)*(r+6+1) = r*(r+1)+2*(6*r+21) := by ring
  have ht : (r+6)*(r+6+1)/2 = r*(r+1)/2+(6*r+21) := by omega
  change A*(m*v+m*(m+1)/2) = A*(r*(n-r)+r*(r+1)/2)+A*3*(2*v+7)
  rw [show n-r = v+6 by omega,show m = r+6 by omega,ht]
  ring

lemma next_shift (A j k : ℕ) (h : j ≤ k) :
    A*j*(k+1-j)*(k+1)/2 =
      A*j*(k-j)*k/2 + A*(j*(k-j)+j*(j+1)/2) := by
  have he : j*(j+1) = 2*(j*(j+1)/2) := by
    rcases (show j%2=0 ∨ (j+1)%2=0 by omega) with hj|hj
    · have hf : j*(j+1) = 2*(j/2*(j+1)) := by
        rw [← mul_assoc, show 2*(j/2) = j by omega]
      omega
    · have hf : j*(j+1) = 2*(j*((j+1)/2)) := by
        rw [mul_left_comm,show 2*((j+1)/2) = j+1 by omega]
      omega
  have heq : A*j*(k+1-j)*(k+1) =
      A*j*(k-j)*k + 2*(A*(j*(k-j)+j*(j+1)/2)) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j+r+1-j = r+1 by omega,show j+r-j = r by omega]
    calc
      _ = A*j*r*(j+r) + A*(2*(j*r)+j*(j+1)) := by ring
      _ = _ := by
        conv_lhs => rw [he]
        ring
  omega

/-- The general m-copy extension follows by induction in steps of six. -/
lemma extend (F : ℕ → Polynomial ℕ) (A : ℕ) (h0 : F 0 = 1)
    (small : ∀ m n : ℕ, 1 ≤ m → m ≤ 5 → m ≤ n → ∀ i : ℕ,
      (X^(A*(m*(n-m)+m*(m+1)/2)) * F n^m * F m).coeff i ≤ (F (n+1)^m).coeff i)
    (six : ∀ m n : ℕ, 6 ≤ m → m ≤ n → ∀ i : ℕ,
      (X^(A*3*(2*(n-m)+7)) * F n^6 * F m).coeff i ≤ (F (n+1)^6 * F (m-6)).coeff i)
    (m n : ℕ) (hmn : m ≤ n) :
    ∀ i : ℕ, (X^(A*(m*(n-m)+m*(m+1)/2)) * F n^m * F m).coeff i ≤
      (F (n+1)^m).coeff i := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 6 ≤ m
    · let r := m-6
      let s := A*(r*(n-r)+r*(r+1)/2)
      let d := A*3*(2*(n-m)+7)
      have rest := ih r (by omega) (by omega)
      have hs : A*(m*(n-m)+m*(m+1)/2) = s + d := six_shift A n m h hmn
      have hpow : ∀ p : Polynomial ℕ, p^m = p^r * p^6 :=
        fun p => by rw [← pow_add,show r+6 = m by omega]
      intro i
      rw [hs,pow_add,hpow,hpow (F (n+1))]
      calc
        (X^s * X^d * (F n^r * F n^6) * F m).coeff i =
            ((X^s * F n^r) * (X^d * F n^6 * F m)).coeff i := by
          congr 1
          ring
        _ ≤ ((X^s * F n^r) * (F (n+1)^6 * F r)).coeff i :=
          coeff_le_mul (fun _ => le_rfl) (six m n h hmn) i
        _ = ((X^s * F n^r * F r) * F (n+1)^6).coeff i := by ring_nf
        _ ≤ (F (n+1)^r * F (n+1)^6).coeff i :=
          coeff_le_mul (p₂ := F (n+1)^6) rest (fun _ => le_rfl) i
    · by_cases hz : m = 0
      · subst m
        intro i
        simp [h0]
      · exact small m n (by omega) (by omega) hmn

/-- The centered shift telescopes as k grows from j. -/
lemma iterate (F : ℕ → Polynomial ℕ) (A : ℕ)
    (step : ∀ m n : ℕ, m ≤ n → ∀ i : ℕ,
      (X^(A*(m*(n-m)+m*(m+1)/2)) * F n^m * F m).coeff i ≤ (F (n+1)^m).coeff i)
    (j k : ℕ) (hjk : j ≤ k) :
    ∀ i : ℕ, (X^(A*j*(k-j)*k/2) * F j^k).coeff i ≤ (F k^j).coeff i := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro i
    let t := A*j*(k-j)*k/2
    let s := A*(j*(k-j)+j*(j+1)/2)
    rw [next_shift A j k hk,pow_add,pow_succ (F j)]
    calc
      (X^t * X^s * (F j^k * F j)).coeff i = (X^s * (X^t * F j^k) * F j).coeff i := by
        congr 1
        ring
      _ ≤ (X^s * F k^j * F j).coeff i :=
        coeff_le_mul (coeff_le_mul (fun _ => le_rfl) ih) (fun _ => le_rfl) i
      _ ≤ (F (k+1)^j).coeff i := step j k hk i

theorem main : H1 → H2 → type_of% @OMA.S_mo_330620.main := by
  intro small six a b j k hab hjk
  let F := fun t : ℕ => gaussianBinomial (t*b) (t*a)
  have h0 : F 0 = 1 := by simp [F,gaussianBinomial]
  exact iterate F (a*(b-a))
    (extend F (a*(b-a)) h0 (fun m n => small a b m n hab) (fun m n => six a b m n hab))
    j k hjk

end OMA.R_mo_330620_R2
