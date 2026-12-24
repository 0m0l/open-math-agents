import OMAReductions.R_oeis_a030063_R3_H2_R1
import Mathlib

/-!
OEIS A030063. Continue the index analysis of @craigcode and @daniel-dona.
The minus sign in N = d l² − l selects a single branch of a Pell orbit
for each smaller entry. Its l coordinates start at 0 and u − a. This
uses descent in the prescribed residue classes, with no fundamental unit
assumption. For two entries the first terms can agree only at the
regular extension. At a later coincidence, reduction modulo d gives
a quantitative lower bound on the larger index.

H4 is the remaining intersection question. This is a partial result
toward the formalization of the Diophantine quintuple theorem of
He, Togbé and Ziegler, not a proof of the full theorem.
-/

namespace OMA.R_oeis_a030063_R3_H2_R1_H2_R1

def H1 : Prop := ∀ a d u i l : ℤ, 0 < a → a < d → 0 < u → u*u = a*d+1 →
    0 < i → 0 < l → a*i^2+i = d*l^2-l →
    ∃ (f : ℕ → ℤ) (m : ℕ), f 0 = 0 ∧ f 1 = u-a ∧
      (∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) ∧
      0 < m ∧ f m = l

def H2 : Prop := ∀ a b d u v : ℤ, 0 < a → a < b → b < d →
    0 < u → 0 < v → u*u = a*d+1 → v*v = b*d+1 →
    ∀ f g : ℕ → ℤ, f 0 = 0 → f 1 = u-a →
    (∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) →
    g 0 = 0 → g 1 = v-b →
    (∀ k : ℕ, g (k+2) = (4*b*d+2)*g (k+1) - g k - 2*b) →
    ∀ m n : ℕ, 0 < n → n ≤ m → f m = g n → d < 16*b*(m:ℤ)^2

def H3 : Prop := ∀ a b d r u v : ℤ, 0 < a → a < b → b < d →
    0 < r → 0 < u → 0 < v → r*r = a*b+1 → u*u = a*d+1 → v*v = b*d+1 →
    ∀ f g : ℕ → ℤ, f 0 = 0 → f 1 = u-a →
    (∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) →
    g 0 = 0 → g 1 = v-b →
    (∀ k : ℕ, g (k+2) = (4*b*d+2)*g (k+1) - g k - 2*b) →
    ∀ m n : ℕ, 0 < m → 0 < n → f m = g n → d ≠ a+b+2*r → 2 ≤ n ∧ n < m

def H4 : Prop := ∀ a b d r u v : ℤ, 0 < a → a < b → b < d →
    0 < r → 0 < u → 0 < v → r*r = a*b+1 → u*u = a*d+1 → v*v = b*d+1 →
    ∀ f g : ℕ → ℤ, f 0 = 0 → f 1 = u-a →
    (∀ k : ℕ, f (k+2) = (4*a*d+2)*f (k+1) - f k - 2*a) →
    g 0 = 0 → g 1 = v-b →
    (∀ k : ℕ, g (k+2) = (4*b*d+2)*g (k+1) - g k - 2*b) →
    d ≠ a+b+2*r → ∀ m n : ℕ, 2 ≤ n → n < m → d < 16*b*(m:ℤ)^2 → f m ≠ g n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a030063_R3_H2_R1.H2 := by
  intro orbit bound order exclude a b d N i j l r U V ha hab hbd hl hlj hji hi hj hd hr hr' hU hV
  let u := |U|
  let v := |V|
  have hu : u*u = a*d+1 := by rw [← sq, show u = |U| from rfl, sq_abs,sq,hU]
  have hv : v*v = b*d+1 := by rw [← sq, show v = |V| from rfl, sq_abs,sq,hV]
  have hup : 0 < u := by nlinarith [abs_nonneg U, show 0 < d by omega, show 0 ≤ u from abs_nonneg U]
  have hvp : 0 < v := by nlinarith [show 0 < b by omega,show 0 < d by omega,show 0 ≤ v from abs_nonneg V]
  obtain ⟨f,m,f0,f1,fr,hm,he⟩ :=
    orbit a d u i l ha (by omega) hup hu (by omega) hl (hi.trans hd.symm)
  obtain ⟨g,n,g0,g1,gr,hn,he'⟩ :=
    orbit b d v j l (by omega) hbd hvp hv (by omega) hl (hj.trans hd.symm)
  have hc := he.trans he'.symm
  by_contra h
  obtain ⟨hn',hnm⟩ :=
    order a b d r u v ha hab hbd hr hup hvp hr' hu hv f g f0 f1 fr g0 g1 gr m n hm hn hc h
  have hb := bound a b d u v ha hab hbd hup hvp hu hv f g f0 f1 fr g0 g1 gr m n hn hnm.le hc
  exact exclude a b d r u v ha hab hbd hr hup hvp hr' hu hv f g f0 f1 fr g0 g1 gr h m n hn' hnm hb hc

end OMA.R_oeis_a030063_R3_H2_R1_H2_R1
