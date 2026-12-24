import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Eliminate the parity line for an odd repeated prime

If each parity class lies in a single fiber of one of the two odd
prime coordinates, the fibers must have opposite orientations. The
unit differences determine the sum of the two oriented products.
Separating the orientations gives high prime power divisibility of
each individual product. Combine this with the residue populations
and the projected second moments to exclude the parity line.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q →
    2<p → 2<q → N=p^(l+2)*2^2*q^2 → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d:p∣N) (e:q∣N) (c:2∣N),
    let f:=ZMod.castHom d (ZMod p)
    let g:=ZMod.castHom e (ZMod q)
    let h:=ZMod.castHom c (ZMod 2)
    ∀ (a:ZMod p) (b:ZMod q) (t:ZMod 2),
    (∀ x∈S, h x=t → g x=b) → (∀ x∈S, h x≠t → f x=a) →
    ∀ (i:ZMod p) (j:ZMod q), i≠a → j≠b →
    p^(l+1) ∣ (S.filter fun x => f x=i).card * (S.filter fun x => g x=j).card

def H2 : Prop :=
  ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q → 2 < p → 2 < q →
    N=p^(l+2)*2^2*q^2 → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    nu S 1=1 → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x∈S, ∀ y∈S, 2∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    ∀ (d:p∣N) (e:q∣N) (c:2∣N), let f:=ZMod.castHom d (ZMod p)
    let g:=ZMod.castHom e (ZMod q)
    let h:=ZMod.castHom c (ZMod 2)
    ∃ (a:ZMod p) (b:ZMod q) (t:ZMod 2), (∀ x∈S, h x=t → g x=b) ∧ (∀ x∈S, h x≠t → f x=a) ∧
      ∀ (i:ZMod p) (j:ZMod q), i≠0 → j≠0 →
      let A:=fun u => (S.filter fun x => f x=a+u).card
      let B:=fun v => (S.filter fun x => g x=b+v).card
      A (-i)*B j + A i*B (-j)=2*p^(l+1)*q

def H3 : Prop :=
  ∀ (N p q l : ℕ) [NeZero N] [NeZero p] [NeZero q], p.Prime → q.Prime → p≠q →
    2 < p → 2 < q → p < 2*q → N=p^(l+2)*2^2*q^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    2*q∣S.card → (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x d : ℕ, x.Prime → 2<x → x^d∣S.card → ∀ i : ℕ, x^d∣(S.filter fun y => y.val%x=i).card) →
    ∀ (d:p∣N) (e:q∣N) (a:ZMod p) (b:ZMod q),
    let A:=fun u => (S.filter fun x => ZMod.castHom d (ZMod p) x=a+u).card
    let B:=fun v => (S.filter fun x => ZMod.castHom e (ZMod q) x=b+v).card
    (∀ i j, i≠0 → j≠0 → A (-i)*B j + A i*B (-j)=2*p^(l+1)*q) →
    (∀ i j, i≠0 → j≠0 → p^(l+1)∣A i*B j) → False

def H4 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    (∀ x m a : ℕ, x.Prime → ¬x∣m → 2<x → N=m*x^(a+1) → ∀ d : ℕ, ¬m∣x^d+1) →
    (1≤l → 2*p≤q^2*r^2) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card=T.card → S.card*T.card=N → q*r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
    (∀ X ∈ [S,T], nu X 1=1) →
    (∀ X ∈ [S,T], ∀ x d : ℕ, x.Prime → 2<x → x^d∣X.card →
      ∀ i : ℕ, x^d∣(X.filter fun y => y.val%x=i).card) →
    (∀ x : ℕ, x.Prime → 2<x → x^2∣N →
      (∀ y : ℕ, y.Prime → y∣N → y≠x → ∃ k a j : ℕ, N=k*y^a ∧ (1+N/x)%k=y^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ z ∈ S, chi N ↑u z)=∑ z ∈ S with z.val % x=c.val % x, chi N ↑u z)) →
    (∀ X ∈ [S,T],
      let L := fun (a b : ℕ) => ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
      (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q)) →
    (∀ d : ℕ, ¬p∣r^d+1) →
    (∀ X ∈ [S,T],
      let L := fun (a b : ℕ) => ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
      ((∃ d : ℕ, r∣p^d+1) → p∣q-1 ∧ L q r) ∧
      ∃ n : ℕ, r-1≤n ∧ (q-1)*n<q*r ∧ (n=r-1 ↔ L r q) ∧
        (2<q → (∃ d : ℕ, p∣q^d+1) → q∣n) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n)) →
    (q=2 → ¬∀ x∈S, ∀ y∈S, 2∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro cover geo arith rest N p q r l _ hp hq hr pq pr qr op en sc size S T hd ps pt
    sz card ds inv unit pop phase lines powers dir
  refine rest N p q r l hp hq hr pq pr qr op en sc size S T hd ps pt sz card ds
    inv unit pop phase lines powers dir ?_
  rintro rfl line
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have d : p∣N := by
    rw [en]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have e : r∣N := by rw [en];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have c : 2∣N := by rw [en];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 2∣2^2) _) _
  have hs : S ∈ [S,T] := by simp
  have ut (u : (ZMod N)ˣ) : nu T u=1 := by
    simpa using (inv T (by simp) u 1).trans (unit T (by simp))
  obtain ⟨n,lo,hi,_,_,fac⟩ := (dir S hs).2
  have small : p < 2*r := by
    have := Nat.le_of_dvd (by omega : 0 < n) (fac ⟨0,by simp⟩)
    omega
  obtain ⟨a,b,t,h₁,h₂,link⟩ := geo N p r l hp hr pr op qr en S T hd
    (unit S hs) ut (inv S hs) line d e c
  apply arith N p r l hp hr pr op qr small en S T hd sz card ds (inv S hs)
    (pop S hs) d e a b link
  intro i j hi hj
  exact cover N p r l hp hr pr op qr en S (inv S hs) d e c a b t h₁ h₂
    (a+i) (b+j) (by simpa using hi) (by simpa using hj)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
