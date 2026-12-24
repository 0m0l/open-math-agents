import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Full prime powers in residue populations

Let S be a subset of a cyclic group of order N. Suppose that the
difference counts of S are invariant under units, and p is an odd
prime with p^d dividing the size of S and p^(2d) dividing N. Then
every population of S modulo p is a multiple of p^d.

Use the norms at every p-power conductor up to p^d to constrain
successive refinements of the population counts. Summing the digit
contributions gives the needed precision for the directed moment.
For the remaining three-prime case both set sizes square to N.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2 < p → 0 < d → p^(2*d)∣N →
    ∀ S : Finset (ZMod N), p^d∣S.card → (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ k : ℕ, k < d → ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R), IsPrimitiveRoot z (p^(k+1)) →
      (p:R)^(2*(d-k)) ∣ (∑ x ∈ S, z^(x.val % p^(k+1))) * (∑ x ∈ S, z^((-x).val % p^(k+1)))

def H2 : Prop :=
  ∀ (N p d k : ℕ) [NeZero N] [NeZero p], p.Prime → k < d → p^(k+1)∣N →
    ∀ S : Finset (ZMod N),
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R), IsPrimitiveRoot z (p^(k+1)) → (p:R)^(2*(d-k)) ∣ (∑ x ∈ S, z^(x.val % p^(k+1))) * (∑ x ∈ S, z^((-x).val % p^(k+1)))) →
    ∀ i j : ℕ, i < p^(k+1) → j < p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)

def H3 : Prop :=
  ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2 < p → 0 < d → p^(2*d)∣N → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ k : ℕ, k < d → ∀ i j : ℕ, i < p^(k+1) → j < p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)) →
    ∀ i : ℕ, p^d ∣ (S.filter fun x => x.val%p=i).card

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
        (2<q → (∃ d : ℕ, p∣q^d+1) → q∣n) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro norm ram moment remn N p q r l _ hp hq hr pq pr qr odd shape desc size
    S T hd ps pt eq prod div inv unit _old keep lines pow dir
  refine remn N p q r l hp hq hr pq pr qr odd shape desc size S T hd ps pt eq prod div
    inv unit ?_ keep lines pow dir
  intro X hx x d prime big xd
  by_cases dz : d=0
  · simp [dz]
  have dp : 0 < d := Nat.pos_of_ne_zero dz
  have : NeZero x := ⟨prime.ne_zero⟩
  have card : X.card^2=N := by
    rw [sq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simpa only [eq] using prod
  have dn : x^(2*d)∣N := by
    rw [mul_comm 2,pow_mul,← card]
    exact pow_dvd_pow_of_dvd xd _
  apply moment N x d prime big dp dn X (inv X hx)
  intro k hk
  exact ram N x d k prime hk ((pow_dvd_pow x (by omega : k+1 ≤ 2*d)).trans dn)
    X (norm N x d prime big dp dn X xd (inv X hx) k hk)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
