import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Power congruences forced by three prime divisors

The lift modulo the other two prime powers uses Euler's theorem on one
factor and the valuation of a power minus one on the other. A second
count of nonunit differences, using residues modulo three, improves the
totient bound even if the multiplier has a different prime order.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ N p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    2<r → 2≤c → N=p^a*q^b*r^c → ¬r∣p-1 → ¬r∣q-1 →
    ¬r^c∣p^(r-1)-1 → ¬r^c∣q^(r-1)-1 →
    ∀ x : ℕ, x.Prime → x∣N → x≠r → ∃ k l j : ℕ, N=k*x^l ∧ (1+N/r)%k=x^j%k

def H2 : Prop :=
  ∀ (N l : ℕ) [NeZero N], l.Prime → l ∣ N → 3 ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
    3*N.totient^2 ≤ N^2

def H3 : Prop :=
  ∀ N p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) →
    N.totient^2 + N*N.totient ≤ N^2 → (3∣N → 3*N.totient^2 ≤ N^2) →
    p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m ∣ p^d+1) →
    (∀ q m b : ℕ, q.Prime → ¬ q ∣ m → 2 ≤ b → N=m*q^(b+1) → 2*q ≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ m a : ℕ, (¬ 2 ∣ m) → N=m*2^(a+1) → (∃ d : ℕ, m ∣ 2^d+1) →
        a=1 ∧ 2 ∣ S.card ∧ 2 ∣ T.card) →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
        N=p^(a+1)*q^(b+1)*r^(c+1) →
        (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
        (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
        ((∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N) ∨
          (S.card=p*q*r ∧ T.card=p*q*r ∧ N=(p*q*r)^2 ∧ nu S 1=1 ∧ nu T 1=1))) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
        ∀ r : ℕ, r.Prime → 2<r → r^2∣N →
        (∀ p : ℕ, p.Prime → p∣N → p≠r → ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
        ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
          (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x) ∧
          N.totient^2 + N*N.totient ≤ N^2 ∧ (r=3 → 3*N.totient^2 ≤ N^2)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
        ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
        N=p^(a+1)*q^(b+1)*r^(c+1) →
        (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
        ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
          2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro lift thirds cutoff rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other _ cases phase
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase ?_
  intro same os ot p q r a b c hp hq hr pq qr eq
  by_cases sm : p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)
  · exact Or.inl sm
  right
  intro x y z i j k hx hy hz xy xz yz gt hk form
  by_contra! h
  obtain ⟨nx,ny,fx,fy⟩ := h
  have act := lift N x y z i j k hx hy hz xy xz yz gt hk form nx ny fx fy
  have d : z^2∣N := by rw [form];exact dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _
  obtain ⟨v,foc,bd,_⟩ := phase same os ot z hz gt d act
  apply sm
  apply cutoff N p q r a b c hp hq hr pq qr eq bd
  intro d3
  exact thirds N z hz (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) d) d3 S T hd same card
    (fun u => by simpa [os] using us u 1) (fun u => by simpa [ot] using ut u 1) v foc

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
