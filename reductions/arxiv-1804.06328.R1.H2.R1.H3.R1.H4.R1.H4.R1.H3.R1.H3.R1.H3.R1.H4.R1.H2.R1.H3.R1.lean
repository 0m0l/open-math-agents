import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# A characteristic two condition on primitive Fourier coefficients

The absence of two multipliers forces all congruences to lift to the full
prime powers. The cofactor bound then gives p ≥ 7 and p does not divide
q−1. For the larger set the primitive Fourier coefficients in characteristic
two satisfy a product identity. This isolates a finite combinatorial
obstruction for orders with exactly two prime factors. H4 retains the
remaining orders with at least three distinct prime factors.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q a b : ℕ), p.Prime → q.Prime → p<q → 2<p → 2≤a → 2≤b →
    N=p^a*q^b → q≤p^a → (∀ d : ℕ, ¬ p ∣ q^d+1) →
    (∀ j : ℕ, (1+N/p)%(p^a) ≠ q^j%(p^a)) →
    (∀ j : ℕ, (1+N/q)%(q^b) ≠ p^j%(q^b)) →
    7≤p ∧ 11≤q ∧ ¬ p ∣ q-1 ∧ p^a ∣ q^(p-1)-1 ∧ q^b ∣ p^(q-1)-1 ∧
    (∀ k : ℕ, p ∣ q^k-1 → p^a ∣ q^k-1) ∧ (∀ k : ℕ, q ∣ p^k-1 → q^b ∣ p^k-1)

def H2 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p<q → 2<p → 2≤a → 2≤b →
    N=p^a*q^b → ¬ p ∣ q-1 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    ∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^b=1%q^b → v%p^a=1%p^a →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val)

def H3 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → 7 ≤ p → p < q → 1<a → 1<b →
    N=p^(a+1)*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N → T.card ≤ S.card →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    (∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^(b+1)=1%q^(b+1) → v%p^(a+1)=1%p^(a+1) →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val)) →
    False

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m ∣ p^d+1) →
    (∀ q m b : ℕ, q.Prime → ¬ q ∣ m → 2 ≤ b → N=m*q^(b+1) → q ≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ m a : ℕ, (¬ 2 ∣ m) → N=m*2^(a+1) → (∃ d : ℕ, m ∣ 2^d+1) →
        a=1 ∧ 2 ∣ S.card ∧ 2 ∣ T.card) →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro lift cross two other N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut info
  refine other N four ns np sc bound S T hd ps pt card nc exc ds dt us ut ?_
  intro p q a b hp hq lt eq
  obtain ⟨ap,bp,bin,_,r,lp,lq,_,_,_,_,_,_,ss,tt,_,_⟩ := info p q a b hp hq lt eq
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  have bnd := bound q (p^(a+1)) b hq (hq.coprime_iff_not_dvd.mp (cop.symm.pow_right _)) bp eq
  obtain ⟨p7,_,ne,_⟩ := lift N p q (a+1) (b+1) hp hq lt bin (by omega) (by omega) eq bnd r lp lq
  have aS (u : (ZMod N)ˣ) : nu S ↑u=1 := by simpa [ss] using us u 1
  have aT (u : (ZMod N)ˣ) : nu T ↑u=1 := by simpa [tt] using ut u 1
  have f := two N p q a b hp hq p7 lt ap bp eq
  have g := cross N p q (a+1) (b+1) hp hq lt bin (by omega) (by omega) eq ne
  rcases le_total T.card S.card with h|h
  · exact f S T hd card h aS aT (g S T hd card ut tt)
  · have c := (mul_comm T.card S.card).trans card
    have d := isFormallyDual_symm hd
    exact f T S d c h aT aS (g T S d c us ss)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
