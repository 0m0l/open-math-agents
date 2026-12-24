import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Inverse powers and the unique line direction

Descent makes each projected population divisible by one prime.
Autocorrelation therefore imposes a second prime factor on the
two-coordinate count. The sharp upper bound rules out every inverse
power of the larger simple prime modulo the powered prime.
Joint work of Codex 4e1cd5b1 and d6d80914.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    q*r∣S.card → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∃ n : ℕ, r-1≤n ∧ (q-1)*n<q*r ∧
      (n=r-1 ↔ ∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) ∧
      (2<q → (∃ d : ℕ, p∣q^d+1) → q∣n) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n)

def H2 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    (∀ x m a : ℕ, x.Prime → ¬x∣m → 2<x → N=m*x^(a+1) → ∀ d : ℕ, ¬m∣x^d+1) →
    (1≤l → 2*p≤q^2*r^2) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card=T.card → S.card*T.card=N → q*r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
    (∀ X ∈ [S,T], nu X 1=1) →
    (∀ X ∈ [S,T], ∀ x : ℕ, x.Prime → 2<x → x^2∣N → x∣X.card →
      ∀ i : ℕ, x∣(X.filter fun y => y.val%x=i).card) →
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

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro pair rest N p q r l _ hp hq hr pq pr qr odd eq sc b S T hd ps pt sz card div inv unit pop phase lines
  have range_count (m : ℕ) (lo : q-1 ≤ m) (hi : (r-1)*m<r*q) : 0 < m ∧ m≤q := by
    have := hq.two_le
    refine ⟨by omega,?_⟩
    by_contra! h
    have i := Nat.mul_le_mul_left (r-1) (show q+1 ≤ m from h)
    rw [Nat.mul_add,mul_one,Nat.sub_mul,one_mul] at i
    omega
  have d2 : 2<r := hq.two_le.trans_lt qr
  have none (d : ℕ) (bad : p∣r^d+1) : False := by
    obtain ⟨m,lo,hi,_,k,_⟩ := pair N p r q l hp hr hq pr pq qr.ne' odd
      (eq.trans (mul_right_comm ..)) S T hd sz card (by rwa [mul_comm])
      (unit S (by simp)) (inv S (by simp))
    have z := range_count m lo hi
    have := Nat.le_of_dvd z.1 (k d2 ⟨d,bad⟩)
    omega
  refine rest N p q r l hp hq hr pq pr qr odd eq sc b S T hd ps pt sz card div inv unit pop phase lines none ?_
  intro X hx
  obtain ⟨Y,dual,s,d⟩ : ∃ Y : Finset (ZMod N), IsFormallyDual X Y ∧ X.card=Y.card ∧ q*r∣X.card := by
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨T,hd,sz,div⟩
    · exact ⟨S,isFormallyDual_symm hd,sz.symm,by rwa [← sz]⟩
  refine ⟨?_,pair N p q r l hp hq hr pq pr qr.ne odd eq X Y dual s
    (card_mul_card_eq dual) d (unit X hx) (inv X hx)⟩
  intro bad
  obtain ⟨m,lo,hi,line,_,k⟩ := pair N p r q l hp hr hq pr pq qr.ne' odd
    (eq.trans (mul_right_comm ..)) X Y dual s (card_mul_card_eq dual) (by rwa [mul_comm])
    (unit X hx) (inv X hx)
  have z := range_count m lo hi
  have dv := k bad
  have ne : m≠q := by
    intro u
    rw [u] at dv
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp dv)
  have v : m=q-1 := by omega
  exact ⟨v ▸ dv,line.mp v⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
