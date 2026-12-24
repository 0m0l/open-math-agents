import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Exactly one line direction at an odd prime power

When the unrestricted prime is odd, each member of the pair has a
line property at exactly one of the two remaining primes. A strict
directed difference inequality proves existence. A second projection
and a bipartite estimate give uniqueness.
Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    q*r∣S.card → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) ∨
    (∀ x ∈ S, ∀ y ∈ S, q ∣ (x-y).val → p ∣ (x-y).val ∨ r ∣ (x-y).val)

def H2 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    (∀ x m a : ℕ, x.Prime → ¬ x ∣ m → 2 < x → N=m*x^(a+1) → ∀ d : ℕ, ¬ m ∣ x^d+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
    (∀ X ∈ [S,T], nu X 1=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) → False

def H3 : Prop :=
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
      (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q)) → False

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m∣p^d+1) →
    (∀ q m b : ℕ, q.Prime → ¬ q∣m → 2 ≤ b → N=m*q^(b+1) → 2*q ≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
  S.card*T.card=N → ¬ Nat.Coprime S.card T.card →
  (∀ m a : ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d : ℕ, m∣2^d+1) →
  a=1 ∧ 2∣S.card ∧ 2∣T.card) →
  (∀ y : ZMod N, S.card∣T.card^2 * nu S y ∧ (y ≠ 0 → nu S y<S.card)) →
  (∀ y : ZMod N, T.card∣S.card^2 * nu T y ∧ (y ≠ 0 → nu T y<T.card)) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
  (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
  (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
  N=p^(a+1)*q^(b+1)*r^(c+1) →
  (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
  (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
  (∃ l : ℕ, l.Prime ∧ l∣S.card ∧ l∣T.card ∧ l^3∣N)) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ r : ℕ, r.Prime → 2<r → r^2∣N →
  (∀ p : ℕ, p.Prime → p∣N → p≠r → ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
  N=p^(a+1)*q^(b+1)*r^(c+1) →
  (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
  ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
  (∀ X ∈ [S,T], ∀ p : ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
  ∀ i : ℕ, p∣(X.filter fun x => x.val%p=i).card) →
  (∀ p q r k e f : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
  e≤1 → f≤1 → N=p^(k+1)*q^(e+1)*r^(f+1) →
  S.card=T.card ∧ nu S 1=1 ∧ nu T 1=1) →
  (∀ p q r l : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p →
    N≠p^(l+2)*q^2*r^2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro lines both unique rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop bal
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop bal ?_
  intro p q r l hp hq hr pq pr qr odd eq
  obtain ⟨same,x,y⟩ := bal p q r (l+1) 1 1 hp hq hr pq pr qr (by decide) (by decide) eq
  have inv : ∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z := by
    intro X hx
    simp at hx
    rcases hx with rfl|rfl
    · exact us
    · exact ut
  have unit : ∀ X ∈ [S,T], nu X 1=1 := by
    intro X hx
    simp at hx
    rcases hx with rfl|rfl
    · exact x
    · exact y
  have dv : q*r∣S.card := by
    have d : q*r∣S.card^2 := by
      have n := card
      rw [← same,← pow_two] at n
      rw [n,eq,mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0))
        (dvd_pow_self _ (by decide : 2≠0))) _
    exact ((Nat.coprime_primes hq hr).mpr qr.ne).mul_dvd_of_dvd_of_dvd
      (hq.dvd_of_dvd_pow ((dvd_mul_right q r).trans d))
      (hr.dvd_of_dvd_pow ((dvd_mul_left r q).trans d))
  have b (hl : 1≤l) : 2*p≤q^2*r^2 := by
    have co : p.Coprime (q^2*r^2) := (((Nat.coprime_primes hp hq).mpr pq).pow_right _).mul_right
      (((Nat.coprime_primes hp hr).mpr pr).pow_right _)
    exact bound p _ (l+1) hp (hp.coprime_iff_not_dvd.mp co) (by omega) (by rw [eq];ring)
  refine unique N p q r l hp hq hr pq pr qr odd eq sc b S T hd ps pt same card dv
    inv unit pop (phase same x y) ?_
  intro X hx
  let L := fun (a b : ℕ) => ∀ z∈X, ∀ w∈X, a∣(z-w).val → p∣(z-w).val ∨ b∣(z-w).val
  change (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q)
  have f : ∃ Y : Finset (ZMod N), IsFormallyDual X Y ∧ X.card=Y.card ∧ X.card=S.card ∧
      (∀ Z ∈ [X,Y], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu Z (↑u*z)=nu Z z) ∧
      (∀ Z ∈ [X,Y], nu Z 1=1) := by
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨T,hd,same,rfl,inv,unit⟩
    · refine ⟨S,isFormallyDual_symm hd,same.symm,same.symm,?_,?_⟩
      · intro Z h
        exact inv Z (by simpa [or_comm] using h)
      · intro Z h
        exact unit Z (by simpa [or_comm] using h)
  obtain ⟨Y,d,s,t,o,g⟩ := f
  constructor
  · have u (a : (ZMod N)ˣ) : nu Y a=1 := by
      simpa [g Y (by simp)] using o Y (by simp) a 1
    exact (lines N p q r l hp hq hr pq pr qr.ne odd eq X Y d s (card_mul_card_eq d)
      (by rwa [t]) (unit X hx) (inv X hx) u).symm
  · rintro ⟨u,v⟩
    exact both N p q r l hp hq hr pq pr qr odd eq sc X Y d s (card_mul_card_eq d) o g v u

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
