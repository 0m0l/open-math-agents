import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Odd order and higher prime power congruences

The directed interval and the parity-line obstruction exclude two.
In odd order the phase supported on a single residue class violates
a strengthened Parseval estimate, apart from the triple 3, 5, 7.
The inverse-power conditions exclude all permutations of that triple.
Retain the full modulus in each remaining congruence by taking
the other prime minus one as part of the exponent before lifting.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    q*r∣S.card → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ d : ℕ, p^d∣S.card → ∀ i : ℕ, p^d∣(S.filter fun y => y.val%p=i).card) →
    (¬∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    ∃ n : ℕ, (q-1)*r < n ∧ n<q*r ∧ p∣n

def H2 : Prop :=
  ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → 2<p → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S u=1) → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x : ℕ, x.Prime → 2<x → x^2∣N →
      (∀ y : ℕ, y.Prime → y∣N → y≠x → ∃ k a j : ℕ, N=k*y^a ∧ (1+N/x)%k=y^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ z ∈ S, chi N ↑u z)=∑ z ∈ S with z.val % x=c.val % x, chi N ↑u z)) →
    (p=3 ∧ q=5 ∧ r=7) ∨
    ∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1

def H3 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p → 2<q →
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
    (let L := fun (a b : ℕ) => ∀ x∈S, ∀ y∈S, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
     (¬L r q → ∃ n : ℕ, (q-1)*r < n ∧ n<q*r ∧ p∣n) ∧
     (¬L q r → ∃ n : ℕ, (r-1)*q < n ∧ n<r*q ∧ p∣n)) →
    (∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1) → False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro window strong rest N p q r l _ hp hq hr pq pr qr op en sc size S T hd ps pt
    sz card ds inv unit pop phase lines powers dir no
  have hs : S ∈ [S,T] := by simp
  have ht : T ∈ [S,T] := by simp
  have us (u : (ZMod N)ˣ) : nu S u=1 := by
    simpa using (inv S hs u 1).trans (unit S hs)
  have ut (u : (ZMod N)ˣ) : nu T u=1 := by
    simpa using (inv T ht u 1).trans (unit T ht)
  have first := window N p q r l hp hq hr pq pr qr.ne op en S T hd sz card ds
    (unit S hs) (inv S hs) ut (fun d => pop S hs p d hp op)
  have second := window N p r q l hp hr hq pr pq qr.ne' op (by rw [en,mul_right_comm])
    S T hd sz card (by rwa [mul_comm]) (unit S hs) (inv S hs) ut (fun d => pop S hs p d hp op)
  have oq : 2 < q := by
    by_contra! h
    obtain rfl : q=2 := le_antisymm h hq.two_le
    have rr := (lines S hs).1.resolve_left (no rfl)
    obtain ⟨m,_,_,em,_,fac⟩ := (dir S hs).2
    have dv := fac ⟨0,by simp⟩
    rw [em.mpr rr] at dv
    obtain ⟨u,low,high,du⟩ := second (no rfl)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub du (dvd_mul_of_dvd_left dv 2))
  refine rest N p q r l hp hq hr pq pr qr op oq en sc size S T hd ps pt sz card ds inv
    unit pop phase lines powers dir ⟨first,second⟩ ?_
  rcases lt_or_gt_of_ne pq with pp|pp
  · have e := strong N p q r (l+1) 1 1 hp hq hr op pp qr en S T hd sz card us ut phase
    refine e.resolve_left ?_
    rintro ⟨rfl,rfl,rfl⟩
    exact (by decide : ¬3∣5-1) ((dir S hs).1 ⟨3,by decide⟩).1
  rcases lt_or_gt_of_ne pr with sr|sr
  · have e := strong N q p r 1 (l+1) 1 hq hp hr oq pp sr
      (by rw [en,mul_comm (p^(l+2))]) S T hd sz card us ut phase
    refine e.resolve_left ?_
    rintro ⟨rfl,rfl,rfl⟩
    exact powers 2 (by decide)
  · have e := strong N q r p 1 1 (l+1) hq hr hp oq qr sr
      (by rw [en];ring) S T hd sz card us ut phase
    refine e.resolve_left ?_
    rintro ⟨rfl,rfl,rfl⟩
    exact powers 3 (by decide)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
