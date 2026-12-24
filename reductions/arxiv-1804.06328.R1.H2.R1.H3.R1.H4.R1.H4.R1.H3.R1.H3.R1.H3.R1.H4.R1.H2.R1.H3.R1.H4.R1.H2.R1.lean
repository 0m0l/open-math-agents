import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Three-prime restrictions from a missing unit difference

Project to the three prime fields. With no unit difference every two
points agree in a coordinate. A third distinct value in the largest field
forces all points onto three lines through a common center. Projected
difference counts give divisibility by the totients for every pair of
prime powers. The counts at opposite noncentral residues have constant
sum, and at most one axis can have unequal noncentral populations.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
open OMA.S_arxiv_1804_06328

def H1 : Prop :=
  ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)

def H2 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p^(a+1)*q^(b+1) ∣ N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      (p^(a+1)*q^(b+1)).totient ∣
        2*(S.filter fun x => (x.val : ZMod p)≠i).card*(S.filter fun x => (x.val : ZMod q)≠j).card

def H3 : Prop :=
  ∀ (N p q : ℕ) [NeZero N], p.Prime → q.Prime → p≠q → p*q ∣ N →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
      (∀ u u', u≠0 → u'≠0 → A u+A (-u)=A u'+A (-u')) ∧
      (∀ v v', v≠0 → v'≠0 → B v+B (-v)=B v'+B (-v')) ∧
      ((∀ u u', u≠0 → u'≠0 → A u=A u') ∨ (∀ v v', v≠0 → v'≠0 → B v=B v'))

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
      (∀ U : Finset (ZMod N), U=S ∨ U=T →
        (nu U 1=0 → ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
          N=p^(a+1)*q^(b+1)*r^(c+1) →
          ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ U,
            ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
            ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
            ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) ∧
        (∀ p q a b : ℕ, p.Prime → q.Prime → p≠q → p^(a+1)*q^(b+1) ∣ N →
          ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ U, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
            ((p^(a+1)*q^(b+1)).totient ∣
              2*(U.filter fun x => (x.val : ZMod p)≠i).card*(U.filter fun x => (x.val : ZMod q)≠j).card) ∧
            let A := fun u => (U.filter fun x => (x.val:ZMod p)-i=u).card
            let B := fun v => (U.filter fun x => (x.val:ZMod q)-j=v).card
            (∀ u u', u≠0 → u'≠0 → A u+A (-u)=A u'+A (-u')) ∧
            (∀ v v', v≠0 → v'≠0 → B v+B (-v)=B v'+B (-v')) ∧
            ((∀ u u', u≠0 → u'≠0 → A u=A u') ∨ (∀ v v', v≠0 → v'≠0 → B v=B v')))) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro center div uniform rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other ?_
  intro U mem
  have data : U.Nonempty ∧ IsPrimitive U ∧
      ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu U (↑u*y)=nu U y := by
    rcases mem with rfl|rfl
    · exact ⟨hd.1,ps,us⟩
    · exact ⟨hd.2.1,pt,ut⟩
  obtain ⟨non,pr,orb⟩ := data
  constructor
  · intro zero p q r a b c hp hq hr pq qr eq
    exact center N p q r a b c hp hq hr pq qr eq U non pr orb zero
  intro p q a b hp hq ne d i j axis
  have d' : p*q ∣ N := dvd_trans
    (Nat.mul_dvd_mul (dvd_pow_self _ (by omega : a+1≠0)) (dvd_pow_self _ (by omega : b+1≠0))) d
  exact ⟨div N p q a b hp hq d U orb i j axis,uniform N p q hp hq ne d' U pr orb i j axis⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
