import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Divisibility of residue populations at odd prime squares

Every residue population is divisible by p if p is odd, its square
divides the order, it divides the size, and the difference counts
are invariant under units. The first step uses ramification to show
the populations are congruent. The first moment of directed pairs
then forces their common residue to be zero.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime →
    ∀ (S : Finset (ZMod N)) (f : ZMod N → ZMod p) (D : ℕ),
      p ∣ S.card → p ∣ D →
      (∀ u : ZMod p, u ≠ 0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card = D) →
      ∀ i j : ZMod p, (S.filter fun x => f x=i).card % p = (S.filter fun x => f x=j).card % p

def H2 : Prop :=
  ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p →
    ∀ (S : Finset (ZMod N)), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : p ∣ N) (d2 : p^2 ∣ N),
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^2))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    ∃ D : ℕ, p ∣ D ∧ (∀ u : ZMod p, u ≠ 0 → (P u).card = D) ∧
      (∑ z ∈ P 1, (g z.1 - g z.2)) = (D : ZMod (p^2))

def H3 : Prop :=
  ∀ (N p : ℕ) [NeZero N] [NeZero p], p.Prime →
    ∀ (S : Finset (ZMod N)) (d : p ∣ N) (d2 : p^2 ∣ N),
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^2))
    let P := (S ×ˢ S).filter fun z => f z.1 - f z.2 = 1
    (∀ i j : ZMod p, (S.filter fun x => f x=i).card % p = (S.filter fun x => f x=j).card % p) →
    (∑ z ∈ P, (g z.1 - g z.2)) = (P.card : ZMod (p^2)) →
    ∀ i : ZMod p, p ∣ (S.filter fun x => f x=i).card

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
        (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
      ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
      N=p^(a+1)*q^(b+1)*r^(c+1) →
      (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
      ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
        2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
      (∀ X ∈ [S,T], ∀ p : ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
      ∀ i : ℕ, p∣(X.filter fun x => x.val%p=i).card) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro ram uniform moment rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases ?_ powers ?_
  · intro same os ot r hr gt d ex
    obtain ⟨c,f,_⟩ := phase same os ot r hr gt d ex
    exact ⟨c,f⟩
  intro X hx p hp gt d2 size i
  have inv : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y := by
    simp at hx
    rcases hx with rfl|rfl
    · exact us
    · exact ut
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ⟨0,1,fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  have d : p∣N := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) d2
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨D,dD,u,m⟩ := uniform N p hp gt X inv d d2
  have eq := ram N p hp X f D size dD u
  rw [← u 1 one_ne_zero] at m
  have zero := moment N p hp X d d2 eq m
  by_cases hi : i<p
  · have e : (X.filter fun x => x.val%p=i) = X.filter fun x => f x=(i:ZMod p) := by
      apply Finset.filter_congr
      intro x _
      have cast : (f x).val = x.val%p := by
        rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
      have ci : (i : ZMod p).val=i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi]
      rw [← cast]
      exact ⟨fun h => ZMod.val_injective p (h.trans ci.symm),fun h => by rw [h,ci]⟩
    rw [e]
    exact zero i
  · have e : (X.filter fun x => x.val%p=i) = ∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun h => hi (h.2 ▸ Nat.mod_lt x.val hp.pos)
    rw [e,Finset.card_empty]
    exact dvd_zero _

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
