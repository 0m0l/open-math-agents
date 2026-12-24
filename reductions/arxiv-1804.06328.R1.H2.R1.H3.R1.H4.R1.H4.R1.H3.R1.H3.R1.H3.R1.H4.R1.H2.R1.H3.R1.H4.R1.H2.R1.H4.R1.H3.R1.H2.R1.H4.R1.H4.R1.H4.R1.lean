import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Coprime projections in the square of a product of three primes

Separate the equal-size square case. The residue population theorem
forces an extra factor of the prime in the directed difference count.
At the largest prime this gives the strict inequality r < pq.
Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p k : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → p.Coprime k →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → S.card=p*k → T.card=p*k →
    S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=1 →
    ∀ (d : p ∣ N),
    let f := ZMod.castHom d (ZMod p)
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∀ i : ZMod p, p ∣ (S.filter fun x => f x=i).card) →
    ∃ a : ℕ, 0<a ∧ a<k ∧ p ∣ k-a ∧ nu T (↑(N/p : ℕ)) = p*a ∧
        ∀ u : ZMod p, u≠0 → (P u).card=S.card*(k-a)

def H2 : Prop :=
  ∀ (N M k : ℕ) [NeZero N] [NeZero M], M.Coprime k →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → S.card=M*k → T.card=M*k →
    S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : M ∣ N),
    let f := ZMod.castHom d (ZMod M)
    S.card ∣ ((S ×ˢ S).filter fun z => f z.1 - f z.2 = 1).card

def H3 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=(p*q*r)^2 → r<p*q →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card=p*q*r → T.card=p*q*r → S.card*T.card=N → nu S 1=1 → nu T 1=1 →
      (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
      (∀ X ∈ [S,T], ∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣X.card →
        ∀ i : ℕ, l∣(X.filter fun x => x.val%l=i).card) →
      (∀ X ∈ [S,T], ∀ (M k : ℕ) [NeZero M], M.Coprime k → X.card=M*k → ∀ d : M∣N,
        let f := ZMod.castHom d (ZMod M)
        X.card ∣ ((X ×ˢ X).filter fun z => f z.1 - f z.2 = 1).card) →
      (∀ X Y : Finset (ZMod N), ((X=S ∧ Y=T) ∨ (X=T ∧ Y=S)) →
        ∀ (l k : ℕ) [NeZero l], l.Prime → 2<l → l.Coprime k → X.card=l*k → ∀ d : l∣N,
        let f := ZMod.castHom d (ZMod l)
        ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧ nu Y (↑(N/l : ℕ)) = l*a ∧
          ∀ u : ZMod l, u≠0 → ((X ×ˢ X).filter fun z => f z.1 - f z.2 = u).card=X.card*(k-a)) →
      (∀ l : ℕ, l.Prime → 2<l → l^2∣N →
        (∀ x : ℕ, x.Prime → x∣N → x≠l → ∃ k a j : ℕ, N=k*x^a ∧ (1+N/l)%k=x^j%k) →
        ∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
          (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
      ((p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
       ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
        2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
      False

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
      (∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro param proj square rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other ?_ phase powers pop
  intro p q r a b c hp hq hr pq qr eq
  obtain ⟨le,ge,e⟩ := cases p q r a b c hp hq hr pq qr eq
  refine ⟨le,ge,?_⟩
  rcases e with cube|⟨size,tize,n,os,ot⟩
  · exact cube
  exfalso
  have same := size.trans tize.symm
  have inv (X) (hx : X ∈ [S,T]) : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y := by
    simp at hx
    rcases hx with rfl|rfl
    · exact us
    · exact ut
  have all (X Y : Finset (ZMod N)) (h : (X=S ∧ Y=T) ∨ (X=T ∧ Y=S))
      (l k : ℕ) [NeZero l] (hl : l.Prime) (gt : 2<l) (co : l.Coprime k)
      (xx : X.card=l*k) (d : l∣N) :
      let f := ZMod.castHom d (ZMod l)
      ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧ nu Y (↑(N/l : ℕ)) = l*a ∧
        ∀ u : ZMod l, u≠0 → ((X ×ˢ X).filter fun z => f z.1 - f z.2 = u).card=X.card*(k-a) := by
    have facts : IsFormallyDual X Y ∧ X.card=Y.card ∧ X ∈ [S,T] ∧ nu X 1=1 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hd,same,by simp,os⟩
      · exact ⟨isFormallyDual_symm hd,same.symm,by simp,ot⟩
    obtain ⟨dual,sz,mem,o⟩ := facts
    have xy := card_mul_card_eq dual
    refine param N l k hl gt co X Y dual xx (sz.symm.trans xx) xy (inv X mem) o d ?_
    intro i
    have dv : l∣X.card := ⟨k,xx⟩
    have d2 : l^2∣N := by rw [← xy,← sz,pow_two];exact Nat.mul_dvd_mul dv dv
    have hpop := pop X mem l hl gt d2 dv i.val
    let f := ZMod.castHom d (ZMod l)
    have e : (X.filter fun x => x.val%l=i.val) = X.filter fun x => f x=i := by
      apply Finset.filter_congr
      intro x _
      have cast : (f x).val=x.val%l := by
        rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
      rw [← cast]
      exact ⟨fun h => ZMod.val_injective l h,fun h => by rw [h]⟩
    rwa [e] at hpop
  have : NeZero r := ⟨hr.ne_zero⟩
  have co : r.Coprime (p*q) :=
    ((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').mul_right
      ((Nat.coprime_primes hr hq).mpr qr.ne')
  have gt := hq.two_le.trans_lt qr
  have rd : r∣N := by rw [← card,size];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨v,vp,vq,dv,_⟩ := all S T (Or.inl ⟨rfl,rfl⟩) r (p*q) hr gt co
    (size.trans (mul_comm _ _)) rd
  have lt : r<p*q := (Nat.le_of_dvd (by omega : 0<p*q-v) dv).trans_lt (by omega)
  refine square N p q r hp hq hr pq qr n lt S T hd ps pt size tize card os ot inv pop ?_ all
    (phase same os ot) (powers same os ot p q r a b c hp hq hr pq qr eq)
  intro X hx M k _ co sz d
  simp at hx
  rcases hx with rfl|rfl
  · exact proj N M k co X T hd sz (same.symm.trans sz) card us d
  · exact proj N M k co X S (isFormallyDual_symm hd) sz (same.trans sz) (by rwa [mul_comm]) ut d

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
