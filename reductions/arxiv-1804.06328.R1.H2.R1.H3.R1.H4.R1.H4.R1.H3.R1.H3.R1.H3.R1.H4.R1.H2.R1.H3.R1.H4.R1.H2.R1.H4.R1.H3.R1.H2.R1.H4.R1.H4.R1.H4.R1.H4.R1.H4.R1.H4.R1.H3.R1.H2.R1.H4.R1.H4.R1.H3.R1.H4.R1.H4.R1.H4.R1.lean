import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Simultaneous prime-power restrictions for the balanced odd case

Write the common size as a prime power times two primes. The first step
uses ramification on one axis. The second compares three directed counts
in each orientation. The third uses the two orientations together with
quadratic reciprocity. The last implication remains open.

Joint work by Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

def H1 : Prop :=
  ∀ (N p a m : ℕ) [NeZero N], p.Prime → 2<p → 2≤a → m<a →
    ∀ d : p^a∣N, ∀ T : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu T (↑u*z)=nu T z) → p^m∣T.card →
    p^m∣((T ×ˢ T).filter fun z => ZMod.castHom d (ZMod (p^a)) (z.1-z.2)=1).card

def H2 : Prop :=
  ∀ (N p q r l m : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    2<p → 2<q → 2<r → l=m+m → N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    S.card=p^(m+1)*q*r → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ d : p^(l+2)∣N, p^(m+1)∣((S ×ˢ S).filter fun z =>
      ZMod.castHom d (ZMod (p^(l+2))) (z.1-z.2)=1).card) →
    (∀ d : q^2∣N, q∣((S ×ˢ S).filter fun z =>
      ZMod.castHom d (ZMod (q^2)) (z.1-z.2)=1).card) →
    ∃ n w v : ℕ, r-1 ≤ n ∧
      (n=r-1 ↔ ∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) ∧
      (q-1)*n < w ∧ w < q*r ∧ p^(m+1)∣w ∧
      (p-1)*p^m*n < v ∧ v < p^(m+1)*r ∧ q∣v ∧
      ((∃ d : ℕ, p∣q^d+1) → q∣w ∧ q∣n) ∧
      ((∃ d : ℕ, p∣r^d+1) → r∣w) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n)

def H3 : Prop :=
  ∀ p q r m n w k u : ℕ, p.Prime → q.Prime → r.Prime → p≠q → 2<q → q<r →
    r-1≤n → q-1≤k → (k=q-1 → p<q ∧ n≠r-1) →
    (q-1)*n<w → w<q*r → p^(m+1)∣w → (r-1)*k<u → u<r*q →
    ((∃ d : ℕ, p∣q^d+1) → q∣w ∧ q∣n ∧ q∣u) →
    ((∃ d : ℕ, q∣p^d+1) → p∣n) → (q<p → ∀ d : ℕ, ¬q∣p^d+1) →
    (p%4=3 → q%4=3 → p<q ∧ (n=r-1 → p∣r-1)) ∧
    ((∃ d : ℕ, p∣q^d+1) → k=q-1 ∧ p<q ∧ p^(m+1)<r ∧ 3*q<r ∧
      ((∃ d : ℕ, q∣p^d+1) → p*q<r))

def H4 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p → 2<q →
    N=p^(l+2)*q^2*r^2 → 2≤l → Even l → 5000 < max p r → 5000^4<N → N<2*N.totient →
    (∀ x m a : ℕ, x.Prime → ¬x∣m → 2<x → N=m*x^(a+1) → ∀ d : ℕ, ¬m∣x^d+1) →
    (1≤l → 2*p≤q^2*r^2) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card=T.card → S.card*T.card=N → q*r∣S.card → r^2<S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) →
    (∀ X ∈ [S,T], nu X 1=1) →
    (∀ X ∈ [S,T], ∀ x d : ℕ, x.Prime → 2<x → x^d∣X.card →
      ∀ i : ℕ, x^d∣(X.filter fun y => y.val%x=i).card) →
    (∀ x : ℕ, x.Prime → 2<x → x^2∣N →
      (∀ y : ℕ, y.Prime → y∣N → y≠x → ∃ k a j : ℕ, N=k*y^a ∧ (1+N/x)%k=y^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ z ∈ S, chi N ↑u z)=∑ z ∈ S with z.val % x=c.val % x, chi N ↑u z)) →
    (∀ d : ℕ, ¬p∣r^d+1) →
    (∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1) → (p%4=3 → r%4=3 → p∣q-1) →
    (q<p → (∀ d : ℕ, ¬q∣p^d+1) ∧ (∀ d : ℕ, ¬r∣p^d+1) ∧
      (p%4=3 → q%4=3 → q∣r-1)) → ∀ m : ℕ, l=m+m → S.card=p^(m+1)*q*r →
    (∀ X ∈ [S,T],
      let L := fun (a b : ℕ) => ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
      let C := fun (a b n w v : ℕ) => b-1≤n ∧ (n=b-1 ↔ L b a) ∧
        (a-1)*n<w ∧ w<a*b ∧ p^(m+1)∣w ∧
        (p-1)*p^m*n<v ∧ v<p^(m+1)*b ∧ a∣v ∧
        ((∃ d : ℕ, p∣a^d+1) → a∣w ∧ a∣n) ∧
        ((∃ d : ℕ, p∣b^d+1) → b∣w) ∧ ((∃ d : ℕ, a∣p^d+1) → p∣n)
      (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q) ∧ (q<p → L r q) ∧
      (L r q → ∀ y : ZMod N, ¬p∣y.val → ¬r∣y.val → nu X y=1) ∧
      ((∃ d : ℕ, r∣p^d+1) → p∣q-1 ∧ L q r) ∧
      ∃ n w v k u t : ℕ, C q r n w v ∧ C r q k u t ∧
        (p%4=3 → q%4=3 → p<q ∧ (L r q → p∣r-1)) ∧
        ((∃ d : ℕ, p∣q^d+1) → L q r ∧ p<q ∧ p^(m+1)<r ∧ 3*q<r ∧
          ((∃ d : ℕ, q∣p^d+1) → p*q<r))) → False

open Finset
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro ram pair gaps rest N p q r l _ hp hq hr pq pr qr op oq en le ev cut high den
    sc bound S T hd ps pt sz card ds rs inv unit pop phase lines powers dir _win sharp mod4 reci
  obtain ⟨m,lm⟩ := ev
  have shape : S.card=p^(m+1)*q*r := by
    have e : S.card^2=(p^(m+1)*q*r)^2 := by
      conv_lhs => rw [sq,show S.card*S.card=N by rwa [←sz] at card,en,lm,
        show m+m+2=(m+1)+(m+1) by omega,pow_add]
      ring
    exact Nat.pow_left_injective (by decide : 2≠0) e
  refine rest N p q r l hp hq hr pq pr qr op oq en le ⟨m,lm⟩ cut high den sc bound S T hd ps pt sz
    card ds rs inv unit pop phase powers sharp mod4 reci m lm shape ?_
  intro X hx L C
  have alt : ∃ Y∈[S,T], IsFormallyDual X Y ∧ X.card=Y.card ∧ X.card*Y.card=N ∧ X.card=S.card := by
    have h := hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e
    · exact ⟨T,by simp,by rwa [e],by rwa [e],by rwa [e],by rw [e]⟩
    · exact ⟨S,by simp,by rw [e];exact isFormallyDual_symm hd,by rw [e,sz],
        by rw [e,mul_comm,card],by rw [e,sz]⟩
  obtain ⟨Y,hy,du,same,ca,xs⟩ := alt
  have ax (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (pa : p≠a) (pb : p≠b)
      (ab : a≠b) (oa : 2<a) (ob : 2<b) (e : N=p^(l+2)*a^2*b^2)
      (s : X.card=p^(m+1)*a*b) : ∃ n w v, C a b n w v := by
    refine pair N p a b l m hp ha hb pa pb ab op oa ob lm e X Y du same ca s
      (unit X hx) (inv X hx) (fun u => ?_) (fun d => ?_) (fun d => ?_)
    · simpa only [mul_one] using (inv Y hy u 1).trans (unit Y hy)
    · apply ram N p (l+2) (m+1) hp op (by omega) (by omega) d X (inv X hx)
      rw [s,mul_assoc]
      exact dvd_mul_right _ _
    · have h := ram N a 2 1 ha oa (by decide) (by decide) d X (inv X hx)
        (by rw [pow_one,s];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      rwa [pow_one] at h
  have orr : 2<r := oq.trans qr
  obtain ⟨n,w,v,A⟩ := ax q r hq hr pq pr qr.ne oq orr en (xs.trans shape)
  obtain ⟨k,u,t,B⟩ := ax r q hr hq pr pq qr.ne' orr oq (by rw [en,mul_right_comm])
    (by rw [xs,shape,mul_right_comm])
  obtain ⟨one,two,three,four⟩ := lines X hx
  refine ⟨one,two,three,four,(dir X hx).1,n,w,v,k,u,t,A,B,?_⟩
  obtain ⟨ln,fl,low,up,dw,_,_,_,x,_,rev⟩ := A
  obtain ⟨lk,gl,ku,uq,_,_,_,_,_,y,_⟩ := B
  have orient (z : k=q-1) : p<q ∧ n≠r-1 := by
    have hl := lines X hx
    have w0 : ¬L r q := fun c => hl.2.1 ⟨gl.mp z,c⟩
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun c => w0 (hl.2.2.1 c)) pq,
      fun e => w0 (fl.mp e)⟩
  obtain ⟨z,h⟩ := gaps p q r m n w k u hp hq hr pq oq qr ln lk orient low up dw ku uq
    (fun o => ⟨(x o).1,(x o).2,y o⟩) rev (fun d => (reci d).1)
  exact ⟨fun a b => ⟨(z a b).1,fun c => (z a b).2 (fl.mpr c)⟩,
    fun o => ⟨gl.mp (h o).1,(h o).2⟩⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
