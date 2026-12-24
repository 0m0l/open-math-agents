import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# A prime cube obstruction to missing units

In the three-prime case, the projection of a set without a unit difference
has two axes with constant noncentral counts. Write the opposite size t as
a squarefree number times D². The two character energies show that if D is
coprime to the original size s then each of the two axes alone contributes
at least half the points, and one contributes strictly more. Thus a prime
divides both s and D, and its cube divides N.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p : ℕ) [NeZero N], p.Prime → p ∣ N →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ i : ZMod p,
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    (∀ u u', u≠0 → u'≠0 → A u=A u') →
    S.card = A 0 + (p-1)*A 1 ∧
    T.card*(S.card^2+(p*A 1)^2) = S.card^2*nu T ((N/p:ℕ):ZMod N)+2*T.card*S.card*(p*A 1) ∧
    (∀ D t₀ : ℕ, T.card=t₀*D^2 → Squarefree t₀ → S.card ∣ D*(p*A 1))

def H2 : Prop :=
  ∀ (N p q : ℕ) [NeZero N], p.Prime → q.Prime → p<q → p ∣ N → q ∣ N →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
      S.card=A 0+(p-1)*A 1 → S.card=B 0+(q-1)*B 1 →
      S.card ∣ p*A 1 → S.card ∣ q*B 1 → False

def H3 : Prop :=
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
            ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k))) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
        N=p^(a+1)*q^(b+1)*r^(c+1) →
        (nu S 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l^2 ∣ T.card ∧ l^3 ∣ N) ∧
        (nu T 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ T.card ∧ l^2 ∣ S.card ∧ l^3 ∣ N)) →
      False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro axis arms rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other info
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other (fun U mem => (info U mem).1) ?_
  intro p q r a b c hp hq hr pq qr eq
  have pqD : p^(a+1)*q^(b+1) ∣ N := ⟨r^(c+1),eq⟩
  have prD : p^(a+1)*r^(c+1) ∣ N := ⟨q^(b+1),eq.trans (by ring)⟩
  have qrD : q^(b+1)*r^(c+1) ∣ N := ⟨p^(a+1),eq.trans (by ring)⟩
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) pqD
  have dq : q ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) pqD
  have dr : r ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) prD
  have force (U V : Finset (ZMod N)) (mem : U=S ∨ U=T) (hu : IsPrimitive U)
      (dual : IsFormallyDual U V) (size : U.card*V.card=N) (zero : nu U 1=0) :
      ∃ l : ℕ, l.Prime ∧ l ∣ U.card ∧ l^2 ∣ V.card ∧ l^3 ∣ N := by
    obtain ⟨i,j,k,cov⟩ := (info U mem).1 zero p q r a b c hp hq hr pq qr eq
    have CP (x) (hx : x∈U) : (x.val:ZMod p)=i ∨ (x.val:ZMod q)=j := by
      have := cov x hx
      tauto
    have CQ (x) (hx : x∈U) : (x.val:ZMod p)=i ∨ (x.val:ZMod r)=k := by
      have := cov x hx
      tauto
    have CR (x) (hx : x∈U) : (x.val:ZMod q)=j ∨ (x.val:ZMod r)=k := by
      have := cov x hx
      tauto
    have ab := ((info U mem).2 p q a b hp hq pq.ne pqD i j CP).2.2.2
    have ac := ((info U mem).2 p r a c hp hr (pq.trans qr).ne prD i k CQ).2.2.2
    have bc := ((info U mem).2 q r b c hq hr qr.ne qrD j k CR).2.2.2
    obtain ⟨t,D,dt',sf⟩ := Nat.sq_mul_squarefree V.card
    have dec : V.card=t*D^2 := dt'.symm.trans (mul_comm _ _)
    have bad : ¬ U.card.Coprime D := by
      intro cop
      have strong (l : ℕ) (hl : l.Prime) (dl : l ∣ N) (z : ZMod l) :
          let A := fun u => (U.filter fun x => (x.val:ZMod l)-z=u).card
          (∀ u u', u≠0 → u'≠0 → A u=A u') →
          U.card=A 0+(l-1)*A 1 ∧ U.card ∣ l*A 1 := by
        intro A regular
        obtain ⟨n,_,dv⟩ := axis N l hl dl U V dual z regular
        exact ⟨n,cop.dvd_of_dvd_mul_left (dv D t dec sf)⟩
      have pa := strong p hp dp i
      have qa := strong q hq dq j
      have ra := strong r hr dr k
      rcases ab with P|Q
      · rcases bc with Q|R
        · exact arms N p q hp hq pq dp dq U hu i j CP (pa P).1 (qa Q).1 (pa P).2 (qa Q).2
        · exact arms N p r hp hr (pq.trans qr) dp dr U hu i k CQ (pa P).1 (ra R).1 (pa P).2 (ra R).2
      · rcases ac with P|R
        · exact arms N p q hp hq pq dp dq U hu i j CP (pa P).1 (qa Q).1 (pa P).2 (qa Q).2
        · exact arms N q r hq hr qr dq dr U hu j k CR (qa Q).1 (ra R).1 (qa Q).2 (ra R).2
    obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd (show U.card.gcd D ≠ 1 from bad)
    have a1 := dvd_trans d (Nat.gcd_dvd_left U.card D)
    have a2 : l^2 ∣ V.card := by
      rw [dec]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_trans d (Nat.gcd_dvd_right _ _)) _) _
    refine ⟨l,hl,a1,a2,?_⟩
    rw [show (3:ℕ)=2+1 by rfl,pow_succ',← size]
    exact Nat.mul_dvd_mul a1 a2
  exact ⟨force S T (.inl rfl) ps hd card,
    force T S (.inr rfl) pt (isFormallyDual_symm hd) ((mul_comm _ _).trans card)⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
