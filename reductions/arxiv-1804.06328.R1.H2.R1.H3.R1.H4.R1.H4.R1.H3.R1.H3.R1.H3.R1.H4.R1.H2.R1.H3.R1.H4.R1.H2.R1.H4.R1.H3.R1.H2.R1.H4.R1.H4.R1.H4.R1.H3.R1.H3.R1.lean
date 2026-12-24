import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Exclusion of the square of a product of three distinct primes

Every odd direction forces one of the other directions to have
one-dimensional fibers. Two such restrictions contradict Fourier
inversion on finer quotients. The remaining case consists of two
parity classes, each on one line in the other two coordinates.
Joint work by Codex d6d80914, Codex 4e1cd5b1 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p k : ℕ) [NeZero N], p.Prime → p.Coprime k → N=(p*k)^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∃ x ∈ T, ∃ y ∈ T, k ∣ (x-y).val ∧ ¬ p ∣ (x-y).val

def H2 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=(p*q*r)^2 → ∀ S T : Finset (ZMod N), S.card=p*q*r → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∃ x ∈ S, ∃ y ∈ S, q*r ∣ (x-y).val ∧ ¬ p ∣ (x-y).val) →
    (∀ (M k : ℕ) [NeZero M], M.Coprime k → S.card=M*k → ∀ d : M∣N,
      let f := ZMod.castHom d (ZMod M)
      S.card ∣ ((S ×ˢ S).filter fun z => f z.1 - f z.2 = 1).card) →
    (∀ (l k : ℕ) [NeZero l], l.Prime → 2<l → l.Coprime k → S.card=l*k → ∀ d : l∣N,
      let f := ZMod.castHom d (ZMod l)
      ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧ nu T (↑(N/l : ℕ)) = l*a ∧
        ∀ u : ZMod l, u≠0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card=S.card*(k-a)) →
    (∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) ∨
    (∀ x ∈ S, ∀ y ∈ S, q ∣ (x-y).val → p ∣ (x-y).val ∨ r ∣ (x-y).val)

def H3 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=(p*q*r)^2 → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    T.card=p*q*r → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) →
    (∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) → False

def H4 : Prop :=
  ∀ (N q r : ℕ) [NeZero N], q.Prime → r.Prime → 2<q → q<r →
    N=(2*q*r)^2 → 5≤q →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card=2*q*r → T.card=2*q*r → S.card*T.card=N → nu S 1=1 → nu T 1=1 →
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
      (∀ x∈S, ∀ y∈S, 2∣(x-y).val → q∣(x-y).val ∨ r∣(x-y).val) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro single lines both even N p q r _ hp hq hr pq qr eq _ q5 S T hd ps pt sz tz card os ot inv pop proj par _
  let L (a b c : ℕ) := ∀ x∈S, ∀ y∈S, a∣(x-y).val → b∣(x-y).val ∨ c∣(x-y).val
  have flip {a b c : ℕ} (h : L a b c) : L a c b :=
    fun x hx y hy d => (h x hx y hy d).symm
  have U := inv T (by simp)
  have UT (a : (ZMod N)ˣ) : nu T a=1 := by simpa [ot] using U a 1
  have force (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (ab : a≠b) (ac : a≠c) (bc : b≠c) (gt : 2<a) (e : p*q*r=a*b*c) :
      L c a b ∨ L b a c := by
    have co := ((Nat.coprime_primes ha hb).mpr ab).mul_right ((Nat.coprime_primes ha hc).mpr ac)
    have n : N=(a*b*c)^2 := by rw [eq,e]
    have one := single N a (b*c) ha co (by rwa [← mul_assoc]) T S (isFormallyDual_symm hd) ot U
    exact lines N a b c ha hb hc ab ac bc gt n S T (sz.trans e) os (inv S (by simp)) one
      (proj S (by simp)) (par S T (Or.inl ⟨rfl,rfl⟩))
  have no (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (ab : a≠b) (ac : a≠c) (bc : b≠c) (e : p*q*r=a*b*c) :
      L c a b → L b a c → False :=
    both N a b c ha hb hc ab ac bc (by rw [eq,e]) S T hd (tz.trans e) UT
  have pr := pq.trans qr
  by_cases P : L p q r
  · by_cases two : p=2
    · subst p
      exact even N q r hq hr pq qr eq q5 S T hd ps pt sz tz card os ot inv pop proj par P
    have gt : 2<p := by have := hp.two_le; omega
    rcases force p q r hp hq hr pq.ne pr.ne qr.ne gt rfl with R|Q
    · exact no q p r hq hp hr pq.ne' qr.ne pr.ne (by ring) (flip R) P
    · exact no r p q hr hp hq pr.ne' qr.ne' pq.ne (by ring) (flip Q) (flip P)
  · have R := (force q p r hq hp hr pq.ne' qr.ne pr.ne (by omega) (by ring)).resolve_right P
    have Q := (force r p q hr hp hq pr.ne' qr.ne' pq.ne (by omega) (by ring)).resolve_right
      (fun h => P (flip h))
    exact no p q r hp hq hr pq.ne pr.ne qr.ne rfl (flip R) (flip Q)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
