import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# The smallest prime cannot carry the line

The lower bound on the largest prime implies a strict majority of units. Decompose the projected opposite populations to exclude a line at the smallest prime. Apply the directed interval and quadratic reciprocity for further restrictions. Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ N p q r l : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    2<p → 2<q → N=p^(l+2)*q^2*r^2 → 16 < max p r → N<2*N.totient

def H2 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → r<p → r<q →
    (p*q*r)^2∣N → N<2*N.totient →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → T.card^2=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
    (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val) → False

def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p≠q → p%4=3 → q%4=3 →
    p∣q^(p/2)+1 ∨ q∣p^(q/2)+1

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
    (∀ X ∈ [S,T],
      let L := fun (a b : ℕ) => ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
      (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q) ∧ (q<p → L r q)) →
    (∀ d : ℕ, ¬p∣r^d+1) →
    (∀ X ∈ [S,T],
      let L := fun (a b : ℕ) => ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
      ((∃ d : ℕ, r∣p^d+1) → p∣q-1 ∧ L q r) ∧
      ∃ n : ℕ, r-1≤n ∧ (q-1)*n<q*r ∧ (n=r-1 ↔ L r q) ∧
        (2<q → (∃ d : ℕ, p∣q^d+1) → q∣n) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n)) →
    (let L := fun (a b : ℕ) => ∀ x∈S, ∀ y∈S, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
     (¬L r q → ∃ n : ℕ, (q-1)*r<n ∧ n<q*r ∧ p∣n) ∧
     (¬L q r → ∃ n : ℕ, (r-1)*q<n ∧ n<r*q ∧ p∣n)) →
    (∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1) → (p%4=3 → r%4=3 → p∣q-1) →
    (q<p → (∀ d : ℕ, ¬q∣p^d+1) ∧ (∀ d : ℕ, ¬r∣p^d+1) ∧
      (p%4=3 → q%4=3 → q∣r-1)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro majority small recip rest N p q r l _ hp hq hr pq pr qr op oq en le ev cut high
    sc bound S T hd ps pt sz card ds rs inv unit pop phase lines powers dir win sharp
  have den := majority N p q r l hp hq hr pq pr qr op oq en (by omega)
  have div : (p*r*q)^2∣N := by
    refine ⟨p^l,?_⟩
    rw [en,pow_add];ring
  have hs : S ∈ [S,T] := by simp
  have ht : T ∈ [S,T] := by simp
  let L := fun (X : Finset (ZMod N)) (a b : ℕ) =>
    ∀ x∈X, ∀ y∈X, a∣(x-y).val → p∣(x-y).val ∨ b∣(x-y).val
  have no (X : Finset (ZMod N)) (h : X∈[S,T]) (lt : q<p) : ¬L X q r := by
    simp at h
    rcases h with eq|eq
    · subst X
      apply small N p r q hp hr hq pr lt qr div den S T hd (by rw [pow_two,← sz];rwa [← sz] at card)
        (inv T ht)
      intro u
      simpa using (inv T ht u 1).trans (unit T ht)
    · subst X
      apply small N p r q hp hr hq pr lt qr div den T S (isFormallyDual_symm hd)
        (by rw [pow_two,sz];rwa [sz] at card) (inv S hs)
      intro u
      simpa using (inv S hs u 1).trans (unit S hs)
  refine rest N p q r l hp hq hr pq pr qr op oq en le ev cut high den sc bound S T hd ps pt sz
    card ds rs inv unit pop phase ?_ powers dir win sharp ?_ ?_
  · intro X h
    exact ⟨(lines X h).1,(lines X h).2,fun lt => (lines X h).1.resolve_left (no X h lt)⟩
  · intro a b
    have d := (recip p r hp hr pr a b).resolve_left (powers _)
    exact ((dir S hs).1 ⟨_,d⟩).1
  intro qp
  have off := no S hs qp
  have on := (lines S hs).1.resolve_left off
  obtain ⟨n,_,_,eq,qdiv,pdiv⟩ := (dir S hs).2
  have ne := eq.mpr on
  subst n
  have first : ∀ d : ℕ, ¬q∣p^d+1 := by
    intro d test
    have a := dvd_mul_of_dvd_left (pdiv ⟨d,test⟩) q
    obtain ⟨w,lo,hi,dv⟩ := win.2 off
    have diff := Nat.dvd_sub dv a
    have b := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) diff
    have e : r*q=(r-1)*q+q := by rw [← Nat.succ_mul,show (r-1).succ=r by omega]
    omega
  have second : ∀ d : ℕ, ¬r∣p^d+1 := by
    intro d test
    exact off ((dir S hs).1 ⟨d,test⟩).2
  exact ⟨first,second,fun a b => qdiv oq ⟨_,(recip p q hp hq pq a b).resolve_right (first _)⟩⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
