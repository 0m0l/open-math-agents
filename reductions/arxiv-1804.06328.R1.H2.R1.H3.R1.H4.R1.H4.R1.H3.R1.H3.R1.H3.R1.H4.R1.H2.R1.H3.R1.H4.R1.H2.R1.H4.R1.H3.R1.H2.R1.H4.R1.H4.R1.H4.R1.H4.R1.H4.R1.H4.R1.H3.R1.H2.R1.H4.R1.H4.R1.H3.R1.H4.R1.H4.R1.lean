import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
# All differences coprime to two primes have multiplicity one off the remaining line

For both sets in the odd family, the line at r excludes the line at q. Projection away from the square of q leaves two possibilities. Exclude the zero multiplicity by prime-order coset isolation and extend to every difference coprime to p and r. Joint work by Codex d6d80914 and 4e1cd5b1, adapting the divisor expansion by Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r l : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<q →
    N=p^(l+2)*q^2*r^2 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → q∣S.card →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) → nu S 1=1 →
    (¬∀ x∈S, ∀ y∈S, q∣(x-y).val → p∣(x-y).val ∨ r∣(x-y).val) →
    (q-1)*nu S q + nu S ((q^2:ℕ):ZMod N)=q

def H2 : Prop :=
  ∀ (N q m : ℕ) [NeZero N], q.Prime → 2<q → ¬ q∣m → N=m*q^2 → N<2*N.totient →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → q∣S.card → ¬ q^2∣S.card →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) → nu S 1=1 →
    nu S q=0 → nu S ((q^2:ℕ):ZMod N)=0

def H3 : Prop :=
  ∀ (N q m : ℕ) [NeZero N], q.Prime → 2<q → N=m*q^2 →
    ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) → nu S 1=1 →
    (q-1)*nu S q + nu S ((q^2:ℕ):ZMod N)=q →
    (nu S q=0 → nu S ((q^2:ℕ):ZMod N)=0) →
    ∀ y : ZMod N, y.val.Coprime m → nu S y=1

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
      (L q r ∨ L r q) ∧ ¬(L q r ∧ L r q) ∧ (q<p → L r q) ∧
      (L r q → ∀ y : ZMod N, ¬p∣y.val → ¬r∣y.val → nu X y=1)) →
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

open Finset
set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro count jump full rest N p q r l _ hp hq hr pq pr qr op oq en le ev cut high den
    sc bound S T hd ps pt sz card ds rs inv unit pop phase lines powers dir win sharp mod4 reci
  refine rest N p q r l hp hq hr pq pr qr op oq en le ev cut high den sc bound S T hd ps pt sz
    card ds rs inv unit pop phase ?_ powers dir win sharp mod4 reci
  intro X hx
  obtain ⟨alt,single,orient⟩ := lines X hx
  refine ⟨alt,single,orient,?_⟩
  intro line y py ry
  have two : ∃ Y : Finset (ZMod N), IsFormallyDual X Y ∧ X.card=Y.card ∧ X.card=S.card := by
    have h := hx
    simp at h
    rcases h with e|e
    · exact ⟨T,by rwa [e],by rwa [e],by rw [e]⟩
    · exact ⟨S,by rw [e];exact isFormallyDual_symm hd,by rw [e,sz],by rw [e,sz]⟩
  obtain ⟨Y,dual,same,xs⟩ := two
  let m := p^(l+2)*r^2
  have eq : N=m*q^2 := by rw [en,mul_right_comm]
  have co : m.Coprime q := (((Nat.coprime_primes hp hq).mpr pq).pow_left _).mul_left
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_left 2)
  have cq := hq.coprime_iff_not_dvd.mp co.symm
  have qs : q∣X.card := by rw [xs];exact (dvd_mul_right q r).trans ds
  have nq : ¬q^2∣X.card := by
    intro h
    have n : X.card^2=N := by rw [xs,pow_two];exact (congrArg (S.card*·) sz).trans card
    have d := pow_dvd_pow_of_dvd h 2
    rw [n,eq,pow_two (q^2)] at d
    exact cq ((dvd_pow_self _ (by decide : 2≠0)).trans
      (Nat.dvd_of_mul_dvd_mul_right (pow_pos hq.pos 2) d))
  have a := count N p q r l hp hq hr pq pr qr oq en X Y dual same qs (inv X hx) (unit X hx)
    (fun h => single ⟨h,line⟩)
  have b := jump N q m hq oq cq eq den X Y dual same qs nq (inv X hx) (unit X hx)
  exact full N q m hq oq eq X (inv X hx) (unit X hx) a b y
    (((hp.coprime_iff_not_dvd.mpr py).symm.pow_right _).mul_right
      ((hr.coprime_iff_not_dvd.mpr ry).symm.pow_right _))

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
