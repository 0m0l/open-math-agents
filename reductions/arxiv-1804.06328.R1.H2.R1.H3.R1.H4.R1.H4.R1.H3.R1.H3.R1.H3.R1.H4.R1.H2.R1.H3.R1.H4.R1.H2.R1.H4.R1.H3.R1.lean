import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Three distinct primes without a shared prime cube

If no shared prime occurs to at least the third power in the order,
the quotient of either size by the common gcd divides the corresponding
unit multiplicity. Counting unit differences between distinct residue
classes forces both quotients and both multiplicities to equal one.
This leaves exactly the square of a product of three distinct primes.
Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
open OMA.S_arxiv_1804_06328

private lemma tight {s t x N q r : ℕ} (qs : 3 ≤ q) (rs : 5 ≤ r)
    (sp : 0 < s) (tp : 0 < t) (xp : 0 < x)
    (st : s*t=N) (ds : s ∣ t^2*x)
    (no : ¬∃ l : ℕ, l.Prime ∧ l ∣ s ∧ l ∣ t ∧ l^3 ∣ N)
    (bd : (q-1)*(r-1)*x*t ≤ q*r*s) : x*t=s := by
  let g := s.gcd t
  let a := s/g
  let b := t/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ sp
  have co : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  have sa : g*a=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s t)
  have tb : g*b=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right s t)
  have ag : a.Coprime g := by
    apply Nat.coprime_of_dvd
    intro l hl la lg
    have d : l^2 ∣ s := by rw [← sa,pow_two]; exact Nat.mul_dvd_mul lg la
    have e : l ∣ t := lg.trans ⟨_,tb.symm⟩
    exact no ⟨l,hl,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans d,e,by
      rw [← st,pow_succ];exact Nat.mul_dvd_mul d e⟩
  have dv : a ∣ x := by
    apply (ag.mul_right (co.pow_right 2)).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [sa,← mul_assoc,← mul_assoc,← pow_two,← mul_pow,tb]
    exact ds
  have divides : s ∣ x*t := by
    rw [← sa,← tb,mul_left_comm]
    exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left dv _)
  have near : q*r < (q-1)*(r-1)*2 := by
    have i : q = q-1+1 := by omega
    have j : r = r-1+1 := by omega
    rw [i,j]
    simp only [Nat.add_sub_cancel]
    set u := q-1
    set v := r-1
    have hu : 2 ≤ u := by omega
    have hv : 4 ≤ v := by omega
    nlinarith
  have lt : x*t < s*2 := by
    rw [mul_assoc] at bd
    have z := bd.trans_lt (Nat.mul_lt_mul_of_pos_right near sp)
    rw [mul_assoc _ 2 s,mul_comm 2] at z
    exact Nat.lt_of_mul_lt_mul_left z
  obtain ⟨k,hk⟩ := divides
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hk;exact (Nat.mul_pos xp tp).ne' hk)
  rw [hk] at lt
  have k2 : k < 2 := Nat.lt_of_mul_lt_mul_left lt
  rw [hk, show k=1 by omega,mul_one]

private lemma radical {p q r s a b c N : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (eq : N=p^(a+1)*q^(b+1)*r^(c+1)) (sz : s*s=N)
    (no : ¬∃ l : ℕ, l.Prime ∧ l ∣ s ∧ l ∣ s ∧ l^3 ∣ N) : s=p*q*r := by
  have sf : Squarefree s := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro l hl d
    have dv := (dvd_mul_right l l).trans d
    exact no ⟨l,hl,dv,dv,by rw [← sz,pow_succ,pow_two];exact Nat.mul_dvd_mul d dv⟩
  have d : p*q*r ∣ N := by
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_pow_self _ (by omega))
      (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))
  have sp := (Nat.coprime_primes hp hq).mpr pq.ne
  have sr := ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)
  apply Nat.dvd_antisymm
  · apply (sf.dvd_pow_iff_dvd (show a+b+c+1 ≠ 0 by omega)).mp
    apply (show s ∣ N by rw [← sz];exact dvd_mul_right _ _).trans
    rw [eq,mul_pow,mul_pow]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega))
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
  · have one {l : ℕ} (hl : l.Prime) (dv : l ∣ p*q*r) : l ∣ s := by
      have u := dv.trans d
      rw [← sz,← pow_two] at u
      exact hl.dvd_of_dvd_pow u
    exact sr.mul_dvd_of_dvd_of_dvd (sp.mul_dvd_of_dvd_of_dvd
      (one hp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
      (one hq (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))) (one hr (dvd_mul_left _ _))


def H1 : Prop :=
  ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S T : Finset (ZMod N), S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card

def H2 : Prop :=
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
        (nu S 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l^2 ∣ T.card ∧ l^3 ∣ N) ∧
        (nu T 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ T.card ∧ l^2 ∣ S.card ∧ l^3 ∣ N)) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
        N=p^(a+1)*q^(b+1)*r^(c+1) →
        (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
        (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
        ((∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N) ∨
          (S.card=p*q*r ∧ T.card=p*q*r ∧ N=(p*q*r)^2 ∧ nu S 1=1 ∧ nu T 1=1))) →
      False

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro est rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other _ zero
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other zero ?_
  intro p q r a b c hp hq hr pq qr eq
  have qs : 3 ≤ q := by have := hp.two_le; omega
  have rs : 5 ≤ r := by
    by_contra! h
    have e : r=4 := by omega
    rw [e] at hr
    exact (by decide : ¬ Nat.Prime 4) hr
  have swap := (mul_comm T.card S.card).trans card
  have xx := est N p q r a b c hp hq hr pq qr eq S T card us
  have yy := est N p q r a b c hp hq hr pq qr eq T S swap ut
  refine ⟨xx,yy,?_⟩
  by_cases no : ∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N
  · exact Or.inl no
  right
  have z := zero p q r a b c hp hq hr pq qr eq
  have pow (l : ℕ) : l ∣ l^2 := dvd_pow_self l (by decide)
  have x : 0 < nu S 1 := Nat.pos_of_ne_zero (fun h => by
    obtain ⟨l,hl,d,e,t⟩ := z.1 h
    exact no ⟨l,hl,d,(pow l).trans e,t⟩)
  have y : 0 < nu T 1 := Nat.pos_of_ne_zero (fun h => by
    obtain ⟨l,hl,d,e,t⟩ := z.2 h
    exact no ⟨l,hl,(pow l).trans e,d,t⟩)
  have sp := hd.1.card_pos
  have tp := hd.2.1.card_pos
  have st := tight qs rs sp tp x card (ds 1).1 no xx
  have ts := tight qs rs tp sp y swap (dt 1).1 (by
    rintro ⟨l,hl,d,e,t⟩;exact no ⟨l,hl,e,d,t⟩) yy
  have same : S.card=T.card := le_antisymm
    (Nat.le_of_dvd tp ⟨nu T 1,ts.symm.trans (mul_comm _ _)⟩)
    (Nat.le_of_dvd sp ⟨nu S 1,st.symm.trans (mul_comm _ _)⟩)
  have size := radical hp hq hr pq qr eq (show S.card*S.card=N by rwa [same] at card ⊢)
    (by rwa [same] at no ⊢)
  have eN : N=(p*q*r)^2 := by rw [← card,← same,size,pow_two]
  exact ⟨size,same.symm.trans size,eN,
    Nat.eq_of_mul_eq_mul_right tp (st.trans (same.trans (one_mul _).symm)),
    Nat.eq_of_mul_eq_mul_right sp (ts.trans (same.symm.trans (one_mul _).symm))⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
