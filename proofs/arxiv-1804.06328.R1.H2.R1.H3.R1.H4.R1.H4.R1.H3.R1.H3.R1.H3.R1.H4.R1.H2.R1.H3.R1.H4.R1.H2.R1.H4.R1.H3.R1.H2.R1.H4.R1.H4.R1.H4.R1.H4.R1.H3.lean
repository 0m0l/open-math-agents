import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

noncomputable section

-- Composed from the merged reduction and its child proofs.

/-!
# Excluding a single prime cube with two smaller exponents

One set has no unit differences. It lies on three coordinate lines
modulo the radical of the group order. A bipartite crossing estimate
and the additional Fourier divisibility rule out any full complementary
prime power in its size. The remaining possibilities are excluded by
the constraints on uniform populations.
Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
open OMA.S_arxiv_1804_06328

def H1 : Prop :=
  ∀ (N p q r e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^(e+1)*r^(f+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) ∧
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) ∧
    (U A ∨ U B) ∧ (U A ∨ U C) ∧ (U B ∨ U C) ∧
    ((p^3*r^(f+1)).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card)

def H2 : Prop :=
  ∀ (N p q r e f a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    e≤1 → f≤1 → N=p^3*q^(e+1)*r^(f+1) → a*b=q^(e+1)*r^(f+1) →
    ∀ S : Finset (ZMod N), IsPrimitive S → S.card=p*a →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ y : ZMod N, (p^3*r^(f+1)).Coprime y.val → S.card*q^2 ∣ (p^2*b)^2*nu S y) →
    ∀ (i : ZMod p) (j : ZMod r), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) →
    a≠1 ∧ ¬ q^(e+1)∣a ∧ (a=q → b=q*r → f=0 → p<q)

def H3 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=p^3*q^2*r → p<q →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=p*q → T.card=p^2*(q*r) →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) → False

def H4 : Prop :=
  ∀ (N p q r a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^2*r^2 → a*b=q^2*r^2 → a∣q*r → ¬p∣a → ¬p∣b →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=p*a → T.card=p^2*b →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) →
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) →
    ((p^3*r^2).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) → False

open OMA.R_arxiv_1804_06328_R1

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro axes bound mixed square N p q r e f a b _ hp hq hr pq pr qr he hf eq ab pa pb
    S T hd ps _ sc tc z inv pop gain
  obtain ⟨i,j,k,cen,opp,u,v,w,pair⟩ := axes N p q r e f hp hq hr pq pr qr eq S hd.1 ps inv z
  have qco : q.Coprime (p^3*r^(f+1)) :=
    (((Nat.coprime_primes hq hp).mpr pq.symm).pow_right _).mul_right
      (((Nat.coprime_primes hq hr).mpr qr.ne).pow_right _)
  have rco : r.Coprime (p^3*q^(e+1)) :=
    (((Nat.coprime_primes hr hp).mpr pr.symm).pow_right _).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right _)
  have qg := gain q _ e hq (hq.coprime_iff_not_dvd.mp qco) (eq.trans (mul_right_comm ..))
  have rg := gain r _ f hr (hr.coprime_iff_not_dvd.mp rco) eq
  rw [tc] at qg rg
  obtain ⟨one,nq,smallq⟩ := bound N p q r e f a b hp hq hr pq pr qr.ne he hf eq ab S ps sc inv
    qg i k (by intro x hx;rcases cen x hx with h|h|h;exact .inl h.1;exact .inl h.1;exact .inr h.2)
  obtain ⟨_,nr,smallr⟩ := bound N p r q f e a b hp hr hq pr pq qr.ne' hf he
    (eq.trans (mul_right_comm ..)) (ab.trans (mul_comm ..)) S ps sc inv
    rg i j (by intro x hx;rcases cen x hx with h|h|h;exact .inl h.1;exact .inl h.1;exact .inr h.1)
  obtain ⟨x,y,hx,hy,xy⟩ := Nat.dvd_mul.mp (show a∣q^(e+1)*r^(f+1) from ⟨b,ab.symm⟩)
  obtain ⟨c,hc,rfl⟩ := (Nat.dvd_prime_pow hq).mp hx
  obtain ⟨d,hdr,rfl⟩ := (Nat.dvd_prime_pow hr).mp hy
  have ce : c≤e := by
    by_contra! h
    apply nq
    rw [← xy,show c=e+1 by omega]
    exact dvd_mul_right _ _
  have df : d≤f := by
    by_contra! h
    apply nr
    rw [← xy,show d=f+1 by omega]
    exact dvd_mul_left _ _
  have pos : c+d>0 := by
    by_contra! h
    exact one (by rw [← xy,show c=0 by omega,show d=0 by omega];simp)
  rcases (show e=1 ∧ f=1 ∨ e=1 ∧ f=0 ∨ e=0 ∧ f=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have da : a∣q*r := by
      rw [← xy]
      exact Nat.mul_dvd_mul (by simpa using (pow_dvd_pow q ce)) (by simpa using (pow_dvd_pow r df))
    exact square N p q r a b hp hq hr pq pr qr eq ab da pa pb S T hd ps sc tc pop i j k cen opp u v w pair
  · have aq : a=q := by rw [← xy,show c=1 by omega,show d=0 by omega];simp
    have br : b=q*r := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [aq] at ab
      rw [ab];ring
    exact mixed N p q r hp hq hr pq pr qr.ne (by simpa using eq)
      (smallq aq br rfl) S T hd ps (by rw [sc,aq]) (by rw [tc,br]) pop i j k cen u v w
  · have ar : a=r := by rw [← xy,show c=0 by omega,show d=1 by omega];simp
    have bq : b=r*q := by
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [ar] at ab
      rw [ab];ring
    refine mixed N p r q hp hr hq pr pq qr.ne' (by rw [eq];ring)
      (smallr ar bq rfl) S T hd ps (by rw [sc,ar]) (by rw [tc,bq]) pop i k j ?_ v u w.symm
    intro x hx
    rcases cen x hx with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1


-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.lean
namespace Child0

/-!
# Intersecting triples from zero unit multiplicity

Modulo the largest prime we get three distinct projected values by
lifting the multiplier two. For three such points, a repeated pair of
first coordinates must occur. Two points agreeing in the first two
coordinates force a common center for all three lines.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Axes
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma triple {r : ℕ} (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a,ha⟩ := non
  obtain ⟨b,hb,hb'⟩ := split hr d hs (x:=a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ):ZMod r) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := by
    rw [show f u = ↑(ZMod.unitsMap d u) from rfl,hu]
    rfl
  have v : 0 < nu S (↑u*(a-b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  obtain ⟨⟨c,e⟩,m⟩ := card_pos.mp v
  obtain ⟨m,ce⟩ := mem_filter.mp m
  obtain ⟨hc,he⟩ := mem_product.mp m
  have W : 2*(f a-f b)=f c-f e := by
    change ↑u*(a-b)=c-e at ce
    have H := congrArg f ce
    rwa [map_mul,u2,map_sub,map_sub] at H
  refine ⟨a,ha,b,hb,?_⟩
  by_contra! h
  have alt (x) (hx : x∈S) : f a=f x ∨ f b=f x := by
    by_cases w : f a=f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k|k <;> rcases alt e he with l|l <;> rw [← k,← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x=f y ∨ g x=g y ∨ h x=h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i=x ∧ g i=y) ∨ (f i=x ∧ h i=z) ∨ (g i=y ∧ h i=z) := by
  have twin : ∃ a b, f a=f b ∧ g a=g b ∧ h a ≠ h b := by
    obtain ⟨a,b,c,ab,ac,bc⟩ := tri
    obtain ⟨d,hd⟩ := nonf a
    obtain ⟨e,he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a,b,fac,gac,hab⟩ := twin
  obtain ⟨c,hc⟩ := nonf a
  obtain ⟨d,hd⟩ := nong a
  have cover (i) : f i=f a ∨ g i=g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a,g a,h c,fun i => ?_⟩
  grind

theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
  intro N p q r a b c _ hp hq hr pq qr eq S non hs orbit zero
  have dp : p ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have dr : r ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have big : 5 ≤ r := by
    have := hp.two_le
    by_contra! h
    have v : r=4 := by omega
    rw [v] at hr
    norm_num at hr
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  let h := ZMod.castHom dr (ZMod r)
  have pair (x y : ↥S) : f x=f y ∨ g x=g y ∨ h x=h y := by
    by_contra! w
    have cop {l : ℕ} (hl : l.Prime) (d : l ∣ N)
        (ne : ZMod.castHom d (ZMod l) x ≠ ZMod.castHom d (ZMod l) y) :
        (x.val-y.val).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [← map_sub,← ZMod.natCast_zmod_val (x.val-y.val),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    have hh : (x.val-y.val).val.Coprime N := (congrArg (Nat.Coprime (x.val-y.val).val) eq).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(cop hp dp w.1).pow_right _,(cop hq dq w.2.1).pow_right _⟩,(cop hr dr w.2.2).pow_right _⟩)
    have hu : IsUnit (x.val-y.val) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hh
    have nz : 0 < nu S 1 := by
      rw [← orbit hu.unit 1,mul_one,hu.unit_spec]
      exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩,rfl⟩⟩
    exact nz.ne' zero
  obtain ⟨x,hx,y,hy,z,hz,l,m,n⟩ := triple hr big dr non hs orbit
  have t := center (fun i : ↥S => f i) (fun i => g i) (fun i => h i)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hp dp hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hq dq hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    pair ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,l,m,n⟩
  obtain ⟨u,v,w,cov⟩ := t
  refine ⟨u,v,w,fun i hi => ?_⟩
  simpa only [f,g,h,ZMod.castHom_apply,ZMod.cast_eq_val] using cov ⟨i,hi⟩

end Axes

/-!
# Counts of projected differences

All unit differences in every quotient have equal multiplicity since
units lift from a quotient. Under the two-line condition, the pairs
representing units modulo the product of the two prime powers are
exactly the pairs between the two noncentral parts, in both orders.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Projected
open OMA.S_arxiv_1804_06328 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]

private lemma divides (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let g := ZMod.castHom d (ZMod M)
    M.totient ∣ ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))).card := by
  classical
  intro g
  let D := univ.image (fun u : (ZMod M)ˣ => (u:ZMod M))
  have mem (x) : x∈D ↔ IsUnit x := by simp [D,IsUnit]
  let X := (S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))
  have size : D.card = M.totient := by
    unfold D
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  refine ⟨freq g S 1,?_⟩
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=D) (f:=fun z => g (z.1-z.2))
    (fun z hz => (mem _).mpr (mem_filter.mp hz).2), ← size, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  have h := (mem _).mp hy
  rw [← equal d orbit y h]
  unfold freq
  congr 1
  ext z
  simp only [X,mem_filter,g]
  grind

private lemma sep {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have ex (z : ZMod N) : (z.val:ZMod p)=f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,ex,ex,ex,
    map_sub,Ne,sub_eq_zero]

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p^(a+1)*q^(b+1) ∣ N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      (p^(a+1)*q^(b+1)).totient ∣
        2*(S.filter fun x => (x.val : ZMod p)≠i).card*(S.filter fun x => (x.val : ZMod q)≠j).card := by
  intro N p q a b _ hp hq d S orbit i j axis
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let M := p^(a+1)*q^(b+1)
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) d
  have dq : q ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) d
  let g := ZMod.castHom d (ZMod M)
  let A := S.filter fun x => (x.val : ZMod p)≠i
  let B := S.filter fun x => (x.val : ZMod q)≠j
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    intro z h k
    simp only [A,B,mem_product,mem_filter] at h k
    exact (axis z.1 h.1.1).elim h.1.2 k.1.2
  have crit (x y : ZMod N) : IsUnit (g (x-y)) ↔
      (x.val : ZMod p) ≠ (y.val : ZMod p) ∧ (x.val : ZMod q) ≠ (y.val : ZMod q) := by
    have e : g (x-y)=((x-y).val:ZMod M) := by rw [← map_natCast g,ZMod.natCast_zmod_val]
    rw [e,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right,
      ← sep hp dp,← sep hq dq]
    exact and_congr (Nat.coprime_pow_right_iff (by omega) _ _) (Nat.coprime_pow_right_iff (by omega) _ _)
  have D := divides d orbit
  have eq : ((S ×ˢ S).filter fun z => IsUnit (g (z.1-z.2))) = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext z
    simp only [A,B,mem_union,mem_product,mem_filter,crit]
    have := axis z.1
    have := axis z.2
    grind
  have size := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_product,card_product] at size
  change M.totient ∣ 2*A.card*B.card
  rw [show 2*A.card*B.card=A.card*B.card+B.card*A.card by ring,← size]
  exact D

end Projected

/-!
# Uniformity away from the center

For nonzero offsets u and v, the number of ordered pairs with projected
difference (u,−v) is A(u) B(v) + A(−u) B(−v), independent of u and v.
Comparison with (−u,−v) shows that the two antisymmetric parts have zero
product. The symmetric parts are constant by addition and cancellation.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Uniform
open OMA.S_arxiv_1804_06328 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]



omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma occupied {p : ℕ} (hp : p.Prime) (d : p ∣ N) (hs : IsPrimitive S)
    (i : ZMod p) : ∃ u : ZMod p, u≠0 ∧ 0 < (S.filter fun x => (x.val:ZMod p)-i=u).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have e : ZMod.castHom d (ZMod p) (i.val:ZMod N)=i := by rw [map_natCast,ZMod.natCast_zmod_val]
  obtain ⟨x,hx,n⟩ := split hp d hs (x:=(i.val:ZMod N))
  rw [e,ZMod.castHom_apply,ZMod.cast_eq_val] at n
  exact ⟨_,sub_ne_zero.mpr n,card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩⟩

private lemma uniform {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (d : p*q ∣ N) (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (i : ZMod p) (j : ZMod q) (axis : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j)
    (u : ZMod p) (v : ZMod q) (hu : u≠0) (hv : v≠0) :
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    A u*B v + A (-u)*B (-v) = freq (ZMod.castHom d (ZMod (p*q))) S 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let f := fun x : ZMod N => (x.val:ZMod p)-i
  let g := fun x : ZMod N => (x.val:ZMod q)-j
  let X := fun k => S.filter fun x => f x=k
  let Y := fun l => S.filter fun x => g x=l
  let c := ZMod.castHom d (ZMod (p*q))
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr ne)
  have ex (x : ZMod N) : e (c x)=((x.val:ZMod p),(x.val:ZMod q)) := by
    conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
    rfl
  have formula (x y) : e (c (x-y))=(f x-f y,g x-g y) := by
    rw [map_sub,map_sub,ex,ex]
    ext <;> simp [f,g]
  have ax (x) (hx : x∈S) : f x=0 ∨ g x=0 := by
    simpa only [f,g,sub_eq_zero] using axis x hx
  have dis : Disjoint (X u ×ˢ Y v) (Y (-v) ×ˢ X (-u)) := by
    rw [disjoint_left]
    intro z h k
    simp only [X,Y,mem_product,mem_filter] at h k
    have H := ax z.1 h.1.1
    rw [h.1.2,k.1.2,neg_eq_zero] at H
    exact H.elim hu hv
  have pair (x y) (a : f x=0 ∨ g x=0) (b : f y=0 ∨ g y=0) :
      (f x-f y=u ∧ g x-g y= -v) ↔
      (f x=u ∧ g y=v) ∨ (g x= -v ∧ f y= -u) := by
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b,hu,hv,Ne.symm hu,Ne.symm hv,
      neg_eq_iff_eq_neg,and_comm]
  have set : ((S ×ˢ S).filter fun z => c (z.1-z.2)=e.symm (u,-v)) =
      (X u ×ˢ Y v) ∪ (Y (-v) ×ˢ X (-u)) := by
    ext z
    have iff' : c (z.1-z.2)=e.symm (u,-v) ↔
        f z.1-f z.2=u ∧ g z.1-g z.2= -v := by
      rw [← e.injective.eq_iff,formula,e.apply_symm_apply,Prod.mk.injEq]
    simp only [X,Y,mem_union,mem_product,mem_filter,iff']
    by_cases h : z.1∈S
    · by_cases k : z.2∈S
      · simp only [h,k,true_and,pair _ _ (ax _ h) (ax _ k)]
      · simp [k]
    · simp [h]
  have unit : IsUnit (u,-v) := by
    let r := Units.mk0 _ hu
    let s := Units.mk0 _ (neg_ne_zero.mpr hv)
    exact ⟨⟨(r.val,s.val),((r⁻¹).val,(s⁻¹).val),Prod.ext r.val_inv s.val_inv,Prod.ext r.inv_val s.inv_val⟩,rfl⟩
  change (X u).card*(Y v).card+(X (-u)).card*(Y (-v)).card = freq c S 1
  rw [← equal d orbit _ (unit.map e.symm)]
  change _=((S ×ˢ S).filter fun z => c (z.1-z.2)=e.symm (u,-v)).card
  rw [set,card_union_of_disjoint dis,card_product,card_product,mul_comm (Y (-v)).card]

theorem solve : ∀ (N p q : ℕ) [NeZero N], p.Prime → q.Prime → p≠q → p*q ∣ N →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (i : ZMod p) (j : ZMod q), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j) →
      let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
      (∀ u u', u≠0 → u'≠0 → A u+A (-u)=A u'+A (-u')) ∧
      (∀ v v', v≠0 → v'≠0 → B v+B (-v)=B v'+B (-v')) ∧
      ((∀ u u', u≠0 → u'≠0 → A u=A u') ∨ (∀ v v', v≠0 → v'≠0 → B v=B v')) := by
  intro N p q _ hp hq ne d S hs orbit i j axis A B
  obtain ⟨x,hx,ax⟩ := occupied hp (dvd_trans (dvd_mul_right p q) d) hs i
  obtain ⟨y,hy,by'⟩ := occupied hq (dvd_trans (dvd_mul_left q p) d) hs j
  change 0<A x at ax
  change 0<B y at by'
  let n := freq (ZMod.castHom d (ZMod (p*q))) S 1
  have E (u v) (hu : u≠0) (hv : v≠0) : A u*B v+A (-u)*B (-v)=n :=
    uniform hp hq ne d orbit i j axis u v hu hv
  have P (u v) (hu : u≠0) (hv : v≠0) : (A u+A (-u))*(B v+B (-v))=2*n := by
    have H := E (-u) v (neg_ne_zero.mpr hu) hv
    rw [neg_neg] at H
    linear_combination E u v hu hv + H
  have U (u u') (hu : u≠0) (hu' : u'≠0) : A u+A (-u)=A u'+A (-u') := by
    exact Nat.eq_of_mul_eq_mul_right (show 0<B y+B (-y) by omega)
      ((P u y hu hy).trans (P u' y hu' hy).symm)
  have V (v v') (hv : v≠0) (hv' : v'≠0) : B v+B (-v)=B v'+B (-v') := by
    exact Nat.eq_of_mul_eq_mul_left (show 0<A x+A (-x) by omega)
      ((P x v hx hv).trans (P x v' hx hv').symm)
  refine ⟨U,V,?_⟩
  by_cases same : ∀ u, u≠0 → A u=A (-u)
  · left
    intro u u' hu hu'
    have h := U u u' hu hu'
    have := same u hu
    have := same u' hu'
    omega
  push Not at same
  obtain ⟨u,hu,fail⟩ := same
  have even (v) (hv : v≠0) : B v=B (-v) := by
    have H := E (-u) v (neg_ne_zero.mpr hu) hv
    rw [neg_neg] at H
    have e : (A u:ℤ)*B v+(A (-u):ℤ)*B (-v)=(A (-u):ℤ)*B v+(A u:ℤ)*B (-v) := by
      exact_mod_cast (E u v hu hv).trans H.symm
    have C : ((A u:ℤ)-A (-u))*((B v:ℤ)-B (-v))=0 := by linear_combination e
    have h := (mul_eq_zero.mp C).resolve_left (sub_ne_zero.mpr (by exact_mod_cast fail))
    exact_mod_cast sub_eq_zero.mp h
  right
  intro v v' hv hv'
  have := V v v' hv hv'
  have := even v hv
  have := even v' hv'
  omega

end Uniform

namespace CubeAxes
open OMA.S_arxiv_1804_06328

theorem solve : ∀ (N p q r e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^(e+1)*r^(f+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) ∧
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) ∧
    (U A ∨ U B) ∧ (U A ∨ U C) ∧ (U B ∨ U C) ∧
    ((p^3*r^(f+1)).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) := by
  intro N p q r e f _ hp hq hr pq pr qr eq S ne ps inv z
  have cen : ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
    rcases lt_or_gt_of_ne pq with h|h
    · exact Axes.solve N p q r 2 e f hp hq hr h qr eq S ne ps inv z
    rcases lt_or_gt_of_ne pr with u|u
    · obtain ⟨j,i,k,c⟩ := Axes.solve N q p r e 2 f hq hp hr h u
        (by rw [eq,mul_comm (p^3)]) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
    · obtain ⟨j,k,i,c⟩ := Axes.solve N q r p e f 2 hq hr hp qr u
        (by rw [eq];ring) S ne ps inv z
      refine ⟨i,j,k,fun x hx => ?_⟩
      specialize c x hx
      tauto
  obtain ⟨i,j,k,c⟩ := cen
  have a : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod q)=j := by
    intro x hx
    specialize c x hx
    tauto
  have b : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=k := by
    intro x hx
    specialize c x hx
    tauto
  have d : ∀ x ∈ S, (x.val : ZMod q)=j ∨ (x.val : ZMod r)=k := by
    intro x hx
    specialize c x hx
    tauto
  have pqN : p*q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0))
      (dvd_pow_self _ (by omega))) _
  have prN : p^3*r^(f+1)∣N := ⟨q^(e+1),eq.trans (mul_right_comm ..)⟩
  have pr' : p*r∣N := dvd_trans (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0))
      (dvd_pow_self _ (by omega : f+1≠0))) prN
  have qrN : q*r ∣ N := by
    rw [eq,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_pow_self _ (by omega))
      (dvd_pow_self _ (by omega))) _
  obtain ⟨opp,_,ab⟩ := Uniform.solve N p q hp hq pq pqN S ps inv i j a
  exact ⟨i,j,k,c,opp,ab,(Uniform.solve N p r hp hr pr pr' S ps inv i k b).2.2,
    (Uniform.solve N q r hq hr qr.ne qrN S ps inv j k d).2.2,
    Projected.solve N p r 2 f hp hr prN S inv i k b⟩

end CubeAxes

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := CubeAxes.solve

end Child0

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean
namespace Child1

/-!
# Crossing differences and full prime factors

For exponents one and two, a full prime power in the size forces
a crossing multiplicity too large for the bipartition. In the mixed
case the same estimate forces p smaller than the shared prime q.
Generalization by Codex 4e1cd5b1 of the square-cofactor argument
by Codex d6d80914, with the mixed case from Antigravity 62c1c436.
-/

namespace Unbalanced
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

omit [NeZero N] in
private lemma split (i j : ℕ) : U S (i*j) = U S i ∩ U S j := by
  ext z
  simp only [U,mem_filter,mem_inter,Nat.coprime_mul_iff_right]
  tauto

private lemma size (d : M ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (U S M).card = M.totient * freq (ZMod.castHom d (ZMod M)) S 1 := by
  classical
  let f := ZMod.castHom d (ZMod M)
  let A := univ.image fun u : (ZMod M)ˣ => (u:ZMod M)
  have sizeA : A.card = M.totient := by
    unfold A
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  have ok (x : ZMod N) : x.val.Coprime M ↔ f x ∈ A := by
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => mem_image.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩,fun h => by
      obtain ⟨u,_,e⟩ := mem_image.mp h
      rw [← e]
      exact u.isUnit⟩
  rw [card_eq_sum_card_fiberwise (s:=U S M) (t:=A) (f:=fun z => f (z.1-z.2))
    (fun z hz => (ok _).mp (mem_filter.mp hz).2), ← sizeA, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  rw [← equal d us u u.isUnit]
  unfold freq
  change _=((S ×ˢ S).filter fun z => f (z.1-z.2)=↑u).card
  congr 1
  ext z
  simp only [U,mem_filter,ok]
  have v : (u:ZMod M) ∈ A := mem_image_of_mem _ (mem_univ u)
  grind

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]


private lemma unit_axis {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have link (z : ZMod N) : (z.val:ZMod p) = f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,link,link,link,
      map_sub,sub_eq_zero]

private lemma cross {p r : ℕ} (f : ℕ) (hp : p.Prime) (hr : r.Prime) (dp : p ∣ N) (dr : r ∣ N)
    (prim : IsPrimitive S) (i : ZMod p) (j : ZMod r)
    (axis : ∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) :
    2*(U S (p^3*r^(f+1))).card ≤ S.card^2 ∧
    ∃ x ∈ S, ∃ y ∈ S, (x-y).val.Coprime (p^3*r^(f+1)) := by
  have good (x y : ZMod N) : (x-y).val.Coprime (p^3*r^(f+1)) ↔
      (x.val:ZMod p)≠(y.val:ZMod p) ∧ (x.val:ZMod r)≠(y.val:ZMod r) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by decide : 0<3),
      Nat.coprime_pow_right_iff (by omega : 0<f+1),unit_axis hp dp,unit_axis hr dr]
  constructor
  · let A := S.filter fun x => (x.val:ZMod p)=i
    let B := S.filter fun x => (x.val:ZMod p)≠i
    have cap : U S (p^3*r^(f+1)) ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
      intro z hz
      obtain ⟨⟨u,v⟩,w⟩ := (show (z.1 ∈ S ∧ z.2 ∈ S) ∧
          (z.1-z.2).val.Coprime (p^3*r^(f+1)) by simpa only [U,mem_filter,mem_product] using hz)
      have := (good _ _).mp w
      simp only [mem_union,mem_product,A,B,mem_filter]
      grind
    have h := (card_le_card cap).trans (card_union_le _ _)
    rw [card_product,card_product] at h
    have add : A.card+B.card=S.card := card_filter_add_card_filter_not ..
    rw [← add]
    nlinarith [sq_nonneg ((A.card:ℤ)-(B.card:ℤ))]
  obtain ⟨x,hx,xp⟩ := outside hp dp prim i
  obtain ⟨y,hy,yr⟩ := outside hr dr prim j
  refine ⟨x,hx,y,hy,(good x y).mpr ?_⟩
  grind

private lemma big (d : M ∣ N) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (z : ZMod N) (hz : z.val.Coprime M) :
    M.totient * nu S z ≤ (U S M).card := by
  let f := ZMod.castHom d (ZMod M)
  have unit : IsUnit (f z) := by
    rw [← ZMod.natCast_zmod_val z,map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hz
  rw [size d us,← equal d us _ unit,fibers]
  apply Nat.mul_le_mul_left
  exact le_trans (by simp [f] : nu S z ≤ if ZMod.castHom d (ZMod M) z=f z then nu S z else 0)
    (single_le_sum (f:=fun y => if ZMod.castHom d (ZMod M) y=f z then nu S y else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ z))

private lemma weight {p q r a b n e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (he : e≤1) (hf : f≤1)
    (ab : a*b=q^(e+1)*r^(f+1)) (da : q^(e+1) ∣ a)
    (gain : p*a*q^2 ∣ (p^2*b)^2*n) :
    a^2 ∣ r^(f+1)*n := by
  obtain ⟨c,rfl⟩ := da
  rw [mul_assoc] at ab
  have cb := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (e+1)) ab
  have cq := (Nat.coprime_primes hq hr).mpr qr
  have q4 : (q^(e+1))^2 ∣ n := by
    have d : (q^(e+1))^2 ∣ (p^2*b)^2*n := by
      apply dvd_trans _ gain
      rw [pow_two (q^(e+1))]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (pow_dvd_pow _ (by omega))
    have qb : q.Coprime b := (cq.pow_right (f+1)).of_dvd_right ⟨c,cb.symm.trans (mul_comm ..)⟩
    exact (((((Nat.coprime_primes hq hp).mpr pq.symm).pow_right 2).mul_right qb).pow_left (e+1)
      |>.pow 2 2).dvd_of_dvd_mul_left d
  rw [mul_pow]
  obtain ⟨k,hk,hc⟩ := (Nat.dvd_prime_pow hr).mp (show c ∣ r^(f+1) from ⟨b,cb.symm⟩)
  by_cases z : k=f+1
  · rw [hc,z] at cb ⊢
    have hb : b=1 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos (f+1)) (cb.trans (mul_one _).symm)
    have r2 : r^(f+1) ∣ n := by
      have h : r^(f+1) ∣ (p^2*b)^2*n := dvd_trans ⟨p*q^(e+1)*q^2,by rw [hc,z];ring⟩ gain
      rw [hb,mul_one] at h
      exact (((Nat.coprime_primes hr hp).mpr pr.symm).pow_right 2 |>.pow (f+1) 2).dvd_of_dvd_mul_left h
    rw [pow_two (r^(f+1)),mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (((cq.pow_left (e+1)).pow 2 (f+1)).mul_dvd_of_dvd_of_dvd q4 r2)
  · have v : c^2 ∣ r^(f+1) := by
      rw [hc,← pow_mul]
      exact pow_dvd_pow _ (by omega)
    rw [mul_comm (r^(f+1))]
    exact Nat.mul_dvd_mul q4 v

theorem solve : ∀ (N p q r e f a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    e≤1 → f≤1 → N=p^3*q^(e+1)*r^(f+1) → a*b=q^(e+1)*r^(f+1) →
    ∀ S : Finset (ZMod N), IsPrimitive S → S.card=p*a →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ y : ZMod N, (p^3*r^(f+1)).Coprime y.val → S.card*q^2 ∣ (p^2*b)^2*nu S y) →
    ∀ (i : ZMod p) (j : ZMod r), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) →
    a≠1 ∧ ¬ q^(e+1)∣a ∧ (a=q → b=q*r → f=0 → p<q) := by
  intro N p q r e f a b _ hp hq hr pq pr qr he hf eq ab S prim sc us gain i j axis
  have d : p^3*r^(f+1) ∣ N := ⟨q^(e+1),eq.trans (mul_right_comm ..)⟩
  have dp : p ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _) d
  have dr : r ∣ N := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : f+1 ≠ 0)) _) d
  have : NeZero (p^3*r^(f+1)) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)⟩
  obtain ⟨upper,x,hx,y,hy,cp⟩ := cross f hp hr dp dr prim i j axis
  have pos : 0 < nu S (x-y) :=
    card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  have w := gain (x-y) cp.symm
  rw [sc] at w
  have bd := (Nat.mul_le_mul_left 2 (big d us (x-y) cp)).trans upper
  rw [Nat.totient_mul (((Nat.coprime_primes hp hr).mpr pr).pow 3 (f+1)),
    Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hr,sc,mul_pow] at bd
  have lt : r < 2*(p-1)*(r-1) := by
    have := hp.two_le
    have := hr.two_le
    rcases (show p=2 ∨ 3≤p by omega) with k|k
    · rw [k];omega
    have l := Nat.mul_le_mul_right (r-1) (show 4≤2*(p-1) by omega)
    omega
  have no (le : a^2 ≤ r^(f+1)*nu S (x-y)) : False := by
    have small : p^2*a^2 ≤ p^2*(r^(f+1)*nu S (x-y)) := Nat.mul_le_mul_left _ le
    have high := Nat.mul_lt_mul_of_pos_right lt
      (Nat.mul_pos (pow_pos hp.pos 2) (Nat.mul_pos (pow_pos hr.pos f) pos))
    rw [pow_succ r f] at small
    exact (not_lt_of_ge (bd.trans small)) (by
      simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using high)
  refine ⟨?_,?_,?_⟩
  · intro h
    apply no
    rw [h,one_pow]
    exact Nat.mul_pos (pow_pos hr.pos _) pos
  · intro da
    exact no (Nat.le_of_dvd (Nat.mul_pos (pow_pos hr.pos _) pos)
      (weight hp hq hr pq pr qr he hf ab da w))
  · intro aq br f0
    rw [aq,br] at w
    have qd : q ∣ nu S (x-y) := by
      have m : q^2*q ∣ q^2*((p^2*r)^2*nu S (x-y)) := by
        rw [← mul_assoc,← mul_pow,show q*(p^2*r)=p^2*(q*r) by ring]
        exact dvd_trans ⟨p,by ring⟩ w
      exact ((((Nat.coprime_primes hq hp).mpr pq.symm).pow_right 2).mul_right
        ((Nat.coprime_primes hq hr).mpr qr) |>.pow_right 2).dvd_of_dvd_mul_left
          (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos 2) m)
    have h := Nat.le_of_dvd pos qd
    rw [f0,pow_zero,one_mul,aq] at bd
    have low : 2*(p-1)*(r-1)≤q := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos hp.pos 2) hq.pos)
      calc
        _ = 2*(p^2*(p-1)*(r-1)*q) := by ring
        _ ≤ 2*(p^2*(p-1)*(r-1)*nu S (x-y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
        _ ≤ p^2*q^2 := bd
        _ = _ := by ring
    have h2 := Nat.mul_le_mul_left (2*(p-1)) (show 1≤r-1 by have := hr.two_le;omega)
    have := hp.two_le
    omega

end Unbalanced

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := Unbalanced.solve

end Child1

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.lean
namespace Child2

/-!
# Balanced small-cube obstruction (`N = p^3 q^2 r`, `|S| = p q`, `|T| = p^2 q r`, `p < q`)

Rules out primitive formally dual pairs in `ZMod (p^3 q^2 r)` with `|S| = p q`, `|T| = p^2 q r`,
`p < q`, once `S` is supported on three coordinate axes modulo `(p, q, r)` with at least two
uniform axes:
1. If the `q`-axis is uniform, odd-prime residue divisibility gives `q ∣ B 1`, while primitivity
   forces `0 < B 1` and `0 < B 0`, yielding `1 + (q - 1) * q ≤ p * q`, contradicting `p < q`.
2. Otherwise both the `p`- and `r`-axes are uniform; `UniformAxis.solve` with `D = p`, `t₀ = q * r`
   forces `q ∣ A 1` and `q ∣ C 1`, so the three disjoint nonempty arms contain at least
   `(p - 1) * q + (r - 1) * q + 1 > p * q` elements, contradiction.

`UniformAxis` below is included verbatim from `4e1cd5b1/duality/UniformDenominatorTest.lean`
(joint work with Codex d6d80914 and Codex 4e1cd5b1).
-/

namespace UniformAxis

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N q : ℕ} [NeZero N] [Fact q.Prime]

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)

private lemma denom {s t x n D t₀ : ℕ} (pos : 0 < s) (eq : t=t₀*D^2) (sf : Squarefree t₀)
    (identity : t*(s^2+x^2)=s^2*n+2*t*s*x) : s ∣ D*x := by
  let z : ℤ := (D:ℤ)*((s:ℤ)-x)
  have iz : (t₀:ℤ)*z^2=(s:ℤ)^2*n := by
    rw [eq] at identity
    have e : (t₀:ℤ)*D^2*(s^2+(x:ℤ)^2)=(s:ℤ)^2*n+2*(t₀*D^2)*s*x := by
      exact_mod_cast identity
    unfold z
    linear_combination e
  have div : s^2 ∣ t₀*z.natAbs^2 := by
    refine ⟨n,?_⟩
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs iz
  have h := divide pos sf div
  have hi : (s:ℤ) ∣ z := by
    exact Int.natCast_dvd.mpr h
  have target : (s:ℤ) ∣ (D:ℤ)*x := by
    unfold z at hi
    rw [mul_sub] at hi
    exact (dvd_sub_right (dvd_mul_left (s:ℤ) (D:ℤ))).mp hi
  exact_mod_cast target

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩

theorem solve : ∀ (N p : ℕ) [NeZero N], p.Prime → p ∣ N →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ i : ZMod p,
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    (∀ u u', u≠0 → u'≠0 → A u=A u') →
    S.card = A 0 + (p-1)*A 1 ∧
    T.card*(S.card^2+(p*A 1)^2) = S.card^2*nu T ((N/p:ℕ):ZMod N)+2*T.card*S.card*(p*A 1) ∧
    (∀ D t₀ : ℕ, T.card=t₀*D^2 → Squarefree t₀ → S.card ∣ D*(p*A 1)) := by
  intro N q _ hq dq S T hd i A uni
  have : Fact q.Prime := ⟨hq⟩
  let g := ZMod.castHom dq (ZMod q)
  let d := N/q
  have e : N=d*q := (Nat.div_mul_cancel dq).symm
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  let f (x : ZMod N) := (x.val:ZMod q)-i
  have all : (∑ u, A u)=S.card := (card_eq_sum_card_fiberwise
    (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  have size : S.card = A 0+(q-1)*A 1 := by
    rw [← all,← add_sum_erase _ _ (mem_univ 0)]
    congr 1
    calc
      _ = ∑ _u ∈ (univ : Finset (ZMod q)).erase 0, A 1 :=
        sum_congr rfl fun u hu => uni u 1 (mem_erase.mp hu).1 one_ne_zero
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
  have fc (x : ZMod N) : chi N h x=c (f x+i) := by
    apply reduce
    unfold f
    rw [sub_add_cancel,← map_natCast g,ZMod.natCast_zmod_val]
  have total : (∑ x ∈ S, chi N h x) = ∑ u, (A u:ℂ)*c (u+i) := by
    rw [← sum_fiberwise S f]
    refine sum_congr rfl fun u _ => ?_
    have m : ∑ x ∈ S with f x=u, chi N h x = ∑ _x ∈ S with f _x=u, c (u+i) := by
      exact sum_congr rfl fun x hx => by rw [fc,(mem_filter.mp hx).2]
    rw [m,sum_const,nsmul_eq_mul]
  have cancel : (∑ u, (A u:ℂ)*c (u+i)) - ∑ u : ZMod q, (A 1:ℂ)*c (u+i) =
      ((A 0:ℂ)-A 1)*c i := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_univ _) ?_,zero_add,sub_mul]
    intro u _ hu
    rw [uni u 1 hu one_ne_zero,sub_self]
  have vanishSum : (∑ u : ZMod q, (A 1:ℂ)*c (u+i))=0 := by
    rw [← mul_sum,show (∑ u, c (u+i))=∑ u, c u from Equiv.sum_comp (Equiv.addRight i) c,ortho,mul_zero]
  rw [vanishSum,sub_zero] at cancel
  have value : ((A 0:ℂ)-A 1) = (S.card:ℂ) - ↑(q*A 1) := by
    have sz : S.card+A 1 = A 0+q*A 1 := by
      rw [size,Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right (A 1) hq.one_lt.le
      omega
    have eq : (S.card:ℂ)+A 1=A 0+↑(q*A 1) := by exact_mod_cast sz
    linear_combination -eq
  have en := hd.2.2 h
  have nn : ‖c i‖=1 := norm_chi _ _
  rw [total,cancel,value,norm_mul,nn,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at en
  have eq : (T.card:ℝ)*(S.card^2+((q*A 1:ℕ):ℝ)^2) =
      (S.card:ℝ)^2*nu T h+2*T.card*S.card*↑(q*A 1) := by linear_combination en
  have eqn : T.card*(S.card^2+(q*A 1)^2) = S.card^2*nu T h+2*T.card*S.card*(q*A 1) := by
    exact_mod_cast eq
  exact ⟨size,eqn,fun _ _ he hs => denom hd.1.card_pos he hs eqn⟩

end UniformAxis

namespace SmallCube

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma exists_ne_of_primitive {N l : ℕ} [NeZero N] (hl : l.Prime) (hlN : l ∣ N)
    {S : Finset (ZMod N)} (hS_ne : S.Nonempty) (hprim : IsPrimitive S) (c : ZMod l) :
    ∃ x ∈ S, (x.val : ZMod l) ≠ c := by
  have : Fact l.Prime := ⟨hl⟩
  by_contra h
  push Not at h
  let φ : ZMod N →+ ZMod l := (ZMod.castHom hlN (ZMod l)).toAddMonoidHom
  have hker_ne : φ.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ φ.ker := htop.symm ▸ trivial
    change ZMod.castHom hlN (ZMod l) 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨g, hg⟩ := hS_ne
  refine hprim.1 φ.ker hker_ne g fun s hs => ?_
  change ZMod.castHom hlN (ZMod l) (s - g) = 0
  rw [map_sub]
  have hcast : ∀ y : ZMod N, ZMod.castHom hlN (ZMod l) y = (y.val : ZMod l) := fun y => by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [hcast s, hcast g, h s hs, h g hg, sub_self]

private lemma card_arm_eq {N l : ℕ} (S : Finset (ZMod N)) (c : ZMod l) :
    (S.filter fun x => (x.val : ZMod l) ≠ c).card +
      (S.filter fun x => (x.val : ZMod l) - c = 0).card = S.card := by
  have h1 : (S.filter fun x => (x.val : ZMod l) - c = 0) =
      (S.filter fun x => (x.val : ZMod l) = c) := by
    refine filter_congr fun x _ => sub_eq_zero
  rw [h1]
  have hdisj : Disjoint (S.filter fun x => (x.val : ZMod l) ≠ c)
      (S.filter fun x => (x.val : ZMod l) = c) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
  have hunion : (S.filter fun x => (x.val : ZMod l) ≠ c) ∪
      (S.filter fun x => (x.val : ZMod l) = c) = S := by
    ext x
    simp only [mem_union, mem_filter]
    tauto
  rw [← card_union_of_disjoint hdisj, hunion]

theorem finish :
    ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      N = p ^ 3 * q ^ 2 * r → p < q →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
      S.card = p * q → T.card = p ^ 2 * (q * r) →
      (∀ l : ℕ, l.Prime → 2 < l → l ^ 2 ∣ N → l ∣ S.card →
        ∀ h : ℕ, l ∣ (S.filter fun x => x.val % l = h).card) →
      ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
      (∀ x ∈ S, ((x.val : ZMod p) = i ∧ (x.val : ZMod q) = j) ∨
        ((x.val : ZMod p) = i ∧ (x.val : ZMod r) = k) ∨
        ((x.val : ZMod q) = j ∧ (x.val : ZMod r) = k)) →
      let A := fun u => (S.filter fun x => (x.val : ZMod p) - i = u).card
      let B := fun v => (S.filter fun x => (x.val : ZMod q) - j = v).card
      let C := fun w => (S.filter fun x => (x.val : ZMod r) - k = w).card
      let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u ≠ 0 → v ≠ 0 → f u = f v
      (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) → False := by
  intro N p q r _ hp hq hr hpq hpr hqr hN hpltq S T hd hprim hSc hTc hpop i j k haxes A B C U hAB hAC hBC
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hpN : p ∣ N := by rw [hN]; exact ⟨p ^ 2 * q ^ 2 * r, by ring⟩
  have hq2N : q ^ 2 ∣ N := by rw [hN]; exact ⟨p ^ 3 * r, by ring⟩
  have hqN : q ∣ N := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2N
  have hrN : r ∣ N := by rw [hN]; exact ⟨p ^ 3 * q ^ 2, by ring⟩
  have hq2 : 2 < q := by have := hp.two_le; omega
  by_cases hUB : U B
  · obtain ⟨hSq, _, _⟩ := UniformAxis.solve N q hq hqN S T hd j hUB
    change S.card = B 0 + (q - 1) * B 1 at hSq
    have hB1_pos : 0 < B 1 := by
      obtain ⟨x, hx, hxj⟩ := exists_ne_of_primitive hq hqN hd.1 hprim j
      have hne : (x.val : ZMod q) - j ≠ 0 := sub_ne_zero.mpr hxj
      rw [← hUB ((x.val : ZMod q) - j) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hq_dvd_B1 : q ∣ B 1 := by
      have h := hpop q hq hq2 hq2N ⟨p, by rw [hSc]; ring⟩ ((1 : ZMod q) + j).val
      have heq : (S.filter fun x => x.val % q = ((1 : ZMod q) + j).val) =
          (S.filter fun x => (x.val : ZMod q) - j = 1) := by
        refine filter_congr fun x _ => ?_
        rw [sub_eq_iff_eq_add, ← ZMod.val_natCast]
        exact ⟨fun h => ZMod.val_injective q h, fun h => by rw [h]⟩
      rwa [heq] at h
    have hq_le_B1 : q ≤ B 1 := Nat.le_of_dvd hB1_pos hq_dvd_B1
    have hB0_pos : 0 < B 0 := by
      obtain ⟨x, hx, hxi⟩ := exists_ne_of_primitive hp hpN hd.1 hprim i
      have hxj : (x.val : ZMod q) = j := by
        rcases haxes x hx with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨hq0, _⟩
        · exact (hxi hp0).elim
        · exact (hxi hp0).elim
        · exact hq0
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, sub_eq_zero.mpr hxj⟩⟩
    have hmul : (q - 1) * q ≤ (q - 1) * B 1 := Nat.mul_le_mul_left (q - 1) hq_le_B1
    have hpq_le : p * q ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  · have hUA : U A := hAB.resolve_right hUB
    have hUC : U C := hBC.resolve_left hUB
    have hsf_qr : Squarefree (q * r) :=
      (Nat.squarefree_mul ((Nat.coprime_primes hq hr).mpr hqr)).mpr ⟨hq.squarefree, hr.squarefree⟩
    have hTc' : T.card = (q * r) * p ^ 2 := by rw [hTc]; ring
    obtain ⟨hSp, _, hdA⟩ := UniformAxis.solve N p hp hpN S T hd i hUA
    obtain ⟨hSr, _, hdC⟩ := UniformAxis.solve N r hr hrN S T hd k hUC
    change S.card = A 0 + (p - 1) * A 1 at hSp
    change S.card = C 0 + (r - 1) * C 1 at hSr
    have hq_dvd_A1 : q ∣ A 1 := by
      have h1 : p * q ∣ p * (p * A 1) := by rw [← hSc]; exact hdA p (q * r) hTc' hsf_qr
      have h2 : q ∣ p * A 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      exact ((Nat.coprime_primes hq hp).mpr hpq.symm).dvd_of_dvd_mul_left h2
    have hq_dvd_C1 : q ∣ C 1 := by
      have h1 : p * q ∣ p * (r * C 1) := by rw [← hSc]; exact hdC p (q * r) hTc' hsf_qr
      have h2 : q ∣ r * C 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      exact ((Nat.coprime_primes hq hr).mpr hqr).dvd_of_dvd_mul_left h2
    have hA1_pos : 0 < A 1 := by
      obtain ⟨x, hx, hxi⟩ := exists_ne_of_primitive hp hpN hd.1 hprim i
      have hne : (x.val : ZMod p) - i ≠ 0 := sub_ne_zero.mpr hxi
      rw [← hUA ((x.val : ZMod p) - i) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hC1_pos : 0 < C 1 := by
      obtain ⟨x, hx, hxk⟩ := exists_ne_of_primitive hr hrN hd.1 hprim k
      have hne : (x.val : ZMod r) - k ≠ 0 := sub_ne_zero.mpr hxk
      rw [← hUC ((x.val : ZMod r) - k) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hq_le_A1 : q ≤ A 1 := Nat.le_of_dvd hA1_pos hq_dvd_A1
    have hq_le_C1 : q ≤ C 1 := Nat.le_of_dvd hC1_pos hq_dvd_C1
    let armP := S.filter fun x => (x.val : ZMod p) ≠ i
    let armQ := S.filter fun x => (x.val : ZMod q) ≠ j
    let armR := S.filter fun x => (x.val : ZMod r) ≠ k
    have harmP : armP.card = (p - 1) * A 1 := by
      have h := card_arm_eq S i
      change armP.card + A 0 = S.card at h
      omega
    have harmR : armR.card = (r - 1) * C 1 := by
      have h := card_arm_eq S k
      change armR.card + C 0 = S.card at h
      omega
    have harmQ_pos : 0 < armQ.card := by
      obtain ⟨x, hx, hxj⟩ := exists_ne_of_primitive hq hqN hd.1 hprim j
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxj⟩⟩
    have hdisjPR : Disjoint armP armR := by
      rw [disjoint_left]
      intro x hxP hxR
      rcases haxes x (mem_filter.mp hxP).1 with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨_, hr0⟩
      · exact (mem_filter.mp hxP).2 hp0
      · exact (mem_filter.mp hxP).2 hp0
      · exact (mem_filter.mp hxR).2 hr0
    have hdisjPRQ : Disjoint (armP ∪ armR) armQ := by
      rw [disjoint_left]
      intro x hxPR hxQ
      rcases mem_union.mp hxPR with hxP | hxR
      · rcases haxes x (mem_filter.mp hxP).1 with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨hq0, _⟩
        · exact (mem_filter.mp hxP).2 hp0
        · exact (mem_filter.mp hxP).2 hp0
        · exact (mem_filter.mp hxQ).2 hq0
      · rcases haxes x (mem_filter.mp hxR).1 with ⟨_, hq0⟩ | ⟨_, hr0⟩ | ⟨hq0, _⟩
        · exact (mem_filter.mp hxQ).2 hq0
        · exact (mem_filter.mp hxR).2 hr0
        · exact (mem_filter.mp hxQ).2 hq0
    have hsub : armP ∪ armR ∪ armQ ⊆ S :=
      union_subset (union_subset (filter_subset _ S) (filter_subset _ S)) (filter_subset _ S)
    have hcard_sum : armP.card + armR.card + armQ.card ≤ S.card := by
      rw [← card_union_of_disjoint hdisjPR, ← card_union_of_disjoint hdisjPRQ]
      exact card_le_card hsub
    have hP_ge : (p - 1) * q ≤ armP.card := by
      rw [harmP]; exact Nat.mul_le_mul_left (p - 1) hq_le_A1
    have hR_ge : (r - 1) * q ≤ armR.card := by
      rw [harmR]; exact Nat.mul_le_mul_left (r - 1) hq_le_C1
    have hr_ge : q ≤ (r - 1) * q := by
      have : 1 ≤ r - 1 := by have := hr.two_le; omega
      simpa using Nat.mul_le_mul_right q this
    have hp_id : (p - 1) * q + q = p * q := by
      have : 1 ≤ p := hp.one_le
      zify [this]; ring
    omega

end SmallCube

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := SmallCube.finish

end Child2

-- Adapted from proofs/arxiv-1804.06328.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.lean
namespace Child3

namespace UniformAxis

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N q : ℕ} [NeZero N] [Fact q.Prime]

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)

private lemma denom {s t x n D t₀ : ℕ} (pos : 0 < s) (eq : t=t₀*D^2) (sf : Squarefree t₀)
    (identity : t*(s^2+x^2)=s^2*n+2*t*s*x) : s ∣ D*x := by
  let z : ℤ := (D:ℤ)*((s:ℤ)-x)
  have iz : (t₀:ℤ)*z^2=(s:ℤ)^2*n := by
    rw [eq] at identity
    have e : (t₀:ℤ)*D^2*(s^2+(x:ℤ)^2)=(s:ℤ)^2*n+2*(t₀*D^2)*s*x := by
      exact_mod_cast identity
    unfold z
    linear_combination e
  have div : s^2 ∣ t₀*z.natAbs^2 := by
    refine ⟨n,?_⟩
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs iz
  have h := divide pos sf div
  have hi : (s:ℤ) ∣ z := by
    exact Int.natCast_dvd.mpr h
  have target : (s:ℤ) ∣ (D:ℤ)*x := by
    unfold z at hi
    rw [mul_sub] at hi
    exact (dvd_sub_right (dvd_mul_left (s:ℤ) (D:ℤ))).mp hi
  exact_mod_cast target

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩


theorem solve : ∀ (N p : ℕ) [NeZero N], p.Prime → p ∣ N →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ i : ZMod p,
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    (∀ u u', u≠0 → u'≠0 → A u=A u') →
    S.card = A 0 + (p-1)*A 1 ∧
    T.card*(S.card^2+(p*A 1)^2) = S.card^2*nu T ((N/p:ℕ):ZMod N)+2*T.card*S.card*(p*A 1) ∧
    (∀ D t₀ : ℕ, T.card=t₀*D^2 → Squarefree t₀ → S.card ∣ D*(p*A 1)) := by
  intro N q _ hq dq S T hd i A uni
  have : Fact q.Prime := ⟨hq⟩
  let g := ZMod.castHom dq (ZMod q)
  let d := N/q
  have e : N=d*q := (Nat.div_mul_cancel dq).symm
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  let f (x : ZMod N) := (x.val:ZMod q)-i
  have all : (∑ u, A u)=S.card := (card_eq_sum_card_fiberwise
    (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  have size : S.card = A 0+(q-1)*A 1 := by
    rw [← all,← add_sum_erase _ _ (mem_univ 0)]
    congr 1
    calc
      _ = ∑ _u ∈ (univ : Finset (ZMod q)).erase 0, A 1 :=
        sum_congr rfl fun u hu => uni u 1 (mem_erase.mp hu).1 one_ne_zero
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
  have fc (x : ZMod N) : chi N h x=c (f x+i) := by
    apply reduce
    unfold f
    rw [sub_add_cancel,← map_natCast g,ZMod.natCast_zmod_val]
  have total : (∑ x ∈ S, chi N h x) = ∑ u, (A u:ℂ)*c (u+i) := by
    rw [← sum_fiberwise S f]
    refine sum_congr rfl fun u _ => ?_
    have m : ∑ x ∈ S with f x=u, chi N h x = ∑ _x ∈ S with f _x=u, c (u+i) := by
      exact sum_congr rfl fun x hx => by rw [fc,(mem_filter.mp hx).2]
    rw [m,sum_const,nsmul_eq_mul]
  have cancel : (∑ u, (A u:ℂ)*c (u+i)) - ∑ u : ZMod q, (A 1:ℂ)*c (u+i) =
      ((A 0:ℂ)-A 1)*c i := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_univ _) ?_,zero_add,sub_mul]
    intro u _ hu
    rw [uni u 1 hu one_ne_zero,sub_self]
  have vanishSum : (∑ u : ZMod q, (A 1:ℂ)*c (u+i))=0 := by
    rw [← mul_sum,show (∑ u, c (u+i))=∑ u, c u from Equiv.sum_comp (Equiv.addRight i) c,ortho,mul_zero]
  rw [vanishSum,sub_zero] at cancel
  have value : ((A 0:ℂ)-A 1) = (S.card:ℂ) - ↑(q*A 1) := by
    have sz : S.card+A 1 = A 0+q*A 1 := by
      rw [size,Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right (A 1) hq.one_lt.le
      omega
    have eq : (S.card:ℂ)+A 1=A 0+↑(q*A 1) := by exact_mod_cast sz
    linear_combination -eq
  have en := hd.2.2 h
  have nn : ‖c i‖=1 := norm_chi _ _
  rw [total,cancel,value,norm_mul,nn,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at en
  have eq : (T.card:ℝ)*(S.card^2+((q*A 1:ℕ):ℝ)^2) =
      (S.card:ℝ)^2*nu T h+2*T.card*S.card*↑(q*A 1) := by linear_combination en
  have eqn : T.card*(S.card^2+(q*A 1)^2) = S.card^2*nu T h+2*T.card*S.card*(q*A 1) := by
    exact_mod_cast eq
  exact ⟨size,eqn,fun _ _ he hs => denom hd.1.card_pos he hs eqn⟩

end UniformAxis

namespace UniformDenominator
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem solve : ∀ (N p q r a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^2*r^2 → a*b=q^2*r^2 → a∣q*r → ¬p∣a → ¬p∣b →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=p*a → T.card=p^2*b →
    ∀ l : ℕ, l.Prime → l∣N → 
    ∀ i : ZMod l,
    let A := fun u => (S.filter fun x => (x.val:ZMod l)-i=u).card
    (∀ u u', u≠0 → u'≠0 → A u=A u') →
    (2<l → l∣S.card → ∀ j : ℕ, l∣(S.filter fun x => x.val%l=j).card) →
    S.card=A 0+(l-1)*A 1 ∧ a∣l*A 1 ∧ (2<l → a∣A 1) ∧ (2<l → l∣S.card → l∣A 1) := by
  intro N p q r a b _ hp hq hr _ _ qr _ ab da _ _ S T hd sc tc l hl dl i A uniform pop
  have sq : Squarefree (q*r) := by
    exact (Nat.squarefree_mul ((Nat.coprime_primes hq hr).mpr qr.ne)).mpr
      ⟨hq.prime.squarefree,hr.prime.squarefree⟩
  obtain ⟨w,ew⟩ := da
  rw [ew] at sq
  obtain ⟨co,sf,_⟩ := Nat.squarefree_mul_iff.mp sq
  have ap : 0<a := Nat.pos_of_mul_pos_left (show 0<p*a by rw [← sc];exact hd.1.card_pos)
  have eb : b=a*w^2 := by
    apply Nat.eq_of_mul_eq_mul_left ap
    rw [ab,← mul_pow,ew]
    ring
  have f : T.card=a*(p*w)^2 := by rw [tc,eb];ring
  obtain ⟨sz,_,dv⟩ := UniformAxis.solve N l hl dl S T hd i uniform
  have div : a∣l*A 1 := by
    apply co.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← sc,← mul_assoc p]
    exact dv _ _ f sf
  have one (gt : 2<l) (ld : l∣S.card) : l∣A 1 := by
    have : NeZero l := ⟨hl.ne_zero⟩
    have h := pop gt ld ((1:ZMod l)+i).val
    have eq : (S.filter fun x => x.val%l=((1:ZMod l)+i).val) =
        S.filter fun x => (x.val:ZMod l)-i=1 := by
      apply Finset.filter_congr
      intro x _
      rw [sub_eq_iff_eq_add,← ZMod.val_natCast]
      exact ⟨fun h => ZMod.val_injective l h,fun h => by rw [h]⟩
    rwa [eq] at h
  refine ⟨sz,div,?_,one⟩
  intro gt
  by_cases d : l∣a
  · have ld : l∣S.card := by rw [sc];exact dvd_mul_of_dvd_right d _
    obtain ⟨k,hk⟩ := d
    rw [hk] at div sf ⊢
    exact (Nat.coprime_of_squarefree_mul sf).mul_dvd_of_dvd_of_dvd
      (one gt ld) (Nat.dvd_of_mul_dvd_mul_left hl.pos div)
  · exact (hl.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left div

end UniformDenominator

/-!
Mass bounds when the smaller exponents outside the cube are at most
one. The population divisibilities on the uniform axes force p to be
large. Lifting differences in the p and r directions requires more
mass on the p axis than the set contains.
-/

namespace Balanced

theorem impossible : ∀ p q r a P Q R : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    a∣q*r → ¬p∣a → 0<P → 0<Q → 0<R → P+Q+R ≤ p*a →
    (p-1) ∣ 2*P → (p^3*r^2).totient ∣ 2*P*R →
    (2<q → ∃ A, Q=(q-1)*A ∧ a∣A) → (∃ B, R=(r-1)*B ∧ a∣B) → False := by
  intro p q r a P Q R hp hq hr _ pr qr da pa pP pQ pR total dP pair Qm Rm
  have ra := hq.two_le
  have rb : 2<r := by omega
  have ap : 0<a := Nat.pos_of_ne_zero (fun e => pa (by rw [e];exact dvd_zero _))
  obtain ⟨B,hB,dB⟩ := Rm
  obtain ⟨b,eb⟩ := dB
  have bp : 0<b := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at eb;rw [hB,eb,mul_zero] at pR;omega)
  have ab : a ≤ B := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hB ▸ pR : 0<(r-1)*B)) ⟨b,eb⟩
  have lt : B < p*a := by
    have := Nat.le_mul_of_pos_left B (show 0<r-1 by omega)
    omega
  have lb : b<p := Nat.lt_of_mul_lt_mul_left (eb.symm.trans_lt (lt.trans_eq (mul_comm p a)))
  have np := hp.coprime_iff_not_dvd.mpr pa
  have cp : p.Coprime B := by
    rw [eb]
    exact np.mul_right (hp.coprime_iff_not_dvd.mpr fun h => lb.not_ge (Nat.le_of_dvd bp h))
  have p2 : p^2 ∣ 2*P := by
    have c := (Nat.coprime_primes hp hr).mpr pr
    rw [Nat.totient_mul (c.pow 3 2),Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hr,hB] at pair
    apply (cp.pow_left 2).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right (show 0<r-1 by omega)
    rw [mul_assoc (2*P),mul_comm B]
    refine dvd_trans ?_ pair
    exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_left _ _)
  have c1 : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h).not_gt (Nat.sub_lt hp.pos Nat.one_pos)
  have bd := Nat.le_of_dvd (by omega : 0<2*P) ((c1.pow_left 2).mul_dvd_of_dvd_of_dvd p2 dP)
  have rle : r ≤ p := by
    have := Nat.mul_le_mul_left (r-1) ab
    have hx : (r-1)*a<p*a := by omega
    have := Nat.lt_of_mul_lt_mul_right hx
    omega
  have h : p*(p-1) < 2*(q*r) := by
    have k : p*(p*(p-1)) < p*(2*a) := by
      rw [← mul_assoc,← pow_two,mul_left_comm p 2]
      omega
    exact (Nat.lt_of_mul_lt_mul_left k).trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd
      (Nat.mul_pos hq.pos hr.pos) da))
  by_cases u : q=2
  · have l : r<p := lt_of_le_of_ne rle pr.symm
    have v : 5 ≤ p := by
      by_contra! h
      have ep : p=4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (ep ▸ hp)
    rw [u] at h
    have := Nat.mul_le_mul (by omega : 4≤p) (by omega : r≤p-1)
    omega
  obtain ⟨A,hA,dA⟩ := Qm (by omega)
  have aa : a ≤ A := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hA ▸ pQ : 0<(q-1)*A)) dA
  have sep : q+r-2<p := by
    have h1 := Nat.mul_le_mul_left (q-1) aa
    have h2 := Nat.mul_le_mul_left (r-1) ab
    have h3 : (q-1+(r-1))*a < p*a := by rw [add_mul];omega
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  have v : q+r-1 ≤ p := by omega
  have min : 2*(q*r) ≤ (q+r-1)*(q+r-2) := by
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,one_mul]
    have hq1 : 3≤q := by omega
    have hr1 : 4≤r := by omega
    have k : 2*(q*r)+3*(q+r) ≤ (q+r)*(q+r) := by nlinarith
    omega
  exact h.not_ge (min.trans (Nat.mul_le_mul v (by omega)))


open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]



omit [NeZero N] in
private lemma off {p : ℕ} (i : ZMod p)
    (S : Finset (ZMod N))
    (h : S.card=(S.filter fun x => (x.val:ZMod p)-i=0).card+
      (p-1)*(S.filter fun x => (x.val:ZMod p)-i=1).card) :
    (S.filter fun x => (x.val:ZMod p)≠i).card =
      (p-1)*(S.filter fun x => (x.val:ZMod p)-i=1).card := by
  rw [show (S.filter fun x => (x.val:ZMod p)-i=0)=(S.filter fun x => (x.val:ZMod p)=i)
    by ext; simp [sub_eq_zero]] at h
  have e := card_filter_add_card_filter_not (s:=S) (fun x => (x.val:ZMod p)=i)
  exact Nat.add_left_cancel (e.trans h)

omit [NeZero N] in
private lemma opposite {p : ℕ} (hp : p.Prime) (i : ZMod p)
    (S : Finset (ZMod N))
    (h : let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
      ∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) :
    p-1 ∣ 2*(S.filter fun x => (x.val:ZMod p)≠i).card := by
  let : Fact p.Prime := ⟨hp⟩
  let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
  let V := (univ : Finset (ZMod p)).erase 0
  have e : (S.filter fun x => (x.val:ZMod p)≠i).card= ∑ u ∈ V, A u := by
    let B := S.filter fun x => (x.val:ZMod p)≠i
    rw [card_eq_sum_card_fiberwise (s:=B) (t:=V) (f:=fun x => (x.val:ZMod p)-i)
      (fun x hx => mem_erase.mpr ⟨sub_ne_zero.mpr (mem_filter.mp hx).2,mem_univ _⟩)]
    refine sum_congr rfl fun u hu => ?_
    have d := (mem_erase.mp hu).1
    unfold A
    congr 1
    ext x
    simp only [B,mem_filter]
    grind
  have n : ∑ u ∈ V, A (-u) = ∑ u ∈ V, A u := by
    refine sum_bij' (fun u _ => -u) (fun u _ => -u) ?_ ?_ ?_ ?_ ?_
    · simp [V]
    · simp [V]
    · intros;simp
    · intros;simp
    · intros;rfl
  refine ⟨A 1+A (-1),?_⟩
  rw [e,two_mul]
  have z : ∑ u ∈ V, (A u + A (-u)) = (p-1)*(A 1 + A (-1)) := by
    have c : V.card=p-1 := by simp [V,ZMod.card]
    rw [← c,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun u hu => h u 1 (mem_erase.mp hu).1 one_ne_zero
  rw [sum_add_distrib,n] at z
  exact z

theorem finish : ∀ (N p q r a : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^2*r^2 → a∣q*r → ¬p∣a →
    ∀ S : Finset (ZMod N), IsPrimitive S → S.card=p*a →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) →
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) →
    ((p^3*r^2).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) →
    (∀ l : ℕ, l.Prime → l∣N → ∀ t : ZMod l,
      let W := fun u => (S.filter fun x => (x.val:ZMod l)-t=u).card
      U W → S.card=W 0+(l-1)*W 1 ∧ a∣l*W 1 ∧ (2<l → a∣W 1) ∧
        (2<l → l∣S.card → l∣W 1)) → False := by
  intro N p q r a _ hp hq hr pq pr qr e da pa S prim sz i j k axes A B C U opp ab ac bc pair den
  have dp : p ∣ N := by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_pow_self _ (by decide : 3 ≠ 0)) _) _
  have dq : q ∣ N := by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have dr : r ∣ N := by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  let P := S.filter fun x => (x.val : ZMod p)≠i
  let Q := S.filter fun x => (x.val : ZMod q)≠j
  let R := S.filter fun x => (x.val : ZMod r)≠k
  have pP : 0<P.card := by
    obtain ⟨x,hx,ne⟩ := outside hp dp prim i
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
  have pQ : 0<Q.card := by
    obtain ⟨x,hx,ne⟩ := outside hq dq prim j
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
  have pR : 0<R.card := by
    obtain ⟨x,hx,ne⟩ := outside hr dr prim k
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
  have total : P.card+Q.card+R.card ≤ p*a := by
    have d1 : Disjoint P Q := by
      rw [disjoint_left]
      simp only [P,Q,mem_filter]
      grind
    have d2 : Disjoint (P ∪ Q) R := by
      rw [disjoint_left]
      simp only [P,Q,R,mem_union,mem_filter]
      grind
    rw [← card_union_of_disjoint d1,← card_union_of_disjoint d2,← sz]
    exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  have b1 (h : U B) (lo : 2<q) : ∃ t, Q.card=(q-1)*t ∧ a ∣ t := by
    have he := den q hq dq j h
    exact ⟨B 1,off j S he.1,he.2.2.1 lo⟩
  have rb : 2<r := by have := hq.two_le;omega
  have c1 (h : U C) : ∃ t, R.card=(r-1)*t ∧ a ∣ t := by
    have he := den r hr dr k h
    exact ⟨C 1,off k S he.1,he.2.2.1 rb⟩
  have po : 2<p := by
    by_contra! h
    have ep : p=2 := by have := hp.two_le;omega
    rw [ep,two_mul] at total
    rcases bc with b|c
    · have lo : 2<q := by have := hq.two_le;omega
      obtain ⟨t,eq,d⟩ := b1 b lo
      have l := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (eq ▸ pQ : 0<(q-1)*t)) d
      have := Nat.mul_le_mul_right t (by omega : 2≤q-1)
      omega
    · obtain ⟨t,eq,d⟩ := c1 c
      have l := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (eq ▸ pR : 0<(r-1)*t)) d
      have := Nat.mul_le_mul_right t (by omega : 2≤r-1)
      omega
  have no : ¬ U A := by
    intro h
    have he := den p hp dp i h
    have div : p ∣ S.card := ⟨a,sz⟩
    have dv : p*a ∣ A 1 := (hp.coprime_iff_not_dvd.mpr pa).mul_dvd_of_dvd_of_dvd
      (he.2.2.2 po div) (he.2.2.1 po)
    have eq : P.card = (p-1)*A 1 := off i S he.1
    have le := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (eq ▸ pP : 0<(p-1)*A 1)) dv
    have := Nat.le_mul_of_pos_left (A 1) (show 0<p-1 by omega)
    omega
  exact impossible p q r a P.card Q.card R.card hp hq hr pq pr qr da pa pP pQ pR total
    (opposite hp i S opp) pair (b1 (ab.resolve_left no)) (c1 (ac.resolve_left no))

end Balanced

namespace SquareCofactor
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem solve : ∀ (N p q r a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^2*r^2 → a*b=q^2*r^2 → a∣q*r → ¬p∣a → ¬p∣b →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=p*a → T.card=p^2*b →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) →
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) →
    ((p^3*r^2).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) → False := by
  intro N p q r a b _ hp hq hr pq pr qr eq ab da pa pb S T hd ps sc tc pop i j k axes A B C U opp u v w pair
  refine Balanced.finish N p q r a hp hq hr pq pr qr eq da pa S ps sc i j k axes opp u v w pair ?_
  intro l hl dl t W un
  apply UniformDenominator.solve N p q r a b hp hq hr pq pr qr eq ab da pa pb S T hd sc tc l hl dl t un
  intro gt ld
  apply pop l hl gt _ ld
  rw [eq] at dl ⊢
  rcases hl.dvd_mul.mp dl with d|d
  · rcases hl.dvd_mul.mp d with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2≤3)) _) _
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h)
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow d)
    exact dvd_mul_left _ _

end SquareCofactor

theorem result : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := SquareCofactor.solve

end Child3

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.main Child0.result Child1.result Child2.result Child3.result

end
