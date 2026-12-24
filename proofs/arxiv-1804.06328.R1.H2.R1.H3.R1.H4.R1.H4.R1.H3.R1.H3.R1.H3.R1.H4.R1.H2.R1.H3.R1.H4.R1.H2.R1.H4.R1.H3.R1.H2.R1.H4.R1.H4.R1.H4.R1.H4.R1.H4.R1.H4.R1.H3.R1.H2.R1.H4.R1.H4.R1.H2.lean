import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# A strengthened congruence for three odd primes

If one class E carries all primitive character sums of S, subtract
the contribution of the frequencies divisible by the smallest prime
from the Parseval bound. Counting the unit differences outside E
then leaves only the prime triple (3,5,7) as a possible exception.

Joint work of Codex d6d80914 and 4e1cd5b1. Includes the TripleLift
argument with the extra factor q-1 absorbed in the base power and adapts the earlier Thirds and TotientCutoff comparisons.
-/
namespace TripleLift

private lemma firstOrder {r a x : ℕ} (ha : 2≤a) (d : r^(a-1) ∣ x)
    (j : ℕ) : (1+x)^j ≡ 1+x*j [MOD r^a] := by
  have v : r^a ∣ x*x := by
    refine dvd_trans ?_ (Nat.mul_dvd_mul d d)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have E : (x:ZMod (r^a))*(x:ZMod (r^a))=0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr v
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (j:ZMod (r^a)) * E

private lemma reach {r a v M : ℕ} (hr : r.Prime) (ha : 2≤a)
    (eq : padicValNat r (v-1)=a-1) (gt : 1<v) :
    ∃ j : ℕ, v^j ≡ 1+r^(a-1)*M [MOD r^a] := by
  have : Fact r.Prime := ⟨hr⟩
  have d : r^(a-1) ∣ v-1 := eq ▸ pow_padicValNat_dvd (p:=r) (n:=v-1)
  obtain ⟨u,hu⟩ := d
  have nd : ¬r∣u := by
    intro w
    have ne := pow_succ_padicValNat_not_dvd (p:=r) (show v-1≠0 by omega)
    rw [eq,pow_succ,hu] at ne
    exact ne (Nat.mul_dvd_mul_left _ w)
  have : NeZero r := ⟨hr.ne_zero⟩
  have unit := (ZMod.isUnit_iff_coprime u r).mpr (hr.coprime_iff_not_dvd.mpr nd).symm
  let j := ((u:ZMod r)⁻¹*M).val
  have h : u*j ≡ M [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold j
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ unit,one_mul]
  refine ⟨j,?_⟩
  have step := firstOrder (x:=v-1) (r:=r) ha ⟨u,hu⟩ j
  rw [show 1+(v-1)=v by omega,hu,mul_assoc] at step
  apply step.trans
  have lift := (h.mul_left' (r^(a-1))).add_left 1
  rwa [← pow_succ,show a-1+1=a by omega] at lift

private lemma component {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (gt : 2<r) (hc : 2≤c)
    (fail : ¬r^c∣p^((r-1)*(q-1))-1) :
    ∃ j : ℕ, (1+(r^c*q^b*p^a)/r) ≡ p^j [MOD r^c*q^b] := by
  have : Fact r.Prime := ⟨hr⟩
  have cop := (Nat.coprime_primes hr hp).mpr pr.symm
  have big : 1<p^((r-1)*(q-1)) := one_lt_pow₀ hp.one_lt (Nat.mul_ne_zero (by omega) (by have := hq.one_lt;omega))
  have d : r ∣ p^((r-1)*(q-1))-1 := by
    have e := Nat.ModEq.pow_totient cop.symm
    rw [Nat.totient_prime hr] at e
    have h := e.pow (q-1)
    rw [← pow_mul,one_pow] at h
    exact (Nat.modEq_iff_dvd' big.le).mp h.symm
  have low : 1 ≤ padicValNat r (p^((r-1)*(q-1))-1) :=
    (padicValNat_dvd_iff_le (by omega : p^((r-1)*(q-1))-1≠0)).mp (by rwa [pow_one])
  have high : padicValNat r (p^((r-1)*(q-1))-1)<c := by
    by_contra! h
    exact fail ((padicValNat_dvd_iff_le (by omega : p^((r-1)*(q-1))-1≠0)).mpr h)
  let e := c-1-padicValNat r (p^((r-1)*(q-1))-1)
  let t := q^b
  have tp : 0 < t := pow_pos hq.pos _
  have tn : ¬r ∣ t := hr.coprime_iff_not_dvd.mp (((Nat.coprime_primes hr hq).mpr qr.symm).pow_right _)
  have exp := Nat.mul_ne_zero (pow_ne_zero e hr.ne_zero) tp.ne'
  have h := padicValNat.pow_sub_pow (hr.odd_of_ne_two (by omega)) big d
    (hr.coprime_iff_not_dvd.mp (cop.pow_right _)) exp
  rw [one_pow,padicValNat.mul (pow_ne_zero e hr.ne_zero) tp.ne',padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd tn,add_zero,show padicValNat r (p^((r-1)*(q-1))-1)+e=c-1 by unfold e; omega] at h
  obtain ⟨j,hj⟩ := reach (M:=q^b*p^a) hr hc h (one_lt_pow₀ big exp)
  have div : r^c*q^b*p^a/r = r^(c-1)*(q^b*p^a) := by
    apply Nat.div_eq_of_eq_mul_right hr.pos
    rw [← mul_assoc,← pow_succ',show c-1+1=c by omega,mul_assoc]
  refine ⟨((r-1)*(q-1))*(r^e*t)*j,?_⟩
  rw [div]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (((Nat.coprime_primes hr hq).mpr qr.symm).pow_left c |>.pow_right b)).mp
  refine ⟨by rw [pow_mul,pow_mul]; exact hj.symm, ?_⟩
  have ht : p^(t*(q-1)) ≡ 1 [MOD q^b] := by
    have e1 := Nat.ModEq.pow_totient (((Nat.coprime_primes hp hq).mpr pq).pow_right (b+1))
    rw [Nat.totient_prime_pow_succ hq] at e1
    exact e1.of_dvd (pow_dvd_pow _ (by omega : b≤b+1))
  have hh : r^(c-1)*(q^b*p^a) ≡ 0 [MOD q^b] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h1 := hh.add_left 1
  rw [add_zero] at h1
  rw [show ((r-1)*(q-1))*(r^e*t)*j=(t*(q-1))*((r-1)*r^e*j) by ring,pow_mul]
  exact h1.trans (by simpa using (ht.pow ((r-1)*r^e*j)).symm)

theorem solve : ∀ N p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    2<r → 2≤c → N=p^a*q^b*r^c → ¬r^c∣p^((r-1)*(q-1))-1 →
    ¬r^c∣q^((r-1)*(p-1))-1 →
    ∀ x : ℕ, x.Prime → x∣N → x≠r → ∃ k l j : ℕ, N=k*x^l ∧ (1+N/r)%k=x^j%k := by
  intro N p q r a b c hp hq hr pq pr qr gt hc eq fp fq x hx d ne
  rw [eq,hx.dvd_mul,hx.dvd_mul] at d
  rcases d with (u|u)|u
  · have := (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow u)
    subst x
    obtain ⟨j,hj⟩ := component (a:=a) (b:=b) hp hq hr pq pr qr gt hc fp
    have f : N=r^c*q^b*p^a := by rw [eq]; ring
    exact ⟨_,_,j,f,by rw [f];exact hj⟩
  · have := (Nat.prime_dvd_prime_iff_eq hx hq).mp (hx.dvd_of_dvd_pow u)
    subst x
    obtain ⟨j,hj⟩ := component (a:=b) (b:=a) hq hp hr pq.symm qr pr gt hc fq
    have f : N=r^c*p^a*q^b := by rw [eq]; ring
    exact ⟨_,_,j,f,by rw [f];exact hj⟩
  · exact (ne ((Nat.prime_dvd_prime_iff_eq hx hr).mp (hx.dvd_of_dvd_pow u))).elim

end TripleLift

namespace StrongPhase
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T E : Finset (ZMod N)}
private def units (N : ℕ) [NeZero N] :=
  univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))

private lemma total (N : ℕ) [NeZero N] : (units N).card = N.totient := by
  rw [units,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]


private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)



private lemma counted (E : Finset (ZMod N)) (p : ℕ) :
    (N:ℝ)*E.card ≤ ∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) x‖^2 := by
  let L := univ.filter fun x : ZMod N => (p:ZMod N)*x=0
  have h (y x : ZMod N) : chi N (p*y) x = chi N y (p*x) := by
    apply (chi_eq_exp_of_intCast _ _ ((x*(p*y)).val:ℤ) (by simp)).trans
    exact (chi_eq_exp_of_intCast _ _ _ (by simp;ring)).symm
  have r : (∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) x‖^2) =
      (N:ℝ)*↑(∑ z ∈ L, nu E z) := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [norm_sq_sum_chi_eq,h]
    rw [sum_comm]
    simp_rw [← mul_sum,sum_chi_eq]
    unfold L
    rw [sum_filter]
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  rw [r]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have e := single_le_sum (f:=nu E) (fun _ _ => Nat.zero_le _) (show (0:ZMod N)∈L by simp [L])
  rw [nu_zero_eq] at e
  exact_mod_cast e

private lemma multi {p : ℕ} (hp : p.Prime) (d : p∣N) (F : ZMod N → ℝ)
    (hf : ∀ y, 0≤F y) :
    ∑ y : ZMod N, F (p*y) ≤ (p:ℝ) * ∑ y ∈ univ \ units N, F y := by
  obtain ⟨m,hm⟩ := d
  have : NeZero m := ⟨by intro h; exact NeZero.ne N (by rw [hm,h,mul_zero])⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let dm : m ∣ N := ⟨p,hm.trans (mul_comm ..)⟩
  let f := ZMod.castHom dm (ZMod m)
  let g := ZMod.castHom (show p∣N from ⟨m,hm⟩) (ZMod p)
  have ne : Nontrivial (ZMod p) := ⟨0,1,fun e => hp.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  have mem : ∀ y ∈ univ, (p:ZMod N)*y ∈ univ \ units N := by
    intro y _
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro e
    obtain ⟨u,_,hu⟩ := mem_image.mp e
    have nz := (u.isUnit.map g).ne_zero
    rw [hu,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at nz
    contradiction
  rw [← sum_fiberwise_of_maps_to mem,mul_sum]
  refine sum_le_sum fun z _ => ?_
  let B := univ.filter fun y : ZMod N => p*y=z
  have le : B.card ≤ p := by
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have eq := blocks dm p (hm.trans (mul_comm ..)) (f x)
    refine le_trans (card_le_card ?_) eq.le
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : (p:ZMod N)*y=p*x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    rw [← sub_eq_zero,← mul_sub,← ZMod.natCast_zmod_val (y-x),← Nat.cast_mul,
       ZMod.natCast_eq_zero_iff] at e
    conv_lhs at e => rw [hm]
    have t := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left hp.pos e)
    rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub] at t
    exact sub_eq_zero.mp t
  change (∑ y ∈ B, F (p*y)) ≤ _
  rw [sum_congr rfl (show ∀ y∈B, F (p*y)=F z from fun y hy => congrArg F (mem_filter.mp hy).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (hf z)

private lemma energy {p : ℕ} (hp : p.Prime) (d : p∣N)
    (hd : IsFormallyDual S T) (ut : ∀ u : (ZMod N)ˣ, nu T u=1)
    (same : ∀ u : (ZMod N)ˣ, ∑ x ∈ E, chi N u x = ∑ x ∈ S, chi N u x)
    (sz : S.card=T.card) :
    p*N.totient*S.card + N*E.card ≤ p*(N*E.card) := by
  let F (y : ZMod N) := ‖∑ x ∈ E, chi N y x‖^2
  have v : ∑ y ∈ units N, F y = (N.totient:ℝ)*S.card := by
    rw [← total,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    apply mul_left_cancel₀ (by exact_mod_cast hd.2.1.card_pos.ne' : (T.card:ℝ)≠0)
    unfold F
    rw [same,hd.2.2,ut,Nat.cast_one,mul_one,← sz,pow_two]
  have low := (counted E p).trans (multi hp d F (fun y => sq_nonneg _))
  have s := sum_sdiff (f:=F) (subset_univ (units N))
  rw [v] at s
  have all : ∑ y, F y=(N:ℝ)*E.card := sum_norm_sq_chi_eq E
  rw [all] at s
  have b := add_le_add_right low ((p:ℝ)*((N.totient:ℝ)*S.card))
  rw [add_comm] at s
  rw [← mul_add,s] at b
  rw [mul_assoc p]
  exact_mod_cast b
-- The counting and totient comparisons adapt Thirds and TotientCutoff
-- by Codex 4e1cd5b1.
private lemma unitCount {l : ℕ} (hl : l.Prime) (d : l ∣ N)
    (subE : E ⊆ S) (sameE : ∀ x ∈ E, ∀ y ∈ E, ZMod.castHom d (ZMod l) x=ZMod.castHom d (ZMod l) y)
    (us : ∀ u : (ZMod N)ˣ, nu S u=1) :
    N.totient+E.card^2 ≤ S.card^2 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have : Nontrivial (ZMod l) := ⟨0,1,fun e => hl.ne_one (ZMod.one_eq_zero_iff.mp e.symm)⟩
  let f := ZMod.castHom d (ZMod l)
  let A := (S ×ˢ S).filter fun z => z.1-z.2 ∈ units N
  have hu : A.card=N.totient := by
    rw [card_eq_sum_card_fiberwise (s:=A) (t:=units N) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2), ← total,show (units N).card = ∑ _x ∈ units N, (1:ℕ) by simp]
    refine sum_congr rfl fun y hy => ?_
    have eq : (A.filter fun z => z.1-z.2=y) =
        (S ×ˢ S).filter fun z => y=z.1-z.2 := by
      ext z
      simp only [A,mem_filter]
      grind
    rw [eq]
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact us u
  have dis : Disjoint A (E ×ˢ E) := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨u,_,v⟩ := mem_image.mp (mem_filter.mp hz).2
    have w : IsUnit (f (z.1-z.2)) := by rw [← v]; exact u.isUnit.map f
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    rw [map_sub,sameE _ h₁ _ h₂,sub_self] at w
    exact w.ne_zero rfl
  have sub : A ∪ E ×ˢ E ⊆ S ×ˢ S :=
    union_subset (filter_subset _ _) (product_subset_product subE subE)
  have hc := card_le_card sub
  rwa [card_union_of_disjoint dis,hu,card_product,card_product,← pow_two,← pow_two] at hc

private lemma one {p u : ℕ} (d : u≤p) (up : 1≤u) :
    (u-1)*p ≤ u*(p-1) := by
  have a : u-1+1=u := by omega
  have b : p-1+1=p := by omega
  nlinarith only [d,congrArg (fun z => z*p) a,congrArg (fun z => u*z) b]

private lemma canonical {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^(a+1)).totient*p = p^(a+1)*(p-1) := by
  rw [Nat.totient_prime_pow hp (Nat.zero_lt_succ a),Nat.succ_sub_one,pow_succ]
  ring

private lemma cutoff (N p q r a b c m s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : 2<p) (pq : p<q) (qr : q<r)
    (eq : N=p^(a+1)*q^(b+1)*r^(c+1))
    (size : s*s=N) (energy : p*N.totient*s+N*m ≤ p*(N*m))
    (unit : N.totient+m^2 ≤ s^2) : p=3 ∧ q=5 ∧ r=7 := by
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have np : 0<N := by rw [eq];positivity
  have cp := ((Nat.coprime_primes hp hq).mpr pq.ne).pow_left (a+1) |>.pow_right (b+1)
  have cq := ((Nat.coprime_primes hp hr).mpr (pq.trans qr).ne).pow_left (a+1) |>.pow_right (c+1)
  have cr := ((Nat.coprime_primes hq hr).mpr qr.ne).pow_left (b+1) |>.pow_right (c+1)
  have prop : N.totient*(p*q*r)=N*((p-1)*(q-1)*(r-1)) := by
    rw [eq,Nat.totient_mul (cq.mul_left cr),Nat.totient_mul cp]
    calc
      _ = ((p^(a+1)).totient*p)*((q^(b+1)).totient*q)*((r^(c+1)).totient*r) := by ring
      _ = _ := by rw [canonical hp,canonical hq,canonical hr];ring
  have lower (x y z : ℕ) (u : x≤p) (v : y≤q) (w : z≤r) (ux : 1≤x) (vy : 1≤y) (wz : 1≤z) :
      ((x-1)*(y-1)*(z-1))*N ≤ x*y*z*N.totient := by
    have mul := Nat.mul_le_mul (Nat.mul_le_mul (one u ux) (one v vy)) (one w wz)
    apply Nat.le_of_mul_le_mul_right _ (show 0<p*q*r by positivity)
    calc
      _ = N*((x-1)*p*((y-1)*q)*((z-1)*r)) := by ring
      _ ≤ N*(x*(p-1)*(y*(q-1))*(z*(r-1))) := Nat.mul_le_mul_left N mul
      _ = x*y*z*(N*((p-1)*(q-1)*(r-1))) := by ring
      _ = _ := by rw [← prop];ring
  have q5 : 5≤q := by
    by_contra! h
    have : q=4 := by omega
    rw [this] at hq; norm_num at hq
  have r11 : r<11 := by
    by_contra! h
    have u := lower 3 5 11 op q5 h (by decide) (by decide) (by decide)
    have v := lower p 5 11 le_rfl q5 h hp.one_le (by decide) (by decide)
    norm_num at u v
    have bound : 40*s≤55*m := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) np)
      nlinarith only [Nat.mul_le_mul_right s v,Nat.mul_le_mul_left 55 energy,
        congrArg (fun z : ℕ => z*N*m) (Nat.sub_add_cancel hp.one_le)]
    nlinarith only [Nat.pow_le_pow_left bound 2,unit,u,np,size]
  have r6 : 6≤r := by omega
  have e7 : r=7 := by interval_cases r <;> first | rfl | norm_num at hr
  have q6 : q≤6 := by omega
  have e5 : q=5 := by interval_cases q <;> first | rfl | norm_num at hq
  have p4 : p≤4 := by omega
  have e3 : p=3 := by interval_cases p <;> first | rfl | norm_num at hp
  exact ⟨e3,e5,e7⟩
theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → 2<p → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S u=1) → (∀ u : (ZMod N)ˣ, nu T u=1) →
    (∀ x : ℕ, x.Prime → 2<x → x^2∣N →
      (∀ y : ℕ, y.Prime → y∣N → y≠x → ∃ k a j : ℕ, N=k*y^a ∧ (1+N/x)%k=y^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ z ∈ S, chi N ↑u z)=∑ z ∈ S with z.val % x=c.val % x, chi N ↑u z)) →
    (p=3 ∧ q=5 ∧ r=7) ∨
    ∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1 := by
  intro N p q r a b c _ hp hq hr op pq qr eq S T hd same sz us ut phase
  by_cases e : p=3 ∧ q=5 ∧ r=7
  · exact Or.inl e
  right
  intro x y z i j k hx hy hz xy xz yz gt hk form
  by_contra! h
  obtain ⟨fx,fy⟩ := h
  have act := TripleLift.solve N x y z i j k hx hy hz xy xz yz gt hk form fx fy
  have dz : z^2∣N := by rw [form];exact dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _
  obtain ⟨v,focus⟩ := phase z hz gt dz act
  have d := (dvd_pow_self z (by decide : 2≠0)).trans dz
  let _ : NeZero z := ⟨hz.ne_zero⟩
  let f := ZMod.castHom d (ZMod z)
  let E := S.filter fun x => f x=f v
  have red : E=S.filter fun x => x.val % z=v.val % z := by
    unfold E
    apply filter_congr
    intro x _
    have cast (w : ZMod N) : (f w).val = w.val%z := by
      rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
    rw [← cast,← cast]
    exact ⟨fun h => by rw [h], fun h => ZMod.val_injective z h⟩
  have dp : p∣N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have en := energy (E:=E) hp dp hd ut (fun u => by rw [red];exact (focus u).symm) same
  have cnt := unitCount hz d (show E ⊆ S from filter_subset _ _)
    (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) us
  exact e (cutoff N p q r a b c E.card S.card hp hq hr op pq qr eq (by rwa [← same] at sz) en cnt)
end StrongPhase

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := StrongPhase.solve
