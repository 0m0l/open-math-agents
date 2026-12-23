import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H4 := SquareCofactor.solve
