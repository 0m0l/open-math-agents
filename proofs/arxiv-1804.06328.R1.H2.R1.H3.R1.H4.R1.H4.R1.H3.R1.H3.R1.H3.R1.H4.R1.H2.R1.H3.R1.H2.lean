import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# A cross-ratio of cyclotomic integers

Let A be the character sum at a primitive Nth root, with N=P Q.
Take commuting automorphisms σ and τ acting only on the P and Q
components respectively. The ratio A στ(A) / (σ(A) τ(A)) is integral.
Indeed A divides N² and at each prime above N one of the automorphisms
fixes the prime, so valuations cancel. All conjugates of the ratio have
modulus one by formal duality. Hence it is a root of unity.

Raise the ratio to 2P. The resulting Qth root is fixed by σ. Multiplying
along the orbit of σ telescopes to 1, so coprimality of Q and φ(P) kills
this root. Interchange P and Q to conclude that the ratio squares to 1.
Specializing at a primitive root in characteristic two removes the sign.

Joint work with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Cross
open Polynomial NumberField IsCyclotomicExtension
open scoped NumberField
variable {R : Type} [CommRing R] [IsDomain R]
variable {N : ℕ} [NeZero N] {z : R}

omit [IsDomain R] in
private lemma transport {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) {F : Type} [CommRing F] [IsDomain F] [NeZero (N:F)] {w : F} (hw : IsPrimitiveRoot w N) :
    ∃ σ : R →+* F, σ z=w := by
  let f := (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom
  let g := (aeval w : ℤ[X] →ₐ[ℤ] F).toRingHom
  have sur : Function.Surjective f := by
    rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
    exact gen
  have le : RingHom.ker f ≤ RingHom.ker g := by
    intro P h
    change aeval z P = 0 at h
    change aeval w P = 0
    have pos := NeZero.pos N
    have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
      clear h
      induction P using Polynomial.induction_on' with
      | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
      | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
          eq_intCast,map_intCast]
    have h' : aeval (ι z) P=0 := by rw [← e,h,map_zero]
    have rz := hz.map_of_injective inj
    apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (rz.isIntegral pos) h')
    rw [← cyclotomic_eq_minpoly rz pos,aeval_def,← eval_map,map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr hw
  let G : {g : ℤ[X] →+* F // RingHom.ker f ≤ RingHom.ker g} := ⟨g,le⟩
  refine ⟨RingHom.liftOfSurjective f sur G,?_⟩
  have h := DFunLike.congr_fun (RingHom.liftOfSurjective_comp f sur G) X
  change RingHom.liftOfSurjective f sur G (aeval z (X : ℤ[X]))=aeval w X at h
  rwa [aeval_X,aeval_X] at h

omit [IsDomain R] in
private lemma in_prime {P : Ideal R} [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (m : (p:R) ∈ P) (k n : ℕ) (hz : z^(k*p^n)=1) :
    (Ideal.Quotient.mk P z)^k=1 := by
  let f := Ideal.Quotient.mk P
  have c : (p : R ⧸ P) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr c
  have : Fact p.Prime := ⟨hp⟩
  apply sub_eq_zero.mp
  by_contra neq
  apply pow_ne_zero (p^n) neq
  rw [sub_pow_char_pow,← pow_mul,← map_pow,hz,map_one,one_pow,sub_self]

omit [IsDomain R] in
private lemma modpow {x : R} {n a b : ℕ} (h : x^n=1) (eq : a%n=b%n) :
    x^a=x^b := by
  have f (m : ℕ) : x^(m%n)=x^m := by
    calc
      _ = x^(m%n) * (x^n)^(m/n) := by rw [h,one_pow,mul_one]
      _ = x^m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [← f a,← f b,eq]


omit [IsDomain R] in
private lemma same {B : Type} [CommRing B] (gen : Algebra.adjoin ℤ {z}=⊤)
    (σ τ : R →+* B) (e : σ z=τ z) : σ=τ := by
  apply RingHom.ext
  intro x
  have mx : x ∈ Algebra.adjoin ℤ {z} := by rw [gen]; trivial
  induction mx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x=z := Set.mem_singleton_iff.mp hx
    exact e
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]

private lemma fix (hz : IsPrimitiveRoot z N) (gen : Algebra.adjoin ℤ {z}=⊤)
    {k p a u : ℕ} (eq : N=k*p^a) (hp : p.Prime) (cu : u.Coprime N)
    (eu : u%k=1%k) (σ : R →+* R) (act : σ z=z^u)
    (P : Ideal R) [P.IsPrime] (m : (p:R) ∈ P) : Ideal.map σ P=P := by
  have sur : Function.Surjective σ := by
    obtain ⟨i,_,hi⟩ := (hz.pow_of_coprime _ cu).eq_pow_of_pow_eq_one hz.pow_eq_one
    intro x
    have mx : x ∈ Algebra.adjoin ℤ {z} := by rw [gen]; trivial
    induction mx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x=z := Set.mem_singleton_iff.mp hx
      exact ⟨x^i,by rw [map_pow,act,hi]⟩
    | algebraMap r => exact ⟨r,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add _ _ _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x*y,map_mul _ _ _⟩
  let f := Ideal.Quotient.mk P
  have E : f.comp σ=f := by
    apply same gen
    have h := in_prime (z:=z) hp m k a (by rw [← eq,hz.pow_eq_one])
    rw [RingHom.comp_apply,act,map_pow]
    exact (modpow h eu).trans (pow_one _)
  have e : Ideal.comap σ P=P := by
    ext x
    rw [Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.Quotient.eq_zero_iff_mem]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun E x))
  exact (congrArg (Ideal.map σ) e.symm).trans (Ideal.map_comap_of_surjective σ sur P)

omit [IsDomain R] in
private lemma divide [IsDedekindDomain R] (σ τ : R →+* R)
    (comm : σ.comp τ=τ.comp σ) (A : R)
    (h : ∀ P : Ideal R, P.IsPrime → A ∈ P → Ideal.map σ P=P ∨ Ideal.map τ P=P) :
    σ A*τ A ∣ A*σ (τ A) := by
  have go (I : Ideal R) : A ∈ I →
      I*Ideal.map σ (Ideal.map τ I)=Ideal.map σ I*Ideal.map τ I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ I hi => rw [Ideal.isUnit_iff.mp hi,Ideal.map_top,Ideal.map_top]; exact fun _ => rfl
    | h₃ I P _ hp ih =>
      intro e
      have hP : P*I ≤ P := Ideal.mul_le_left
      have hI : P*I ≤ I := Ideal.mul_le_right
      have pe : P*Ideal.map σ (Ideal.map τ P)=Ideal.map σ P*Ideal.map τ P := by
        rcases h P (Ideal.isPrime_of_prime hp) (hP e) with l|r
        · rw [Ideal.map_map,comm,← Ideal.map_map,l]
        · rw [r,mul_comm]
      rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_mul,mul_mul_mul_comm,pe,ih (hI e),
        mul_mul_mul_comm]
  have hA := (go (Ideal.span {A}) (Ideal.subset_span (Set.mem_singleton A))).le
  simp only [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at hA
  exact hA


omit [IsDomain R] in
private lemma ratio [IsDedekindDomain R] {p q a b u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (eq : N=p^a*q^b)
    (hz : IsPrimitiveRoot z N) (gen : Algebra.adjoin ℤ {z}=⊤)
    (cu : u.Coprime N) (cv : v.Coprime N) (eu : u%q^b=1%q^b) (ev : v%p^a=1%p^a)
    (σ τ : R →+* R) (su : σ z=z^u) (tv : τ z=z^v)
    (comm : σ.comp τ=τ.comp σ) (A : R) (av : A ∣ (N:R)^2) :
    σ A*τ A ∣ A*σ (τ A) := by
  apply divide σ τ comm
  intro P pp m
  have n : (N:R) ∈ P := pp.mem_of_pow_mem 2 (by obtain ⟨k,e⟩ := av; rw [e]; exact P.mul_mem_right k m)
  have f : (p:R)^a * (q:R)^b ∈ P := by simpa only [eq,Nat.cast_mul,Nat.cast_pow] using n
  rcases pp.mem_or_mem f with x|x
  · exact Or.inl (fix hz gen (eq.trans (mul_comm _ _)) hp cu eu σ su P (pp.mem_of_pow_mem a x))
  · exact Or.inr (fix hz gen eq hq cv ev τ tv P (pp.mem_of_pow_mem b x))


private def step (σ : R →+* R) : ℕ → R →+* R
  | 0 => RingHom.id R
  | k+1 => σ.comp (step σ k)

private lemma telescope (σ : R →+* R) (X Y c : R) (nz : X≠0) (ny : Y≠0)
    (ns : σ X≠0) (e : X * σ Y = σ X * Y * c) (fixc : σ c=c)
    {k : ℕ} (cyc : step σ k=RingHom.id R) : c^k=1 := by
  have E (m : ℕ) : X * step σ m Y=step σ m X*Y*c^m := by
    induction m with
    | zero => simp [step]
    | succ m ih =>
      have t := congrArg σ ih
      rw [map_mul,map_mul,map_mul,map_pow,fixc] at t
      apply mul_left_cancel₀ ns
      simp only [step,RingHom.comp_apply]
      calc
        _ = X * (σ X * σ (step σ m Y)) := by ring
        _ = (X * σ Y) * σ (step σ m X) * c^m := by rw [t]; ring
        _ = _ := by rw [e,pow_succ]; ring
  have h := E k
  rw [cyc,RingHom.id_apply,RingHom.id_apply] at h
  exact mul_left_cancel₀ (mul_ne_zero nz ny) (h.symm.trans (mul_one _).symm)

private lemma kill {P Q u : ℕ} (eq : N=P*Q) (cp : P.Coprime Q)
    (co : Q.Coprime P.totient) (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) (cu : u.Coprime N) (eu : u%Q=1%Q)
    (σ : R →+* R) (act : σ z=z^u) (X Y t : R) (nz : X≠0) (ny : Y≠0)
    (ns : σ X≠0) (e : X*σ Y=σ X*Y*t) (rt : t^(2*N)=1) : (t^2)^P=1 := by
  let c := (t^2)^P
  have cq : c^Q=1 := by unfold c; rw [← pow_mul,← eq,← pow_mul,rt]
  have fc : σ c=c := by
    obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one
      (show c^N=1 by rw [eq,mul_comm,pow_mul,cq,one_pow])
    rw [← hi,map_pow,act,← pow_mul,mul_comm,pow_mul,hi]
    exact (modpow cq eu).trans (pow_one _)
  have cyc : step σ P.totient = RingHom.id R := by
    have H (k : ℕ) : step σ k z=z^(u^k) := by
      induction k with
      | zero => simp [step]
      | succ k ih => rw [step,RingHom.comp_apply,ih,map_pow,act,← pow_mul,← pow_succ']
    apply same gen
    rw [H,RingHom.id_apply]
    have m : u^P.totient ≡ 1 [MOD N] := by
      have v : u ≡ 1 [MOD Q] := eu
      have d : P ∣ N := ⟨Q,eq⟩
      rw [eq,← Nat.modEq_and_modEq_iff_modEq_mul cp]
      exact ⟨Nat.ModEq.pow_totient (cu.of_dvd_right d),by simpa using v.pow P.totient⟩
    exact (modpow hz.pow_eq_one m).trans (pow_one _)
  have h : c^P.totient=1 := by
    apply telescope σ (X^(2*P)) (Y^(2*P)) c (pow_ne_zero _ nz) (pow_ne_zero _ ny)
      (by rw [map_pow]; exact pow_ne_zero _ ns) _ fc cyc
    unfold c
    rw [map_pow,map_pow,← pow_mul,← mul_pow,e,mul_pow,mul_pow]
  have d : orderOf c ∣ 1 := by
    rw [← co.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr cq) (orderOf_dvd_iff_pow_eq_one.mpr h)
  exact (pow_one c).symm.trans (orderOf_dvd_iff_pow_eq_one.mp d)


private noncomputable def mask (S : Finset (ZMod N)) (w : R) :=
  ∑ x ∈ S, w^x.val

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma root : IsPrimitiveRoot (chi N 1 1) N := by
  rw [chi_eq_exp_of_intCast _ _ (1:ℤ) (by simp)]
  simpa using Complex.isPrimitiveRoot_exp N (NeZero.ne N)

private lemma power (y : ZMod N) (n : ℕ) :
    chi N y 1 ^ n = chi N ((n:ZMod N)*y) 1 := by
  rw [← chi_nsmul_left,nsmul_eq_mul]

private lemma sum_eq (S : Finset (ZMod N)) (y : ZMod N) :
    mask S (chi N y 1)=∑ s ∈ S, chi N y s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← chi_nsmul_right,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

private lemma energy {S T : Finset (ZMod N)} (hd : IsFormallyDual S T)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) {v : ℂ} (hv : IsPrimitiveRoot v N) :
    (T.card : ℝ) * ‖mask S v‖^2 = (S.card:ℝ)^2 := by
  have r := root (N:=N)
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_pow_eq_one hv.pow_eq_one
  have cop := (r.pow_iff_coprime (NeZero.pos N) i).mp (hi.symm ▸ hv)
  rw [power,mul_one] at hi
  have h := ut (ZMod.unitOfCoprime i cop) 1
  rw [ZMod.coe_unitOfCoprime,mul_one,one] at h
  rw [← hi,sum_eq,hd.2.2,h,Nat.cast_one,mul_one]

omit [IsDomain R] [NeZero N] in
private lemma mapped {R' : Type} [CommRing R'] (φ : R →+* R')
    (S : Finset (ZMod N)) (v : R) : φ (mask S v)=mask S (φ v) := by
  simp only [mask,map_sum,map_pow]

private lemma back {v : ℂ} (hv : IsPrimitiveRoot v N) (S : Finset (ZMod N)) :
    mask S (v^(N-1))=star (mask S v) := by
  have e : v^(N-1) = star v := by
    have h : v^(N-1)*v=1 := by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos N),hv.pow_eq_one]
    apply mul_right_cancel₀ (hv.isUnit (NeZero.ne N)).ne_zero
    rw [h,mul_comm (star v),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hv.norm'_eq_one (NeZero.ne N),one_pow,Complex.ofReal_one]
  simp only [mask,star_sum,star_pow,e]

omit [IsDomain R] in
private lemma divides {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (sz : S.card*T.card=N)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) (hz : IsPrimitiveRoot z N)
    (ι : R →+* ℂ) (inj : Function.Injective ι) :
    mask S z ∣ (N:R)^2 := by
  have h : (mask S z)*(mask S (z^(N-1))*T.card)=(S.card:R)^2 := by
    apply inj
    rw [map_mul,map_mul,mapped,mapped,map_pow,back (hz.map_of_injective inj),map_natCast,
      map_pow,map_natCast,← mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      mul_comm]
    exact_mod_cast energy hd ut one (hz.map_of_injective inj)
  conv => rhs; rw [← sz,Nat.cast_mul,mul_pow,← h]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma torsion {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] {v t : 𝓞 K} {m n : ℕ}
    (hv : IsPrimitiveRoot v N) (hm : m.Coprime N) (hn : n.Coprime N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) 
    (e : mask S v * mask S (v^(m*n))=mask S (v^m)*mask S (v^n)*t) : t^(2*N)=1 := by
  let f := algebraMap (𝓞 K) K
  have E (φ : K →+* ℂ) : ‖φ (f t)‖=1 := by
    let ψ := φ.comp f
    have inj : Function.Injective ψ := φ.injective.comp RingOfIntegers.coe_injective
    have h := energy hd ut one (hv.map_of_injective inj)
    rw [← mapped] at h
    have tp : 0 < (T.card:ℝ) := by exact_mod_cast hd.2.1.card_pos
    have sp : 0 < (S.card:ℝ) := by exact_mod_cast hd.1.card_pos
    have nz : ‖ψ (mask S v)‖≠0 := by
      intro q
      rw [q,zero_pow (by decide : 2≠0),mul_zero] at h
      exact (pow_pos sp 2).ne h
    have E (i : ℕ) (d : i.Coprime N) : ‖ψ (mask S (v^i))‖=‖ψ (mask S v)‖ := by
      have g := energy hd ut one ((hv.pow_of_coprime _ d).map_of_injective inj)
      rw [← mapped] at g
      have t' := mul_left_cancel₀ tp.ne' (g.trans h.symm)
      nlinarith [norm_nonneg (ψ (mask S (v^i))),norm_nonneg (ψ (mask S v))]
    have t' := congrArg (fun x => ‖ψ x‖) e
    simp only [map_mul,norm_mul,E m hm,E n hn,E _ (hm.mul_left hn)] at t'
    exact mul_left_cancel₀ (mul_ne_zero nz nz) (t'.symm.trans (mul_one _).symm)
  have w := Embeddings.pow_eq_one_of_norm_eq_one K ℂ t.isIntegral_coe E
  obtain ⟨n,hn,hn'⟩ := w
  have fin : IsOfFinOrder (f t) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hn'⟩
  have h := (IsPrimitiveRoot.orderOf (f t)).dvd_of_isCyclotomicExtension N
    fin.orderOf_pos.ne'
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_one]
  exact orderOf_dvd_iff_pow_eq_one.mp h


private lemma inField (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (ha : 2≤a) (hb : 2≤b) (eq : N=p^a*q^b) (ne : ¬ p ∣ q-1)
    (S T : Finset (ZMod N)) (hd : IsFormallyDual S T) (sz : S.card*T.card = N)
    (ut : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)
    (one : nu T 1=1) :
    ∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^b=1%q^b → v%p^a=1%p^a →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val) := by
  intro F _ _ _ w hw
  have : IsCyclotomicExtension {N} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let z := zeta N ℤ (𝓞 K)
  have hz : IsPrimitiveRoot z N := zeta_spec N ℤ (𝓞 K)
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) hz
  let φ : K →+* ℂ := Classical.choice inferInstance
  let ι := φ.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective ι := φ.injective.comp RingOfIntegers.coe_injective
  let A := mask S z
  have av : A ∣ (N:𝓞 K)^2 := divides hd sz ut one hz ι inj
  have nz {B : Type} [CommRing B] [IsDomain B] [NeZero (N:B)] (f : 𝓞 K →+* B) :
      f A ≠ 0 := by
    have d := map_dvd f av
    intro e
    rw [e,zero_dvd_iff,map_pow,map_natCast] at d
    exact (pow_ne_zero 2 (NeZero.ne (N:B))) d
  obtain ⟨f,fw⟩ := transport ι inj hz gen hw
  constructor
  · have h := nz f
    unfold A at h
    rw [mapped,fw] at h
    exact h
  intro u v cu cv eu ev
  have : NeZero (N:𝓞 K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  obtain ⟨σ,su⟩ := transport ι inj hz gen (hz.pow_of_coprime _ cu)
  obtain ⟨τ,tv⟩ := transport ι inj hz gen (hz.pow_of_coprime _ cv)
  have comm : σ.comp τ=τ.comp σ := by
    apply same gen
    rw [RingHom.comp_apply,RingHom.comp_apply,tv,su,map_pow,map_pow,su,tv,
      ← pow_mul,← pow_mul,mul_comm u v]
  obtain ⟨t,e⟩ := ratio hp hq eq hz gen cu cv eu ev σ τ su tv comm A av
  have d : mask S z * mask S (z^(u*v))=mask S (z^u)*mask S (z^v)*t := by
    simpa only [A,mapped,tv,su,map_pow,← pow_mul] using e
  have rt := torsion hz cu cv hd ut one d
  have c := (Nat.coprime_primes hp hq).mpr lt.ne
  have cp := (c.pow_left a).pow_right b
  have c1 : (q^b).Coprime (p^a).totient := by
    rw [Nat.totient_prime_pow hp (by omega : 0<a)]
    exact ((c.symm.pow_right _).mul_right
      (hq.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (show 0<p-1 by have := hp.one_lt; omega) h
        omega))).pow_left _
  have c2 : (p^a).Coprime (q^b).totient := by
    rw [Nat.totient_prime_pow hq (by omega : 0<b)]
    exact ((c.pow_right _).mul_right (hp.coprime_iff_not_dvd.mpr ne)).pow_left _
  have az : A ≠ 0 := nz (RingHom.id _)
  have u1 := kill eq cp c1 hz gen cu eu σ su A (τ A) t az (nz τ) (nz σ) e rt
  have e' : A*τ (σ A)=τ A*σ A*t := by
    rw [mul_comm (τ A),← e]
    exact congrArg (A * ·) (DFunLike.congr_fun comm.symm A)
  have u2 := kill (eq.trans (mul_comm _ _)) cp.symm c2 hz gen cv ev τ tv A (σ A) t
    az (nz σ) (nz τ) e' rt
  have o : orderOf (t^2) ∣ 1 := by
    rw [← cp.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr u1) (orderOf_dvd_iff_pow_eq_one.mpr u2)
  have sq : (f t)^2=1 := by
    have r : t^2=1 := (pow_one _).symm.trans (orderOf_dvd_iff_pow_eq_one.mp o)
    rw [← map_pow,r,map_one]
  have ft : f t=1 := by
    rcases sq_eq_one_iff.mp sq with h|h
    · exact h
    · have h2 : (2:F)=0 := by simpa using CharP.cast_eq_zero F 2
      rw [h]
      linear_combination -h2
  have out := congrArg f d
  simp only [map_mul,mapped,map_pow,fw,ft,mul_one] at out
  exact out

theorem solve : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p<q → 2<p → 2≤a → 2≤b →
    N=p^a*q^b → ¬ p ∣ q-1 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    ∀ (F : Type) [Field F] [CharP F 2] [NeZero (N:F)] (w : F),
      IsPrimitiveRoot w N → (∑ x ∈ S, w^x.val) ≠ 0 ∧
      ∀ u v : ℕ, u.Coprime N → v.Coprime N → u%q^b=1%q^b → v%p^a=1%p^a →
        (∑ x ∈ S, w^x.val) * (∑ x ∈ S, (w^(u*v))^x.val) =
        (∑ x ∈ S, (w^u)^x.val) * (∑ x ∈ S, (w^v)^x.val) := by
  intro N p q a b _ hp hq lt _ ha hb eq ne S T hd sz ut one
  have : NeZero (N:ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  exact inField (CyclotomicField N ℚ) p q a b hp hq lt ha hb eq ne S T hd sz ut one

end Cross

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := Cross.solve
