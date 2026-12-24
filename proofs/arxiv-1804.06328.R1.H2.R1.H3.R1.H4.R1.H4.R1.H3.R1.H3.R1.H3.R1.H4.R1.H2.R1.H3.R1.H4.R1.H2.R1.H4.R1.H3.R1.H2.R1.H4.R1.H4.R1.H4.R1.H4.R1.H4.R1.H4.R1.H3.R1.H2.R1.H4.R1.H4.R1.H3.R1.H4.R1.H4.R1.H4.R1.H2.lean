import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
Three simultaneous frequency bounds in the balanced two-square case.
Codex 4e1cd5b1, adapting the prime strictness and single-axis arguments
of Codex d6d80914 with the projection and descent calculations.
-/

namespace Descent
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Polynomial Finset
variable {p q : ℕ} [Fact p.Prime]

private lemma divides_rem {k : ℕ} (u : ℕ) :
    (X^k-1 : (ZMod p)[X]) ∣ X^u-X^(u%k) := by
  have E := mul_geom_sum (X^k : (ZMod p)[X]) (u/k)
  refine ⟨(∑ i ∈ range (u/k), (X^k : (ZMod p)[X])^i) * X^(u%k),?_⟩
  rw [← mul_assoc,E,sub_mul,one_mul,← pow_mul,← pow_add,
    Nat.div_add_mod]

private lemma expand_mod {L d : ℕ} (h : L%q=p^d%q) (A : (ZMod p)[X]) :
    (X^q-1 : (ZMod p)[X]) ∣ expand (ZMod p) L A - A^(p^d) := by
  have v : (X^q-1 : (ZMod p)[X]) ∣ X^L-X^(p^d) := by
    have a := divides_rem (p:=p) (k:=q) L
    rw [h] at a
    simpa using dvd_sub a (divides_rem (p:=p) (k:=q) (p^d))
  induction A using Polynomial.induction_on' with
  | add A B hA hB =>
    rw [map_add,add_pow_char_pow,add_sub_add_comm]
    exact dvd_add hA hB
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,expand_C,map_pow,expand_X,mul_pow,← C_pow,
      ZMod.pow_card_pow,← pow_mul,← pow_mul,mul_comm n, pow_mul,pow_mul,← mul_sub]
    exact dvd_mul_of_dvd_right (v.trans (sub_dvd_pow_sub_pow _ _ n)) _

private lemma sep {n : ℕ} (hn : ¬ p ∣ n) :
    (X^n - 1 : (ZMod p)[X]).Separable := by
  have h : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  simpa only [map_one] using separable_X_pow_sub_C (1:ZMod p) h one_ne_zero

private lemma descend {L d : ℕ} (hn : ¬ p ∣ q) (hl : ¬ p ∣ L)
    (h : L%q=p^d%q) (k : ℕ) (A : (ZMod p)[X])
    (div : (X^q-1)^(2*k) ∣ A * expand (ZMod p) L A) :
    (X^q-1)^k ∣ A := by
  let D := (X^q-1 : (ZMod p)[X])
  have hd : D.Separable := sep hn
  have nd : D ≠ 0 := by
    have qp : 0<q := Nat.pos_of_ne_zero fun e => hn (e.symm ▸ dvd_zero p)
    simpa [D] using X_pow_sub_C_ne_zero qp (1:ZMod p)
  change D^(2*k) ∣ A * expand (ZMod p) L A at div
  change D^k ∣ A
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have Ddiv : D ∣ A*expand (ZMod p) L A :=
      (dvd_pow_self _ (by omega : 2*(k+1)≠0)).trans div
    have dv : D ∣ A^(p^d+1) := by
      rw [pow_succ',← sub_sub_cancel (expand (ZMod p) L A) (A^(p^d)),mul_sub]
      exact dvd_sub Ddiv (dvd_mul_of_dvd_right (expand_mod h A) A)
    obtain ⟨B,rfl⟩ := (hd.squarefree.dvd_pow_iff_dvd (by omega : p^d+1 ≠ 0)).mp dv
    let G := ∑ i ∈ range L, (X^q : (ZMod p)[X])^i
    have eq : expand (ZMod p) L D = D*G := by
      unfold D G
      rw [map_sub,map_pow,expand_X,map_one,mul_geom_sum,← pow_mul,← pow_mul,mul_comm L]
    have co : IsCoprime D G := by
      apply Separable.isCoprime
      rw [← eq]
      unfold D
      rw [map_sub,map_pow,expand_X,map_one,← pow_mul]
      exact sep (fun e => ((Fact.out : p.Prime).dvd_mul.mp e).elim hl hn)
    rw [map_mul,eq,show 2*(k+1)=2+2*k by omega,pow_add] at div
    rw [show D*B*(D*G*expand (ZMod p) L B)=D^2*((B*expand (ZMod p) L B)*G) by ring] at div
    have hh := (mul_dvd_mul_iff_left (pow_ne_zero 2 nd)).mp div
    rw [pow_succ']
    exact mul_dvd_mul_left D (ih B ((co.pow_left (m:=2*k)).dvd_of_dvd_mul_right hh))

variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private noncomputable def mask (S : Finset (ZMod N)) : ℤ[X] :=
  ∑ s ∈ S, X^s.val

private lemma cyclo {n : ℕ} (hn : 0<n) (dv : n∣N) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) :
    cyclotomic n (ZMod p) ∣
      (mask S * expand ℤ (N-1) (mask S)).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨m,hm⟩ := dv
  let y := (m:ZMod N)
  let z := chi N y 1
  have pos := NeZero.pos N
  have root : IsPrimitiveRoot z n := by
    have e : z=Complex.exp (2*Real.pi*Complex.I/(N:ℂ))^m := by
      unfold z y
      rw [chi_eq_exp_of_intCast _ _ (m:ℤ) (by simp),← Complex.exp_nat_mul,Int.cast_natCast]
      congr 1
      ring
    rw [e]
    exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow pos (hm.trans (mul_comm n m))
  have eval (s : ZMod N) : z^s.val=chi N y s := by
    unfold z
    rw [← chi_nsmul_right,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  have rev (s : ZMod N) : (z^(N-1))^s.val=star (chi N y s) := by
    rw [← pow_mul,mul_comm,pow_mul,eval,← chi_nsmul_right,star_chi,nsmul_eq_mul,
      Nat.cast_sub pos,Nat.cast_one,ZMod.natCast_self,zero_sub,neg_one_mul]
  obtain ⟨k,hk⟩ := div y
  have en : ‖∑ s ∈ S, chi N y s‖ ^ 2 = (p:ℝ)*k := by
    apply mul_left_cancel₀ (show (T.card : ℝ) ≠ 0 by exact_mod_cast hd.2.1.card_pos.ne')
    rw [hd.2.2]
    exact_mod_cast hk.trans (by ring : p*T.card*k=T.card*(p*k))
  have v : aeval z (mask S * expand ℤ (N-1) (mask S) - (p:ℤ[X])*(k:ℤ[X])) = 0 := by
    simp only [mask,map_sub,map_mul,map_natCast,map_sum,map_pow,expand_X,aeval_X,eval,rev,
      ← star_sum]
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,en,
      Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,sub_self]
  have f := minpoly.isIntegrallyClosed_dvd (root.isIntegral hn) v
  rw [← cyclotomic_eq_minpoly root hn] at f
  have g := Polynomial.map_dvd (Int.castRingHom (ZMod p)) f
  simpa only [map_cyclotomic,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_natCast,
    CharP.cast_eq_zero ((ZMod p)[X]) p,zero_mul,sub_zero] using g

private lemma combine {a : ℕ} (hq : q.Prime) (ne : p ≠ q) (gt : 2<p)
    (dv : q * p^(a+1) ∣ N) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) :
    (X^q-1)^(2*p^a) ∣ (mask S * expand ℤ (N-1) (mask S)).map
      (Int.castRingHom (ZMod p)) := by
  have hp := (Fact.out : p.Prime)
  have : Fact q.Prime := ⟨hq⟩
  have nq : ¬ p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have s := sep nq
  rw [← cyclotomic_prime_mul_X_sub_one] at s
  have d1 := cyclo (pow_pos hp.pos (a+1)) ((dvd_mul_left _ q).trans dv) hd div
  have d2 := cyclo (Nat.mul_pos (pow_pos hp.pos (a+1)) hq.pos)
    (by rwa [mul_comm]) hd div
  have e1 : cyclotomic (p^(a+1)) (ZMod p) = (X-1)^(p^(a+1)-p^a) := by
    simpa using cyclotomic_mul_prime_pow_eq (ZMod p) (p:=p) (m:=1)
      hp.not_dvd_one (show 0<a+1 by omega)
  rw [e1] at d1
  rw [cyclotomic_mul_prime_pow_eq (ZMod p) nq (show 0<a+1 by omega),
    Nat.add_sub_cancel] at d2
  have w := s.isCoprime.pow.mul_dvd d2 d1
  rw [← mul_pow,cyclotomic_prime_mul_X_sub_one] at w
  refine dvd_trans (pow_dvd_pow _ ?_) w
  rw [pow_succ]
  have h := Nat.mul_le_mul_left (p^a) (show 3 ≤ p by omega)
  omega

omit [NeZero N] in
private lemma cells {k : ℕ} (hk : 0<k)
    (dv : (X^k-1 : (ZMod p)[X]) ∣ (mask S).map (Int.castRingHom (ZMod p))) (i : ℕ) :
    p ∣ (S.filter fun x => x.val%k=i).card := by
  let R : (ZMod p)[X] := ∑ x ∈ S, X^(x.val%k)
  have eq : (mask S).map (Int.castRingHom (ZMod p)) = ∑ x ∈ S, X^x.val := by
    unfold mask
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) _ = _
    rw [_root_.map_sum]
    apply sum_congr rfl
    intro x _
    change Polynomial.map _ (X ^ x.val) = _
    rw [Polynomial.map_pow,Polynomial.map_X]
  rw [eq] at dv
  have dr : X^k-1 ∣ R := by
    have d : (X^k-1 : (ZMod p)[X]) ∣ (∑ x ∈ S, X^x.val) - R := by
      unfold R
      rw [← sum_sub_distrib]
      exact Finset.dvd_sum fun x _ => divides_rem x.val
    simpa using dvd_sub dv d
  have low : R.natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro x _
    rw [natDegree_X_pow]
    have := Nat.mod_lt x.val hk
    omega
  have zr : R = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt dr
    rw [← C_1 (R:=ZMod p),natDegree_X_pow_sub_C]
    omega
  have h := congrArg (fun f : (ZMod p)[X] => f.coeff i) zr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [R,finsetSum_coeff,coeff_X_pow,coeff_zero,card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,eq_comm] using h

theorem solve : ∀ (N p q a : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p →
    (∃ d : ℕ, q ∣ p^d+1) → q * p^(a+1) ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) →
    ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card := by
  intro N p q a _ hp hq ne gt powm dv S T hd div i
  have : Fact p.Prime := ⟨hp⟩
  have nq : ¬ p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have pd : p ∣ N := dvd_trans (by rw [pow_succ,← mul_assoc]; exact dvd_mul_left _ _) dv
  have qd : q ∣ N := dvd_trans (dvd_mul_right _ _) dv
  have es : N-1+1=N := Nat.sub_add_cancel (NeZero.pos N)
  have hl : ¬ p ∣ N-1 := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right h).mp (es.symm ▸ pd))
  obtain ⟨d,h⟩ := powm
  have eq : (N-1)%q=p^d%q := by
    have e : Nat.ModEq q (N-1+1) (p^d+1) := by
      rw [es]
      exact (Nat.mod_eq_zero_of_dvd qd).trans (Nat.mod_eq_zero_of_dvd h).symm
    exact Nat.ModEq.add_right_cancel' 1 e
  have f := combine hq ne gt dv hd div
  rw [Polynomial.map_mul,expand_eq_comp_X_pow,Polynomial.map_comp,Polynomial.map_pow,
    Polynomial.map_X,← expand_eq_comp_X_pow] at f
  have g := descend nq hl eq _ _ f
  rw [sub_pow_char_pow,one_pow,← pow_mul] at g
  exact cells (Nat.mul_pos hq.pos (pow_pos hp.pos _)) g i

end Descent

namespace PrimeStrict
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


variable {q : ℕ} [Fact q.Prime]

private def mass (S : Finset (ZMod N)) (g : ZMod N →+* ZMod q) (i : ZMod q) :=
  ∑ y : ZMod N with g y = i, nu S y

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

private lemma count_formula (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (ht : IsFormallyDual S T) (sz : S.card = T.card)
    (same : ∀ i : ZMod q, i ≠ 0 → mass S g 1 = mass S g i) :
    S.card ^ 2 = q * mass S g 1 + S.card * nu T (d:ZMod N) := by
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
  have all : ∑ i, mass S g i = S.card ^ 2 := (sum_fiberwise univ g (nu S)).trans (sum_nu_eq S)
  have ident : (∑ i, (mass S g i : ℂ) * c i) + q * (mass S g 1 : ℂ) = (S.card:ℂ)^2 := by
    have z : ∑ i, (mass S g i : ℂ) * (c i - 1) =
        ∑ i : ZMod q, (mass S g 1 : ℂ) * (c i - 1) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i=0
      · simp [hi,c,chi_zero_right]
      · rw [same i hi]
    rw [← mul_sum,sum_sub_distrib,ortho,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at z
    simp_rw [mul_sub,mul_one] at z
    rw [sum_sub_distrib,← Nat.cast_sum,all,Nat.cast_pow] at z
    linear_combination z
  have E : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = ∑ i, (mass S g i : ℂ) * c i := by
    rw [norm_sq_sum_chi_eq,← sum_fiberwise univ g]
    refine sum_congr rfl fun i _ => ?_
    rw [mass,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun y hy => by rw [reduce y i (mem_filter.mp hy).2]
  have A := ht.2.2 h
  rw [← sz,sq (S.card:ℝ),mul_assoc] at A
  have B := mul_left_cancel₀ (by exact_mod_cast ht.1.card_pos.ne' : (S.card:ℝ) ≠ 0) A
  have C : ((‖∑ s ∈ S, chi N h s‖ : ℝ) : ℂ)^2 = (S.card:ℂ)*nu T h := by exact_mod_cast B
  rw [← E,C,add_comm] at ident
  exact_mod_cast ident.symm

private lemma differences {R : Type} [AddCommMonoid R] (f : ZMod N → R) :
    ∑ s ∈ S, ∑ t ∈ S, f (s-t) = ∑ y : ZMod N, nu S y • f y := by
  rw [← sum_product']
  rw [← sum_fiberwise (S ×ˢ S) (fun u => u.1-u.2)]
  refine sum_congr rfl fun y _ => ?_
  have h : (∑ u ∈ S ×ˢ S with u.1-u.2=y, f (u.1-u.2)) =
      ∑ u ∈ S ×ˢ S with u.1-u.2=y, f y := by
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [h,sum_const]
  unfold nu
  congr 2
  ext u
  simp [eq_comm]

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod q) (x : ZMod q) : ℤ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod q) (b : ZMod q) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℤ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma equi (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1)
    (x : ZMod q) : pop S a x=pop S a (x-1) := by
  have E (b : ZMod q) : (∑ z, pop S a z * pop S a (z-b)) =
      (mass S a b : ℤ) := by
    rw [corr,differences (fun y => if a y=b then (1:ℤ) else 0),mass, sum_filter]
    simp
  have h : (∑ z, pop S a z * pop S a z) = ∑ z, pop S a z * pop S a (z-1) := by
    have e := E 0
    simp only [sub_zero] at e
    rw [e,E,same]
  have sh : (∑ z, pop S a (z-1) * pop S a (z-1)) = ∑ z, pop S a z * pop S a z := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1)) (fun z => pop S a z * pop S a z)
  have ss : ∑ z, (pop S a z-pop S a (z-1))^2 = 0 := by
    simp_rw [sub_sq, pow_two]
    rw [sum_add_distrib,sum_sub_distrib]
    simp_rw [mul_assoc]
    rw [← mul_sum,sh,h]
    ring
  have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ss x (mem_univ _)
  nlinarith

private lemma first (a : ZMod N →+* ZMod q) (same : mass S a 0 = mass S a 1) :
    (∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y) = 0 := by
  let f (z : ZMod N) := if a z=1 then z else 0
  have eq : (∑ s ∈ S, ∑ t ∈ S, f (s-t)) =
      ∑ y : ZMod N with a y=1, (nu S y:ZMod N)*y := by
    rw [differences f,sum_filter]
    simp [f,nsmul_eq_mul]
  rw [← eq]
  have e (s t : ZMod N) :
      f (s-t) = (if a t=a s-1 then s else 0) - (if a s=a t+1 then t else 0) := by
    have e1 : a t=a s-1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination -i
    have e2 : a s=a t+1 ↔ a (s-t)=1 := by rw [map_sub]; constructor <;> intro i <;> linear_combination i
    unfold f
    simp only [e1,e2]
    split <;> simp
  simp_rw [e, sum_sub_distrib]
  rw [sub_eq_zero]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have sh : pop S a (a s-1) = pop S a (a s+1) :=
    (equi a same (a s)).symm.trans (by simpa using (equi a same (a s+1)).symm)
  have he := congrArg (fun z : ℤ => (z:ZMod N)*s) sh
  simpa only [pop, Int.cast_sum, apply_ite (Int.cast (R:=ZMod N)), Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private lemma reflected {p l : ℕ} (pp : p.Prime) (hp : 2<p)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (d : p ∣ N) (d2 : p^(l+1) ∣ N) :
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^(l+1)))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∑ z ∈ P 1, (g z.1 - g z.2)) = ((P 1).card : ZMod (p^(l+1))) := by
  let : Fact p.Prime := ⟨pp⟩
  intro f g P
  have dp : p ∣ p^(l+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  let a := ZMod.castHom dp (ZMod p)
  let A := univ.filter fun y => a y = 1
  let h := fun z : ZMod N × ZMod N => g z.1 - g z.2
  have link (z) : a (h z) = f z.1 - f z.2 := by
    change a (g z.1 - g z.2) = _
    rw [map_sub,← RingHom.comp_apply,← RingHom.comp_apply,ZMod.castHom_comp]
  have mem (z) (hz : z ∈ P 1) : h z ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(link z).trans (mem_filter.mp hz).2⟩
  have freqA (y) (hy : y ∈ A) :
      ((P 1).filter (fun z => h z=y)).card = freq g S 1 := by
    have one : a y = 1 := (mem_filter.mp hy).2
    have unit : IsUnit y := by
      have eq : (y.val:ZMod p)=1 := by rw [← map_natCast a,ZMod.natCast_zmod_val,one]
      have cp := (ZMod.isUnit_iff_coprime y.val p).mp (by rw [eq]; exact isUnit_one)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime y.val (p^(l+1))).mpr (cp.pow_right (l+1))
    rw [← equal d2 us y unit]
    unfold freq
    change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
    congr 1
    ext z
    simp only [P,mem_filter,map_sub,← link]
    change ((_ ∧ a (h z)=1) ∧ h z=y) ↔ _ ∧ h z=y
    grind
  have inv : ∑ y ∈ A, (2-y) = ∑ y ∈ A, y := by
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intros; abel
    · intros; abel
    · intros; rfl
  have mean : ∑ y ∈ A, y = (A.card : ZMod (p^(l+1))) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at inv
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr hp.ne
    have u := (ZMod.isUnit_iff_coprime 2 (p^(l+1))).mpr (cp.pow_right (l+1))
    apply u.mul_right_inj.mp
    push_cast
    linear_combination -inv
  have count : (P 1).card = A.card * freq g S 1 := by
    rw [card_eq_sum_card_fiberwise mem,← smul_eq_mul,← sum_const]
    exact sum_congr rfl freqA
  change ∑ z ∈ P 1, h z = _
  rw [← sum_fiberwise_of_maps_to mem h,count,Nat.cast_mul,mul_comm,← mean,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← freqA y hy,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => (mem_filter.mp hz).2


theorem strict :
    ∀ (N p l k : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → ¬p ∣ k →
    N=p^(l+1)*k → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    S.card=T.card → S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : p∣N), let f := ZMod.castHom d (ZMod p)
    p*((S ×ˢ S).filter fun z => f z.1-f z.2=1).card < N := by
  intro N p l k _ _ hp gt np e S T hd sc card us d f
  let : Fact p.Prime := ⟨hp⟩
  have fm (u) : freq f S u = mass S f u := by rw [fibers,mass,sum_filter]
  have same (u : ZMod p) (hu : u ≠ 0) : mass S f 1 = mass S f u := by
    rw [← fm,← fm]
    exact (equal d us u (isUnit_iff_ne_zero.mpr hu)).symm
  have sq : S.card^2=N := by rw [pow_two,sc];rwa [sc] at card
  have eq := count_formula f (N/p) (Nat.div_mul_cancel d).symm hd sc same
  rw [sq] at eq
  have fe : ((S ×ˢ S).filter fun z => f z.1-f z.2=1).card = mass S f 1 := by
    simpa only [freq,map_sub] using fm 1
  rw [fe]
  refine lt_of_le_of_ne (by omega) ?_
  intro full
  have bal : mass S f 0 = mass S f 1 := by
    have eq : ∑ i, mass S f i = N := (sum_fiberwise univ f (nu S)).trans ((sum_nu_eq S).trans sq)
    have con : ∑ _i : ZMod p, mass S f 1 = N := by
      rw [sum_const,card_univ,ZMod.card,smul_eq_mul,full]
    rw [← add_sum_erase _ _ (mem_univ (0:ZMod p))] at eq con
    have rest : (∑ i ∈ univ.erase 0, mass S f i) = ∑ _i ∈ (univ : Finset (ZMod p)).erase 0, mass S f 1 :=
      sum_congr rfl fun i hi => (same i (mem_erase.mp hi).1).symm
    rw [rest] at eq
    exact add_right_cancel (eq.trans con.symm)
  have dp : p^(l+1)∣N := ⟨k,e⟩
  let g := ZMod.castHom dp (ZMod (p^(l+1)))
  have moment := reflected hp gt us d dp
  dsimp only at moment
  rw [fe] at moment
  have z : (∑ t ∈ S ×ˢ S with f t.1 - f t.2 = 1, (t.1-t.2))= (0:ZMod N) := by
    rw [sum_filter,sum_product]
    conv => rhs; rw [← first f bal,sum_filter]
    simpa only [map_sub,nsmul_eq_mul,mul_ite,mul_zero] using
      (differences (S:=S) (fun u => if f u=1 then u else 0))
  have v := congrArg g z
  rw [map_sum,map_zero] at v
  simp only [map_sub] at v
  have dv := (ZMod.natCast_eq_zero_iff (mass S f 1) (p^(l+1))).mp (moment.symm.trans v)
  have id : mass S f 1 = p^l*k := Nat.eq_of_mul_eq_mul_left hp.pos
    (full.trans (e.trans (by rw [pow_succ];ring)))
  rw [id,pow_succ] at dv
  exact np (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) dv)

end PrimeStrict
namespace PowerSingle
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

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


private lemma total (d : M ∣ N) {l : ℕ} (sq : N=M*l) (power : N∣M^2) (un : ∀ u : (ZMod N)ˣ, nu S u=1) :
    freq (ZMod.castHom d (ZMod M)) S 1=l := by
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=l := blocks d l sq 1
  let P := (S ×ˢ S).filter fun z => f (z.1-z.2)=1
  change P.card=l
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => z.1-z.2)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, (1:ℕ) = l := by rw [sum_const,size,smul_eq_mul,mul_one]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
    exact (cp.pow_right 2).of_dvd_right power
  rw [← un unit.unit,unit.unit_spec]
  unfold nu P
  congr 1
  ext z
  simp only [mem_filter]
  grind

private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod M) (x : ZMod M) : ℕ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod M) (b : ZMod M) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℕ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N/M*t.val:ℕ):ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val:ZMod M)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  have z : ((↑(y.val*t.val:ℕ):ℤ):ZMod M) = f y*t := by
    rw [Int.cast_natCast,Nat.cast_mul,link,ZMod.natCast_zmod_val]
  let L : ℕ := N/M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val*(L*t.val)):ℤ)) (by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,L]),chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N:ℂ)=↑(N/M:ℕ)*(M:ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N/M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N/M:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp


omit [NeZero N] in
private lemma inv (f : ZMod N →+* ZMod M) (x : ZMod M) :
    (M:ℂ)*pop S f x =
      ∑ j : ZMod M, (∑ u ∈ S, chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul,← chi_add_right]
  rw [sum_comm]
  simp_rw [sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [pop,Nat.cast_sum,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp

private lemma vanish (hd : IsFormallyDual S T) {k p : ℕ} (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (j : ZMod M) (hj : ¬ p ∣ j.val) :
    ∑ u ∈ S, chi M j (ZMod.castHom d (ZMod M) u)=0 := by
  let z := ((N/M*j.val:ℕ):ZMod N)
  have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at e; exact NeZero.ne N e)
  have zv : z.val=k*j.val := by
    rw [show z=((k*j.val:ℕ):ZMod N) by
      unfold z
      rw [show N/M=k by rw [e,Nat.mul_div_cancel _ (NeZero.pos M)]]]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by rw [e];exact Nat.mul_lt_mul_of_pos_left j.val_lt kp)]
  have v : nu T z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨h,hz⟩ := mem_filter.mp hw
    obtain ⟨a,b⟩ := mem_product.mp h
    have q := no _ a _ b
    rw [← hz,zv] at q
    exact hj (co.dvd_of_dvd_mul_left (q (dvd_mul_right _ _)))
  have h := hd.2.2 z
  rw [v,Nat.cast_zero,mul_zero] at h
  have t := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.2.1.card_pos.ne')
  have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t)
  exact (sum_congr rfl (fun u _ => (wave d j u).symm)).trans zf

private lemma flat {p m : ℕ} [NeZero m] (d : m ∣ M) (e : M=m*p)
    {x y : ZMod M} (h : ZMod.castHom d (ZMod m) x=ZMod.castHom d (ZMod m) y)
    (j : ZMod M) (hj : p ∣ j.val) : chi M j (-x)=chi M j (-y) := by
  let a := ZMod.castHom d (ZMod m)
  have dv : m ∣ (y-x).val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast a,ZMod.natCast_zmod_val,map_sub]
    exact sub_eq_zero.mpr h.symm
  have z : (y-x)*j=0 := by
    conv => lhs; lhs; rw [← ZMod.natCast_zmod_val (y-x)]
    conv => lhs; rhs; rw [← ZMod.natCast_zmod_val j]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq e).trans (Nat.mul_dvd_mul dv hj)
  have u : chi M j (y-x)=1 := by
    rw [chi_eq_exp_of_intCast j _ 0 (by rw [Int.cast_zero,z])]
    simp
  conv => lhs; arg 3; rw [show -x = -y+(y-x) by abel]
  rw [chi_add_right,u,mul_one]

private lemma uniform {p k m : ℕ} [NeZero m] (hd : IsFormallyDual S T) (co : p.Coprime k)
    (no : ∀ x ∈ T, ∀ y ∈ T, k ∣ (x-y).val → p ∣ (x-y).val)
    (d : M ∣ N) (e : N=k*M) (b : m ∣ M) (l : M=m*p) (r : m ∣ N) (i : ZMod m) :
    p ∣ pop S (ZMod.castHom r (ZMod m)) i := by
  let g := ZMod.castHom d (ZMod M)
  let a := ZMod.castHom b (ZMod m)
  let A := univ.filter (fun y => a y=i)
  have size : A.card=p := blocks b p l i
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective b i
  have eq (y : ZMod M) (hy : y ∈ A) : pop S g y = pop S g x := by
    have H : a y=a x := (mem_filter.mp hy).2.trans hx.symm
    apply Nat.cast_injective (R:=ℂ)
    apply mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M:ℂ) ≠ 0)
    rw [inv,inv]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : p ∣ j.val
    · rw [flat b l H j hj]
    · have h : ∑ u ∈ S, chi M j (g u)=0 := vanish hd co no d e j hj
      rw [h,zero_mul,zero_mul]
  refine ⟨pop S g x,?_⟩
  have id : p*pop S g x = ∑ y ∈ A, pop S g y := by
    rw [← size,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => (eq y hy).symm
  rw [id,← ZMod.castHom_comp b d]
  unfold pop
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [RingHom.comp_apply,sum_ite_eq,mem_filter,mem_univ,true_and,A,a,g]

theorem power_single :
    ∀ (N p k t : ℕ) [NeZero N], p.Prime → p.Coprime k → N=(p*k)^2*t →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → (∀ u : (ZMod N)ˣ, nu S u=1) →
    ∃ x ∈ T, ∃ y ∈ T, k ∣ (x-y).val ∧ ¬ p ∣ (x-y).val := by
  intro N p k t _ hp co e S T hd un
  by_contra! no
  let m := p*k*t
  have em : N=m*(p*k) := by unfold m;rw [e];ring
  have power : N∣m^2 := ⟨t,by unfold m;rw [e];ring⟩
  have : NeZero m := ⟨by
    intro z;rw [z,zero_mul] at em; exact NeZero.ne N em⟩
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne _) hp.ne_zero⟩
  have d : m ∣ N := ⟨_,em⟩
  have en : N=k*(m*p) := by rw [em];ring
  have dm : m*p ∣ N := ⟨k,by rw [en,mul_comm k]⟩
  let f := ZMod.castHom d (ZMod m)
  have popdiv (i) : p ∣ pop S f i :=
    uniform hd co no dm en (dvd_mul_right _ p) rfl d i
  have h : p*p ∣ p*k := by
    have link : (∑ x, pop S f x * pop S f (x-1))=p*k := by
      rw [corr,← sum_product']
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      exact total d em power un
    rw [← link]
    exact dvd_sum fun i _ => Nat.mul_dvd_mul (popdiv i) (popdiv _)
  exact (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mul_dvd_mul_left hp.pos h)

end PowerSingle
namespace PairDirection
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

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

private lemma wave (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N/M*t.val:ℕ):ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val:ZMod M)=f y := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  have z : ((↑(y.val*t.val:ℕ):ℤ):ZMod M) = f y*t := by
    rw [Int.cast_natCast,Nat.cast_mul,link,ZMod.natCast_zmod_val]
  let L : ℕ := N/M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val*(L*t.val)):ℤ)) (by simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,L]),chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N:ℂ)=↑(N/M:ℕ)*(M:ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N/M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N/M:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma dual_div (d : M ∣ N) (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (a : ZMod M) :
    S.card ∣ M*freq (ZMod.castHom d (ZMod M)) S a := by
  let f := ZMod.castHom d (ZMod M)
  let k := fun t : ZMod M => ((N/M*t.val:ℕ):ZMod N)
  have id (t : ZMod M) :
      (S.card:ℂ)*nu T (k t) = ∑ y : ZMod N, (nu S y:ℂ)*chi M t (f y) := by
    have eq := hd.2.2 (k t)
    rw [← sz,sq (S.card:ℝ),mul_assoc] at eq
    have h := mul_left_cancel₀ (by exact_mod_cast hd.1.card_pos.ne' : (S.card:ℝ) ≠ 0) eq
    have h1 : (S.card:ℂ)*nu T (k t) = ((‖∑ s ∈ S, chi N (k t) s‖:ℝ):ℂ)^2 := by
      exact_mod_cast h.symm
    rw [h1,norm_sq_sum_chi_eq]
    exact sum_congr rfl fun y _ => by rw [show chi N (k t) y=chi M t (f y) from wave d t y]
  apply integer_test hd.1.card_pos (∑ t, (nu T (k t):ℂ)*chi M t (-a))
  · apply IsIntegral.sum
    intro t _
    apply (isIntegral_natCast _).mul
    apply IsIntegral.of_pow (NeZero.pos M)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,id,Finset.sum_mul,mul_assoc,← chi_add_right]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,sum_chi_eq,← sub_eq_add_neg,sub_eq_zero]
  rw [fibers,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (nu S y:ℂ)*(if f y=a then (M:ℂ) else 0)=
    (M:ℂ)*((if f y=a then nu S y else 0:ℕ):ℂ)
  split <;> simp [mul_comm]


private lemma step {P L k : ℕ} (dm : M∣N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (hd : IsFormallyDual S T) (sz : S.card=T.card)
    (eq : U S M=U S P) (tot : M.totient=P.totient*L)
    (co : k.Coprime M) (dk : k∣S.card) :
    ∃ b, (U S P).card=P.totient * L * k * b := by
  obtain ⟨b,h⟩ := co.dvd_of_dvd_mul_left (dk.trans (dual_div dm hd sz 1))
  exact ⟨b,by rw [← eq,size dm us,tot,h];ring⟩

omit [NeZero N] in
private lemma strict_pair {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (bad : ¬∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) :
    (U S (p*q*r)).card < (U S (p*q)).card := by
  rw [split]
  apply card_lt_card
  refine ⟨inter_subset_left,?_⟩
  push Not at bad
  obtain ⟨a,ha,b,hb,dr,dp,dq⟩ := bad
  intro inc
  have mem : (a,b) ∈ U S (p*q) := by
    rw [split]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hp.coprime_iff_not_dvd.mpr dp).symm⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hq.coprime_iff_not_dvd.mpr dq).symm⟩⟩
  exact hr.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc mem)).2).2.symm dr

omit [NeZero N] in
private lemma supp (p l : ℕ) : U S (p^(l+1))= U S p := by
  ext z
  simp only [U,mem_filter,Nat.coprime_pow_right_iff (Nat.succ_pos l)]

private lemma mulcount {p q r l : ℕ} (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (e : N=p^(l+1)*q^2*r^2) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (hd : IsFormallyDual S T) (sz : S.card=T.card) (dr : r ∣ S.card) :
    ∃ b, (U S (p*q)).card=(p-1)*(q-1)*(p^l*q*r)*b := by
  have : NeZero (p^(l+1)*q^2) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have dm : p^(l+1)*q^2∣N := ⟨_,e⟩
  have eq : U S (p^(l+1)*q^2)=U S (p*q) := by
    rw [split,split p q,supp,supp q 1]
  have tot : (p^(l+1)*q^2).totient=(p*q).totient*(p^l*q) := by
    rw [Nat.totient_mul (pq.pow _ _),Nat.totient_mul pq,Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hq,Nat.totient_prime hp,Nat.totient_prime hq]
    ring
  obtain ⟨b,hb⟩ := step dm us hd sz eq tot ((pr.pow_left _).mul_left (qr.pow_left _)).symm dr
  exact ⟨b,by
    rw [hb,Nat.totient_mul pq,Nat.totient_prime hp,Nat.totient_prime hq]
    ring⟩


private def pop (S : Finset (ZMod N)) (a : ZMod N →+* ZMod M) (x : ZMod M) : ℕ :=
  ∑ s ∈ S, if a s=x then 1 else 0

omit [NeZero N] in
private lemma corr (a : ZMod N →+* ZMod M) (b : ZMod M) (S : Finset (ZMod N)) :
    ∑ x, pop S a x * pop S a (x-b) =
      ∑ s ∈ S, ∑ t ∈ S, if a (s-t)=b then (1:ℕ) else 0 := by
  unfold pop
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [sum_ite_eq,mem_univ,if_true]
  refine sum_congr rfl fun t _ => ?_
  have e : a t=a s-b ↔ a (s-t)=b := by
    rw [map_sub]
    constructor <;> intro i <;> linear_combination -i
  simp only [e]

private lemma double (d : M∣N) (q : ℕ)
    (div : ∀ i : ℕ, q∣(S.filter fun x => x.val%M=i).card) :
    q*q∣freq (ZMod.castHom d (ZMod M)) S 1 := by
  let f := ZMod.castHom d (ZMod M)
  have link : freq f S 1 = ∑ x, pop S f x * pop S f (x-1) := by
    rw [corr, ← sum_product']
    simp only [freq,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [link]
  have u (i : ZMod M) : q∣pop S f i := by
    have e : (S.filter fun x => x.val%M=i.val) = S.filter fun x => f x=i := by
      apply Finset.filter_congr
      intro x _
      have cast : (f x).val=x.val%M := by
        rw [← ZMod.val_natCast,← map_natCast f,ZMod.natCast_zmod_val]
      rw [← cast]
      exact ⟨fun h => ZMod.val_injective M h,fun h => by rw [h]⟩
    have a := div i.val
    rw [e] at a
    simpa only [pop,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using a
  exact dvd_sum fun i _ => Nat.mul_dvd_mul (u i) (u _)

private lemma descend {p q r l n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (e : N=p^(l+2)*q^2*r^2) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (hd : IsFormallyDual S T) (sz : S.card=T.card) (card : S.card*T.card=N)
    (pair : (U S (p*q)).card=(p-1)*(q-1)*(p^(l+1)*q*r)*n) :
    (2<q → (∃ d : ℕ, p∣q^d+1) → q∣n) ∧ (2<p → (∃ d : ℕ, q∣p^d+1) → p∣n) := by
  have cp := (Nat.coprime_primes hp hq).mpr pq
  have dp : p∣S.card := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [pow_two,show S.card*S.card=N by rwa [← sz] at card,e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q∣S.card := by
    apply hq.dvd_of_dvd_pow (n:=2)
    rw [pow_two,show S.card*S.card=N by rwa [← sz] at card,e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) _
  have ready (a : ℕ) (d : a∣S.card) (y : ZMod N) : a*T.card∣S.card^2*nu T y := by
    rw [← sz,pow_two]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d (dvd_refl _)) _
  have m : q*p^(l+1+1)∣N := by
    rw [e,mul_comm q]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl _)
      (dvd_pow_self _ (by decide : 2≠0))) _
  have k : p*q∣N := by
    rw [e]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_pow_self _ (by omega))
      (dvd_pow_self _ (by decide : 2≠0))) _
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  constructor
  · intro gt inv
    have : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have h := Descent.solve N q p 1 hq hp pq.symm gt inv
      (by rw [e];exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (dvd_pow_self _ (by omega)) (dvd_refl _)) _) S T hd (ready _ dq)
    rw [pow_one] at h
    have dv := double k q h
    rw [size k us,Nat.totient_mul cp,Nat.totient_prime hp,Nat.totient_prime hq,
      mul_assoc ((p-1)*(q-1))] at pair
    rw [Nat.eq_of_mul_eq_mul_left pos pair] at dv
    have z : q∣(p^(l+1)*r)*n := by
      apply Nat.dvd_of_mul_dvd_mul_left hq.pos
      convert dv using 1
      ring
    exact ((cp.symm.pow_right _).mul_right ((Nat.coprime_primes hq hr).mpr qr)).dvd_of_dvd_mul_left z
  · intro gt inv
    have : NeZero (q*p^(l+1)) := ⟨mul_ne_zero hq.ne_zero (pow_ne_zero _ hp.ne_zero)⟩
    have h := Descent.solve N p q (l+1) hp hq pq gt inv m S T hd (ready _ dp)
    have d : q*p^(l+1)∣N := (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (Nat.le_succ _))).trans m
    have dv := double d p h
    have occ : U S (q*p^(l+1))=U S (p*q) := by rw [mul_comm q,split,split p q,supp]
    rw [← occ,size d us,Nat.totient_mul (cp.symm.pow_right _),Nat.totient_prime hq,
      Nat.totient_prime_pow_succ hp] at pair
    have eq : freq (ZMod.castHom d (ZMod (q*p^(l+1)))) S 1 = p*(q*r*n) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt)
        (Nat.mul_pos (pow_pos hp.pos l) (Nat.sub_pos_of_lt hp.one_lt)))
      rw [pair,pow_succ];ring
    rw [eq] at dv
    exact (cp.mul_right ((Nat.coprime_primes hp hr).mpr pr)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hp.pos dv)

theorem solve : ∀ (N p q r l m : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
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
      ((∃ d : ℕ, p∣r^d+1) → r∣w) ∧ ((∃ d : ℕ, q∣p^d+1) → p∣n) := by
  intro N p q r l m _ hp hq hr pq pr qr odd oq orr lm e S T hd sz card sc un us ut ramP ramQ
  have div : q*r∣S.card := by rw [sc,mul_assoc];exact dvd_mul_left _ _
  have a := (Nat.coprime_primes hp hq).mpr pq
  have b := (Nat.coprime_primes hp hr).mpr pr
  have c := (Nat.coprime_primes hq hr).mpr qr
  obtain ⟨n,hn⟩ := mulcount hp hq hr a b c e us hd sz ((dvd_mul_left r q).trans div)
  have full : (U S (p*q*r)).card=(p-1)*(q-1)*(r-1)*(p^(l+1)*q*r) := by
    have eq : U S N=U S (p*q*r) := by
      conv => lhs; arg 2; rw [e]
      rw [split,split,split (p*q) r,split p q,supp,supp q 1,supp r 1]
    have f : freq (ZMod.castHom (dvd_refl N) (ZMod N)) S 1=1 := by rw [fibers];simp [un]
    rw [← eq,size (dvd_refl N) us,f,mul_one]
    conv => lhs; arg 1; rw [e]
    rw [Nat.totient_mul ((b.pow _ _).mul_left (c.pow _ _)),Nat.totient_mul (a.pow _ _),
      Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr]
    ring
  have up : ∃ n, (U S p).card=(p-1)*(p^(l+1)*q*r)*n ∧ n<q*r := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have d : p^(l+2)∣N := ⟨q^2*r^2,e.trans (mul_assoc ..)⟩
    have dp := (dvd_pow_self _ (by omega : l+2≠0)).trans d
    have eq : (p^(l+2)).totient=p.totient*p^(l+1) := by
      rw [Nat.totient_prime_pow_succ hp,Nat.totient_prime hp,mul_comm]
    obtain ⟨n,hn⟩ := step d us hd sz (supp _ _) eq ((a.mul_right b).pow_left _).symm div
    have form : (U S p).card=(p-1)*(p^(l+1)*q*r)*n := by rw [hn,Nat.totient_prime hp];ring
    refine ⟨n,form,?_⟩
    have E : N=p^(l+1+1)*(q*r)^2 := by rw [e];ring
    have v := PrimeStrict.strict N p (l+1) ((q*r)^2) hp odd
      (hp.coprime_iff_not_dvd.mp ((a.mul_right b).pow_right _)) E S T hd sz card us dp
    have link : freq (ZMod.castHom dp (ZMod p)) S 1=p^(l+1)*q*r*n := by
      rw [size dp us,Nat.totient_prime hp, mul_assoc (p-1)] at form
      exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) form
    simp only [freq,map_sub] at link
    dsimp only at v
    rw [link] at v
    have z : p*(p^(l+1)*q*r)*n < p*(p^(l+1)*q*r)*(q*r) := by
      rw [mul_assoc p _ n]
      exact v.trans_eq (by rw [E,pow_succ p (l+1)];ring)
    exact lt_of_mul_lt_mul_left z (Nat.zero_le _)
  obtain ⟨w,hw,lt⟩ := up
  obtain ⟨dv,dw⟩ := descend hp hq hr pq pr qr e us hd sz card hn
  have factor : 0 < (p-1)*(p^(l+1)*q*r) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr.pos)
  have ep : 0 < (p-1)*(q-1)*(p^(l+1)*q*r) := by
    rw [mul_right_comm]
    exact Nat.mul_pos factor (Nat.sub_pos_of_lt hq.one_lt)
  have low : (U S (p*q*r)).card ≤ (U S (p*q)).card := by
    rw [split];exact card_le_card inter_subset_left
  have full' : (U S (p*q*r)).card=(p-1)*(q-1)*(p^(l+1)*q*r)*(r-1) := by
    rw [full,mul_right_comm _ (r-1)]
  have rn : r-1 ≤ n := by
    rw [full',hn] at low
    exact Nat.le_of_mul_le_mul_left low ep
  have iffline : n=r-1 ↔ ∀ x∈S, ∀ y∈S, r∣(x-y).val → p∣(x-y).val ∨ q∣(x-y).val := by
    constructor
    · intro he
      by_contra no
      have u := strict_pair hp hq hr no
      rw [full',hn,he] at u
      exact lt_irrefl _ u
    · intro line
      have sub : U S (p*q) ⊆ U S (p*q*r) := by
        rw [split (p*q) r,split p q]
        intro z hz
        obtain ⟨x,y⟩ := mem_inter.mp hz
        obtain ⟨xy,w⟩ := mem_filter.mp x
        obtain ⟨u,v⟩ := mem_product.mp xy
        refine mem_inter.mpr ⟨hz,mem_filter.mpr ⟨xy,(hr.coprime_iff_not_dvd.mpr ?_).symm⟩⟩
        intro d
        exact (line _ u _ v d).elim (hp.coprime_iff_not_dvd.mp w.symm)
          (hq.coprime_iff_not_dvd.mp (mem_filter.mp y).2.symm)
      have h := le_antisymm (card_le_card sub) low
      rw [hn,full'] at h
      exact Nat.eq_of_mul_eq_mul_left ep h

  have count : (q-1)*n < w := by
    have h : (U S (p*q)).card < (U S p).card := by
      obtain ⟨x,hx,y,hy,d,v⟩ := PowerSingle.power_single N p (q*r) (p^l) hp (a.mul_right b)
        (by rw [e,pow_add];ring) T S (isFormallyDual_symm hd) ut
      rw [split]
      apply card_lt_card
      refine ⟨inter_subset_left,?_⟩
      intro inc
      have z : (x,y)∈U S p := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
        (hp.coprime_iff_not_dvd.mpr v).symm⟩
      exact hq.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc z)).2).2.symm
        ((dvd_mul_right q r).trans d)
    rw [hn,hw,mul_right_comm (p-1) (q-1),mul_assoc ((p-1)*(p^(l+1)*q*r))] at h
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have dpower : p^(m+1)∣w := by
    have d : p^(l+2)∣N := ⟨q^2*r^2,e.trans (mul_assoc ..)⟩
    have : NeZero (p^(l+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have freqeq : freq (ZMod.castHom d (ZMod (p^(l+2)))) S 1 = q*r*w := by
      apply Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (pow_pos hp.pos (l+1)) (Nat.sub_pos_of_lt hp.one_lt))
      rw [← Nat.totient_prime_pow_succ hp,← size d us,supp,hw,Nat.totient_prime_pow_succ hp]
      ring
    have h : p^(m+1) ∣ freq (ZMod.castHom d (ZMod (p^(l+2)))) S 1 :=
      ramP d
    rw [freqeq] at h
    exact ((a.mul_right b).pow_left _).dvd_of_dvd_mul_left h
  have divides (x y : ℕ) (hx : x.Prime) (px : p ≠ x) (xy : x.Coprime y) (ox : 2<x)
      (en : N=p^(l+2)*x^2*y^2) (ord : ∃ d : ℕ, p∣x^d+1) (comm : q*r=x*y) : x∣w := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have dp : p∣N := by
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    have dx : x∣S.card := (dvd_mul_right _ _).trans (comm ▸ div : x*y∣S.card)
    have D := Descent.solve N x p 0 hx hp px.symm ox ord
      (by rw [en,pow_one];exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by decide))) _) S T hd
      (by intro j;rw [← sz,pow_two];exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul dx dvd_rfl) _)
    rw [pow_zero,mul_one] at D
    have h := double dp x D
    rw [size dp us,Nat.totient_prime hp,mul_assoc (p-1) _ w] at hw
    rw [Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hw] at h
    have z : x∣ (p^(l+1)*y)*w := by
      apply Nat.dvd_of_mul_dvd_mul_left hx.pos
      rw [mul_assoc (p^(l+1)) q r,comm] at h
      convert h using 1
      ring
    exact ((((Nat.coprime_primes hp hx).mpr px).symm.pow_right _).mul_right xy).dvd_of_dvd_mul_left z
  have other : ∃ v, (p-1)*p^m*n < v ∧ v < p^(m+1)*r ∧ q∣v := by
    have d : q^2∣N := by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have : NeZero q := ⟨hq.ne_zero⟩
    have co : q.Coprime (p^(m+1)*r) := (a.symm.pow_right _).mul_right c
    have dr : p^(m+1)*r ∣ S.card := by rw [sc,mul_right_comm];exact dvd_mul_right _ _
    have eq : (q^2).totient=q.totient*q := by
      rw [Nat.totient_prime_pow_succ hq,Nat.totient_prime hq,pow_one,mul_comm]
    obtain ⟨v,hv⟩ := step d us hd sz (supp q 1) eq (co.symm.pow_right _) dr
    rw [Nat.totient_prime hq] at hv
    have fq : freq (ZMod.castHom d (ZMod (q^2))) S 1=p^(m+1)*r*v := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) hq.pos)
      rw [← Nat.totient_prime hq,← eq,← size d us,supp q 1,hv,eq,Nat.totient_prime hq]
      ring
    have dq := (dvd_pow_self q (by decide : 2≠0)).trans d
    refine ⟨v,?_,?_,?_⟩
    · have h : (U S (p*q)).card < (U S q).card := by
        obtain ⟨x,hx,y,hy,d0,v0⟩ := PowerSingle.power_single N q (p*r) (p^l) hq (a.symm.mul_right c)
          (by rw [e,pow_add];ring) T S (isFormallyDual_symm hd) ut
        rw [split]
        apply card_lt_card
        refine ⟨inter_subset_right,?_⟩
        intro inc
        have z : (x,y)∈U S q := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
          (hq.coprime_iff_not_dvd.mpr v0).symm⟩
        exact hp.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc z)).1).2.symm
          ((dvd_mul_right p r).trans d0)
      rw [hn,hv] at h
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((q-1)*q*(p^(m+1)*r)))
      have j : p^(l+1)=p^m*p^(m+1) := by rw [←pow_add,lm,Nat.add_assoc]
      rw [j] at h
      exact lt_of_eq_of_lt (by ring) h
    · have E : N=q^(1+1)*(p^(m+1)*r)^2 := by
        rw [e,lm,show m+m+2=(m+1)+(m+1) by omega,pow_add];ring
      have strict := PrimeStrict.strict N q 1 ((p^(m+1)*r)^2) hq oq
        (hq.coprime_iff_not_dvd.mp (co.pow_right _)) E S T hd sz card us dq
      have link : freq (ZMod.castHom dq (ZMod q)) S 1=q*(p^(m+1)*r)*v := by
        rw [size dq us,Nat.totient_prime hq] at hv
        apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq.one_lt)
        rw [hv];ring
      simp only [freq,map_sub] at link
      dsimp only at strict
      rw [link] at strict
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (q*(q*(p^(m+1)*r))))
      rw [mul_assoc q _ v]
      exact strict.trans_eq (by rw [E];ring)
    · have D : q∣freq (ZMod.castHom d (ZMod (q^2))) S 1 := ramQ d
      rw [fq] at D
      exact co.dvd_of_dvd_mul_left D
  obtain ⟨v,vl,vu,vd⟩ := other
  exact ⟨n,w,v,rn,iffline,count,lt,dpower,vl,vu,vd,fun o => ⟨divides q r hq pq c oq e o rfl,dv oq o⟩,
    fun o => divides r q hr pr c.symm orr (by rw [e,mul_right_comm]) o (mul_comm q r),dw odd⟩
end PairDirection

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := PairDirection.solve
