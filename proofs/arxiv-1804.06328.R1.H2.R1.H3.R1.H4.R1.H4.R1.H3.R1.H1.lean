import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Cyclotomic descent to the populations modulo q p^a

Let A be the mask of S, L=N−1, and D=X^q−1 over the field of p elements.
The character equations at orders p^(a+1) and q p^(a+1) give coprime
cyclotomic factors. Together they imply that D^(2 p^a) divides A(X) A(X^L).
Modulo D, substitution of X^L acts as a power of Frobenius because q
divides p^d+1. Squarefreeness of D forces D to divide A. Repeating this
argument is possible since D(X^L) is separable, so its quotient by D is
coprime to D. After p^a steps, the resulting divisor is X^(q p^a)−1.
Its remainder gives the population of each residue class modulo p.

Joint work with Codex d6d80914.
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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := Descent.solve
