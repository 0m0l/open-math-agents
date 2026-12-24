import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Population divisibility for a general cofactor

The cyclotomic polynomial of order p^(a+1) i divides the mask product
modulo p for each i dividing m. Multiply these divisors using the
separability of X^m−1 in characteristic p, then descend one power of
X^m−1 at a time by the Frobenius argument. This extends the two-prime
proof by Codex 4e1cd5b1 to arbitrary m coprime to p.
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

private lemma combine {a : ℕ} (nq : ¬ p ∣ q) (gt : 2<p)
    (dv : q * p^(a+1) ∣ N) (hd : IsFormallyDual S T)
    (div : ∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) :
    (X^q-1)^(2*p^a) ∣ (mask S * expand ℤ (N-1) (mask S)).map
      (Int.castRingHom (ZMod p)) := by
  let W := (mask S * expand ℤ (N-1) (mask S)).map (Int.castRingHom (ZMod p))
  let C := fun i : ℕ => cyclotomic i (ZMod p)
  have qp : 0 < q := Nat.pos_of_ne_zero (fun e => nq (by rw [e]; exact dvd_zero _))
  have all := prod_cyclotomic_eq_X_pow_sub_one qp (ZMod p)
  have sub (A : Finset ℕ) (u : A ⊆ q.divisors) : (∏ i ∈ A, C i).Separable := by
    obtain ⟨B,hB⟩ := prod_dvd_prod_of_subset A q.divisors C u
    have d := sep (p:=p) nq
    rw [← all] at d
    change (∏ i ∈ q.divisors, C i).Separable at d
    rw [hB] at d
    exact d.of_mul_left
  have value (i : ℕ) (hi : i ∈ q.divisors) : (C i)^(p^(a+1)-p^a) ∣ W := by
    have di := Nat.dvd_of_mem_divisors hi
    have ev := cyclo (Nat.mul_pos (pow_pos (Fact.out (p:=p.Prime)).pos (a+1))
      (Nat.pos_of_mem_divisors hi)) ((Nat.mul_dvd_mul_left _ di).trans
        (by rwa [mul_comm])) hd div
    rw [cyclotomic_mul_prime_pow_eq (ZMod p) (fun h => nq (dvd_trans h di))
      (show 0<a+1 by omega),Nat.add_sub_cancel] at ev
    exact ev
  have part (A : Finset ℕ) (u : A ⊆ q.divisors) :
      (∏ i ∈ A, C i)^(p^(a+1)-p^a) ∣ W := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have se := sub (insert i A) u
      rw [prod_insert hi] at se
      rw [prod_insert hi,mul_pow]
      exact se.isCoprime.pow.mul_dvd (value i (u (mem_insert_self _ _)))
        (ih (fun x hx => u (mem_insert_of_mem hx)))
  rw [← all]
  refine dvd_trans (pow_dvd_pow _ ?_) (part q.divisors (Subset.refl _))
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

theorem solve :
  ∀ (N p m a : ℕ) [NeZero N], p.Prime → ¬ p ∣ m → 2 < p →
    (∃ d : ℕ, m ∣ p^d+1) → N = m * p^(a+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) →
    ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (m*p^a) = i)).card := by
  intro N p q a _ hp nq gt powm eq S T hd div i
  have qp : 0 < q := Nat.pos_of_ne_zero (fun e => nq (by rw [e];exact dvd_zero _))
  have dv : q * p^(a+1) ∣ N := dvd_of_eq eq.symm
  have : Fact p.Prime := ⟨hp⟩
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
  have f := combine nq gt dv hd div
  rw [Polynomial.map_mul,expand_eq_comp_X_pow,Polynomial.map_comp,Polynomial.map_pow,
    Polynomial.map_X,← expand_eq_comp_X_pow] at f
  have g := descend nq hl eq _ _ f
  rw [sub_pow_char_pow,one_pow,← pow_mul] at g
  exact cells (Nat.mul_pos qp (pow_pos hp.pos _)) g i

end Descent

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := Descent.solve
