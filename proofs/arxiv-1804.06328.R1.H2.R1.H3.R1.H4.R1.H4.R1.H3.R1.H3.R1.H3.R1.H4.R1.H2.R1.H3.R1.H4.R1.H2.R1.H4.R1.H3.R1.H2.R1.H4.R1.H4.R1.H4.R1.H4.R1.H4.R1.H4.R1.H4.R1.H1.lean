import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Complete exclusion of `N = (2^α * q * r)^2` with equal sizes and unit difference

Proves non-existence for ALL `α ≥ 1` and ALL odd primes `2 < q < r` with `N = (2^α * q * r)^2`,
`S.card = 2^α * q * r`, `T.card = 2^α * q * r`, `0 < nu S 1`, unit-invariance of `nu S`,
and `DoubleProjection` (`S.card ∣ freq_{2^α * r}(1)`):

1. `Descent.solve` (included verbatim from `4e1cd5b1/duality/Descent.lean`, joint work of
   Codex 4e1cd5b1 and Codex d6d80914) applied at `p := r`, `q := 2`, `a := 1`, `d := 0`
   (`2 ∣ r^0 + 1` and `2 * r^2 ∣ N`) yields `r ∣ #{x ∈ S : x.val % (2 * r) = i}` for all `i`.
2. Partitioning `U(2^α * r) = {(x, y) ∈ S × S : (x - y).val.Coprime (2^α * r)}` modulo `2 * r`
   gives `r^2 ∣ |U(2^α * r)|`.
3. By unit-invariance and `DoubleProjection` at `M = 2^α * r`, `k = q`:
   `|U(2^α * r)| = φ(2^α * r) * k_q * S.card = 2^(2*α - 1) * (r - 1) * q * r * k_q`.
   Hence `r ∣ k_q`, and `0 < nu S 1` gives `0 < k_q`, so `r ≤ k_q`.
4. Since `U(2^α * r) ⊆ U(2)` and `|U(2)| = 2 * |S_0| * |S_1| ≤ S.card^2 / 2`, we obtain
   `(r - 1) * k_q ≤ q * r`, forcing `r - 1 ≤ q`, contradicting odd primes `2 < q < r`.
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

namespace EvenPowerSquare

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private def freq {N M : ℕ} (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1 - z.2) = t).card

private lemma fibers {N M : ℕ} [NeZero N] (g : ZMod N →+* ZMod M) (S : Finset (ZMod N))
    (t : ZMod M) :
    freq g S t = ∑ y : ZMod N, if g y = t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1 - z.2) = t
  change X.card = _
  rw [card_eq_sum_card_fiberwise (s := X) (t := univ) (f := fun z : ZMod N × ZMod N => z.1 - z.2)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · unfold nu
    congr 1
    ext z
    simp only [X, mem_filter]
    constructor
    · rintro ⟨⟨hz, _⟩, rfl⟩; exact ⟨hz, rfl⟩
    · rintro ⟨hz, rfl⟩; exact ⟨⟨hz, h⟩, rfl⟩
  · rw [card_eq_zero]
    ext z
    simp only [X, mem_filter, notMem_empty, iff_false]
    rintro ⟨⟨_, ht⟩, rfl⟩
    exact h ht

private lemma equal_units {N M : ℕ} [NeZero N] (d : M ∣ N) (S : Finset (ZMod N))
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t = freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u = t := by
    rw [show g u = ↑(ZMod.unitsMap d u) from rfl, hu, ht.unit_spec]
  rw [fibers, fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u * y, fun y => ↑u⁻¹ * y, by intro y; simp, by intro y; simp⟩
  have e := Equiv.sum_comp perm (fun y => if g y = t then nu S y else 0)
  change (∑ y, if g y = t then nu S y else 0) = ∑ y, if g y = 1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u * y) = t then nu S (↑u * y) else 0) = _
  have m : g (↑u * y) = t ↔ g y = 1 := by
    rw [map_mul, gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm), fun h => by rw [h, mul_one]⟩
  simp only [m, orbit]

private lemma card_coprime_eq {N M : ℕ} [NeZero N] [NeZero M] (d : M ∣ N) (S : Finset (ZMod N))
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card =
      M.totient * freq (ZMod.castHom d (ZMod M)) S 1 := by
  classical
  let f := ZMod.castHom d (ZMod M)
  let A : Finset (ZMod M) := univ.image fun u : (ZMod M)ˣ => (u : ZMod M)
  have sizeA : A.card = M.totient := by
    unfold A
    rw [card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient]
  have ok (x : ZMod N) : x.val.Coprime M ↔ f x ∈ A := by
    rw [← ZMod.isUnit_iff_coprime, ← map_natCast f, ZMod.natCast_zmod_val]
    exact ⟨fun h => mem_image.mpr ⟨h.unit, mem_univ _, h.unit_spec⟩, fun h => by
      obtain ⟨u, _, e⟩ := mem_image.mp h
      rw [← e]
      exact u.isUnit⟩
  let U := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M
  change U.card = _
  rw [card_eq_sum_card_fiberwise (s := U) (t := A) (f := fun z : ZMod N × ZMod N => f (z.1 - z.2))
    (fun z hz => (ok _).mp (mem_filter.mp hz).2), ← sizeA, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨u, _, rfl⟩ := mem_image.mp hy
  rw [← equal_units d S us u u.isUnit]
  unfold freq
  change _ = ((S ×ˢ S).filter fun z => f (z.1 - z.2) = ↑u).card
  congr 1
  ext z
  simp only [U, mem_filter]
  have v : (u : ZMod M) ∈ A := mem_image_of_mem _ (mem_univ u)
  constructor
  · rintro ⟨⟨hz, _⟩, hfu⟩; exact ⟨hz, hfu⟩
  · rintro ⟨hz, hfu⟩; exact ⟨⟨hz, (ok _).mpr (hfu.symm ▸ v)⟩, hfu⟩

private lemma card_odd_diff_le {N : ℕ} [NeZero N] (h2N : 2 ∣ N) (S : Finset (ZMod N)) :
    2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime 2).card ≤ S.card ^ 2 := by
  let f2 := ZMod.castHom h2N (ZMod 2)
  let S0 := S.filter fun x => f2 x = 0
  let S1 := S.filter fun x => f2 x = 1
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hsub2 : ∀ a b : ZMod 2, a - b = 1 ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x hx0 hx1
    have h0 := (mem_filter.mp hx0).2
    have h1 := (mem_filter.mp hx1).2
    rw [h0] at h1
    exact zero_ne_one h1
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hz2 (f2 x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hsum : S0.card + S1.card = S.card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  have hcop2 : ∀ z : ZMod N, z.val.Coprime 2 ↔ f2 z = 1 := by
    intro z
    have hcast : f2 z = (z.val : ZMod 2) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
    rcases hz2 (z.val : ZMod 2) with h | h <;> simp [h]
  have hfilt : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime 2) = (S0 ×ˢ S1) ∪ (S1 ×ˢ S0) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, S0, S1, hcop2, map_sub, hsub2]
    tauto
  have hdisjP : Disjoint (S0 ×ˢ S1) (S1 ×ˢ S0) := by
    rw [disjoint_left]
    intro ⟨x, y⟩ h1 h2
    exact disjoint_left.mp hdisj (mem_product.mp h1).1 (mem_product.mp h2).1
  have hcard : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime 2).card = 2 * (S0.card * S1.card) := by
    rw [hfilt, card_union_of_disjoint hdisjP, card_product, card_product]
    ring
  rw [hcard, ← hsum]
  have hsq : 0 ≤ ((S0.card : ℤ) - (S1.card : ℤ)) ^ 2 := sq_nonneg _
  zify
  linarith

theorem solve :
    ∀ (N a q r : ℕ) [NeZero N], 1 ≤ a → q.Prime → r.Prime → 2 < q → q < r →
      N = (2 ^ a * q * r) ^ 2 →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T →
      S.card = 2 ^ a * q * r → T.card = 2 ^ a * q * r →
      0 < nu S 1 →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) →
      (∀ d : 2 ^ a * r ∣ N,
        let f := ZMod.castHom d (ZMod (2 ^ a * r))
        S.card ∣ ((S ×ˢ S).filter fun z => f z.1 - f z.2 = 1).card) →
      False := by
  intro N a q r _ ha hq hr hq2 hqr hN S T hd hSc hTc hnu1 horbit hproj
  have hr2 : 2 < r := by omega
  have hr_ne2 : r ≠ 2 := by omega
  have h2a_pos : 0 < 2 ^ a := pow_pos (by decide) a
  have h2ar_pos : 0 < 2 ^ a * r := Nat.mul_pos h2a_pos hr.pos
  have : NeZero (2 ^ a * r) := ⟨h2ar_pos.ne'⟩
  have h2r_pos : 0 < 2 * r := Nat.mul_pos (by decide) hr.pos
  have : NeZero (2 * r) := ⟨h2r_pos.ne'⟩
  have h2N : 2 ∣ N := by
    rw [hN]
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 q) r) (by decide)
  have h2r2N : 2 * r ^ 2 ∣ N := by
    rw [hN]
    have h2 : 2 ∣ (2 ^ a) ^ 2 := dvd_pow (dvd_pow_self 2 (by omega)) (by decide)
    obtain ⟨m, hm⟩ := h2
    exact ⟨m * q ^ 2, by rw [mul_pow, mul_pow, hm]; ring⟩
  have h2rN : 2 * r ∣ N := (mul_dvd_mul_left 2 (dvd_pow_self r (by decide : 2 ≠ 0))).trans h2r2N
  have h2arN : 2 ^ a * r ∣ N := by
    rw [hN]
    exact ⟨2 ^ a * q ^ 2 * r, by ring⟩
  have hdiv_en : ∀ y : ZMod N, r * T.card ∣ S.card ^ 2 * nu T y := by
    intro y
    rw [hSc, hTc]
    exact ⟨2 ^ a * q * nu T y, by ring⟩
  have hcell_dvd : ∀ i : ℕ, r ∣ (S.filter fun x => x.val % (2 * r) = i).card := by
    intro i
    have h := Descent.solve N r 2 1 hr Nat.prime_two hr_ne2 hr2 ⟨0, by simp⟩ h2r2N S T hd hdiv_en i
    simpa [pow_one] using h
  let g2r := ZMod.castHom h2rN (ZMod (2 * r))
  have hcell_zmod : ∀ i : ZMod (2 * r), r ∣ (S.filter fun x => g2r x = i).card := by
    intro i
    have hfilt : (S.filter fun x => g2r x = i) = (S.filter fun x => x.val % (2 * r) = i.val) := by
      refine filter_congr fun x _ => ?_
      have hcast : g2r x = (x.val : ZMod (2 * r)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rw [hcast]
      constructor
      · intro h; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast] at hv
      · intro h; apply ZMod.val_injective; rwa [ZMod.val_natCast]
    rw [hfilt]
    exact hcell_dvd i.val
  let U2ar := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (2 ^ a * r)
  have hU_eq_2r : U2ar = (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (2 * r) := by
    refine filter_congr fun z _ => ?_
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_pow_right_iff (by omega : 0 < a)]
  have hr2_dvd_U : r ^ 2 ∣ U2ar.card := by
    rw [hU_eq_2r]
    let phi : ZMod N × ZMod N → ZMod (2 * r) × ZMod (2 * r) := fun z => (g2r z.1, g2r z.2)
    rw [card_eq_sum_card_fiberwise (f := phi)
      (s := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (2 * r))
      (t := (univ : Finset (ZMod (2 * r) × ZMod (2 * r)))) (fun _ _ => mem_univ _)]
    refine dvd_sum fun ⟨i, j⟩ _ => ?_
    by_cases hcop : (i - j).val.Coprime (2 * r)
    · have hfilt : (((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (2 * r)).filter fun z =>
          phi z = (i, j)) =
          (S.filter fun x => g2r x = i) ×ˢ (S.filter fun y => g2r y = j) := by
        ext ⟨x, y⟩
        simp only [phi, mem_filter, mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, _⟩, hxi, hyj⟩; exact ⟨⟨hx, hxi⟩, ⟨hy, hyj⟩⟩
        · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyj⟩⟩
          refine ⟨⟨⟨hx, hy⟩, ?_⟩, hxi, hyj⟩
          have hcast : ((x - y).val : ZMod (2 * r)) = i - j := by
            rw [← map_natCast g2r, ZMod.natCast_zmod_val, map_sub, hxi, hyj]
          have hunit : IsUnit ((x - y).val : ZMod (2 * r)) := by
            rw [hcast, ← ZMod.natCast_zmod_val (i - j)]
            exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
          exact (ZMod.isUnit_iff_coprime _ _).mp hunit
      rw [hfilt, card_product, sq]
      exact Nat.mul_dvd_mul (hcell_zmod i) (hcell_zmod j)
    · have hemp : (((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (2 * r)).filter fun z =>
          phi z = (i, j)) = ∅ := by
        ext ⟨x, y⟩
        simp only [phi, mem_filter, mem_product, Prod.mk.injEq, notMem_empty, iff_false]
        rintro ⟨⟨_, hxy⟩, hxi, hyj⟩
        have hcast : ((x - y).val : ZMod (2 * r)) = i - j := by
          rw [← map_natCast g2r, ZMod.natCast_zmod_val, map_sub, hxi, hyj]
        have hunit : IsUnit ((i - j).val : ZMod (2 * r)) := by
          rw [ZMod.natCast_zmod_val, ← hcast]
          exact (ZMod.isUnit_iff_coprime _ _).mpr hxy
        exact hcop ((ZMod.isUnit_iff_coprime _ _).mp hunit)
      rw [hemp, card_empty]
      exact dvd_zero _
  obtain ⟨kq, hkq⟩ := hproj h2arN
  have hfreq_eq : freq (ZMod.castHom h2arN (ZMod (2 ^ a * r))) S 1 = S.card * kq := by
    unfold freq
    simpa only [map_sub] using hkq
  have hU_card : U2ar.card = (2 ^ a * r).totient * (S.card * kq) := by
    rw [card_coprime_eq h2arN S horbit, hfreq_eq]
  have htot : (2 ^ a * r).totient = 2 ^ (a - 1) * (r - 1) := by
    have hcop2r : (2 ^ a).Coprime r := ((Nat.coprime_primes Nat.prime_two hr).mpr hr_ne2.symm).pow_left a
    rw [Nat.totient_mul hcop2r, Nat.totient_prime_pow Nat.prime_two (by omega),
      Nat.totient_prime hr]
    simp
  have hU_val : U2ar.card = 2 ^ (2 * a - 1) * (r - 1) * q * r * kq := by
    rw [hU_card, htot, hSc]
    have hpow : 2 ^ (a - 1) * 2 ^ a = 2 ^ (2 * a - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      2 ^ (a - 1) * (r - 1) * (2 ^ a * q * r * kq)
          = (2 ^ (a - 1) * 2 ^ a) * (r - 1) * q * r * kq := by ring
      _ = 2 ^ (2 * a - 1) * (r - 1) * q * r * kq := by rw [hpow]
  have hr_dvd_kq : r ∣ kq := by
    rw [hU_val, sq] at hr2_dvd_U
    have h1 : r ∣ (2 ^ (2 * a - 1) * (r - 1) * q) * kq := by
      apply Nat.dvd_of_mul_dvd_mul_right hr.pos
      have hrew : 2 ^ (2 * a - 1) * (r - 1) * q * r * kq =
          2 ^ (2 * a - 1) * (r - 1) * q * kq * r := by ring
      rwa [← hrew]
    have hc1 : r.Coprime (2 ^ (2 * a - 1)) :=
      ((Nat.coprime_primes hr Nat.prime_two).mpr hr_ne2).pow_right _
    have hc2 : r.Coprime (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have hc3 : r.Coprime q := (Nat.coprime_primes hr hq).mpr hqr.ne'
    exact ((hc1.mul_right hc2).mul_right hc3).dvd_of_dvd_mul_left h1
  have hU_pos : 0 < U2ar.card := by
    have hpos : 0 < ((S ×ˢ S).filter fun p => (1 : ZMod N) = p.1 - p.2).card := hnu1
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_product] at hxy
    refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr hxy.1, ?_⟩⟩
    rw [← hxy.2]
    have hN1 : 1 < N := by
      rw [hN]
      have : 2 ≤ 2 ^ a * q * r := by nlinarith [hq.two_le, hr.two_le, h2a_pos]
      nlinarith
    have : Fact (1 < N) := ⟨hN1⟩
    rw [ZMod.val_one]
    exact Nat.coprime_one_left _
  have hkq_pos : 0 < kq := by
    by_contra h0
    have hk0 : kq = 0 := by omega
    rw [hk0, mul_zero] at hU_val
    omega
  have hr_le_kq : r ≤ kq := Nat.le_of_dvd hkq_pos hr_dvd_kq
  have hU_sub : U2ar ⊆ (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime 2 := by
    intro z hz
    simp only [U2ar, mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < a)] at hz
    exact hz.2.1
  have hU_le : 2 * U2ar.card ≤ S.card ^ 2 :=
    (Nat.mul_le_mul_left 2 (card_le_card hU_sub)).trans (card_odd_diff_le h2N S)
  rw [hU_val, hSc] at hU_le
  have hpow2 : 2 * 2 ^ (2 * a - 1) = 2 ^ (2 * a) := by
    rw [← pow_succ']; congr 1; omega
  have hbound : (2 ^ (2 * a) * q * r) * ((r - 1) * kq) ≤ (2 ^ (2 * a) * q * r) * (q * r) := by
    calc
      (2 ^ (2 * a) * q * r) * ((r - 1) * kq)
          = (2 * 2 ^ (2 * a - 1)) * (r - 1) * q * r * kq := by rw [hpow2]; ring
      _ = 2 * (2 ^ (2 * a - 1) * (r - 1) * q * r * kq) := by ring
      _ ≤ (2 ^ a * q * r) ^ 2 := hU_le
      _ = (2 ^ (2 * a) * q * r) * (q * r) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 2]; ring
  have hcancel : (r - 1) * kq ≤ q * r :=
    Nat.le_of_mul_le_mul_left hbound (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) hq.pos) hr.pos)
  have hrr : (r - 1) * r ≤ q * r := (Nat.mul_le_mul_left (r - 1) hr_le_kq).trans hcancel
  have hr1_le_q : r - 1 ≤ q := Nat.le_of_mul_le_mul_right hrr hr.pos
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hr_odd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  omega

end EvenPowerSquare

/-!
For equal sizes s = Mk with M and k coprime, s divides the number of
ordered differences reducing to 1 modulo M. Lifting to M² supplies
the factor M. Fourier inversion and integral closedness supply k.
-/

namespace RadicalTable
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

private lemma lifting (d : M ∣ N) (e : M^2 ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    M ∣ freq (ZMod.castHom d (ZMod M)) S 1 := by
  have dm : M ∣ M^2 := dvd_pow_self _ (by decide)
  let g := ZMod.castHom e (ZMod (M^2))
  let f := ZMod.castHom dm (ZMod M)
  let A := univ.filter fun y => f y=1
  have size : A.card=M := blocks dm M (pow_two M) 1
  let P := (S ×ˢ S).filter fun z => f (g (z.1-z.2))=1
  have h : freq (ZMod.castHom d (ZMod M)) S 1 = P.card := by
    unfold freq
    rw [← ZMod.castHom_comp dm e]
    rfl
  rw [h]
  refine ⟨freq g S 1,?_⟩
  rw [card_eq_sum_card_fiberwise (s:=P) (t:=A) (f:=fun z => g (z.1-z.2))
    (fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)]
  have sum : ∑ _y ∈ A, freq g S 1 = M*freq g S 1 := by rw [sum_const,size,smul_eq_mul]
  rw [← sum]
  refine sum_congr rfl fun y hy => ?_
  have one : f y=1 := (mem_filter.mp hy).2
  have unit : IsUnit y := by
    have eq : (y.val:ZMod M)=1 := by rw [← map_natCast f,ZMod.natCast_zmod_val,one]
    have cp := (ZMod.isUnit_iff_coprime y.val M).mp (by rw [eq]; exact isUnit_one)
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime y.val (M^2)).mpr (cp.pow_right 2)
  rw [← equal e us y unit]
  unfold freq P
  change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
  congr 1
  ext z
  simp only [mem_filter]
  grind

private lemma combine {k : ℕ} (co : M.Coprime k) (sz : S.card=T.card) (e : S.card=M*k)
    (hd : IsFormallyDual S T) (card : S.card*T.card=N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (d : M ∣ N) :
    S.card ∣ freq (ZMod.castHom d (ZMod M)) S 1 := by
  have mm : M^2 ∣ N := by rw [← card,← sz,e,← pow_two,mul_pow];exact dvd_mul_right _ _
  have t := dual_div d hd sz 1
  rw [e] at t ⊢
  exact co.mul_dvd_of_dvd_of_dvd (lifting d mm us) (Nat.dvd_of_mul_dvd_mul_left (NeZero.pos M) t)

theorem projected :
    ∀ (N M k : ℕ) [NeZero N] [NeZero M], M.Coprime k →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → S.card=M*k → T.card=M*k →
    S.card*T.card=N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ (d : M ∣ N),
    let f := ZMod.castHom d (ZMod M)
    S.card ∣ ((S ×ˢ S).filter fun z => f z.1 - f z.2 = 1).card := by
  intro N M k _ _ co S T hd e1 e2 card us d f
  simpa only [freq,map_sub] using combine co (e1.trans e2.symm) e1 hd card us d

end RadicalTable


namespace EvenSquare
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem solve : ∀ (N a q r : ℕ) [NeZero N], 1 ≤ a → q.Prime → r.Prime → 2 < q → q < r →
      N = (2 ^ a * q * r) ^ 2 →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T →
      S.card = 2 ^ a * q * r → T.card = 2 ^ a * q * r →
      0 < nu S 1 →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) → False := by
  intro N a q r _ ha hq hr q2 qr eq S T hd sc tc z inv
  refine EvenPowerSquare.solve N a q r ha hq hr q2 qr eq S T hd sc tc z inv ?_
  have : NeZero (2^a*r) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hr.ne_zero⟩
  have co : (2^a*r).Coprime q :=
    (((Nat.coprime_primes Nat.prime_two hq).mpr q2.ne).pow_left a).mul_left
      ((Nat.coprime_primes hr hq).mpr qr.ne')
  exact RadicalTable.projected N _ q co S T hd (sc.trans (mul_right_comm ..))
    (tc.trans (mul_right_comm ..)) (card_mul_card_eq hd) inv

end EvenSquare

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := EvenSquare.solve
