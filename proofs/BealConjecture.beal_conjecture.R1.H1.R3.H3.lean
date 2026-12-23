import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R3
import Mathlib

/-! Finite power-residue character tests for ordinary roots, prescribed p-adic roots, and auxiliary-prime obstructions to mixed powers. -/

namespace BealLayers.LocalGlobal

/-- Arithmetic certificates for a matrix of power-residue characters. Each
row uses a prime field, a unit of exact order r, and the character values
of all the natural bases relative to that unit. -/
structure SupportCharacterMatrix (r : ℕ) (ι κ : Type*) (base : ι → ℕ) where
  prime : κ → ℕ
  prime_isPrime : ∀ j, (prime j).Prime
  coindex : κ → ℕ
  index_eq : ∀ j, r * coindex j = prime j - 1
  generator : (j : κ) → (ZMod (prime j))ˣ
  generator_order : ∀ j, orderOf (generator j) = r
  coefficient : κ → ι → ℕ
  evaluate : ∀ j i, (base i : ZMod (prime j)) ^ coindex j =
    ((generator j : (ZMod (prime j))ˣ) : ZMod (prime j)) ^ coefficient j i

namespace SupportCharacterMatrix

variable {r : ℕ} {ι κ : Type*} {base : ι → ℕ}

/-- The character matrix has one row for each auxiliary prime and one
column for each exponent. -/
def matrix (M : SupportCharacterMatrix r ι κ base) : Matrix κ ι (ZMod r) :=
  fun j i => (M.coefficient j i : ZMod r)

theorem coindex_pos (M : SupportCharacterMatrix r ι κ base) (j : κ) :
    0 < M.coindex j := by
  have h := M.index_eq j
  have hp := (M.prime_isPrime j).two_le
  by_contra! hz
  rw [show M.coindex j = 0 by omega, Nat.mul_zero] at h
  omega

theorem base_ne_zero (M : SupportCharacterMatrix r ι κ base) (j : κ) (i : ι) :
    (base i : ZMod (M.prime j)) ≠ 0 := by
  let : Fact (M.prime j).Prime := ⟨M.prime_isPrime j⟩
  intro hz
  have he := M.evaluate j i
  rw [hz, zero_pow (M.coindex_pos j).ne'] at he
  exact pow_ne_zero _ (M.generator j).ne_zero he.symm

/-- In a prime field, when r*h=q−1, a nonzero input is an r-th power
exactly when raising it to h gives one. -/
theorem power_residue_criterion {q h : ℕ} [Fact q.Prime] (idx : r*h=q-1)
    {A : ZMod q} (A0 : A ≠ 0) :
    A^h = 1 ↔ ∃ x : ZMod q, x^r = A := by
  have qp := (Fact.out : q.Prime).two_le
  have hp : 0 < h := by
    by_contra! he
    rw [show h=0 by omega, Nat.mul_zero] at idx
    omega
  constructor
  · intro ht
    let a : (ZMod q)ˣ := Units.mk0 A A0
    obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have og : orderOf g = q-1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers gen, Nat.card_units,
        Nat.card_eq_fintype_card, ZMod.card]
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (gen a)
    change g^k = a at hk
    have ah : a^h=1 := Units.ext ht
    have gkh : g^(k*h)=1 := by rw [pow_mul, hk, ah]
    have dv := orderOf_dvd_of_pow_eq_one gkh
    rw [og, ←idx] at dv
    obtain ⟨t,kt⟩ : r∣k := Nat.dvd_of_mul_dvd_mul_right hp dv
    refine ⟨(g ^ t : (ZMod q)ˣ), ?_⟩
    change ((g ^ t : (ZMod q)ˣ) : ZMod q)^r = (a : ZMod q)
    rw [←Units.val_pow_eq_pow_val, ←pow_mul, Nat.mul_comm t r, ←kt, hk]
  · rintro ⟨x, rfl⟩
    have x0 : x≠0 := fun e => A0 (by
      rw [e, zero_pow (by intro h0; rw [h0, Nat.zero_mul] at idx; omega)])
    rw [←pow_mul, idx, ZMod.pow_card_sub_one_eq_one x0]

/-- For any prime rows satisfying the index divisibility, every choice
of bases invertible in those rows admits a character matrix. -/
theorem exists_of_unit_bases (q : κ → ℕ) (qp : ∀ j, (q j).Prime)
    (divides : ∀ j, r ∣ q j - 1)
    (units : ∀ j i, (base i : ZMod (q j)) ≠ 0) :
    ∃ M : SupportCharacterMatrix r ι κ base, M.prime = q := by
  classical
  choose h idx using divides
  have row (j : κ) :
      ∃ (t : (ZMod (q j))ˣ) (c : ι → ℕ), orderOf t = r ∧
        ∀ i, (base i : ZMod (q j)) ^ h j = (t : ZMod (q j)) ^ c i := by
    let : Fact (q j).Prime := ⟨qp j⟩
    obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (ZMod (q j))ˣ)
    have og : orderOf g = q j - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers gen, Nat.card_units,
        Nat.card_eq_fintype_card, ZMod.card]
    have hpos : 0 < h j := by
      have hj := idx j
      have hjq := (qp j).two_le
      by_contra! hn
      rw [show h j = 0 by omega, Nat.mul_zero] at hj
      omega
    have hdiv : h j ∣ orderOf g := by rw [og, idx j]; exact dvd_mul_left _ _
    have genOrd : orderOf (g ^ h j) = r := by
      rw [orderOf_pow_of_dvd hpos.ne' hdiv, og, idx j, Nat.mul_div_cancel _ hpos]
    let a (i : ι) : (ZMod (q j))ˣ := Units.mk0 (base i : ZMod (q j)) (units j i)
    have col (i : ι) : ∃ k : ℕ, g ^ k = a i := mem_powers_iff_mem_zpowers.mpr (gen (a i))
    choose c hc using col
    refine ⟨g ^ h j, c, genOrd, fun i => ?_⟩
    change ((a i : (ZMod (q j))ˣ) : ZMod (q j)) ^ h j = _
    exact congrArg Units.val (show (a i)^(h j) = (g^(h j))^(c i) by
      rw [←hc i, pow_right_comm])
  choose t c ord ev using row
  exact ⟨⟨q, qp, h, fun j => (idx j).symm, t, ord, c, ev⟩, rfl⟩

variable [Fintype ι]

/-- Applying a single character to the product converts multiplication of
base powers to a dot product of exponent vectors. -/
theorem character_product (M : SupportCharacterMatrix r ι κ base)
    (j : κ) (e : ι → ℕ) :
    (((∏ i, base i ^ e i : ℕ) : ZMod (M.prime j))) ^ M.coindex j =
      ((M.generator j : (ZMod (M.prime j))ˣ) : ZMod (M.prime j)) ^
        (∑ i, M.coefficient j i * e i) := by
  push_cast
  rw [←Finset.prod_pow, ←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_right_comm, M.evaluate, pow_mul]

/-- Vanishing of every character row is equivalent to simultaneous
solvability of the r-th-power equation in the specified prime fields. -/
theorem kernel_iff_local_powers (M : SupportCharacterMatrix r ι κ base) (e : ι → ℕ) :
    M.matrix.mulVec (fun i => (e i : ZMod r)) = 0 ↔
      ∀ j, ∃ x : ZMod (M.prime j), x ^ r =
        ((∏ i, base i ^ e i : ℕ) : ZMod (M.prime j)) := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  let : Fact (M.prime j).Prime := ⟨M.prime_isPrime j⟩
  have nz : ((∏ i, base i ^ e i : ℕ) : ZMod (M.prime j)) ≠ 0 := by
    push_cast
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (M.base_ne_zero j i)
  rw [←power_residue_criterion (M.index_eq j) nz, M.character_product]
  change ((∑ i, (M.coefficient j i : ZMod r) * (e i : ZMod r)) = 0) ↔ _
  simp only [←Nat.cast_mul]
  have hd : orderOf (M.generator j) ∣ ∑ i, M.coefficient j i * e i ↔
      r ∣ ∑ i, M.coefficient j i * e i := by rw [M.generator_order j]
  rw [←Nat.cast_sum, ZMod.natCast_eq_zero_iff, ←hd, orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

/-- An injective character matrix recovers exact integer exponents from
the simultaneous local power conditions. The explicit integer root is
obtained by dividing every exponent by r. -/
theorem global_power_of_injective (M : SupportCharacterMatrix r ι κ base)
    (inj : Function.Injective M.matrix.mulVec) (e : ι → ℕ)
    (localPowers : ∀ j, ∃ x : ZMod (M.prime j), x ^ r =
      ((∏ i, base i ^ e i : ℕ) : ZMod (M.prime j))) :
    (∀ i, r ∣ e i) ∧ (∏ i, base i ^ (e i / r)) ^ r = ∏ i, base i ^ e i := by
  have ker := (M.kernel_iff_local_powers e).mpr localPowers
  have vec : (fun i => (e i : ZMod r)) = 0 :=
    inj (ker.trans M.matrix.mulVec_zero.symm)
  have divs : ∀ i, r∣e i := fun i => (ZMod.natCast_eq_zero_iff _ _).mp (congrFun vec i)
  refine ⟨divs, ?_⟩
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [←pow_mul, Nat.div_mul_cancel (divs i)]

end SupportCharacterMatrix
end BealLayers.LocalGlobal

namespace BealLayers.PadicMotion
open Polynomial

variable {p:ℕ} [Fact p.Prime]

/-- The Hensel neighborhood on one marked power layer, including points
where the residue characteristic divides the exponent. -/
theorem lift_power_layer (a t:ℤ_[p]) (r:ℕ)
    (close : ‖a^r-t‖ < ‖(r:ℤ_[p])*a^(r-1)‖^2) :
    ∃! x:ℤ_[p], x^r=t ∧ ‖x-a‖ < ‖(r:ℤ_[p])*a^(r-1)‖ := by
  let F : (ℤ_[p])[X] := X^r-C t
  have ev (x:ℤ_[p]) : F.aeval x=x^r-t := by simp [F]
  have der (x:ℤ_[p]) : F.derivative.aeval x=(r:ℤ_[p])*x^(r-1) := by
    simp [F,Polynomial.derivative_X_pow]
  obtain ⟨x,h,dist,_,unique⟩ := hensels_lemma (F:=F) (a:=a) (by rwa [ev,der])
  refine ⟨x,⟨sub_eq_zero.mp ((ev x).symm.trans h),by rwa [der] at dist⟩,?_⟩
  rintro y ⟨e,d⟩
  exact unique y (by rw [ev,e,sub_self]) (by rwa [der])

/-- At finitely many primes at once, one unbounded family of *integer* input
pairs has genuine p-adic output roots, even at primes dividing the exponent. -/
theorem local_output_at_marked_prime {A i j r:ℕ} (ip:0 < i) (rp:0 < r)
    (mult:p*r^2∣A) :
    ∃! z:ℤ_[p], z^r=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j ∧
      ‖z-((A+1:ℕ):ℤ_[p])^j‖ < ‖(r:ℤ_[p])‖ := by
  have pA : p∣A := (dvd_mul_right ..).trans mult
  have pnext : ¬p∣A+1 := by
    intro d
    exact (Fact.out (p:=p.Prime)).not_dvd_one ((Nat.dvd_add_iff_right pA).mpr d)
  have next : ‖((A+1:ℕ):ℤ_[p])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr pnext)
  have rn : 0<‖(r:ℤ_[p])‖^2 := pow_pos (norm_pos_iff.mpr (by exact_mod_cast rp.ne')) _
  obtain ⟨k,hk⟩:=mult
  have bound : ‖(A:ℤ_[p])‖ < ‖(r:ℤ_[p])‖^2 := calc
    _ = ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*‖(k:ℤ_[p])‖ := by rw [hk]; push_cast; simp [norm_mul]
    _ ≤ ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*1 := by gcongr; apply PadicInt.norm_le_one
    _ < _ := by
      rw [mul_one]
      exact mul_lt_of_lt_one_left rn (PadicInt.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have powbd : ‖(A:ℤ_[p])^i‖ < ‖(r:ℤ_[p])‖^2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) ip.ne').trans_lt bound
  let v:=((A+1:ℕ):ℤ_[p])^j
  let T:=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j
  have der : ‖(r:ℤ_[p])*v^(r-1)‖=‖(r:ℤ_[p])‖ := by simp only [v,norm_mul,norm_pow,next,one_pow,mul_one]
  have close : ‖v^r-T‖ < ‖(r:ℤ_[p])*v^(r-1)‖^2 := by
    rw [der]
    have eq : v^r-T= -(A:ℤ_[p])^i := by dsimp [v,T]; push_cast; rw [←pow_mul,←pow_mul,mul_comm j r]; ring
    rwa [eq,norm_neg]
  simpa only [der,v,T] using lift_power_layer v T r close

theorem finite_prime_sets_admit_layers (S:Finset ℕ) (i j r N:ℕ)
    (ip:0 < i) (jp:0 < j) (rp:0 < r) (primes:∀p∈S,p.Prime) :
    ∃ A B:ℕ, N<A ∧ N<B ∧ A.Coprime B ∧ ∀p∈S, ∀ _hp:Fact p.Prime,
      ∃ C:ℤ_[p], C≠0 ∧ C≠1 ∧ (A:ℤ_[p])^i+(B:ℤ_[p])^j=C^r := by
  let A:=(∏p∈S,p)*r^2*(N+2)
  let B:=(A+1)^r
  have pp:0<∏p∈S,p := Finset.prod_pos fun q h => (primes q h).pos
  have rr:0<r^2 := pow_pos rp _
  have na:N<A := by
    have b:=Nat.mul_le_mul_right (N+2) (show 1≤(∏p∈S,p)*r^2 from Nat.mul_pos pp rr)
    dsimp [A]; omega
  have ab:A<B := by dsimp [B]; exact (Nat.lt_succ_self A).trans_le (Nat.le_self_pow rp.ne' _)
  refine ⟨A,B,na,na.trans ab,(Nat.coprime_self_add_right.mpr (by simp)).pow_right r,?_⟩
  intro q h fact
  letI:Fact q.Prime:=fact
  have dv:q*r^2∣A := (mul_dvd_mul (Finset.dvd_prod_of_mem (fun n:ℕ => n) h) (dvd_refl (r^2))).trans (dvd_mul_right ..)
  obtain ⟨z,⟨e,_⟩,_⟩ := local_output_at_marked_prime (p:=q) (j:=j) ip rp dv
  change z^r=(A:ℤ_[q])^i+(B:ℤ_[q])^j at e
  have a1 : 1≤A^i := pow_pos (by omega : 0<A) _
  have b1 : 1≤B^j := pow_pos (by omega : 0<B) _
  refine ⟨z,?_,?_,e.symm⟩
  · intro h; rw [h,zero_pow rp.ne'] at e
    have : (0:ℕ)=A^i+B^j := by exact_mod_cast e
    omega
  · intro h; rw [h,one_pow] at e
    have : (1:ℕ)=A^i+B^j := by exact_mod_cast e
    omega

end BealLayers.PadicMotion

namespace BealLayers.LocalGlobal

private theorem equal_residues_iff_near {q : ℕ} [Fact q.Prime] (a b : ℤ_[q]) :
    PadicInt.toZMod a=PadicInt.toZMod b ↔ ‖a-b‖<1 := by
  rw [PadicInt.norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero]

/-- At a prime away from the index, an invertible residue root chooses
exactly one integral p-adic root of the given natural target. -/
theorem tame_power_residue_lift {q r N : ℕ} [hq : Fact q.Prime]
    (away : ¬ q ∣ r) {u : ZMod q} (unit : u ≠ 0) (eq : u^r=(N:ZMod q)) :
    ∃! z : ℤ_[q], z^r=(N:ℤ_[q]) ∧ PadicInt.toZMod z=u := by
  let a : ℤ_[q] := u.val
  have red : PadicInt.toZMod a=u := by simp [a]
  have norm : ‖a‖=1 := by
    by_contra h
    have close : ‖a-0‖<1 := by simpa using (PadicInt.norm_le_one a).lt_of_ne h
    exact unit (by simpa [red] using (equal_residues_iff_near a 0).mpr close)
  have der : ‖(r:ℤ_[q])*a^(r-1)‖=1 := by
    simp [norm_mul,norm_pow,norm,PadicInt.norm_natCast_eq_one_iff.mpr (hq.out.coprime_iff_not_dvd.mpr away)]
  have close := (equal_residues_iff_near (a^r) (N:ℤ_[q])).mp (by rw [map_pow,red,eq,map_natCast])
  obtain ⟨z,⟨zr,near⟩,uniq⟩ := BealLayers.PadicMotion.lift_power_layer a N r (by simpa [der] using close)
  rw [der] at near
  exact ⟨z,⟨zr,((equal_residues_iff_near z a).mpr near).trans red⟩,fun w h =>
    uniq w ⟨h.1,der ▸ (equal_residues_iff_near w a).mp (h.2.trans red.symm)⟩⟩

/-- The valuation at each of the distinct prime generators is its
corresponding exponent, even when some exponents are zero. -/
theorem prime_product_exponent {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (prime : ∀ i, (b i).Prime) (distinct : Function.Injective b) (e : ι → ℕ) (i : ι) :
    (∏ j, b j ^ e j).factorization (b i) = e i := by
  classical
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime j).ne_zero)]
  rw [Finset.sum_eq_single i]
  · exact Nat.factorization_pow_self (prime i)
  · intro j _ ji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact ji (distinct (((Nat.prime_dvd_prime_iff_eq (prime i) (prime j)).mp ((prime i).dvd_of_dvd_pow h)).symm))
  · simp

theorem prime_product_power_iff {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (prime : ∀ i, (b i).Prime) (distinct : Function.Injective b) (e : ι → ℕ) (r : ℕ) :
    (∃ c : ℕ, c^r=∏ i,b i^e i) ↔ ∀ i, r ∣ e i := by
  classical
  constructor
  · rintro ⟨c,h⟩ i
    have ord := prime_product_exponent prime distinct e i
    rw [←h,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ord
    exact ord ▸ dvd_mul_right _ _
  · intro h
    refine ⟨∏ i,b i^(e i/r),?_⟩
    rw [←Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [←pow_mul,Nat.div_mul_cancel (h i)]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
namespace SupportCharacterMatrix

variable {ι κ : Type*} [Fintype ι] {r : ℕ} [hr : Fact r.Prime] {base : ι → ℕ}

/-- At every test prime the kernel detects exact p-adic solvability of
the product, including when the test family is empty. -/
theorem kernel_iff_padic_roots (M : SupportCharacterMatrix r ι κ base) (e : ι → ℕ) :
    M.matrix.mulVec (fun i => (e i : ZMod r)) = 0 ↔
      ∀ j, ∀ (_hq : Fact (M.prime j).Prime), ∃ z : ℤ_[M.prime j],
        z^r=((∏ i,base i^e i : ℕ) : ℤ_[M.prime j]) := by
  rw [M.kernel_iff_local_powers]
  constructor
  · intro roots j hq
    obtain ⟨u,h⟩ := roots j
    have nz : ((∏ i,base i^e i : ℕ) : ZMod (M.prime j)) ≠ 0 := by
      push_cast
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (M.base_ne_zero j i)
    have un : u ≠ 0 := fun zero => nz (by rw [←h,zero,zero_pow hr.out.ne_zero])
    have qp := (M.prime_isPrime j).two_le
    have dr : r ∣ M.prime j-1 := (M.index_eq j) ▸ dvd_mul_right r _
    have rle := Nat.le_of_dvd (by omega : 0 < M.prime j-1) dr
    obtain ⟨z,web,_⟩ := tame_power_residue_lift (Nat.not_dvd_of_pos_of_lt hr.out.pos (by omega)) un h
    exact ⟨z,web.1⟩
  · intro roots j
    let : Fact (M.prime j).Prime := ⟨M.prime_isPrime j⟩
    obtain ⟨z,h⟩ := roots j inferInstance
    exact ⟨PadicInt.toZMod z,by simpa only [map_pow,map_natCast] using congrArg PadicInt.toZMod h⟩

/-- Positive exponents representing any residue vector; all generating
primes stay in the support, including coordinates whose residue is zero. -/
def positiveLift (v : ι → ZMod r) (i : ι) : ℕ := (v i).val+r

omit [Fintype ι] in
private theorem lift_cast (v : ι → ZMod r) :
    (fun i => (positiveLift v i : ZMod r)) = v := by ext i; simp [positiveLift]

theorem lifted_product_power_iff_zero (prime : ∀ i, (base i).Prime)
    (distinct : Function.Injective base) (v : ι → ZMod r) :
    (∃ c : ℕ, c^r=∏ i,base i^positiveLift v i) ↔ v=0 := by
  rw [prime_product_power_iff prime distinct]
  constructor
  · intro h
    funext i
    simpa [positiveLift] using (ZMod.natCast_eq_zero_iff _ _).mpr (h i)
  · rintro rfl i
    simp [positiveLift]

/-- A nonzero kernel vector supplies a positive product of the distinct
generating primes that has roots at every test prime but no natural root. -/
theorem singular_local_nonpower (M : SupportCharacterMatrix r ι κ base)
    (prime : ∀ i, (base i).Prime) (distinct : Function.Injective base)
    (singular : ¬ Function.Injective M.matrix.mulVec) :
    ∃ e : ι → ℕ, (∀ i, 0 < e i) ∧
      (∀ j, ∀ (_hq : Fact (M.prime j).Prime), ∃ z : ℤ_[M.prime j],
        z^r=((∏ i,base i^e i : ℕ) : ℤ_[M.prime j])) ∧
      ¬∃ c : ℕ, c^r=∏ i,base i^e i := by
  classical
  have non : ¬ ∀ v, M.matrix.mulVec v=0 → v=0 := by
    intro h
    exact singular (LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr h))
  push Not at non
  obtain ⟨v,ker,nz⟩ := non
  refine ⟨positiveLift v,fun i => Nat.add_pos_right _ hr.out.pos,(M.kernel_iff_padic_roots _).mp ?_,
    fun g => nz ((lifted_product_power_iff_zero prime distinct v).mp g)⟩
  rwa [lift_cast]

/-- The local tests detect ordinary powers on every product with this
exact prime support if and only if the character matrix is injective. -/
theorem injective_iff_uniform_reconstruction (M : SupportCharacterMatrix r ι κ base)
    (prime : ∀ i, (base i).Prime) (distinct : Function.Injective base) :
    Function.Injective M.matrix.mulVec ↔
      ∀ e : ι → ℕ, (∀ i, 0 < e i) →
      (∀ j, ∀ (_hq : Fact (M.prime j).Prime), ∃ z : ℤ_[M.prime j],
        z^r=((∏ i,base i^e i : ℕ) : ℤ_[M.prime j])) →
      ∃ c : ℕ, c^r=∏ i,base i^e i := by
  constructor
  · intro inj e _ h
    exact ⟨_,(M.global_power_of_injective inj e
      ((M.kernel_iff_local_powers e).mp ((M.kernel_iff_padic_roots e).mpr h))).2⟩
  · intro uniform
    by_contra bad
    obtain ⟨e,ep,roots,none⟩ := M.singular_local_nonpower prime distinct bad
    exact none (uniform e ep roots)

/-- The number of locally admissible exponent classes is determined
exactly by the rank of the matrix of characters. -/
theorem card_locally_admissible_classes (M : SupportCharacterMatrix r ι κ base) :
    Nat.card {v : ι → ZMod r // ∀ j, ∀ (_hq : Fact (M.prime j).Prime),
      ∃ z : ℤ_[M.prime j], z^r=((∏ i,base i^positiveLift v i : ℕ) : ℤ_[M.prime j])} =
    r^(Fintype.card ι - Module.finrank (ZMod r) (LinearMap.range M.matrix.mulVecLin)) := by
  classical
  let L := M.matrix.mulVecLin
  have ident (v : ι → ZMod r) := M.kernel_iff_padic_roots (positiveLift v)
  have equiv := Equiv.subtypeEquivRight (fun v => by
    simpa only [lift_cast] using (ident v).symm)
  change Nat.card _ = _
  have card : Nat.card {v : ι → ZMod r // M.matrix.mulVec v=0} =
      r^Module.finrank (ZMod r) (LinearMap.ker L) := by
    change Nat.card (LinearMap.ker L) = _
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod r),ZMod.card]
  have ranks := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at ranks
  exact (Nat.card_congr equiv).trans (card.trans (congrArg (r^·) (by dsimp [L] at *; omega)))

end SupportCharacterMatrix
end BealLayers.LocalGlobal

/- The private Barlow–Abel and first-case lemmas below are taken from
Left to Solve, BealConjecture.beal_conjecture.R3.H3.R2, by @noaholland. -/

namespace BealLayers.LocalGlobal.Germain

/-- The cofactor of y + z in y ^ p + z ^ p, and its residue modulo y + z. -/
private lemma cofactor {p : ℕ} (hodd : Odd p) (y z : ℤ) :
    ∃ φ : ℤ, y ^ p + z ^ p = (y + z) * φ ∧ (y + z) ∣ φ - (p : ℤ) * y ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul y (-z) p
    rw [Odd.neg_pow hodd z, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)) - (p : ℤ) * y ^ (p - 1)
        = ∑ i ∈ Finset.range p, (y ^ i * (-z) ^ (p - 1 - i) - y ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : y ^ (p - 1) = y ^ i * y ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-z) - y ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : y + z ∣ (-z) - y := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

/-- Barlow-Abel relation: if u ^ p + v ^ p + w ^ p = 0 with u, v coprime and p not dividing w,
then u + v is a p-th power and so is the cofactor, which is p * u ^ (p - 1) modulo u + v. -/
private lemma barlow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w : ℤ} (huv : IsCoprime u v)
    (h : u ^ p + v ^ p + w ^ p = 0) (hw : ¬ (p : ℤ) ∣ w) :
    ∃ a α : ℤ, u + v = a ^ p ∧ (u + v) ∣ α ^ p - (p : ℤ) * u ^ (p - 1) := by
  obtain ⟨φ, hφ, hdiv⟩ := cofactor hodd u v
  have hprod : (u + v) * φ = (-w) ^ p := by
    rw [Odd.neg_pow hodd, ← hφ]
    linear_combination h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnp : ¬ (p : ℤ) ∣ u + v := by
    intro hd
    have h1 : (p : ℤ) ∣ (-w) ^ p := by
      rw [← hprod]
      exact Dvd.dvd.mul_right hd φ
    exact hw ((dvd_neg).mp (hpZ.dvd_of_dvd_pow h1))
  have hcop : IsCoprime (u + v) φ := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, -⟩
      exact hnp (by rw [h1]; exact dvd_zero _)
    · intro l hl hl1 hl2
      have h3 : l ∣ (p : ℤ) * u ^ (p - 1) := by
        have h4 := dvd_sub hl2 (hl1.trans hdiv)
        rwa [sub_sub_cancel] at h4
      rcases hl.dvd_or_dvd h3 with h4 | h4
      · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp h4
        exact hnp (hassoc.dvd_iff_dvd_left.mp hl1)
      · have hu : l ∣ u := hl.dvd_of_dvd_pow h4
        have hv : l ∣ v := by
          have h5 := dvd_sub hl1 hu
          rwa [add_sub_cancel_left] at h5
        exact hl.not_isUnit (huv.isUnit_of_dvd' hu hv)
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
  obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd hprod
  refine ⟨a, α, ha, ?_⟩
  rw [← hα]
  exact hdiv

/-- Modulo q = 2 p + 1 a p-th power is 0, 1 or -1. -/
private lemma pow_trichotomy {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hq : q = 2 * p + 1) (t : ZMod q) :
    t ^ p = 0 ∨ t ^ p = 1 ∨ t ^ p = -1 := by
  by_cases ht : t = 0
  · left
    rw [ht]
    exact zero_pow hp0
  · right
    have h1 : t ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have h2 : q - 1 = p * 2 := by omega
    rw [h2, pow_mul] at h1
    exact sq_eq_one_iff.mp h1

private lemma three_ne {q : ℕ} (hq : 3 < q) : (3 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h4 := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Three residues among 0, 1, -1 with sum 0 modulo a prime above 3: one of them is 0. -/
private lemma sum_three {q : ℕ} [Fact q.Prime] (h3 : (3 : ZMod q) ≠ 0) {e1 e2 e3 : ZMod q}
    (he1 : e1 = 0 ∨ e1 = 1 ∨ e1 = -1) (he2 : e2 = 0 ∨ e2 = 1 ∨ e2 = -1)
    (he3 : e3 = 0 ∨ e3 = 1 ∨ e3 = -1) (hs : e1 + e2 + e3 = 0) :
    e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
  by_contra hcon
  have n1 : e1 ≠ 0 := fun h0 => hcon (Or.inl h0)
  have n2 : e2 ≠ 0 := fun h0 => hcon (Or.inr (Or.inl h0))
  have n3 : e3 ≠ 0 := fun h0 => hcon (Or.inr (Or.inr h0))
  rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl <;>
    rcases he3 with rfl | rfl | rfl <;>
    first
      | exact absurd rfl n1
      | exact absurd rfl n2
      | exact absurd rfl n3
      | exact h3 (by linear_combination hs)
      | exact h3 (by linear_combination (-1 : ZMod q) * hs)
      | exact h1 (by linear_combination hs)
      | exact h1 (by linear_combination (-1 : ZMod q) * hs)

private lemma not_both_zero {q : ℕ} [Fact q.Prime] {x z : ℤ} (h : IsCoprime x z)
    (hx : (x : ZMod q) = 0) (hz : (z : ZMod q) = 0) : False := by
  obtain ⟨u, v, huv⟩ := h
  have hc := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at hc
  rw [hx, hz] at hc
  simp at hc

/-- Sophie Germain's argument for an auxiliary prime q with properties (A) and (B), once q is
known to divide x. -/
private lemma core {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hx : (x : ZMod q) = 0) : False := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨a, α, ha, hα⟩ := barlow hp hodd hyz (by linear_combination h) hpx
  obtain ⟨b, -, hb, -⟩ := barlow hp hodd hxz.symm (by linear_combination h) hpy
  obtain ⟨c, -, hc, -⟩ := barlow hp hodd hxy h hpz
  have ha' : (y : ZMod q) + (z : ZMod q) = (a : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) ha
  have hb' : (z : ZMod q) + (x : ZMod q) = (b : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hb
  have hc' : (x : ZMod q) + (y : ZMod q) = (c : ZMod q) ^ p := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hc
  rw [hx, add_zero] at hb'
  rw [hx, zero_add] at hc'
  have hy0 : (y : ZMod q) ≠ 0 := fun h0 => not_both_zero hxy hx h0
  have hz0 : (z : ZMod q) ≠ 0 := fun h0 => not_both_zero hxz hx h0
  have hsum : (c : ZMod q) ^ p + (b : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [Odd.neg_pow hodd, ← hc', ← hb', ← ha']
    ring
  have hc0 : (c : ZMod q) ≠ 0 := by
    intro t
    apply hy0
    rw [hc', t, zero_pow hp0]
  have hyz0 : (y : ZMod q) + (z : ZMod q) = 0 := by
    rcases hA _ _ _ hsum with t | t | t
    · exact absurd t hc0
    · exfalso
      apply hz0
      rw [hb', t, zero_pow hp0]
    · rw [ha', neg_eq_zero.mp t, zero_pow hp0]
  obtain ⟨k, hk⟩ := hα
  have hk' : (α : ZMod q) ^ p - (p : ZMod q) * (y : ZMod q) ^ (p - 1)
      = ((y : ZMod q) + (z : ZMod q)) * (k : ZMod q) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hk
  rw [hyz0, zero_mul] at hk'
  have hαp : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := sub_eq_zero.mp hk'
  have hd0 : ((c : ZMod q) ^ (p - 1)) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hc0)
  have hy1 : (y : ZMod q) ^ (p - 1) = ((c : ZMod q) ^ (p - 1)) ^ p := by
    rw [hc', ← pow_mul, ← pow_mul, mul_comm]
  apply hB ((α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹)
  rw [mul_pow, inv_pow, hαp, hy1]
  exact mul_inv_cancel_right₀ hd0 _

/-- The Sophie Germain criterion: if an auxiliary prime q satisfies (A) and (B), then
x ^ p + y ^ p + z ^ p = 0 with pairwise coprime integers forces p to divide x * y * z. -/
private theorem criterion {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hodd : Odd p)
    (hA : ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0)
    (hB : ∀ t : ZMod q, t ^ p ≠ (p : ZMod q))
    {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hcon
  have hpx : ¬ (p : ℤ) ∣ x := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_right hd y) z)
  have hpy : ¬ (p : ℤ) ∣ y := fun hd => hcon (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd x) z)
  have hpz : ¬ (p : ℤ) ∣ z := fun hd => hcon (Dvd.dvd.mul_left hd (x * y))
  have hc := congrArg (Int.cast : ℤ → ZMod q) h
  push_cast at hc
  rcases hA _ _ _ hc with t | t | t
  · exact core hp hodd hA hB h hxy hyz hxz hpx hpy hpz t
  · exact core hp hodd hA hB (by linear_combination h) hyz hxz.symm hxy.symm hpy hpz hpx t
  · exact core hp hodd hA hB (by linear_combination h) hxz.symm hxy hyz.symm hpz hpx hpy t

/-- Property (A) for q = 2 p + 1. -/
private lemma germain_A {p q : ℕ} [Fact q.Prime] (hp0 : p ≠ 0) (hp3 : 3 ≤ p) (hq : q = 2 * p + 1) :
    ∀ e1 e2 e3 : ZMod q, e1 ^ p + e2 ^ p + e3 ^ p = 0 → e1 = 0 ∨ e2 = 0 ∨ e3 = 0 := by
  intro e1 e2 e3 hs
  have h3 : (3 : ZMod q) ≠ 0 := three_ne (by omega)
  rcases sum_three h3 (pow_trichotomy hp0 hq e1) (pow_trichotomy hp0 hq e2)
    (pow_trichotomy hp0 hq e3) hs with t | t | t
  · exact Or.inl ((pow_eq_zero_iff hp0).mp t)
  · exact Or.inr (Or.inl ((pow_eq_zero_iff hp0).mp t))
  · exact Or.inr (Or.inr ((pow_eq_zero_iff hp0).mp t))

/-- Property (B) for q = 2 p + 1. -/
private lemma germain_B {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q = 2 * p + 1) :
    ∀ t : ZMod q, t ^ p ≠ (p : ZMod q) := by
  intro s hαp
  rcases pow_trichotomy hp.ne_zero hq s with t | t | t
  · rw [t] at hαp
    have h0 : ((p : ℕ) : ZMod q) = 0 := hαp.symm
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd hp.pos h0
    omega
  · rw [t] at hαp
    have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, ← hαp, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd (by omega) h0
    omega
  · rw [t] at hαp
    have h0 : ((p + 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, ← hαp]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h4 := Nat.le_of_dvd (by omega) h0
    omega
/-- In a ^ m + b ^ n = c ^ k with a, b coprime, the base c is coprime to a and to b. -/
private lemma coprime_third {a b c m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hab : a.Coprime b) (he : a ^ m + b ^ n = c ^ k) : a.Coprime c ∧ b.Coprime c := by
  have hNo {l : ℕ} (hl : l.Prime) (ha : l ∣ a) (hb : l ∣ b) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, ha, hb⟩) hab
  constructor
  · apply Nat.coprime_of_dvd
    intro l hl ha hc
    have hA : l ∣ a ^ m := dvd_pow ha hm
    have hC : l ∣ a ^ m + b ^ n := by
      rw [he]
      exact dvd_pow hc hk
    have hB := (Nat.dvd_add_right hA).mp hC
    exact hNo hl ha (hl.dvd_of_dvd_pow hB)
  · apply Nat.coprime_of_dvd
    intro l hl hb hc
    have hB : l ∣ b ^ n := dvd_pow hb hn
    have hC : l ∣ a ^ m + b ^ n := by
      rw [he]
      exact dvd_pow hc hk
    have hA := (Nat.dvd_add_left hB).mp hC
    exact hNo hl (hl.dvd_of_dvd_pow hA) hb

/-- On a primitive signed Fermat triple, an odd exponent prime which
divides a specified coordinate must divide that same coordinate twice. -/
theorem fermat_divisible_coordinate_square {p : ℕ} {x y z : ℤ}
    (hp : p.Prime) (po : Odd p) (xy : IsCoprime x y) (xz : IsCoprime x z)
    (eq : x^p + y^p + z^p = 0) (px : (p : ℤ) ∣ x) : (p : ℤ)^2 ∣ x := by
  let : Fact p.Prime := ⟨hp⟩
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have py : ¬(p : ℤ) ∣ y := fun h => pp.not_isUnit (xy.isUnit_of_dvd' px h)
  have pz : ¬(p : ℤ) ∣ z := fun h => pp.not_isUnit (xz.isUnit_of_dvd' px h)
  obtain ⟨a,_,ha,_⟩ := barlow hp po xy eq pz
  obtain ⟨b,_,hb,_⟩ := barlow hp po xz (by linear_combination eq) py
  have zeroX := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr px
  have linear : (y : ZMod p) + (z : ZMod p) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod p) eq
    push_cast at e
    simpa only [ZMod.pow_card,zeroX,zero_add] using e
  have pd : (p : ℤ) ∣ y + z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact linear)
  have p3 : 3 ≤ p := by
    have ne := po.not_two_dvd_nat
    have := hp.two_le
    by_contra h
    obtain rfl : p = 2 := by omega
    exact ne dvd_rfl
  have psq : (p : ℤ)^2 ∣ y + z := by
    by_contra h
    have val : emultiplicity (p : ℤ) (y+z) = (1:ℕ) :=
      emultiplicity_eq_coe.mpr ⟨by simpa using pd, h⟩
    have ed : emultiplicity (p : ℤ) (y^p + z^p) = 2 := by
      have e := emultiplicity_pow_prime_sub_pow_prime pp po
        (show (p : ℤ) ∣ y - -z by simpa using pd) py
      simpa [po.neg_pow,val,one_add_one_eq_two] using e
    have big : (p : ℤ)^3 ∣ y^p + z^p := by
      rw [show y^p+z^p = -(x^p) by linarith, dvd_neg]
      exact (pow_dvd_pow (p:ℤ) p3).trans (pow_dvd_pow_of_dvd px _)
    have low := pow_dvd_iff_le_emultiplicity.mp big
    rw [ed] at low
    norm_num at low
  have pa : (p : ℤ) ∣ a+b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have he := congrArg (Int.cast : ℤ → ZMod p) ha
    have hf := congrArg (Int.cast : ℤ → ZMod p) hb
    push_cast at he hf ⊢
    simp only [ZMod.pow_card,zeroX,zero_add] at he hf
    simpa [←he,←hf] using linear
  obtain ⟨g,hg,gr⟩ := cofactor po a b
  have pg : (p : ℤ) ∣ g := by
    obtain ⟨j,hj⟩ := pa.trans gr
    exact ⟨a^(p-1)+j,by linear_combination hj⟩
  have bigSum : (p : ℤ)^2 ∣ a^p+b^p := by
    rw [hg,pow_two]
    exact mul_dvd_mul pa pg
  have twoX : (p : ℤ)^2 ∣ 2*x := by
    rw [show 2*x = a^p+b^p-(y+z) by linear_combination ha+hb]
    exact dvd_sub bigSum psq
  have co : IsCoprime (p : ℤ) (2:ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr po)
  exact (co.pow_left).dvd_of_dvd_mul_left twoX

/-- The auxiliary prime divides some base and the square of the exponent
prime divides some base of every primitive Fermat triple. The two bases
may differ. -/
theorem sophie_germain_square_and_auxiliary {p A B C : ℕ}
    (hp : p.Prime) (pg : 3 ≤ p) (hq : (2*p+1).Prime) (co : A.Coprime B)
    (eq : A^p + B^p = C^p) :
    (p^2∣A ∨ p^2∣B ∨ p^2∣C) ∧ (2*p+1∣A ∨ 2*p+1∣B ∨ 2*p+1∣C) := by
  let q := 2*p+1
  let : Fact q.Prime := ⟨hq⟩
  have po := hp.odd_of_ne_two (by omega)
  obtain ⟨ac,bc⟩ := coprime_third hp.ne_zero hp.ne_zero hp.ne_zero co eq
  have xy := Nat.isCoprime_iff_coprime.mpr co
  have xz := (Nat.isCoprime_iff_coprime.mpr ac).neg_right
  have yz := (Nat.isCoprime_iff_coprime.mpr bc).neg_right
  have signed : (A : ℤ)^p + (B : ℤ)^p + (-(C:ℤ))^p = 0 := by
    rw [po.neg_pow]
    have e : (A : ℤ)^p + (B : ℤ)^p = (C : ℤ)^p := by exact_mod_cast eq
    linear_combination e
  have aux := germain_A (q:=q) hp.ne_zero pg rfl
  have mark := criterion hp po aux (germain_B hp pg rfl) signed xy yz xz
  have pp := Nat.prime_iff_prime_int.mp hp
  constructor
  · rcases pp.dvd_or_dvd mark with ab|c
    · rcases pp.dvd_or_dvd ab with a|b
      · left
        exact_mod_cast fermat_divisible_coordinate_square hp po xy xz signed a
      · right; left
        exact_mod_cast fermat_divisible_coordinate_square hp po xy.symm yz
          (by linear_combination signed) b
    · right; right
      exact_mod_cast (dvd_neg.mp (fermat_divisible_coordinate_square hp po xz.symm yz.symm
        (by linear_combination signed) c))
  · have reduce := congrArg (Int.cast : ℤ → ZMod q) signed
    push_cast at reduce
    rcases aux _ _ _ reduce with a|b|c
    · exact Or.inl ((ZMod.natCast_eq_zero_iff ..).mp a)
    · exact Or.inr (Or.inl ((ZMod.natCast_eq_zero_iff ..).mp b))
    · exact Or.inr (Or.inr ((ZMod.natCast_eq_zero_iff ..).mp (neg_eq_zero.mp c)))

end BealLayers.LocalGlobal.Germain

namespace BealLayers.LocalGlobal

/-- For products of distinct prime bases, existence of the ordinary
positive root and equality to every selected p-adic branch have explicit
and separately checkable exponent and residue conditions. -/
theorem prescribed_support_branches_iff {ι κ : Type*} [Fintype ι] {r : ℕ}
    [hr : Fact r.Prime] {b : ι → ℕ} (M : SupportCharacterMatrix r ι κ b)
    (prime : ∀ i, (b i).Prime) (distinct : Function.Injective b) (e : ι → ℕ)
    (z : (j : κ) → (_h : Fact (M.prime j).Prime) → ℤ_[M.prime j])
    (roots : ∀ j, ∀ (h : Fact (M.prime j).Prime),
      (z j h)^r=((∏ i,b i^e i : ℕ) : ℤ_[M.prime j])) :
    let B := ∏ i,b i^(e i/r)
    (∃ c : ℕ, 0<c ∧ c^r=∏ i,b i^e i ∧
      ∀ j, ∀ (h : Fact (M.prime j).Prime), z j h=(c:ℤ_[M.prime j])) ↔
    (∀ i, r ∣ e i) ∧ ∀ j, ∀ (h : Fact (M.prime j).Prime), PadicInt.toZMod (z j h)=(B:ZMod (M.prime j)) := by
  intro B
  have rebuild (dv : ∀ i,r ∣ e i) : B^r=∏ i,b i^e i := by
    dsimp [B]
    rw [←Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [←pow_mul,Nat.div_mul_cancel (dv i)]
  have bp : 0<B := Finset.prod_pos fun i _ => pow_pos (prime i).pos _
  constructor
  · rintro ⟨c,_,cr,selections⟩
    have dv := (prime_product_power_iff prime distinct e r).mp ⟨c,cr⟩
    have cb : c=B := Nat.pow_left_injective hr.out.ne_zero (cr.trans (rebuild dv).symm)
    exact ⟨dv,fun j h => by rw [selections j h,cb,map_natCast]⟩
  · rintro ⟨dv,selected⟩
    refine ⟨B,bp,rebuild dv,?_⟩
    intro j hq
    let q := M.prime j
    have qgt := (M.prime_isPrime j).two_le
    have dr : r ∣ M.prime j-1 := (M.index_eq j) ▸ dvd_mul_right r _
    have rle := Nat.le_of_dvd (by omega : 0 < M.prime j-1) dr
    have unit : (B : ZMod q) ≠ 0 := by
      dsimp [B,q]
      push_cast
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (M.base_ne_zero j i)
    have rb : (B : ZMod q)^r=((∏ i,b i^e i : ℕ) : ZMod q) := by
      simpa only [Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod q)) (rebuild dv)
    have ib : (B : ℤ_[M.prime j])^r=((∏ i,b i^e i : ℕ) : ℤ_[M.prime j]) := by exact_mod_cast rebuild dv
    obtain ⟨w,_,unique⟩ := tame_power_residue_lift (q:=M.prime j)
      (Nat.not_dvd_of_pos_of_lt hr.out.pos (by omega)) unit rb
    exact (unique (z j hq) ⟨roots j hq,selected j hq⟩).trans
      (unique (B:ℤ_[M.prime j]) ⟨ib,map_natCast _ _⟩).symm

/-- Once both summands have ordinary r-th roots, the Sophie Germain
divisibilities lift to the original summands or their sum. -/
theorem pure_summands_germain_marks {X Y C r : ℕ} (rr : r.Prime) (rg : 3 ≤ r)
    (safe : (2*r+1).Prime) (co : X.Coprime Y) (eq : X+Y=C^r)
    (hx : ∃ a : ℕ, a^r=X) (hy : ∃ b : ℕ, b^r=Y) :
    (r^(2*r)∣X ∨ r^(2*r)∣Y ∨ r^(2*r)∣X+Y) ∧
    ((2*r+1)^r∣X ∨ (2*r+1)^r∣Y ∨ (2*r+1)^r∣X+Y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have ab : a.Coprime b := (co.coprime_dvd_left (dvd_pow_self _ rr.ne_zero)).coprime_dvd_right
    (dvd_pow_self _ rr.ne_zero)
  obtain ⟨sq,mark⟩ := Germain.sophie_germain_square_and_auxiliary rr rg safe ab eq
  have transfer {s : ℕ} (h : s∣a ∨ s∣b ∨ s∣C) :
      s^r∣a^r ∨ s^r∣b^r ∨ s^r∣a^r+b^r := by
    rw [eq]
    rcases h with lo|mid|hi
    · exact Or.inl (pow_dvd_pow_of_dvd lo r)
    · exact Or.inr (Or.inl (pow_dvd_pow_of_dvd mid r))
    · exact Or.inr (Or.inr (pow_dvd_pow_of_dvd hi r))
  exact ⟨by simpa only [←pow_mul] using transfer sq,transfer mark⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
namespace SupportCharacterMatrix

/-- Characters at primes dividing the opposite summand can be evaluated
without factoring the sum or being supplied local roots. -/
theorem recover_from_opposite_support {ι κ : Type*} [Fintype ι] {r Y C : ℕ}
    {b : ι → ℕ} (M : SupportCharacterMatrix r ι κ b) (e : ι → ℕ)
    (opposite : ∀ j, M.prime j ∣ Y) (eq : (∏ i,b i^e i)+Y=C^r)
    (injective : Function.Injective M.matrix.mulVec) :
    (∀ i,r ∣ e i) ∧ (∏ i,b i^(e i/r))^r=∏ i,b i^e i := by
  apply M.global_power_of_injective injective e
  intro j
  have vanish := (ZMod.natCast_eq_zero_iff Y (M.prime j)).mpr (opposite j)
  exact ⟨C,by
    simpa only [Nat.cast_add,Nat.cast_pow,vanish,add_zero] using
      congrArg (fun n : ℕ => (n : ZMod (M.prime j))) eq.symm⟩

/-- Two injective character matrices on opposite prime supports force
the high prime powers on the actual summands or their sum. -/
theorem opposite_support_germain_marks {ι κ ι' κ' : Type*} [Fintype ι] [Fintype ι']
    {r C : ℕ} {b : ι → ℕ} {d : ι' → ℕ} (M : SupportCharacterMatrix r ι κ b)
    (L : SupportCharacterMatrix r ι' κ' d) (e : ι → ℕ) (f : ι' → ℕ)
    (rr : r.Prime) (rg : 3 ≤ r) (safe : (2*r+1).Prime)
    (injM : Function.Injective M.matrix.mulVec) (injL : Function.Injective L.matrix.mulVec) :
    let X := ∏ i,b i^e i
    let Y := ∏ i,d i^f i
    (∀ j,M.prime j ∣ Y) → (∀ j,L.prime j ∣ X) → X.Coprime Y → X+Y=C^r →
    (r^(2*r)∣X ∨ r^(2*r)∣Y ∨ r^(2*r)∣X+Y) ∧
    ((2*r+1)^r∣X ∨ (2*r+1)^r∣Y ∨ (2*r+1)^r∣X+Y) := by
  intro X Y qy qx co eq
  exact pure_summands_germain_marks rr rg safe co eq
    ⟨_,(M.recover_from_opposite_support e qy eq injM).2⟩
    ⟨_,(L.recover_from_opposite_support f qx ((Nat.add_comm Y X).trans eq) injL).2⟩

end SupportCharacterMatrix
end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal.SupportCharacterMatrix

variable {r : ℕ} [hr : Fact r.Prime] {ι κ κ' : Type*} [Fintype ι] {b : ι → ℕ}

/-- Using at least one row at every prime of an injective matrix preserves
injectivity, irrespective of the chosen row generators. -/
theorem injective_of_place_cover (M : SupportCharacterMatrix r ι κ b)
    (N : SupportCharacterMatrix r ι κ' b) (inj : Function.Injective M.matrix.mulVec)
    (cover : ∀ j, ∃ t, N.prime t = M.prime j) : Function.Injective N.matrix.mulVec := by
  change Function.Injective N.matrix.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  let e (i : ι) := (v i).val
  have cast : (fun i => (e i : ZMod r)) = v := by ext i; simp [e]
  have localN := (N.kernel_iff_local_powers e).mp (cast ▸ hv)
  have kerM := (M.kernel_iff_local_powers e).mpr (by
    intro j
    obtain ⟨t,ht⟩ := cover j
    let rootsAt (q : ℕ) : Prop :=
      ∃ x : ZMod q, x ^ r = ((∏ i, b i ^ e i : ℕ) : ZMod q)
    exact Eq.mp (congrArg rootsAt ht) (localN t))
  rw [cast] at kerM
  exact inj (kerM.trans M.matrix.mulVec_zero.symm)

/-- The number of distinct test primes, counting repeated rows only
once, is at least the number of exponent coordinates of an injective matrix. -/
theorem card_le_distinct_test_primes [Fintype κ] (M : SupportCharacterMatrix r ι κ b)
    (inj : Function.Injective M.matrix.mulVec) :
    Fintype.card ι ≤ (Finset.univ.image M.prime).card := by
  classical
  let S := Finset.univ.image M.prime
  have rep (x : S) : ∃ j, M.prime j = x.val := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp x.property
    exact ⟨j,h⟩
  choose f hf using rep
  let N : SupportCharacterMatrix r ι S b :=
    ⟨fun x => M.prime (f x), fun x => M.prime_isPrime (f x),
      fun x => M.coindex (f x), fun x => M.index_eq (f x),
      fun x => M.generator (f x), fun x => M.generator_order (f x),
      fun x => M.coefficient (f x), fun x => M.evaluate (f x)⟩
  have injN := M.injective_of_place_cover N inj (by
    intro j
    let x : S := ⟨M.prime j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    exact ⟨x,hf x⟩)
  have cnt := Fintype.card_le_of_injective N.matrix.mulVec injN
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at cnt
  exact (Nat.pow_le_pow_iff_right hr.out.one_lt).mp cnt

private theorem image_subset_of_covered {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : σ → ℕ} {g : τ → ℕ} (h : ∀ j, ∃ i, f j = g i) :
    Finset.univ.image f ⊆ Finset.univ.image g := by
  intro n hn
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨i,hi⟩ := h j
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩

/-- When the test primes of each injective matrix come from the other
support, both supports have the same size. Every generating base must
itself appear as a test prime and be congruent to one modulo r. -/
theorem opposite_place_saturation {ι' : Type*} [Fintype ι'] [Fintype κ] [Fintype κ']
    {d : ι' → ℕ} (M : SupportCharacterMatrix r ι κ b)
    (L : SupportCharacterMatrix r ι' κ' d)
    (injM : Function.Injective M.matrix.mulVec) (injL : Function.Injective L.matrix.mulVec)
    (insideM : ∀ j, ∃ i, M.prime j = d i) (insideL : ∀ j, ∃ i, L.prime j = b i) :
    Fintype.card ι = Fintype.card ι' ∧
    (∀ i, ∃ j, L.prime j = b i) ∧ (∀ i, ∃ j, M.prime j = d i) ∧
    (∀ i, r ∣ b i - 1) ∧ (∀ i, r ∣ d i - 1) := by
  classical
  have subM := image_subset_of_covered (f:=M.prime) (g:=d) insideM
  have subL := image_subset_of_covered (f:=L.prime) (g:=b) insideL
  have m0 := M.card_le_distinct_test_primes injM
  have l0 := L.card_le_distinct_test_primes injL
  have m1 := Finset.card_le_card subM
  have l1 := Finset.card_le_card subL
  have bMax : (Finset.univ.image b).card ≤ Fintype.card ι := by
    simpa only [Finset.card_univ] using (Finset.card_image_le (f:=b) (s:=Finset.univ))
  have dMax : (Finset.univ.image d).card ≤ Fintype.card ι' := by
    simpa only [Finset.card_univ] using (Finset.card_image_le (f:=d) (s:=Finset.univ))
  have eqM := Finset.eq_of_subset_of_card_le subM (by omega)
  have eqL := Finset.eq_of_subset_of_card_le subL (by omega)
  have satB (i : ι) : ∃ j, L.prime j = b i := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp (eqL ▸ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
    exact ⟨j,h⟩
  have satD (i : ι') : ∃ j, M.prime j = d i := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp (eqM ▸ (Finset.mem_image_of_mem d (Finset.mem_univ i)))
    exact ⟨j,h⟩
  refine ⟨by omega,satB,satD,?_,?_⟩
  · intro i
    obtain ⟨j, hj⟩ := satB i
    rw [←hj, ←L.index_eq j]
    exact dvd_mul_right _ _
  · intro i
    obtain ⟨j, hj⟩ := satD i
    rw [←hj, ←M.index_eq j]
    exact dvd_mul_right _ _

end BealLayers.LocalGlobal.SupportCharacterMatrix

namespace BealLayers.LocalGlobal

private theorem power_lifts_one_digit {a b r : ℕ} (h : a ≡ b [MOD r]) :
    a^r ≡ b^r [MOD r^2] := by
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  have d := Nat.modEq_iff_dvd.mp h
  rw [← geom_sum₂_mul (b:ℤ) (a:ℤ) r, pow_two]
  exact mul_dvd_mul (dvd_geom_sum₂_self d) d

private theorem prime_of_supported_product {ι : Type*} [Fintype ι]
    {q : ℕ} (qq : q.Prime) {b : ι → ℕ} (primes : ∀ i,(b i).Prime) (e : ι → ℕ)
    (hit : q ∣ ∏ i,b i^e i) : ∃ i,q=b i := by
  obtain ⟨i,_,dv⟩ := (qq.prime.dvd_finsetProd_iff _).mp hit
  exact ⟨i,(Nat.prime_dvd_prime_iff_eq qq (primes i)).mp (qq.dvd_of_dvd_pow dv)⟩

private theorem product_one_at_index {ι : Type*} [Fintype ι] {b : ι → ℕ}
    {r : ℕ} (primes : ∀ i,(b i).Prime) (div : ∀ i,r∣b i-1) (e : ι → ℕ) :
    ∏ i,b i^e i ≡ 1 [MOD r] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  apply Finset.prod_eq_one
  intro i _
  have h := (Nat.modEq_iff_dvd' (primes i).one_le).mpr (div i)
  have bh : (b i : ZMod r)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h.symm
  simp [bh]

namespace SupportCharacterMatrix

/-- If the characters at the opposite prime supports are injective in
both directions, a primitive power sum can survive only at a base-two
Wieferich prime whose Sophie Germain auxiliary integer is composite. -/
theorem opposite_support_restriction {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {r C : ℕ}
    {b : ι → ℕ} {d : ι' → ℕ} (M : SupportCharacterMatrix r ι κ b)
    (L : SupportCharacterMatrix r ι' κ' d) (e : ι → ℕ) (f : ι' → ℕ)
    (primeB : ∀ i,(b i).Prime) (primeD : ∀ i,(d i).Prime)
    (injM : Function.Injective M.matrix.mulVec) (injL : Function.Injective L.matrix.mulVec)
    (rr : r.Prime) (rg : 3 ≤ r) :
    let X := ∏ i,b i^e i
    let Y := ∏ i,d i^f i
    X.Coprime Y → X+Y=C^r → (∀ j,M.prime j ∣ Y) → (∀ j,L.prime j ∣ X) →
    ¬(2*r+1).Prime ∧ 2^r ≡ 2 [MOD r^2] := by
  intro X Y co eq qy qx
  let : Fact r.Prime := ⟨rr⟩
  obtain ⟨_,_,_,bm,dm⟩ := opposite_place_saturation M L injM injL
    (fun j => prime_of_supported_product (M.prime_isPrime j) primeD f (qy j))
    (fun j => prime_of_supported_product (L.prime_isPrime j) primeB e (qx j))
  have mx : X ≡ 1 [MOD r] := product_one_at_index primeB bm e
  have my : Y ≡ 1 [MOD r] := product_one_at_index primeD dm f
  have mxy : X+Y ≡ 2 [MOD r] := mx.add my
  constructor
  · intro safe
    obtain ⟨mark,_⟩ := M.opposite_support_germain_marks L e f rr rg safe injM injL qy qx co eq
    have small {n k : ℕ} (h : n ≡ k [MOD r]) (kp : 0<k) (kg : k<r) :
        ¬r^(2*r)∣n := fun dv => (Nat.not_dvd_of_pos_of_lt kp kg)
          ((h.dvd_iff dvd_rfl).mp ((dvd_pow_self r (by have := rr.pos; omega : 2*r≠0)).trans dv))
    exact mark.elim (small mx (by decide) (by omega)) (fun h =>
      h.elim (small my (by decide) (by omega)) (small mxy (by decide) (by omega)))
  · obtain ⟨_,bx⟩ := M.recover_from_opposite_support e qy eq injM
    obtain ⟨_,dy⟩ := L.recover_from_opposite_support f qx ((Nat.add_comm Y X).trans eq) injL
    have mx2 : X ≡ 1 [MOD r^2] := by
      change (∏ i,b i^e i) ≡ 1 [MOD r^2]
      rw [←bx]
      simpa using power_lifts_one_digit (product_one_at_index primeB bm (fun i => e i/r))
    have my2 : Y ≡ 1 [MOD r^2] := by
      change (∏ i,d i^f i) ≡ 1 [MOD r^2]
      rw [←dy]
      simpa using power_lifts_one_digit (product_one_at_index primeD dm (fun i => f i/r))
    have c2 : C ≡ 2 [MOD r] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      have h := (ZMod.natCast_eq_natCast_iff ..).mpr (eq ▸ mxy : C^r ≡ 2 [MOD r])
      simpa only [Nat.cast_pow,ZMod.pow_card] using h
    exact (power_lifts_one_digit c2).symm.trans (eq ▸ mx2.add my2)

end SupportCharacterMatrix
end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open scoped Matrix

namespace SupportCharacterMatrix

variable {r t : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {base : ι → ℕ}

/-- A linear combination of character rows determines the residue of the
integer product at another modulus, even when the character kernel is nonzero. -/
theorem product_eq_one_of_row_combination (M : SupportCharacterMatrix r ι κ base)
    (weights : κ → ZMod r) (d e : ι → ℕ) {g : ZMod t} (gr : g^r = 1)
    (row : Matrix.vecMul weights M.matrix = fun i => (d i : ZMod r))
    (evaluate : ∀ i, (base i : ZMod t) = g^(d i))
    (ker : M.matrix.mulVec (fun i => (e i : ZMod r)) = 0) :
    ((∏ i, base i^e i : ℕ) : ZMod t) = 1 := by
  have vanishes := Matrix.dotProduct_mulVec weights M.matrix (fun i => (e i : ZMod r))
  rw [ker,dotProduct_zero,row] at vanishes
  have h : (∑ i, (d i : ZMod r) * (e i : ZMod r)) = 0 := vanishes.symm
  simp only [←Nat.cast_mul,←Nat.cast_sum,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k,hk⟩ := h
  push_cast
  calc
    ∏ i, (base i : ZMod t)^e i = ∏ i, g^(d i * e i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [evaluate,pow_mul]
    _ = g^(∑ i, d i * e i) := Finset.prod_pow_eq_pow_sum ..
    _ = 1 := by rw [hk,pow_mul,gr,one_pow]

/-- If every row prime divides the other base, the putative integer
solution lies in the character kernel. A row combination transferring
the product to one at an auxiliary modulus gives the final obstruction. -/
theorem row_combination_excludes_sum (M : SupportCharacterMatrix r ι κ base)
    (weights : κ → ZMod r) (d e : ι → ℕ) {B C n : ℕ} (np : 0 < n)
    (supports : ∀ j, M.prime j ∣ B) {g : ZMod t} (gr : g^r = 1)
    (row : Matrix.vecMul weights M.matrix = fun i => (d i : ZMod r))
    (evaluate : ∀ i, (base i : ZMod t) = g^(d i))
    (other : (B : ZMod t) = 1) (two : ¬ ∃ u : ZMod t, u^r = 2) :
    (∏ i, base i^e i) + B^n ≠ C^r := by
  intro eq
  have ker := (M.kernel_iff_local_powers e).mpr (by
    intro j
    refine ⟨C,?_⟩
    have ez := congrArg (fun x : ℕ => (x : ZMod (M.prime j))) eq
    simpa only [Nat.cast_add,Nat.cast_pow,(ZMod.natCast_eq_zero_iff ..).mpr (supports j),
      zero_pow np.ne',add_zero] using ez.symm)
  have eqone := M.product_eq_one_of_row_combination weights d e gr row evaluate ker
  have final := congrArg (fun x : ℕ => (x : ZMod t)) eq
  exact two ⟨C,by simpa only [Nat.cast_add,Nat.cast_pow,eqone,other,one_pow,
    one_add_one_eq_two] using final.symm⟩

end SupportCharacterMatrix

private theorem class899_residues {A : ℕ} (a : A ≡ 899 [MOD 4577]) :
    (A : ZMod 23) = 2 ∧ (A : ZMod 199) = 103 := by
  have red {q : ℕ} (d : q∣4577) : (A : ZMod q) = (899 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (a.of_dvd d)
  exact ⟨(red (by decide : 23∣4577)).trans (by decide),
    (red (by decide : 199∣4577)).trans (by decide)⟩

/-- An arbitrary finite collection of independent exponents is excluded
on these progressions. The single character row constrains only their sum. -/
theorem progressions_finite_product_exclude_eleventh {ι : Type*} [Fintype ι]
    {base : ι → ℕ} {B C n : ℕ} (e : ι → ℕ)
    (a : ∀ i, base i ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) (np : 0 < n) :
    (∏ i, base i^e i) + B^n ≠ C^11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  let gen : (ZMod 23)ˣ := Units.mk0 4 (by decide)
  let M : SupportCharacterMatrix 11 ι Unit base :=
    { prime := fun _ => 23, prime_isPrime := fun _ => by decide,
      coindex := fun _ => 2, index_eq := fun _ => rfl,
      generator := fun _ => gen,
      generator_order := fun _ => orderOf_eq_prime (by apply Units.ext; decide)
        (by intro h; exact (by decide : (4 : ZMod 23) ≠ 1) (congrArg Units.val h)),
      coefficient := fun _ _ => 1,
      evaluate := fun _ i => by rw [(class899_residues (a i)).1]; decide }
  have rb {q : ℕ} (d : q∣4577) : (B : ZMod q) = (598 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (b.of_dvd d)
  refine M.row_combination_excludes_sum (fun _ => 1) (fun _ => 1) e np
    (fun _ => (ZMod.natCast_eq_zero_iff B 23).mp ((rb (by decide)).trans (by decide)))
    (g:=(103 : ZMod 199)) (by decide) ?_ ?_
    ((rb (by decide : 199∣4577)).trans (by decide)) ?_
  · funext i
    simp [M,Matrix.vecMul,dotProduct,SupportCharacterMatrix.matrix]
  · intro i
    simpa only [pow_one] using (class899_residues (a i)).2
  · rintro ⟨u,hu⟩
    have un : u ≠ 0 := by
      rintro rfl
      exact (by decide : (0 : ZMod 199) ≠ 2) (by simpa using hu)
    have last : (2 : ZMod 199)^18 = 1 := by
      rw [←hu,←pow_mul]
      exact ZMod.pow_card_sub_one_eq_one un
    exact (by decide : (2 : ZMod 199)^18 ≠ 1) last

/-- The two-column instance permits positive exponents (1,10) at the
row prime and (1,2) at the auxiliary prime, with explicit unit roots. -/
theorem two_column_progressions_have_separate_roots {A D B : ℕ}
    (a : A ≡ 899 [MOD 4577]) (d : D ≡ 899 [MOD 4577]) (b : B ≡ 598 [MOD 4577]) :
    (A : ZMod 23)*(D : ZMod 23)^10+(B : ZMod 23)^5 = (2 : ZMod 23)^11 ∧
    (A : ZMod 199)*(D : ZMod 199)^2+(B : ZMod 199)^5 = (41 : ZMod 199)^11 := by
  have rb {q : ℕ} (dq : q∣4577) : (B : ZMod q) = (598 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (b.of_dvd dq)
  obtain ⟨a23,a199⟩ := class899_residues a
  obtain ⟨d23,d199⟩ := class899_residues d
  exact ⟨by rw [a23,d23,rb (by decide : 23∣4577)]; decide,
    by rw [a199,d199,rb (by decide : 199∣4577)]; decide⟩

end BealLayers.LocalGlobal

/- The classical power-residue example of Trost (1934), associated with
the exceptional case of the Grunwald–Wang theorem. -/

namespace BealLayers.LocalGlobal

/-- At every odd prime, one of the square roots of 2, −2, or −1
supplies an eighth root of 16 in the residue field. -/
theorem wang_eighth_root_residue {q : ℕ} [hq : Fact q.Prime] (odd : q ≠ 2) :
    ∃ x : ZMod q, x ^ 8 = 16 := by
  have nd : ¬q ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp h)
  have two : (2 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
  by_cases hI : IsSquare (-1 : ZMod q)
  · obtain ⟨i,hi⟩ := hI
    have ii : i^2 = -1 := by simpa only [pow_two] using hi.symm
    have step : (1+i)^2 = 2*i := by linear_combination ii
    refine ⟨1+i, ?_⟩
    calc (1+i)^8 = ((1+i)^2)^4 := by ring
         _ = (2*i)^4 := by rw [step]
         _ = 16 := by rw [mul_pow, show i^4=(i^2)^2 by ring, ii]; norm_num
  by_cases h2 : IsSquare (2 : ZMod q)
  · obtain ⟨i,hi⟩ := h2
    have ii : i^2 = 2 := by simpa only [pow_two] using hi.symm
    exact ⟨i, by rw [show i^8=(i^2)^4 by ring, ii]; norm_num⟩
  have hneg : IsSquare (-2 : ZMod q) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr two)).mp
    rw [show (-2 : ZMod q) = (-1)*2 by ring, map_mul,
        quadraticChar_neg_one_iff_not_isSquare.mpr hI,
        quadraticChar_neg_one_iff_not_isSquare.mpr h2]
    norm_num
  obtain ⟨i,hi⟩ := hneg
  have ii : i^2 = -2 := by simpa only [pow_two] using hi.symm
  exact ⟨i, by rw [show i^8=(i^2)^4 by ring, ii]; norm_num⟩

/-- Sixteen has an exact eighth root among the q-adic units for every
odd prime q. -/
theorem wang_eighth_root_odd_padic {q : ℕ} [hq : Fact q.Prime] (odd : q ≠ 2) :
    ∃ z : ℤ_[q], IsUnit z ∧ z ^ 8 = 16 := by
  have nd (k : ℕ) : ¬ q ∣ 2^k := fun h =>
    odd ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp (hq.out.dvd_of_dvd_pow h))
  have n16 : ((16 : ℕ) : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 16 q).mp (nd 4)
  obtain ⟨x,hx⟩ := wang_eighth_root_residue odd
  have nx : x ≠ 0 := by intro h; rw [h,zero_pow (by decide : 8≠0)] at hx; exact n16 hx.symm
  obtain ⟨z,⟨hz,_⟩,_⟩ := tame_power_residue_lift (N:=16) (r:=8) (nd 3) nx hx
  have unit16 : IsUnit ((16 : ℕ) : ℤ_[q]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hq.out.coprime_iff_not_dvd.mpr (nd 4)))
  rw [←hz] at unit16
  exact ⟨z,(isUnit_pow_iff (by decide : 8≠0)).mp unit16,hz⟩

/-- Multiplying by any (8k)-th power leaves the dyadic valuation
congruent to 4k modulo 8k. -/
theorem wang_no_dyadic_root {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    ¬ ∃ z : ℤ_[2], z ^ (8*k) = (16 : ℤ_[2])^k * (s : ℤ_[2])^(8*k) := by
  rintro ⟨z, hz⟩
  have sn : (s : ℤ_[2]) ≠ 0 := by exact_mod_cast hs.ne'
  have v2 : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p (p:=2)
  have v := congrArg PadicInt.valuation hz
  rw [PadicInt.valuation_pow, PadicInt.valuation_mul (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ sn), show (16 : ℤ_[2])=2^4 by norm_num, PadicInt.valuation_pow,
    PadicInt.valuation_pow, v2, PadicInt.valuation_pow] at v
  have e : k * (8*z.valuation) = k * (4 + 8*(s : ℤ_[2]).valuation) := by
    linear_combination v
  have := Nat.eq_of_mul_eq_mul_left hk e
  omega

/-- For every index divisible by eight this family has exact integral
roots at all odd primes and lacks a root at two or in the natural numbers. -/
theorem wang_all_odd_places {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    (∀ q : ℕ, ∀ [_hq : Fact q.Prime], q ≠ 2 → ∃ z : ℤ_[q],
      z^(8*k) = (16 : ℤ_[q])^k * (s : ℤ_[q])^(8*k)) ∧
    (¬ ∃ z : ℤ_[2], z^(8*k) = (16 : ℤ_[2])^k * (s : ℤ_[2])^(8*k)) ∧
    ¬ ∃ n : ℕ, n^(8*k) = 16^k * s^(8*k) := by
  refine ⟨?_, wang_no_dyadic_root hk hs, ?_⟩
  · intro q hq odd
    obtain ⟨z,_,hz⟩ := wang_eighth_root_odd_padic odd
    exact ⟨z*(s:ℤ_[q]), by rw [mul_pow,pow_mul z, hz]⟩
  · rintro ⟨n, hn⟩
    exact wang_no_dyadic_root hk hs ⟨n, by exact_mod_cast hn⟩

/-- Even with arbitrarily many rows, every eighth-power character matrix
on the singleton prime base 2 kills the nonzero exponent class 4. -/
theorem wang_matrix_not_injective {κ : Type*}
    (M : SupportCharacterMatrix 8 Unit κ (fun _ => 2)) :
    M.matrix.mulVec (fun _ => (4 : ZMod 8)) = 0 ∧ ¬Function.Injective M.matrix.mulVec := by
  have ker := (M.kernel_iff_local_powers (fun _ => 4)).mpr (by
    intro j
    let : Fact (M.prime j).Prime := ⟨M.prime_isPrime j⟩
    have odd : M.prime j ≠ 2 := by
      intro he
      have hj := M.index_eq j
      rw [he] at hj
      omega
    simpa using wang_eighth_root_residue odd)
  refine ⟨ker, fun inj => ?_⟩
  have zero := congrFun (inj (ker.trans M.matrix.mulVec_zero.symm)) ()
  exact (by decide : (4 : ZMod 8) ≠ 0) zero

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R3.H3 := by
  constructor
  · intro X Y Z r rp rg co eq
    dsimp only
    have recover {strict : Bool} {T O : ℕ} (sum : T+O=Z^r) (c : ∃ n m : ℕ, ∃ (b e : Fin n → ℕ) (q h : Fin m → ℕ)
        (g : (j : Fin m) → (ZMod (q j))ˣ) (a : Fin m → Fin n → ℕ),
        T = ∏ i, b i ^ e i ∧ (∀ j, (q j).Prime) ∧ (∀ j, r * h j = q j - 1) ∧
        (∀ j, orderOf (g j) = r) ∧
        (∀ j i, (b i : ZMod (q j)) ^ h j = (g j : ZMod (q j)) ^ a j i) ∧
        Function.Injective (Matrix.mulVec (fun j i => (a j i : ZMod r))) ∧
        (strict=true → (∀ i, (b i).Prime) ∧ ∀ j, q j ∣ O) ∧
        ∀ j, q j ∣ O ∨ ∃ u : ZMod (q j), u ^ r = (T : ZMod (q j))) : ∃ D : ℕ, D^r=T := by
      obtain ⟨n,m,b,e,q,h,g,a,product,primes,index_eq,order,evaluate,inj,_,roots⟩ := c
      let M : BealLayers.LocalGlobal.SupportCharacterMatrix r (Fin n) (Fin m) b :=
        ⟨q,primes,h,index_eq,g,order,a,evaluate⟩
      subst T
      apply Exists.intro (∏ i,b i^(e i/r))
      apply (M.global_power_of_injective inj e ?_).2
      intro j
      rcases roots j with mark | localRoot
      · refine ⟨Z, ?_⟩
        simpa only [Nat.cast_add,Nat.cast_pow,(ZMod.natCast_eq_zero_iff ..).mpr mark,add_zero] using
          congrArg (fun n : ℕ => (n : ZMod (q j))) sum.symm
      · exact localRoot
    constructor
    · intro aux xcert ycert
      exact BealLayers.LocalGlobal.pure_summands_germain_marks rp rg aux co eq (recover (strict:=false) eq xcert)
        (recover (strict:=false) ((Nat.add_comm Y X).trans eq) ycert)
    · rintro ⟨n,m,b,e,q,h,g,a,prod,prime,idx,ord,ev,inj,strict,_⟩
        ⟨n',m',b',e',q',h',g',a',prod',prime',idx',ord',ev',inj',strict',_⟩
      let M : BealLayers.LocalGlobal.SupportCharacterMatrix r (Fin n) (Fin m) b := ⟨q,prime,h,idx,g,ord,a,ev⟩
      let L : BealLayers.LocalGlobal.SupportCharacterMatrix r (Fin n') (Fin m') b' := ⟨q',prime',h',idx',g',ord',a',ev'⟩
      subst X; subst Y
      exact M.opposite_support_restriction L e e' (strict rfl).1 (strict' rfl).1 inj inj' rp rg co eq
        (strict rfl).2 (strict' rfl).2
  · constructor
    · intro X B Z j jp
      dsimp only
      rintro ⟨bc,n,b,e,ac,rfl⟩
      exact BealLayers.LocalGlobal.progressions_finite_product_exclude_eleventh e ac bc jp
    · intro k s D kp sp purported
      exact (BealLayers.LocalGlobal.wang_all_odd_places kp sp).2.2 ⟨D,purported.symm⟩
