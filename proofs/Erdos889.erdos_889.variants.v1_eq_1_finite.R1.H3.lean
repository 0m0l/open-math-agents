import OMAReductions.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Finiteness of the even exceptions for Erdős 889

For an exceptional starting value, every prime up to P that does not divide n
has a distinct first multiple in (n,n+P] whose prime factors are all at most P.
The first-hit argument uses the two-prime observation of @rorcores in the
merged sibling proof OMA.E889.one_lt_v₀_of_two_primes.

Take P to be a sufficiently large fixed power of the binary logarithmic
scale of n. Discard the few hits with large residual cofactor. A prime power
above P can occur at only one hit, so many of the remaining hits are small
multiples of a single large prime power. Grouping their bases and exponents
would give two nearby weighted powers that the polynomial estimate excludes.
-/

namespace E889
open Nat
open Finset Polynomial

/-- Each step multiplies the coefficient at degree j by j minus the selected degree. -/
private noncomputable def st_ (s : ℕ) (f : ℤ[X]) : ℕ → ℤ[X]
  | 0 => f
  | i+1 => X * (st_ s f i).derivative - C ((s : ℤ)+i) * st_ s f i

lemma sc_ (s j : ℕ) (f : ℤ[X]) (i : ℕ) :
    (st_ s f i).coeff j = f.coeff j * ∏ l ∈ range i, ((j : ℤ) - (s+l)) := by
  induction i with
  | zero => simp [st_]
  | succ i ih =>
    simp only [st_, coeff_sub, coeff_C_mul, prod_range_succ]
    have h (g : ℤ[X]) : (X * g.derivative).coeff j = j * g.coeff j := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
    rw [h, ih]
    ring

lemma sd_ (s i b : ℕ) (g f : ℤ[X]) (h : g ^ (b+i) ∣ f) :
    g ^ b ∣ st_ s f i := by
  induction i generalizing b with
  | zero => simpa [st_] using h
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih (b+1) (by rwa [show b+1+i = b+(i+1) by omega])
    rw [st_, hw, derivative_mul, derivative_pow_succ]
    refine dvd_sub ?_ ?_
    · apply dvd_mul_of_dvd_right
      apply dvd_add
      · apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_left; exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _


lemma bt_ (N b u h : ℕ) (hb : b ≤ N) :
    ∑ j ∈ Ico b (N+1), h^j * u^(N-j) * N.choose j ≤
      N^b * h^b * (h+u)^(N-b) := by
  rw [add_pow, mul_sum, sum_Ico_eq_sum_range, show N+1-b=N-b+1 by omega]
  apply sum_le_sum
  intro j hj
  have hc : N.choose (b+j) ≤ N^b * (N-b).choose j := calc
    _ ≤ N.choose (b+j) * (b+j).choose b := Nat.le_mul_of_pos_right _ (choose_pos (by omega))
    _ = _ := by rw [choose_mul (by omega : b ≤ b+j), Nat.add_sub_cancel_left]
    _ ≤ _ := mul_le_mul_right _ (choose_le_pow _ _)
  rw [pow_add]
  calc
    _ ≤ (h^b*h^j) * u^(N-(b+j)) * (N^b*(N-b).choose j) := mul_le_mul_left _ hc
    _ = _ := by rw [Nat.sub_sub]; simp only [Nat.cast_id]; ring

/-- Apply the Euler operators at degrees d+1 through 2d to the binomial of
degree a+d. Its evaluation at h is divisible by (u+h)^a. The terms through
degree d are divisible by u^a, and all remaining nonzero terms are positive.
The first and last estimates on this tail give the integer separation below. -/
lemma npa (a d u h : ℕ) (ha : d+1 ≤ a) (hu : 0 < u) (hh : 0 < h) :
    ∃ U V E : ℤ,
      ((u+h : ℕ) : ℤ)^a * V - (u : ℤ)^a * U = E ∧
      (u : ℤ)^(a-d-1) ≤ E ∧
      E ≤ ((a+d : ℕ) : ℤ)^(d+(2*d+1)) * (h : ℤ)^(2*d+1) *
        ((u+h : ℕ) : ℤ)^(a-d-1) ∧
      |V| ≤ (((a+d)*(u+h) : ℕ) : ℤ)^d := by
  let N := a+d
  let b := 2*d+1
  let v := u+h
  have hb : b ≤ N := by dsimp [N,b]; omega
  let f := st_ (d+1) ((X+C (u : ℤ))^N) d
  let w (j : ℕ) := ∏ l ∈ range d, ((j : ℤ) - ((d+1 : ℕ)+ (l:ℤ)))
  let T (j : ℕ) := (h : ℤ)^j * (u : ℤ)^(N-j) * (N.choose j : ℤ) * w j
  have hf (j : ℕ) : f.coeff j * (h : ℤ)^j = T j := by
    simp only [f, sc_, coeff_X_add_C_pow, w, T]; ring
  have hdeg : f.natDegree ≤ N := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [f, sc_, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, zero_mul]
  obtain ⟨g,hg⟩ := sd_ (d+1) d a (X+C (u:ℤ)) ((X+C (u:ℤ))^N) (dvd_refl _)
  let V := g.eval (h:ℤ)
  have hs : (v:ℤ)^a * V = ∑ j ∈ range (N+1), T j := by
    calc
      _ = f.eval (h:ℤ) := by simp [f,hg,V,v,add_comm]
      _ = _ := by rw [eval_eq_sum_range' (by omega : f.natDegree < N+1)]; simp_rw [hf]
  have low : (u:ℤ)^a ∣ ∑ j ∈ range b, T j := by
    apply dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hjd : j ≤ d
    · have he : a ≤ N-j := by dsimp [N]; omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow _ he) _) _) _
    · have hz : w j = 0 := by
        apply prod_eq_zero (i := j-(d+1)) (mem_range.mpr ?_)
        · have he : j-(d+1)+(d+1) = j := by omega
          exact_mod_cast (show (j:ℤ)-((d+1:ℕ)+(↑(j-(d+1)):ℤ))=0 by omega)
        · dsimp [b] at hj'; omega
      simp [T,hz]
  obtain ⟨U,hU⟩ := low
  let E := ∑ j ∈ Ico b (N+1), T j
  have hsp := sum_range_add_sum_Ico T (by omega : b ≤ N+1)
  have hw (j : ℕ) (hj : j ≤ N) : |w j| ≤ (N:ℤ)^d := by
    dsimp only [w]; rw [abs_prod]
    have hh₁ : ∀ l ∈ range d, |(j:ℤ)-((d+1:ℕ)+(l:ℤ))| ≤ N := by
      intro l hl
      have := mem_range.mp hl
      dsimp [b] at hb
      exact abs_le.mpr ⟨by omega, by omega⟩
    simpa using prod_le_prod (fun l _ => abs_nonneg _) hh₁
  have hwpos (j : ℕ) (hj : b ≤ j) : 1 ≤ w j := by
    apply Finset.one_le_prod
    intro l hl
    have := mem_range.mp hl
    dsimp [b] at hj
    omega
  have hwT (j : ℕ) (hj : j ≤ N) :
      |T j| ≤ (N:ℤ)^d * ((h:ℤ)^j * (u:ℤ)^(N-j) * N.choose j) := by
    simp only [T, abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [mul_comm ((N:ℤ)^d)]
    exact mul_le_mul_of_nonneg_left (hw j hj) (by positivity)
  have htail₀ (j : ℕ) (hj : b ≤ j) (hj' : j ≤ N) : (u:ℤ)^(N-j) ≤ T j := by
    have hc : (1:ℤ) ≤ N.choose j := by exact_mod_cast choose_pos hj'
    have hh' : (1:ℤ) ≤ (h:ℤ)^j := one_le_pow₀ (by exact_mod_cast hh)
    dsimp [T]
    calc
      _ = 1 * (u:ℤ)^(N-j) * 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact hwpos _ hj
  refine ⟨U,V,E,?_,?_,?_,?_⟩
  · change (v:ℤ)^a * V - (u:ℤ)^a * U = E
    dsimp [E]; omega
  · have hsg := single_le_sum (f := T) (fun i hi => (by positivity : 0 ≤ (u:ℤ)^(N-i)).trans
        (htail₀ i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega))) (mem_Ico.mpr ⟨le_rfl, (show b < N+1 by omega)⟩)
    simpa [N,b, show a+d-(2*d+1) = a-d-1 by omega] using (htail₀ b le_rfl hb).trans hsg
  · calc
      E ≤ ∑ j ∈ Ico b (N+1), (N:ℤ)^d * ((h:ℤ)^j * (u:ℤ)^(N-j) * N.choose j) :=
        sum_le_sum fun j hj => (le_abs_self _).trans (hwT _ (by have := (mem_Ico.mp hj).2; omega))
      _ = _ := (mul_sum ..).symm
      _ ≤ (N:ℤ)^d * ((N:ℤ)^b * (h:ℤ)^b * ((h+u:ℕ):ℤ)^(N-b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast bt_ N b u h hb
      _ = _ := by rw [show N-b=a-d-1 by dsimp [N,b]; omega, Nat.add_comm h u, pow_add]; dsimp [N,b]; ring
  · have hsum : |(v:ℤ)^a * V| ≤ (N:ℤ)^d * (v:ℤ)^N := by
      rw [hs]
      calc
        _ ≤ _ := abs_sum_le_sum_abs _ _
        _ ≤ _ := sum_le_sum (fun j hj => hwT j (by have := mem_range.mp hj; omega))
        _ = _ := by rw [← mul_sum]; congr 1; simp [v, Nat.cast_add, add_comm (u:ℤ), add_pow]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v:ℤ)^a)] at hsum
    have H : (v:ℤ)^a * |V| ≤ (v:ℤ)^a * ((N:ℤ)*(v:ℤ))^d := by
      convert hsum using 1; dsimp [N]; rw [pow_add,mul_pow]; ring
    exact (le_of_mul_le_mul_left H (by dsimp [v]; positivity))

/-- A sufficiently close pair would give a positive multiple of c*u^a strictly
below c*u^a, using the integer coefficients of the approximation. -/
lemma spg (B d a u h c e : ℕ)
    (hB : 2 ≤ B) (ha : 10*(d+1) ≤ a) (hN : a+d ≤ B^2)
    (hu : B^32 ≤ u) (hv : u+h ≤ B^64) (hh : 0 < h) (hsmall : h ≤ B^4)
    (hc : 0 < c) (he : 0 < e) (hc' : c ≤ B^d) (he' : e ≤ B^d) :
    ¬ |(c*u^a : ℕ) - ((e*(u+h)^a : ℕ) : ℤ)| ≤ (B:ℤ)^64 := by
  intro hclose
  let v := u+h
  let N := a+d
  let b := 2*d+1
  let r := a-d-1
  have har : a = r+(d+1) := by dsimp [r]; omega
  have h4 : 4 ≤ B^2 := by nlinarith
  have hbig : 4*c*e*N^(d+b)*h^b < v^(d+1) := calc
    _ ≤ B^2*B^d*B^d*(B^2)^(d+b)*(B^4)^b := by gcongr
    _ = B^(2+d+d+2*(d+b)+4*b) := by simp only [pow_add,pow_mul]
    _ < (B^32)^(d+1) := by rw [← pow_mul]; apply Nat.pow_lt_pow_right (by omega); dsimp [b]; omega
    _ ≤ _ := Nat.pow_le_pow_left (by dsimp [v]; omega) _
  have hlow : 4*c*(N*v)^d*B^64 < u^r := calc
    _ ≤ B^2*B^d*(B^2*B^64)^d*B^64 := by gcongr
    _ = B^(2+d+(2+64)*d+64) := by simp only [pow_add,pow_mul]
    _ < (B^32)^r := by rw [← pow_mul]; apply Nat.pow_lt_pow_right (by omega); dsimp [r]; omega
    _ ≤ _ := Nat.pow_le_pow_left hu _
  have hupos : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < B) _) hu
  obtain ⟨U,V,E,hid,hEₗ,hEᵤ,hV⟩ := npa a d u h (by omega) hupos hh
  change (v:ℤ)^a*V - (u:ℤ)^a*U = E at hid
  change (u:ℤ)^r ≤ E at hEₗ
  change E ≤ (N:ℤ)^(d+b)*(h:ℤ)^b*(v:ℤ)^r at hEᵤ
  push_cast at hV hclose
  change |V| ≤ ((N:ℤ)*(v:ℤ))^d at hV
  change |(c:ℤ)*(u:ℤ)^a - (e:ℤ)*(v:ℤ)^a| ≤ (B:ℤ)^64 at hclose
  have hl : 4*(c:ℤ)*|V| *(B:ℤ)^64 < (u:ℤ)^r := by
    apply lt_of_le_of_lt _ (by exact_mod_cast hlow : (4:ℤ)*c*((N:ℤ)*v)^d*(B:ℤ)^64 < (u:ℤ)^r)
    gcongr
  have hbE : 4*(c:ℤ)*e*E < (v:ℤ)^a := calc
    _ ≤ 4*(c:ℤ)*e*((N:ℤ)^(d+b)*(h:ℤ)^b*(v:ℤ)^r) := by gcongr
    _ = (4*(c:ℤ)*e*(N:ℤ)^(d+b)*(h:ℤ)^b)*(v:ℤ)^r := by ring
    _ < (v:ℤ)^(d+1)*(v:ℤ)^r := by
      apply mul_lt_mul_of_pos_right _ (by dsimp [v]; positivity); exact_mod_cast hbig
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hur : (u:ℤ)^r ≤ (u:ℤ)^a := pow_le_pow_right₀ (by exact_mod_cast hupos) (by omega)
  have hc1 : (1:ℤ) ≤ c := by exact_mod_cast hc
  have he1 : (1:ℤ) ≤ e := by exact_mod_cast he
  let x : ℤ := c*(u:ℤ)^a
  let y : ℤ := e*(v:ℤ)^a
  let M : ℤ := (c:ℤ)*e*E
  let err : ℤ := (c:ℤ)*V*(x-y)
  have hx : (u:ℤ)^a ≤ x := le_mul_of_one_le_left (by positivity) hc1
  have hy : (v:ℤ)^a ≤ y := le_mul_of_one_le_left (by positivity) he1
  have hM : E ≤ M := le_mul_of_one_le_left (le_trans (by positivity) hEₗ)
    (one_le_mul_of_one_le_of_one_le hc1 he1)
  have herr : |err| ≤ (c:ℤ)*|V| *(B:ℤ)^64 := by
    dsimp [err]; simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    exact mul_le_mul_of_nonneg_left hclose (by positivity)
  have hdist : (B:ℤ)^64 < x := by
    have hnv : 0 < (N*v)^d := pow_pos (Nat.mul_pos (by dsimp [N]; omega) (by dsimp [v]; omega)) _
    have hh' : B^64 < u^r := by
      apply lt_of_le_of_lt _ hlow
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact (by exact_mod_cast hh' : (B:ℤ)^64 < (u:ℤ)^r).trans_le (hur.trans hx)
  change |x-y| ≤ _ at hclose
  have hid' : x * (c*V - e*U) = M+err := by
    dsimp [M,err,x,y]; rw [← hid]; ring
  have hst : 0 < M+err ∧ M+err < x := by
    have hse : -|err| ≤ err := neg_abs_le _
    have hse' := le_abs_self err
    have hd := abs_le.mp hclose
    have hm4 : 4*M < (v:ℤ)^a := by dsimp [M]; linarith only [hbE]
    have he4 : 4*((c:ℤ)*|V| *(B:ℤ)^64) < (u:ℤ)^r := by linarith only [hl]
    constructor <;> omega
  have hz : 1 ≤ (c:ℤ)*V-e*U := by
    by_contra! H
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show (c:ℤ)*V-e*U ≤ 0 by omega)
    omega
  have := le_mul_of_one_le_right (show 0 ≤ x by omega) hz
  omega

def gt_ (P x : ℕ) := P.primesLE.filter (fun q => P < q ^ x.factorization q)
def se_ (P x q : ℕ) := if q ^ x.factorization q ≤ P then x.factorization q else 0
def rs_ (P x : ℕ) := ∏ q ∈ P.primesLE, q ^ se_ P x q

lemma rpos (P x : ℕ) : 0 < rs_ P x :=
  prod_pos fun _ hq => pow_pos (mem_primesLE.mp hq).2.pos _

lemma sr_ {P x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors ⊆ P.primesLE) :
    rs_ P x * (∏ q ∈ gt_ P x, q ^ x.factorization q) = x := by
  have hd : rs_ P x = ∏ q ∈ P.primesLE with ¬ P < q ^ x.factorization q, q ^ x.factorization q := by
    simp [rs_, se_, prod_filter]
  rw [hd, mul_comm, gt_, prod_filter_mul_prod_filter_not]
  rw [← prod_subset hs (fun q _ hq => by
    have : x.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
    simp [this])]
  exact prod_factorization_pow_eq_self hx

lemma ic_ {P n m : ℕ} (hm : 0 < m) (hmP : m ≤ P) :
    ((Ioc n (n+P)).filter fun x => m ∣ x).card ≤ 2*(P/m) := by
  have hsub : (Ioc 0 n).filter (fun x => m ∣ x) ⊆ (Ioc 0 (n+P)).filter (fun x => m ∣ x) := by
    intro x hx
    simp only [mem_filter,mem_Ioc] at hx ⊢; omega
  have he : (Ioc n (n+P)).filter (fun x => m ∣ x) =
      ((Ioc 0 (n+P)).filter fun x => m ∣ x) \ ((Ioc 0 n).filter fun x => m ∣ x) := by
    ext x
    simp only [mem_filter, mem_Ioc, mem_sdiff]; omega
  rw [he,card_sdiff_of_subset hsub, Ioc_filter_dvd_card_eq_div, Ioc_filter_dvd_card_eq_div,
    Nat.add_div hm]
  have := Nat.div_pos hmP hm
  split <;> omega

lemma rel {P n q : ℕ} (hP : P ≠ 0) (hq : q.Prime) (S : Finset ℕ)
    (hS : S ⊆ Ioc n (n+P)) :
    ∑ x ∈ S, se_ P x q ≤ 2 * P.factorial.factorization q := by
  let L := Nat.log q P
  have he (x : ℕ) : se_ P x q ≤ L := by
    dsimp [se_]; split
    · exact le_log_of_pow_le hq.one_lt ‹_›
    · omega
  have hex (x : ℕ) : se_ P x q = ∑ i ∈ Ico 1 (L+1), if i ≤ se_ P x q then 1 else 0 := by
    rw [sum_boole]
    have H : (Ico 1 (L+1)).filter (fun i => i ≤ se_ P x q) = Ico 1 (se_ P x q+1) := by
      ext i; simp only [mem_filter,mem_Ico]; have := he x; omega
    simp [H,Nat.card_Ico]
  rw [sum_congr rfl (fun x _ => hex x)]
  rw [sum_comm,Nat.factorization_factorial hq (Nat.lt_succ_self L),mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_boole]
  have hsub : S.filter (fun x => i ≤ se_ P x q) ⊆ (Ioc n (n+P)).filter (fun x => q^i ∣ x) := by
    intro x hx
    obtain ⟨hxS,he⟩ := mem_filter.mp hx
    have hxI := mem_Ioc.mp (hS hxS)
    apply mem_filter.mpr ⟨hS hxS, (hq.pow_dvd_iff_le_factorization (by omega)).mpr ?_⟩
    dsimp [se_] at he
    split at he <;> omega
  apply (card_le_card hsub).trans
  apply ic_ (pow_pos hq.pos _)
  have := (mem_Ico.mp hi).2
  exact (Nat.pow_le_pow_right hq.pos (by omega : i ≤ L)).trans (pow_log_le_self _ hP)

/-- For each prime, count its powers up to P across the interval. A modulus
m ≤ P has at most twice floor(P/m) multiples there. Legendre's formula then
bounds the exponent of that prime by twice its exponent in P factorial. -/
lemma rp_ {P n : ℕ} (hP : P ≠ 0) (S : Finset ℕ) (hS : S ⊆ Ioc n (n+P)) :
    ∏ x ∈ S, rs_ P x ≤ P.factorial^2 := by
  simp only [rs_, prod_comm (s := S) (t := P.primesLE), Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ q ∈ P.primesLE, q ^ (2 * P.factorial.factorization q) := by
      apply prod_le_prod (fun _ _ => zero_le _)
      intro q hq
      exact Nat.pow_le_pow_right (mem_primesLE.mp hq).2.pos (rel hP (mem_primesLE.mp hq).2 S hS)
    _ = _ := by
      simp only [Nat.mul_comm 2, pow_mul, prod_pow]
      congr 1
      have hsub : P.factorial.primeFactors ⊆ P.primesLE := by
        intro q hq
        obtain ⟨hqp,hqd,_⟩ := mem_primeFactors.mp hq
        exact mem_primesLE.mpr ⟨(hqp.dvd_factorial.mp hqd), hqp⟩
      rw [← prod_subset hsub (fun q _ hq => by
        have h : P.factorial.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
        simp [h])]
      exact prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)


def sh_ (n P : ℕ) :=
  (Ioc n (n+P)).filter (fun x => x.primeFactors ⊆ P.primesLE)

lemma ch_ {n P : ℕ} (hnP : P^2 < n)
    (hwin : ∀ k : ℕ, 1 ≤ k → k^2 < n →
      ((n+k).primeFactors.filter fun q => k < q).card ≤ 1) :
    P.primesLE.card ≤ (sh_ n P).card + n.primeFactors.card := by
  classical
  let D := P.primesLE.filter (fun p => ¬ p ∣ n)
  let k (p : ℕ) := p - n%p
  have hhit (p : ℕ) (hp : p ∈ D) :
      n+k p ∈ sh_ n P ∧ p ∣ n+k p ∧ k p < p := by
    obtain ⟨hmem,hnd⟩ := mem_filter.mp hp
    obtain ⟨hpP,hprime⟩ := mem_primesLE.mp hmem
    have hrem := mod_lt n hprime.pos
    have hrem₁ : n%p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hk : 0 < k p ∧ k p < p := by dsimp [k]; omega
    have hplus : n+k p = p*(n/p+1) := by
      rw [Nat.mul_add,Nat.mul_one]; dsimp [k]; have := mod_add_div n p; omega
    have hpd : p ∣ n+k p := hplus ▸ dvd_mul_right _ _
    have hc := hwin (k p) hk.1 ((Nat.pow_le_pow_left (by omega : k p ≤ P) 2).trans_lt hnP)
    have hpm : p ∈ (n+k p).primeFactors.filter (fun r => k p < r) := mem_filter.mpr
      ⟨mem_primeFactors.mpr ⟨hprime,hpd,by omega⟩, hk.2⟩
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,hpd,hk.2⟩
    intro q hq
    apply mem_primesLE.mpr ⟨?_,(mem_primeFactors.mp hq).1⟩
    by_contra! H
    have := card_le_one.mp hc p hpm q (mem_filter.mpr ⟨hq,by omega⟩)
    omega
  have hcd := card_le_card_of_injOn (s := D) (t := sh_ n P) (fun p => n+k p)
    (fun p hp => (hhit p hp).1) (by
      intro p hp q hq heq
      have hpc := (hhit p hp).2; have hqc := (hhit q hq).2
      have hP := mem_primesLE.mp (mem_filter.mp hp).1
      have hQ := mem_primesLE.mp (mem_filter.mp hq).1
      change n+k p = n+k q at heq
      have hk : k p = k q := by omega
      have hkp : 0 < k p := by dsimp [k]; have := mod_lt n hP.2.pos; omega
      have hc := hwin (k p) hkp ((Nat.pow_le_pow_left (by omega : k p ≤ P) 2).trans_lt hnP)
      rw [← hk] at hqc
      exact card_le_one.mp hc p (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hP.2,hpc.1,by omega⟩,hpc.2⟩)
        q (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hQ.2,hqc.1,by omega⟩,hqc.2⟩))
  have HD : P.primesLE \ D ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
    exact mem_primeFactors.mpr ⟨(mem_primesLE.mp hp₁).2, by simpa [D,hp₁] using hp₂, by omega⟩
  have := card_le_card HD
  rw [card_sdiff_of_subset (show D ⊆ P.primesLE from filter_subset ..)] at this
  omega

lemma pfc {n : ℕ} (hn : n ≠ 0) : n.primeFactors.card ≤ Nat.log 2 n := by
  apply le_log_of_pow_le (by decide)
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod (fun _ _ => by decide) (fun _ hp => (mem_primeFactors.mp hp).1.two_le)
    _ ≤ n := le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)

lemma dg_ {P n x y : ℕ} (hx : x ∈ Ioc n (n+P)) (hy : y ∈ Ioc n (n+P))
    (hne : x ≠ y) : Disjoint (gt_ P x) (gt_ P y) := by
  rw [disjoint_left]
  intro q hqx hqy
  obtain ⟨hxp,hxg⟩ := mem_filter.mp hqx
  obtain ⟨_,hyg⟩ := mem_filter.mp hqy
  have hq := (mem_primesLE.mp hxp).2
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx; obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  let m := min (x.factorization q) (y.factorization q)
  have hxD : q^m ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left ..)
  have hyD : q^m ∣ y := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right ..)
  have hlg : P < q^m := by
    dsimp [m]; rcases le_total (x.factorization q) (y.factorization q) with he|he
    · simpa [min_eq_left he] using hxg
    · simpa [min_eq_right he] using hyg
  rcases lt_or_gt_of_ne hne with h|h
  · have := le_of_dvd (by omega : 0 < y-x) (dvd_sub hyD hxD); omega
  · have := le_of_dvd (by omega : 0 < x-y) (dvd_sub hxD hyD); omega

lemma gb_ {P n : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioc n (n+P)) :
    ∑ x ∈ S, (gt_ P x).card ≤ P.primesLE.card := by
  rw [← card_biUnion (fun x hx y hy hne => dg_ (hS hx) (hS hy) hne)]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)

lemma pl_ (L : ℕ) (hL : 0 < L) :
    2^L ≤ L*(2^L).primesLE.card+(L+1) := by
  let P := (2:ℕ)^L
  have hP : 1 < P := Nat.one_lt_two_pow hL.ne'
  have hc := Chebyshev.pi_ge P
  have hl : 0 < Real.log (P:ℝ) := Real.log_pos (by exact_mod_cast hP)
  have hc' := (div_le_iff₀ hl).mp hc
  have hlog : Real.log (P:ℝ) = L*Real.log 2 := by simp [P,Real.log_pow]
  have hlog' : Real.log (P+1:ℝ) ≤ Real.log (P:ℝ) + Real.log 2 := by
    rw [← Real.log_mul (by positivity : (P:ℝ) ≠ 0) (by norm_num)]
    apply Real.log_le_log (by positivity); have : (1:ℝ) ≤ P := by exact_mod_cast hP.le
    linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [hlog] at hlog' hc'
  rw [← Nat.primesLE_card_eq_primeCounting] at hc'
  change P ≤ L*P.primesLE.card + (L+1)
  have h : (P:ℝ)*Real.log 2 ≤ ((L:ℝ)*P.primesLE.card + (L+1))*Real.log 2 := by
    linarith only [hc',hlog']
  exact_mod_cast (le_of_mul_le_mul_right h h₂)

def base (P x : ℕ) := (gt_ P x).sup id

lemma bs_ {P x : ℕ} (h : (gt_ P x).card = 1) :
    gt_ P x = {base P x} := by
  obtain ⟨q,hq⟩ := card_eq_one.mp h
  simp [base,hq]

/-- A singleton hit with large base is determined by its exponent and the
quotient of its base by B^4. The separation lemma proves injectivity. -/
lemma sb_ {B t d n : ℕ} (hB : 2 ≤ B) (hBt : B=2^t)
    (hlo : 2^B ≤ n) (hhi : n+B^64 < 2^(3*B)) (hN : 3*B+d ≤ B^2)
    (hexp : d+64*t*(10*(d+1)) < B)
    (T : Finset ℕ) (hT : T ⊆ sh_ n (B^64))
    (hres : ∀ x ∈ T, rs_ (B^64) x ≤ 2^d)
    (hone : ∀ x ∈ T, (gt_ (B^64) x).card = 1) :
    T.card ≤ B^32+(B^60+1)*(3*B+1) := by
  classical
  let P := B^64
  let q := base P
  let a (x : ℕ) := x.factorization (q x)
  let c := rs_ P
  have hxI {x : ℕ} (hx : x ∈ T) := (mem_filter.mp (hT hx)).1
  have qmem {x : ℕ} (hx : x ∈ T) : q x ∈ gt_ P x := by
    rw [bs_ (hone x hx)]; exact mem_singleton_self _
  have hrepr {x : ℕ} (hx : x ∈ T) : c x * q x ^ a x = x := by
    have hlo' := (mem_Ioc.mp (hxI hx)).1
    have H := sr_ (by omega : x ≠ 0) (mem_filter.mp (hT hx)).2
    rw [bs_ (hone x hx), prod_singleton] at H
    exact H
  have qbound {x : ℕ} (hx : x ∈ T) := mem_primesLE.mp (mem_filter.mp (qmem hx)).1
  have hqa {x : ℕ} (hx : x ∈ T) : a x ≤ 3*B := by
    have hpow : 2^a x ≤ q x ^ a x := Nat.pow_le_pow_left (qbound hx).2.two_le _
    have hrepr' := hrepr hx
    have hc := rpos P x
    have hu := (mem_Ioc.mp (hxI hx)).2
    have hxle : 2^a x ≤ x := hpow.trans ((Nat.le_mul_of_pos_left _ hc).trans_eq hrepr')
    by_contra! H
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3*B ≤ a x)
    omega
  have hqa' {x : ℕ} (hx : x ∈ T) : 10*(d+1) ≤ a x := by
    by_contra! h
    have hP : P = 2^(64*t) := by dsimp [P]; rw [hBt,← pow_mul]; congr 1; omega
    have hle : x ≤ 2^(d+64*t*(10*(d+1))) := calc
      _ = c x * q x ^ a x := (hrepr hx).symm
      _ ≤ 2^d * P ^ (10*(d+1)) := by
        apply Nat.mul_le_mul (hres x hx)
        exact (Nat.pow_le_pow_left (qbound hx).1 _).trans (Nat.pow_le_pow_right (by dsimp [P]; positivity) h.le)
      _ = _ := by rw [hP,pow_add,← pow_mul]
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
    have := (mem_Ioc.mp (hxI hx)).1
    omega
  have hinj {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (heq : q x = q y) : x=y := by
    by_contra h
    exact (disjoint_left.mp (dg_ (hxI hx) (hxI hy) h) (qmem hx)) (heq ▸ qmem hy)
  let S := T.filter (fun x => q x < B^32)
  have hsm : S.card ≤ B^32 := by
    rw [← card_range (B^32)]
    apply card_le_card_of_injOn q (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
    intro x hx y hy; exact hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  let R := T \ S
  let H := B^4
  let key (x : ℕ) := (q x / H, a x)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ T ∧ B^32 ≤ q x := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact ⟨hx,by simpa [S,hx] using hn⟩
  have hcoll {x y : ℕ} (hxR : x ∈ R) (hyR : y ∈ R) (hkey : key x = key y) :
      ¬ q x < q y := by
    intro hlt
    obtain ⟨hx,hqx⟩ := hR hxR
    obtain ⟨hy,_⟩ := hR hyR
    have hj : q x / H = q y / H := congrArg Prod.fst hkey
    have he : a x = a y := congrArg Prod.snd hkey
    let h := q y - q x
    have hadd : q x + h = q y := by dsimp [h]; omega
    have hh : h ≤ H := by
      have h₁ := mod_add_div (q x) H; have h₂ := mod_add_div (q y) H
      rw [hj] at h₁
      have := mod_lt (q y) (show 0 < H by dsimp [H]; positivity)
      dsimp [h]; omega
    have hgap := spg B d (a x) (q x) h (c x) (c y) hB (hqa' hx)
      (by have := hqa hx; omega) hqx (hadd ▸ (qbound hy).1) (by dsimp [h]; omega) hh
      (rpos _ _) (rpos _ _) ((hres x hx).trans (Nat.pow_le_pow_left hB _))
      ((hres y hy).trans (Nat.pow_le_pow_left hB _))
    rw [hadd,hrepr hx,he,hrepr hy] at hgap
    have hxi := mem_Ioc.mp (hxI hx); have hyi := mem_Ioc.mp (hxI hy)
    apply hgap
    have H₁ : (x:ℤ) ≤ n+(B:ℤ)^64 := by exact_mod_cast hxi.2
    have H₂ : (y:ℤ) ≤ n+(B:ℤ)^64 := by exact_mod_cast hyi.2
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hcd : R.card ≤ ((range (B^60+1)) ×ˢ (range (3*B+1))).card := by
    apply card_le_card_of_injOn key
    · intro x hx
      have hp := (qbound (hR hx).1).1
      have hdiv : q x / H ≤ B^60 := by
        apply (Nat.div_le_div_right hp).trans
        dsimp [P,H]; rw [show B^64 = B^60 * B^4 by ring, Nat.mul_div_cancel _ (by positivity)]
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [key]; omega), mem_range.mpr (Nat.lt_succ_of_le (hqa (hR hx).1))⟩
    · intro x hx y hy he
      exact hinj (hR hx).1 (hR hy).1 (by have := hcoll hx hy he; have := hcoll hy hx he.symm; omega)
  rw [card_product,card_range,card_range] at hcd
  have ht : R.card = T.card - S.card := card_sdiff_of_subset (filter_subset ..)
  omega

/-- At scale P = B^64, B = 2^t, the supply of primes exceeds the combined
budgets for large residuals, small bases, and singleton-hit cells. -/
lemma el_ (t n : ℕ) (ht : 1000000 ≤ t)
    (hhuge : 1000000*(t+1)^5 ≤ 2^t)
    (hlo : 2^(2^t) ≤ n) (hhi : n < 2^(2*2^t))
    (hwin : ∀ k : ℕ, 1 ≤ k → k^2 < n →
      ((n+k).primeFactors.filter fun q => k < q).card ≤ 1) : False := by
  classical
  let B := 2^t
  let L := 64*t
  let P := B^64
  let d := t^3
  have hP : P = 2^L := by dsimp [P,L,B]; rw [← pow_mul]; congr 1; omega
  have hB : 100 ≤ B := by change _ ≤ B at hhuge; nlinarith only [hhuge, show 1 ≤ (t+1)^5 from one_le_pow₀ (by omega)]
  have hx : d+64*t*(10*(d+1)) < B := by
    change _ ≤ B at hhuge
    apply lt_of_lt_of_le _ hhuge
    dsimp [d]; ring_nf; omega
  have hLB : L+L < B := by
    dsimp [L,d] at *; nlinarith only [hx,ht,zero_le (t^3),zero_le (t^4)]
  have hsP : P^2 < n := by
    apply lt_of_lt_of_le _ hlo
    rw [hP,← pow_mul]; apply Nat.pow_lt_pow_right (by decide); omega
  have hsum : n+P < 2^(3*B) := by
    have hle : P ≤ 2^(2*B) := hP ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hle' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*B+1 ≤ 3*B)
    rw [pow_succ] at hle'; change n < 2^(2*B) at hhi; omega
  have hN : 3*B+d ≤ B^2 := by
    have := mul_le_mul_right B (show 4 ≤ B by omega); nlinarith only [this,hx,zero_le (64*t*(10*(d+1)))]
  let S := sh_ n P
  let D := S.filter (fun x => 2^d < rs_ P x)
  let G := S \ D
  let T := G.filter (fun x => (gt_ P x).card = 1)
  have hSI : S ⊆ Ioc n (n+P) := filter_subset ..
  have hDS : D ⊆ S := filter_subset ..
  have hGS : G ⊆ S := sdiff_subset
  have hTG : T ⊆ G := filter_subset ..
  have hres {x : ℕ} (hx : x ∈ G) : rs_ P x ≤ 2^d := by
    obtain ⟨hxS,hxD⟩ := mem_sdiff.mp hx; simpa [D,hxS] using hxD
  have htc := sb_ (by omega : 2 ≤ B) (rfl : B=2^t) hlo hsum hN hx T
    (hTG.trans hGS) (fun _ hx => hres (hTG hx)) (fun _ hx => (mem_filter.mp hx).2)
  have hdc : d*D.card ≤ 2*L*P := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    calc
      2^(d*D.card) = ∏ _x ∈ D, 2^d := by simp [pow_mul]
      _ ≤ ∏ x ∈ D, rs_ P x := prod_le_prod (fun _ _ => zero_le _) (fun _ hx => (mem_filter.mp hx).2.le)
      _ ≤ P.factorial^2 := rp_ (by dsimp [P,B]; positivity) D (hDS.trans hSI)
      _ ≤ (P^P)^2 := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
      _ = 2^(2*L*P) := by nth_rw 1 [hP]; rw [← pow_mul,← pow_mul]; congr 1; ring
  have hpos {x : ℕ} (hxG : x ∈ G) : 0 < (gt_ P x).card := by
    have hxS := hGS hxG
    have hxI := mem_Ioc.mp (hSI hxS)
    by_contra! H
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero H)
    have hr := sr_ (by omega : x ≠ 0) (mem_filter.mp hxS).2
    rw [he,prod_empty,mul_one] at hr
    have hm := hres hxG
    rw [hr] at hm
    exact (not_lt_of_ge (hm.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ B)).trans hlo))) hxI.1
  have hgb : 2*G.card ≤ P.primesLE.card + T.card := calc
    _ = ∑ _x ∈ G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ G, ((gt_ P x).card + if (gt_ P x).card=1 then 1 else 0) := by
      apply sum_le_sum
      intro x hxG
      have := hpos hxG
      split <;> omega
    _ = (∑ x ∈ G, (gt_ P x).card) + T.card := by rw [sum_add_distrib,sum_boole]; rfl
    _ ≤ _ := Nat.add_le_add_right (gb_ G (hGS.trans hSI)) _
  have hw : n.primeFactors.card ≤ 2*B := by
    have hn : n ≠ 0 := by have hh := pow_pos (by decide : 0 < 2) B; omega
    exact (pfc hn).trans (Nat.log_lt_of_lt_pow hn hhi).le
  have hch := ch_ hsP hwin
  change P.primesLE.card ≤ S.card+n.primeFactors.card at hch
  have hgcard : G.card = S.card-D.card := card_sdiff_of_subset hDS
  have hpc : P.primesLE.card ≤ 2*D.card+(4*B+B^32+(B^60+1)*(3*B+1)) := by omega
  have hpl := pl_ L (by dsimp [L]; omega)
  rw [← hP] at hpl
  have hbad : 4*L*D.card ≤ P := by
    have hcoef : 2*L*(4*L) ≤ d := by
      dsimp [L,d]
      have H := mul_le_mul_right (t^2) (show 32768 ≤ t by omega)
      nlinarith only [H]
    have hh : 2*L*(4*L*D.card) ≤ 2*L*P := by
      rw [← Nat.mul_assoc]; exact (mul_le_mul_right _ hcoef).trans hdc
    exact Nat.le_of_mul_le_mul_left hh (by dsimp [L]; positivity)
  have hB1 : 1 ≤ B := by omega
  have h₁ : B ≤ B^60 := by simpa using (Nat.pow_le_pow_right (by omega : 0<B) (by decide : 1 ≤ 60))
  have h₂ : B^32 ≤ B^60 := Nat.pow_le_pow_right (by omega) (by decide)
  have hrest : 4*B+B^32+(B^60+1)*(3*B+1) ≤ 13*B^61 := calc
    _ ≤ 4*B^60+B^60+(B^60+B^60)*(3*B+B) := by gcongr; omega
    _ ≤ _ := by
      have hh := mul_le_mul_left (5*B^60) hB1
      nlinarith only [hh]
  have hnum : L*(4*B+B^32+(B^60+1)*(3*B+1))+(L+1) ≤ 15*B^62 := calc
    _ ≤ B*(13*B^61)+(B^62+B^62) := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 62)
      simp only [pow_one] at hh
      gcongr <;> omega
    _ = _ := by ring
  have hlast : 30*B^62 < P := by
    dsimp [P]
    have hh := Nat.mul_lt_mul_of_pos_right (show 30 < B^2 by nlinarith) (show 0 < B^62 by positivity)
    nlinarith only [hh]
  have hfinal := (mul_le_mul_left L hpc)
  nlinarith only [hpl,hbad,hnum,hlast,hfinal]

lemma ps_ {t : ℕ} (ht : 1000000 ≤ t) : 1000000*(t+1)^5 ≤ 2^t := by
  have aux (k : ℕ) : (128+k+1)^6 ≤ 2^(128+k) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        _ ≤ (128+k+1)^6*2 := by ring_nf; omega
        _ ≤ 2^(128+k)*2 := mul_le_mul_right 2 ih
        _ = _ := by rw [← pow_succ]; rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 128 ≤ t by omega)
  calc
    _ ≤ (t+1)*(t+1)^5 := mul_le_mul_right _ (by omega)
    _ = (t+1)^6 := by ring
    _ ≤ _ := hk ▸ aux k

lemma fw_ (s : ℕ) (hs : 1000000 ≤ s) :
    OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H3 := by
  apply (Set.finite_Iio (2^(2^s) : ℕ)).subset
  intro n hn
  obtain ⟨hnpos,_,hwin⟩ := hn
  change n < 2^(2^s)
  by_contra! H
  let l := Nat.log 2 n
  let t := Nat.log 2 l
  have hl : 2^s ≤ l := le_log_of_pow_le (by decide) H
  have ht : s ≤ t := le_log_of_pow_le (by decide) hl
  have hlo : 2^(2^t) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (pow_log_le_self 2 (by
      have := pow_pos (by decide : 0 < 2) s; omega : l ≠ 0))).trans (pow_log_le_self _ hnpos.ne')
  have hhi : n < 2^(2*2^t) := by
    have hh := lt_pow_succ_log_self (by decide : 1 < 2) l
    change l < 2^(t+1) at hh
    rw [pow_succ] at hh
    exact (lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (show l+1 ≤ 2*2^t by omega))
  exact el_ t n (hs.trans ht) (ps_ (hs.trans ht)) hlo hhi hwin

end E889

-- Credit: @MrSeizy
theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H3 :=
  E889.fw_ 1000000 le_rfl
