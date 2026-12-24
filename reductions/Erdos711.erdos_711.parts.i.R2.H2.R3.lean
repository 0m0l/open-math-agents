import OMAReductions.R_Erdos711_erdos_711_parts_i_R2
import Mathlib

/-!
# Cubic cutoff and large-prime transversals for Erdős 711(i)
Credit: @kumagi.

The midpoint argument follows Chen and Korsky, Improved Bounds for Distinct
Multiples in Intervals, arXiv:2607.26450, Lemma 2.1. We use forward paths
(u, u+j e, u+2j e), with d and e both dividing u, and allow d=e.
The first third of the window supplies the two initial incidences.
A collision estimate for equal residues of x or 2x avoids splitting by parity.

We then separate the small prime fibers by repeating a transversal in
disjoint windows. The other window has only large fibers. Both remaining
tasks concern families of size at least q³/(D(D+1)), where q is the integer
part of n^δ and D is the integer part of n^(δ²).

The Hall and divisor-growth code adapts this step's R2, including the
arguments of Steve Digital (PR #5001) and LAPRAI (PR #5254).
-/
namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R3
open Filter Finset

/-- Every large prime labels at most one requested divisor. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let D := ⌊(n:ℝ)^(δ^2)⌋₊
    ∀ (U : Finset ℕ) (p : ℕ → ℕ),
      (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ (p d).Prime ∧ p d ∣ d ∧ Nat.sqrt n < p d) →
      q^3 ≤ D*(D+1)*U.card →
      Set.InjOn p (U : Set ℕ) →
      ∀ r : ℕ, U.card ≤ ((Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y).card

/-- Every occupied large prime labels strictly more than q divisors. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let D := ⌊(n:ℝ)^(δ^2)⌋₊
    ∀ (U : Finset ℕ) (p : ℕ → ℕ),
      (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ (p d).Prime ∧ p d ∣ d ∧ Nat.sqrt n < p d) →
      q^3 ≤ D*(D+1)*U.card →
      (∀ d ∈ U, q < (U.filter fun e => p e = p d).card) →
      ∀ r : ℕ, U.card ≤ ((Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y).card

lemma cs (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ S, f x)^2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) f

lemma grid (Y : Finset ℕ) (d : ℕ) (hd : 0 < d) (f g : ℕ → ℕ) :
    ((Y ×ˢ Y).filter fun t => f t.1 % d = g t.2 % d).card =
      ∑ r ∈ range d, (Y.filter fun x => f x % d = r).card *
        (Y.filter fun y => g y % d = r).card := by
  simp only [card_filter,sum_product,sum_mul,mul_sum]
  rw [sum_comm (s:=Y) (t:=Y)]
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=range d)]
  apply sum_congr rfl
  intro y _
  simp [Nat.mod_lt _ hd,eq_comm]

lemma residue (Y : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    2*((Y ×ˢ Y).filter fun t => 2*t.1 % d = t.2 % d).card ≤
      ((Y ×ˢ Y).filter fun t => 2*t.1 % d = 2*t.2 % d).card +
      ((Y ×ˢ Y).filter fun t => t.1 % d = t.2 % d).card := by
  rw [grid Y d hd (fun x => 2*x) (fun x => x),grid Y d hd (fun x => 2*x) (fun x => 2*x),
    grid Y d hd (fun x => x) (fun x => x),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  have aux : ∀ a b : ℕ, 2*(a*b) ≤ a*a+b*b :=
    fun a b => by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact aux _ _


lemma collision (U Y : Finset ℕ) (r H D c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (hy : Y ⊆ Icc (r+1) (r+H))
    (τ : ∀ z, 0 < z → z ≤ 2*H → z.divisors.card ≤ D) :
    (∑ d ∈ U, ((Y ×ˢ Y).filter fun t => c*t.1 % d = c*t.2 % d).card) ≤
      Y.card*(U.card + Y.card*D) := by
  have off {x y : ℕ} (hx : x ∈ Y) (hy' : y ∈ Y) (lt : x < y) :
      (U.filter fun d => c*x % d = c*y % d).card ≤ D := by
    have h := mem_Icc.mp (hy hx)
    have h' := mem_Icc.mp (hy hy')
    have l := Nat.mul_lt_mul_of_pos_left lt hc
    have top : c*y-c*x ≤ 2*H := by
      rw [←Nat.mul_sub_left_distrib]
      exact Nat.mul_le_mul hc' (by omega)
    apply le_trans _ (τ (c*y-c*x) (by omega) top)
    apply card_le_card
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' l.le).mp (mem_filter.mp hd).2,by omega⟩
  simp only [card_filter,sum_product]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ Y, (U.card + Y.card*D) := by
      apply sum_le_sum
      intro x hx
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ Y, ((if y=x then U.card else 0) + D) := by
          apply sum_le_sum
          intro y hy'
          rw [←card_filter]
          rcases lt_trichotomy x y with lt|eq|gt
          · exact (off hx hy' lt).trans (Nat.le_add_left ..)
          · subst y
            simp
          · apply le_trans _ ((off hy' hx gt).trans (Nat.le_add_left ..))
            exact card_le_card fun d h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.symm⟩
        _ = _ := by simp [sum_add_distrib,hx]
    _ = _ := by simp

lemma path_bound (U X Y : Finset ℕ) (r H q D : ℕ)
    (hu : ∀ e ∈ U, 0 < e)
    (hy : Y ⊆ Icc (r+1) (r+H))
    (τ : ∀ z, 0 < z → z ≤ 2*H → z.divisors.card ≤ D)
    (more : ∀ u ∈ X, ∀ e ∈ U, e ∣ u → ∀ j ∈ Icc 1 q, u+j*e ∈ Y ∧ u+2*(j*e) ∈ Y) :
    (∑ u ∈ X, (U.filter (· ∣ u)).card ^ 2) * q ≤
      Y.card*(U.card + Y.card*D)*D := by
  let A := fun u => U.filter (· ∣ u)
  let P := X.sigma fun u => (A u ×ˢ A u) ×ˢ Icc 1 q
  let B := fun d => (Y ×ˢ Y).filter fun t => 2*t.1 % d = t.2 % d
  let W := U.sigma fun d => (B d).sigma fun t =>
    U.filter fun e => t.1 < t.2 ∧ e ∣ t.2-t.1
  let f : (Σ _u : ℕ, (ℕ × ℕ) × ℕ) → (Σ _d : ℕ, Σ _t : ℕ × ℕ, ℕ) :=
    fun z => ⟨z.2.1.1, (z.1+z.2.2*z.2.1.2,z.1+2*(z.2.2*z.2.1.2)),z.2.1.2⟩
  have low : P.card ≤ W.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨u,⟨d,e⟩,j⟩ hz
      change Sigma.mk u ((d,e),j) ∈ P at hz
      simp only [P,A,mem_sigma,mem_product,mem_filter] at hz
      obtain ⟨hx,⟨⟨hd,dv⟩,⟨he,ev⟩⟩,hj⟩ := hz
      obtain ⟨hm,hw⟩ := more u hx e he ev j hj
      have pos := Nat.mul_pos (mem_Icc.mp hj).1 (hu e he)
      change f ⟨u, (d,e), j⟩ ∈ W
      simp only [f,W,B,mem_sigma,mem_product,mem_filter]
      refine ⟨hd,⟨⟨hm,hw⟩,?_⟩,he,by omega,?_⟩
      · rw [show 2*(u+j*e) = (u+2*(j*e))+u by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv]
        simp
      · rw [show u+2*(j*e)-(u+j*e) = j*e by omega]
        exact dvd_mul_left _ _
    · rintro ⟨u,⟨d,e⟩,j⟩ hz ⟨v,⟨b,c⟩,k⟩ _ eq
      have he : e ∈ U := (mem_filter.mp (mem_product.mp (mem_product.mp
        (mem_sigma.mp (show Sigma.mk u ((d,e),j) ∈ P from hz)).2).1).2).1
      have a := congrArg (fun z => z.1) eq
      have h := congrArg (fun z => z.2.1.1) eq
      have g := congrArg (fun z => z.2.1.2) eq
      have s := congrArg (fun z => z.2.2) eq
      dsimp [f] at a h g s
      subst b
      subst c
      have ej := Nat.eq_of_mul_eq_mul_right (hu e he) (show j*e=k*e by omega)
      have uv : u=v := by omega
      subst k
      subst v
      rfl
  have hP : P.card = (∑ u ∈ X, (U.filter (· ∣ u)).card ^ 2) * q := by
    simp [P,A,card_sigma,card_product,sq,sum_mul]
  have hW : W.card ≤ (∑ d ∈ U, (B d).card)*D := by
    rw [show W.card = _ from card_sigma U _,sum_mul]
    apply sum_le_sum
    intro d _
    rw [card_sigma]
    calc
      _ ≤ ∑ _t ∈ B d, D := by
        apply sum_le_sum
        intro t ht
        by_cases lt : t.1 < t.2
        · have hh := mem_product.mp (mem_filter.mp ht).1
          have hl := mem_Icc.mp (hy hh.1)
          have hr := mem_Icc.mp (hy hh.2)
          apply le_trans _ (τ (t.2-t.1) (by omega) (by omega))
          exact card_le_card fun e h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2.2,by omega⟩
        · simp [lt]
      _ = _ := by simp
  have hB : (∑ d ∈ U, (B d).card) ≤ Y.card*(U.card + Y.card*D) := by
    have l := sum_le_sum (s:=U) (fun d hd => residue Y d (hu d hd))
    rw [←mul_sum,sum_add_distrib] at l
    have x := collision U Y r H D 2 (by decide) (by decide) hy τ
    have y := collision U Y r H D 1 (by decide) (by decide) hy τ
    simp only [one_mul] at y
    dsimp [B]
    omega
  rw [←hP]
  exact low.trans (hW.trans (Nat.mul_le_mul_right _ hB))

namespace DivisorGrowth

open Real
open scoped Topology

private theorem pointwise (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 0 < y →
      (y.divisors.card : ℝ) ≤ C*(y:ℝ)^ε := by
  have grow : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually_ge_atTop (2:ℝ))
  let b := (2:ℝ)^ε-1
  have bp : 0 < b := by
    dsimp [b]
    have h := rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) he
    simpa using h
  let C := 1+b⁻¹
  have C1 : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr bp.le)
  have Cb : 1 ≤ C*b := by
    dsimp [C]
    rw [add_mul,one_mul,inv_mul_cancel₀ bp.ne']
    linarith
  refine ⟨C^K,pow_pos (zero_lt_one.trans_le C1) _,?_⟩
  intro y hy
  let P := y.primeFactors
  let W (p : ℕ) := (p:ℝ)^ε
  let u (p : ℕ) : ℝ := if p<K then C else 1
  have hb (p : ℕ) (hp : p ∈ P) : (2:ℝ)^ε ≤ W p :=
    rpow_le_rpow (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) he.le
  have term (p : ℕ) (hp : p ∈ P) :
      (y.factorization p : ℝ)+1 ≤ u p*(W p)^y.factorization p := by
    have Wp : 0 ≤ W p := by dsimp [W]; positivity
    have hbig := hb p hp
    have bern := one_add_mul_sub_le_pow (show -1 ≤ W p by linarith) (y.factorization p)
    have ep : (0:ℝ) ≤ y.factorization p := by positivity
    by_cases small : p<K
    · rw [show u p = C by simp [u,small]]
      have hh : 1 ≤ C*(W p-1) := Cb.trans (mul_le_mul_of_nonneg_left
        (show b ≤ W p-1 by dsimp [b]; linarith) (zero_le_one.trans C1))
      have eHH := mul_le_mul_of_nonneg_left hh ep
      have eBern := mul_le_mul_of_nonneg_left bern (zero_le_one.trans C1)
      nlinarith only [C1,eHH,eBern]
    · simp only [u, if_neg small, one_mul]
      have ht : 2 ≤ W p := hK p (le_of_not_gt small)
      nlinarith only [bern,mul_nonneg ep (show 0 ≤ W p-2 by linarith)]
  have uj : ∏ p ∈ P, u p ≤ C^K := by
    let small := P.filter (fun p => p<K)
    have hh : small ⊆ range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    have hc : small.card ≤ K := by simpa using card_le_card hh
    calc
      _ = ∏ _p ∈ small, C := by
        symm
        exact prod_filter (s := P) (fun p => p<K) (fun _ => C)
      _ = C^small.card := prod_const _
      _ ≤ C^K := pow_le_pow_right₀ C1 hc
  have wprod : (∏ p ∈ P, (W p)^y.factorization p) = (y:ℝ)^ε := by
    trans ∏ p ∈ P, ((p:ℝ)^y.factorization p)^ε
    · apply prod_congr rfl
      intro p _
      exact rpow_pow_comm (show (0:ℝ) ≤ p by positivity) _ _
    rw [finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have eq : (∏ p ∈ P, (p:ℝ)^y.factorization p) = (y:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hy.ne').symm
    rw [eq]
  calc
    (y.divisors.card:ℝ) = ∏ p ∈ P, ((y.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hy.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ P, u p*(W p)^y.factorization p :=
      prod_le_prod (fun _ _ => by positivity) term
    _ = (∏ p ∈ P,u p)*(y:ℝ)^ε := by rw [prod_mul_distrib,wprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right uj (rpow_nonneg (by positivity) _)

theorem uniform (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ n^3 →
    (y.divisors.card : ℝ) ≤ (n:ℝ)^δ := by
  let ε := δ/6
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hb⟩ := pointwise ε he
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C] with n hn y hy hyn
  have hpow : (y:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hyn
  have hp : ((n:ℝ)^3)^ε = (n:ℝ)^(δ/2) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ C*(y:ℝ)^ε := hb y hy
    _ ≤ C*((n:ℝ)^3)^ε := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hpow he.le) hC.le
    _ = C*(n:ℝ)^(δ/2) := by rw [hp]
    _ ≤ (n:ℝ)^(δ/2)*(n:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [← rpow_add' (by positivity) (by linarith : δ/2+δ/2 ≠ 0), show δ/2+δ/2=δ by ring]

end DivisorGrowth


/-- Each divisor has at least q distinct multiples in a window of length nq. -/
lemma many_multiples (r n q : ℕ) (U : Finset ℕ)
    (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n) :
    ∀ d ∈ U, q ≤ (((Finset.Icc (r+1) (r+n*q)).filter
      (fun y => ∃ k ∈ U, k ∣ y)).filter (d ∣ ·)).card := by
  classical
  let I := Finset.Icc (r+1) (r+n*q)
  intro d hd
  change q ≤ ((I.filter (fun y => ∃ k ∈ U, k ∣ y)).filter (d ∣ ·)).card
  obtain ⟨hd0, hdn⟩ := hU d hd
  let g (j : ℕ) := (r / d + 1 + j) * d
  have hg : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hij
    omega
  rw [← Finset.card_range q, ← Finset.card_image_of_injective _ hg]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hjq := Finset.mem_range.mp hj
  have hdiv : d ∣ g j := dvd_mul_left _ _
  have hlo := Nat.mod_lt r (by omega : 0 < d)
  have heq := Nat.mod_add_div r d
  rw [Nat.mul_comm d (r/d)] at heq
  have hmul : (j+1)*d ≤ q*n := Nat.mul_le_mul (by omega) hdn
  have hin : g j ∈ I := by
    apply Finset.mem_Icc.mpr
    dsimp [g]
    rw [show r/d+1+j = r/d+(j+1) by omega, Nat.add_mul]
    rw [Nat.mul_comm q n] at hmul
    constructor
    · have := Nat.mul_le_mul_right d (show 1 ≤ j+1 by omega)
      simp only [one_mul] at this
      omega
    · omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hin, d, hd, hdiv⟩, hdiv⟩


/-- The cubic obstruction only uses bounds on divisors of small differences,
even when the shift is arbitrarily large. -/
theorem cubic (r n q D : ℕ) (U : Finset ℕ)
    (hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n)
    (τ : ∀ z, 0 < z → z ≤ 2*(n*(3*q)) → z.divisors.card ≤ D)
    (fail : ((Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y).card < U.card) :
    q^3 ≤ D*(D+1)*U.card := by
  let X := (Icc (r+1) (r+n*q)).filter fun y => ∃ d ∈ U, d ∣ y
  let Y := (Icc (r+1) (r+n*(3*q))).filter fun y => ∃ d ∈ U, d ∣ y
  change Y.card < U.card at fail
  have sub : X ⊆ Y := by
    intro u h
    obtain ⟨hu,e⟩ := mem_filter.mp h
    obtain ⟨l,w⟩ := mem_Icc.mp hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,w.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) _)⟩,e⟩
  let f := fun u => (U.filter (· ∣ u)).card
  have hi : (∑ u ∈ X, f u^2)*q ≤ Y.card*(U.card + Y.card*D)*D := by
    apply path_bound U X Y r (n*(3*q)) q D (fun e he => (hU e he).1) (filter_subset ..) τ
    intro u hx e he dv j hj
    have l := mem_Icc.mp (mem_filter.mp hx).1
    have je : j*e ≤ n*q := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul (mem_Icc.mp hj).2 (hU e he).2
    have eq : n*(3*q) = 3*(n*q) := by ring
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,he,dvd_add dv (dvd_mul_left ..)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,he,dvd_add dv (dvd_mul_of_dvd_right (dvd_mul_left ..) _)⟩⟩
  have inc : U.card*q ≤ ∑ u ∈ X, f u := by
    have l := sum_le_sum (s:=U) (many_multiples r n q U hU)
    simp only [card_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at l
    dsimp [f,X]
    simp only [card_filter]
    rwa [sum_comm]
  have lo : (U.card*q)^2 ≤ U.card * ∑ u ∈ X, f u^2 :=
    (Nat.pow_le_pow_left inc 2).trans ((cs X f).trans
      (Nat.mul_le_mul_right _ ((card_le_card sub).trans fail.le)))
  apply Nat.le_of_mul_le_mul_left (c:=U.card^2) _ (pow_pos (by omega) _)
  calc
    _ = (U.card*q)^2*q := by ring
    _ ≤ (U.card*(∑ u ∈ X, f u^2))*q := Nat.mul_le_mul_right _ lo
    _ = U.card*((∑ u ∈ X, f u^2)*q) := by ring
    _ ≤ U.card*(Y.card*(U.card + Y.card*D)*D) := Nat.mul_le_mul_left _ hi
    _ ≤ U.card*(U.card*(U.card + U.card*D)*D) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul fail.le
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ fail.le) _)))
    _ = _ := by ring


lemma join_windows (U : Finset ℕ) (m w h : ℕ) :
    ((Icc (m+1) (m+w)).filter fun y => ∃ d ∈ U, d ∣ y).card +
    ((Icc (m+w+1) (m+w+h)).filter fun y => ∃ d ∈ U, d ∣ y).card ≤
    ((Icc (m+1) (m+(w+h))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  rw [←card_union_of_disjoint]
  · apply card_le_card
    intro y hy
    rcases mem_union.mp hy with l|l <;>
      obtain ⟨a,b⟩ := mem_filter.mp l <;> rw [mem_Icc] at a <;>
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),b⟩
  · apply disjoint_left.mpr
    intro y hy hz
    have := mem_Icc.mp (mem_filter.mp hy).1
    have := mem_Icc.mp (mem_filter.mp hz).1
    omega

lemma repeat_windows (U : Finset ℕ) (m h a : ℕ)
    (many : ∀ r, a ≤ ((Icc (r+1) (r+h)).filter fun y => ∃ d ∈ U, d ∣ y).card) (k : ℕ) :
    k*a ≤ ((Icc (m+1) (m+k*h)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (Nat.add_le_add ih (many (m+k*h))).trans (join_windows U m (k*h) h)

theorem transversal_windows (U : Finset ℕ) (p : ℕ → ℕ) (q h : ℕ)
    (one : ∀ T ⊆ U, Set.InjOn p (T : Set ℕ) →
      ∀ r, T.card ≤ ((Icc (r+1) (r+h)).filter fun y => ∃ d ∈ T, d ∣ y).card)
    (many : ∀ T ⊆ U, (∀ d ∈ T, q < (T.filter fun e => p e = p d).card) →
      ∀ r, T.card ≤ ((Icc (r+1) (r+h)).filter fun y => ∃ d ∈ T, d ∣ y).card)
    (m : ℕ) :
    U.card ≤ ((Icc (m+1) (m+(q*h+h))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
  classical
  let small := fun d => (U.filter fun e => p e = p d).card ≤ q
  let V := U.filter small
  let W := U.filter fun d => ¬small d
  let G := V.image p
  have choice : ∀ g ∈ G, ∃ d ∈ V, p d = g := fun g hg => mem_image.mp hg
  choose! rep inside right using choice
  let T := G.image rep
  have sub : T ⊆ U := by
    intro t ht
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (inside g hg)).1
  have inj : Set.InjOn p (T : Set ℕ) := by
    intro a ha b hb eq
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [right g hg,right j hj] at eq
    rw [eq]
  have size : V.card ≤ q*T.card := by
    have bij : Set.InjOn rep (G : Set ℕ) := by
      intro g hg j hj eq
      rw [←right g hg,←right j hj,eq]
    have cover : V.filter (fun d => p d ∈ G) = V :=
      filter_true_of_mem (fun d hd => mem_image_of_mem p hd)
    have count := sum_card_fiberwise_eq_card_filter V G p
    rw [cover] at count
    rw [show T.card=G.card from card_image_of_injOn bij,←count]
    calc
      _ ≤ ∑ _g ∈ G, q := by
        apply sum_le_sum
        intro g hg
        have l : (U.filter fun e => p e = p (rep g)).card ≤ q :=
          (mem_filter.mp (inside g hg)).2
        rw [right g hg] at l
        exact (card_le_card (filter_subset_filter _ (filter_subset _ U))).trans l
      _ = _ := by simp [Nat.mul_comm]
  have low : V.card ≤ ((Icc (m+1) (m+q*h)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
    apply size.trans
    apply repeat_windows
    intro r
    apply (one T sub inj r).trans
    apply card_le_card
    intro y hy
    obtain ⟨l,d,hd,dv⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨l,d,sub hd,dv⟩
  have rich : ∀ d ∈ W, q < (W.filter fun e => p e = p d).card := by
    intro d hd
    have x : ¬small d := (mem_filter.mp hd).2
    have id : W.filter (fun e => p e = p d) = U.filter (fun e => p e = p d) := by
      ext e
      simp only [W,mem_filter]
      refine ⟨fun t => ⟨t.1.1,t.2⟩,?_⟩
      rintro ⟨hu,eq⟩
      exact ⟨⟨hu,by simpa only [small,eq] using x⟩,eq⟩
    rw [id]
    exact Nat.lt_of_not_ge x
  have high : W.card ≤ ((Icc (m+q*h+1) (m+q*h+h)).filter fun y => ∃ d ∈ U, d ∣ y).card := by
    apply (many W (filter_subset ..) rich (m+q*h)).trans
    apply card_le_card
    intro y hy
    obtain ⟨l,d,hd,dv⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨l,d,(mem_filter.mp hd).1,dv⟩
  have tot : V.card+W.card=U.card := card_filter_add_card_filter_not small
  exact tot ▸ ((Nat.add_le_add low high).trans (join_windows U m (q*h) h))

lemma match_residue (n r q : ℕ) (P : ℕ → Prop)
    (hHall : ∀ U : Finset ℕ,
      (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ P d) →
      U.card ≤ ((Finset.Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ U, d ∣ y)).card) :
    ∃ a : Fin n → ℕ,
      Set.InjOn a {i | P (i.val+1)} ∧
      ∀ i : Fin n, (P (i.val+1)) →
        r < a i ∧ a i ≤ r+n*q ∧ (i.val+1) ∣ a i := by
  classical
  let R := {i : Fin n | P (i.val+1)}
  let val (i : R) := i.val.val+1
  have hval : Function.Injective val := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_right_cancel hij
  let I := Finset.Icc (r+1) (r+n*q)
  let T (i : R) := I.filter (val i ∣ ·)
  have hex : ∀ t : Finset R, t.card ≤ (t.biUnion T).card := by
    intro t
    let U := t.image val
    have hU : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ P d := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.val.isLt, i.property⟩
    have hc : U.card = t.card := Finset.card_image_of_injective t hval
    rw [← hc]
    apply (hHall U hU).trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyI,d,hd,hdy⟩ := Finset.mem_filter.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_biUnion.mpr ⟨i,hi, Finset.mem_filter.mpr ⟨hyI,hdy⟩⟩
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hex
  let a (i : Fin n) := if hi : i ∈ R then f ⟨i,hi⟩ else 0
  refine ⟨a, ?_, ?_⟩
  · intro i hi j hj hij
    change i ∈ R at hi
    change j ∈ R at hj
    have he : f ⟨i,hi⟩ = f ⟨j,hj⟩ := by simpa [a, hi, hj] using hij
    exact congrArg Subtype.val (hf he)
  · intro i hi
    change i ∈ R at hi
    obtain ⟨hI,hd⟩ := Finset.mem_filter.mp (ht ⟨i,hi⟩)
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hI
    simpa [a,hi,val] using (show r < f ⟨i,hi⟩ ∧ f ⟨i,hi⟩ ≤ r+n*q ∧ (i.val+1) ∣ f ⟨i,hi⟩
      from ⟨hl,hu,hd⟩)


lemma width {n q : ℕ} {δ ε : ℝ} (hn : 1 ≤ n)
    (big : 7 ≤ (n:ℝ)^δ) (hq : (q:ℝ) ≤ (n:ℝ)^δ) (hex : 3*δ ≤ ε) :
    ((n*(3*q*(q+1))+1:ℕ):ℝ) ≤ (n:ℝ)^(1+ε) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have a : (q:ℝ)+1 ≤ 2*(n:ℝ)^δ := by linarith
  have b : 3*(q:ℝ)*((q:ℝ)+1) ≤ 6*((n:ℝ)^δ)^2 := by
    have v := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 3))
      a (by positivity) (by positivity)
    linarith
  have c : (1:ℝ) ≤ n*((n:ℝ)^δ)^2 :=
    one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by linarith))
  push_cast
  calc
    _ ≤ n*(6*((n:ℝ)^δ)^2)+1 := by gcongr
    _ ≤ 7*(n:ℝ)*((n:ℝ)^δ)^2 := by linarith
    _ ≤ (n:ℝ)^δ * n * ((n:ℝ)^δ)^2 := by gcongr
    _ = (n:ℝ)^(1+3*δ) := by
      rw [show 1+3*δ = 1 + (δ + (δ+δ)) by ring,Real.rpow_add pos,Real.rpow_add pos,Real.rpow_add pos,Real.rpow_one]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by linarith)

lemma range_bound {n q : ℕ} {δ : ℝ} (hn : 6 ≤ n) (hd : δ ≤ 1)
    (hq : (q:ℝ) ≤ (n:ℝ)^δ) : 2*(n*(3*q)) ≤ n^3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l : q ≤ n := by
    have v := hq.trans (Real.rpow_le_rpow_of_exponent_le h hd)
    rw [Real.rpow_one] at v
    exact_mod_cast v
  calc
    _ = 6*n*q := by ring
    _ ≤ n*n*n := by gcongr
    _ = _ := by ring


/-- The cubic cutoff alone gives the 4/3 + ε bound for all divisors,
without either of the remaining hypotheses. -/
theorem all_divisors (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∃ L : ℕ, Erdos711.HasDivisibleDistinctTuple n m L ∧
      (L:ℝ) ≤ (n:ℝ)^(4/3+ε) := by
  classical
  let η := min (ε/2) (1/3)
  let δ := 1/3+η
  have eta : 0 < η := lt_min (by positivity) (by norm_num)
  have small : η ≤ ε/2 := min_le_left _ _
  have third : η ≤ 1/3 := min_le_right _ _
  have hd : δ ≤ 1 := by dsimp [δ]; linarith
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop eta).comp tendsto_natCast_atTop_atTop
  filter_upwards [DivisorGrowth.uniform η eta,grow.eventually_ge_atTop 17,
    eventually_ge_atTop (6:ℕ)] with n hτ big hn m
  let q := ⌊(n:ℝ)^δ⌋₊
  let D := ⌊(n:ℝ)^η⌋₊
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0:ℝ) < n := by linarith
  have hq : (q:ℝ) ≤ (n:ℝ)^δ := Nat.floor_le (by positivity)
  have hD : (D:ℝ) ≤ (n:ℝ)^η := Nat.floor_le (by positivity)
  have ge : (n:ℝ)^η ≤ (n:ℝ)^δ :=
    Real.rpow_le_rpow_of_exponent_le h (by dsimp [δ]; linarith)
  have qq : (n:ℝ)^δ ≤ 2*q := by
    have v : (n:ℝ)^δ < (q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have exp : ((n:ℝ)^δ)^3 = (n:ℝ)^η * n * ((n:ℝ)^η)^2 := by
    rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)) η 2]
    rw [show δ * (↑(3:ℕ):ℝ) = η+1+η*↑(2:ℕ) by dsimp [δ]; ring,
      Real.rpow_add pos,Real.rpow_add pos,Real.rpow_one]
  have cutoff : D*(D+1)*n < q^3 := by
    have a : (D:ℝ)+1 ≤ 2*(n:ℝ)^η := by linarith
    have b : (D:ℝ)*((D:ℝ)+1)*n ≤ (n:ℝ)^η*(2*(n:ℝ)^η)*n := by gcongr
    have c : 16*(n:ℝ)*((n:ℝ)^η)^2 < (n:ℝ)^η * n * ((n:ℝ)^η)^2 := by
      have l : 16 < (n:ℝ)^η := by linarith
      gcongr
    have v : ((n:ℝ)^δ)^3 ≤ (2*(q:ℝ))^3 := by gcongr
    rw [exp] at v
    have ans : (D:ℝ)*((D:ℝ)+1)*n < (q:ℝ)^3 := by linarith only [b,c,v]
    exact_mod_cast ans
  have τ : ∀ z, 0 < z → z ≤ 2*(n*(3*q)) → z.divisors.card ≤ D :=
    fun z hz l => Nat.le_floor (hτ z hz (l.trans (range_bound hn hd hq)))
  obtain ⟨a,inj,ok⟩ := match_residue n m (3*q) (fun _ => True) (by
    intro U hu
    by_contra! fail
    have card : U.card ≤ n := by
      have sub : U ⊆ Icc 1 n := fun d hd => mem_Icc.mpr ⟨(hu d hd).1,(hu d hd).2.1⟩
      simpa using card_le_card sub
    exact cutoff.not_ge ((cubic m n q D U
      (fun d hd => ⟨(hu d hd).1,(hu d hd).2.1⟩) τ fail).trans (Nat.mul_le_mul_left _ card)))
  refine ⟨n*(3*q)+1,⟨a,fun i j e => inj (show True from trivial) (show True from trivial) e,?_⟩,?_⟩
  · intro i
    obtain ⟨l,u,d⟩ := ok i trivial
    exact ⟨l,by omega,d⟩
  · push_cast
    have le : 1 ≤ (n:ℝ)*(n:ℝ)^δ := one_le_mul_of_one_le_of_one_le h (by linarith)
    calc
      _ ≤ 4*(n:ℝ)*(n:ℝ)^δ := by linarith [mul_le_mul_of_nonneg_left hq pos.le]
      _ ≤ (n:ℝ)^η * n * (n:ℝ)^δ := by gcongr; linarith
      _ = (n:ℝ)^(η+1+δ) := by rw [Real.rpow_add pos (η+1) δ,Real.rpow_add pos η 1,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by dsimp [δ]; linarith)

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2.H2 := by
  classical
  intro single rich ε he
  let δ := min (ε/3) (1/3)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have third : δ ≤ 1/3 := min_le_right _ _
  have small : 3*δ ≤ ε := by
    have := min_le_left (ε/3) (1/3 : ℝ)
    dsimp [δ]
    linarith
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [single δ hd third,rich δ hd third,DivisorGrowth.uniform (δ^2) (by positivity),
    grow.eventually_ge_atTop 7,eventually_ge_atTop (6:ℕ)] with n s t ht big hn m
  let q := ⌊(n:ℝ)^δ⌋₊
  let D := ⌊(n:ℝ)^(δ^2)⌋₊
  have hq : (q:ℝ) ≤ (n:ℝ)^δ := Nat.floor_le (by positivity)
  have span := range_bound hn (by linarith : δ ≤ 1) hq
  have τ : ∀ z, 0 < z → z ≤ 2*(n*(3*q)) → z.divisors.card ≤ D :=
    fun z hz l => Nat.le_floor (ht z hz (l.trans span))
  have hall : ∀ U : Finset ℕ,
      (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
      U.card ≤ ((Icc (m+1) (m+n*(3*q*(q+1)))).filter fun y => ∃ d ∈ U, d ∣ y).card := by
    intro U hU
    have good : ∀ d ∈ U, ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p :=
      fun d hd => (hU d hd).2.2
    choose! p hp using good
    have bound : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n :=
      fun d hd => ⟨(hU d hd).1,(hU d hd).2.1⟩
    have label : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ (p d).Prime ∧ p d ∣ d ∧ Nat.sqrt n < p d :=
      fun d hd => ⟨(bound d hd).1,(bound d hd).2,hp d hd⟩
    rw [show n*(3*q*(q+1)) = q*(n*(3*q))+n*(3*q) by ring]
    apply transversal_windows U p
    · intro T sub inj r
      by_contra! fail
      have cut := cubic r n q D T (fun d hd => bound d (sub hd)) τ fail
      exact fail.not_ge (s T p (fun d hd => label d (sub hd)) cut inj r)
    · intro T sub many r
      by_contra! fail
      have cut := cubic r n q D T (fun d hd => bound d (sub hd)) τ fail
      exact fail.not_ge (t T p (fun d hd => label d (sub hd)) cut many r)
  obtain ⟨a,inj,ok⟩ := match_residue n m (3*q*(q+1))
    (fun d => ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) hall
  refine ⟨n*(3*q*(q+1))+1,width (by omega) big hq small,a,inj,?_⟩
  intro i hi
  obtain ⟨l,u,d⟩ := ok i hi
  exact ⟨l,by omega,d⟩

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R3
