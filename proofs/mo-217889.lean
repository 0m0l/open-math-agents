import OMAStatements.S_mo_217889

open MvPolynomial Finset
namespace Orbit
noncomputable section
variable {σ K : Type} [Field K] {Q : ℕ}

def geo (f : MvPolynomial σ K) (i : σ) (Q L : ℕ) :=
  ∑ j ∈ range (L+1), (X i ^ Q) ^ j * f ^ (L+1-1-j)

lemma geo_bound (i : σ) (L : ℕ) {f : MvPolynomial σ K} (hf : f.totalDegree < Q) :
    (geo f i Q L).totalDegree ≤ Q * L := by
  apply totalDegree_finsetSum_le
  intro j hj
  simp only [mem_range, Nat.lt_succ_iff] at hj
  apply (totalDegree_mul ..).trans
  rw [← pow_mul, totalDegree_X_pow]
  apply (Nat.add_le_add_left ((totalDegree_pow ..).trans
    (Nat.mul_le_mul_left _ hf.le)) _).trans
  rw [Nat.add_sub_cancel, mul_comm (L-j), ← mul_add, Nat.add_sub_of_le hj]

lemma geo_coeff (i : σ) (L : ℕ) {f g : MvPolynomial σ K} (hf : f.totalDegree < Q)
    (e : σ →₀ ℕ) (he : g.totalDegree ≤ e.degree) :
    coeff (e + Finsupp.single i (Q * L)) (g * geo f i Q L) = coeff e g := by
  unfold geo
  rw [sum_range_succ, mul_add, coeff_add]
  have hz : coeff (e + Finsupp.single i (Q * L))
      (g * ∑ j ∈ range L, (X i ^ Q) ^ j * f ^ (L+1-1-j)) = 0 := by
    rw [Finset.mul_sum, coeff_sum]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, map_add, Finsupp.degree_single]
    apply lt_of_le_of_lt (totalDegree_mul ..)
    apply Nat.add_lt_add_of_le_of_lt he
    apply lt_of_le_of_lt (totalDegree_mul ..)
    rw [← pow_mul, totalDegree_X_pow, Nat.add_sub_cancel]
    have h := (totalDegree_pow f (L-j)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hf (by omega))
    apply lt_of_lt_of_eq (Nat.add_lt_add_left h (Q*j))
    rw [mul_comm (L-j), ← mul_add, Nat.add_sub_of_le hj'.le]
  rw [hz, zero_add, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, ← pow_mul,
    X_pow_eq_monomial, coeff_mul_monomial, mul_one]

lemma prod_bound (s : Finset σ) (L : ℕ) {F : σ → MvPolynomial σ K}
    (hf : ∀ i, (F i).totalDegree < Q) :
    (∏ i ∈ s, geo (F i) i Q L).totalDegree ≤ s.card * (Q * L) := by
  apply (totalDegree_finsetProd ..).trans
  simpa using sum_le_sum (s := s) (fun i _ => geo_bound i L (hf i))

def shiftExp (s : Finset σ) (w : ℕ) := ∑ i ∈ s, Finsupp.single i w

lemma shift_deg (s : Finset σ) (w : ℕ) : (shiftExp s w).degree = s.card * w := by
  simp [shiftExp]

lemma prod_coeff (s : Finset σ) (L : ℕ) {F : σ → MvPolynomial σ K}
    (hf : ∀ i, (F i).totalDegree < Q) {g : MvPolynomial σ K}
    (e : σ →₀ ℕ) (he : g.totalDegree ≤ e.degree) :
    coeff (e + shiftExp s (Q * L)) (g * ∏ i ∈ s, geo (F i) i Q L) = coeff e g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftExp]
  | @insert i s hi ih =>
    have hs : shiftExp (insert i s) (Q * L) =
        shiftExp s (Q * L) + Finsupp.single i (Q * L) := by
      rw [shiftExp, sum_insert hi, add_comm, shiftExp]
    rw [hs, ← add_assoc, prod_insert hi, mul_comm (geo _ _ _ _), ← mul_assoc,
      geo_coeff i L (hf i) _ _, ih]
    rw [map_add, shift_deg]
    exact (totalDegree_mul ..).trans (Nat.add_le_add he (prod_bound s L hf))

variable [Fintype σ]
set_option maxHeartbeats 800000 in
theorem low_not_mem {F : σ → MvPolynomial σ K} (hf : ∀ i, (F i).totalDegree < Q)
    {g : MvPolynomial σ K} (hg : g.totalDegree < Q) (hne : g ≠ 0) :
    g ∉ Ideal.span (Set.range fun i => X i ^ Q - F i) := by
  classical
  intro h
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let L := (univ : Finset σ).sup fun i => (a i).totalDegree + (F i).totalDegree + 1
  obtain ⟨e, he, hdeg⟩ := Finset.exists_mem_eq_sup g.support
    (show g.support.Nonempty from support_nonempty.mpr hne) (fun e => Finsupp.degree e)
  have heq : g.totalDegree = e.degree := hdeg
  let u := e + shiftExp univ (Q * L)
  let b := fun i => geo (F i) i Q L
  have key (i : σ) : coeff u (a i * (X i ^ Q - F i) * ∏ j, b j) = 0 := by
    let s := univ.erase i
    let r := a i * ∏ j ∈ s, b j
    have step : a i * (X i ^ Q - F i) * ∏ j, b j =
        r * (X i ^ (Q * (L+1)) - F i ^ (L+1)) := by
      rw [← mul_prod_erase _ b (mem_univ i), pow_mul, ← geom_sum₂_mul]
      unfold r s b geo
      ring
    rw [step, mul_sub, coeff_sub, X_pow_eq_monomial, coeff_mul_monomial']
    have hu : ¬ Finsupp.single i (Q * (L+1)) ≤ u := by
      intro hle
      have hi := hle i
      have hei := Finsupp.le_degree i e
      simp [u, shiftExp, Finsupp.single_apply, Nat.mul_succ] at hi
      omega
    rw [if_neg hu, zero_sub, neg_eq_zero]
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, show u = e + shiftExp univ (Q * L) from rfl, map_add, shift_deg]
    have hc : univ.card = s.card + 1 := (card_erase_add_one (mem_univ i)).symm
    rw [hc, Nat.succ_mul]
    have haL : (a i).totalDegree + (F i).totalDegree + 1 ≤ L :=
      le_sup (f := fun j => (a j).totalDegree + (F j).totalDegree + 1) (mem_univ i)
    have hr := (totalDegree_mul (a i) (∏ j ∈ s, b j)).trans
      (Nat.add_le_add_left (prod_bound s L hf) _)
    have hb := (totalDegree_mul r (F i ^ (L+1))).trans
      (Nat.add_le_add hr (totalDegree_pow ..))
    have hm := Nat.mul_le_mul_right L (show (F i).totalDegree + 1 ≤ Q from hf i)
    rw [Nat.succ_mul] at hm
    rw [Nat.succ_mul, mul_comm L] at hb
    omega
  have hz : coeff u (g * ∏ j, b j) = 0 := by
    rw [← ha, sum_mul, coeff_sum]
    exact sum_eq_zero fun i _ => key i
  exact (mem_support_iff.mp he) ((prod_coeff univ L hf e heq.le).symm.trans hz)
end
end Orbit

open MvPolynomial Finset
namespace Orbit
noncomputable section
variable {σ R A B : Type} [Fintype σ] [CommRing R] [CommRing A] [CommRing B] [Algebra A B]

def box (s : σ → ℕ) : Set (σ →₀ ℕ) := {e | ∀ i, e i < s i}

lemma box_finite (s : σ → ℕ) : (box s).Finite := by
  classical
  let v := Finsupp.equivFunOnFinite.symm s
  exact (Set.finite_Iic v).subset (fun e he i => (he i).le)

set_option maxHeartbeats 600000 in
lemma span_box (f : MvPolynomial σ R →+* B) (fs : Function.Surjective f)
    (fc : ∀ c, ∃ a : A, f (C c) = algebraMap A B a)
    (s : σ → ℕ) (G : σ → σ → MvPolynomial σ R)
    (dg : ∀ i j, (G i j).totalDegree < s i) (b : σ → σ → A)
    (rel : ∀ i, f (X i ^ s i) = ∑ j, b i j • f (G i j)) :
    Submodule.span A ((fun e => f (monomial e 1)) '' box s) = ⊤ := by
  classical
  let V := Submodule.span A ((fun e => f (monomial e 1)) '' box s)
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨p, rfl⟩ := fs y
  change f p ∈ V
  induction p using WellFounded.induction (measure (fun p : MvPolynomial σ R => p.totalDegree)).wf with
  | h p ih =>
    rw [p.as_sum, map_sum]
    apply V.sum_mem
    intro e he
    by_cases h : e ∈ box s
    · obtain ⟨a, ha⟩ := fc (coeff e p)
      have hv : f (monomial e 1) ∈ V := Submodule.subset_span ⟨e, h, rfl⟩
      simpa only [Algebra.smul_def, ← ha, ← map_mul, C_mul_monomial, mul_one] using V.smul_mem a hv
    change ¬ ∀ i, e i < s i at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    let u := e - Finsupp.single i (s i)
    have hu : u + Finsupp.single i (s i) = e := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr hi)
    have hd : u.degree + s i ≤ p.totalDegree := by
      rw [← Finsupp.degree_single i (s i), ← map_add, hu]
      exact le_totalDegree he
    have hm : monomial e (coeff e p) = monomial u (coeff e p) * X i ^ s i := by
      rw [X_pow_eq_monomial, monomial_mul, hu, mul_one]
    rw [hm, map_mul, rel, Finset.mul_sum]
    apply V.sum_mem
    intro j _
    rw [mul_smul_comm, ← map_mul]
    apply V.smul_mem
    apply ih
    apply lt_of_le_of_lt (totalDegree_mul ..)
    exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (totalDegree_monomial_le ..)
      (dg i j)) hd

end
end Orbit

namespace Orbit
open MvPolynomial
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

lemma stabilize [Module.Finite K B] (I : Ideal B) (N : ℕ) (h : Module.finrank K B ≤ N) :
    I ^ N ≤ I ^ (N+1) := by
  by_contra bad
  have strict (n : ℕ) (hn : n ≤ N) : I ^ (n+1) < I ^ n := by
    apply lt_of_le_not_ge (Ideal.pow_le_pow_right (by omega))
    intro hl
    apply bad
    have ht := Ideal.mul_mono hl (le_refl (I ^ (N-n)))
    rwa [← pow_add, ← pow_add, show n + (N-n) = N by omega,
      show n + 1 + (N-n) = N+1 by omega] at ht
  let r (n : ℕ) := Module.finrank K ((I ^ n).restrictScalars K)
  have bound (n : ℕ) (hn : n ≤ N+1) : r n + n ≤ N := by
    induction n with
    | zero =>
      exact (Submodule.finrank_le _).trans h
    | succ n ih =>
      have ht : r (n+1) < r n := Submodule.finrank_lt_finrank_of_lt
        ((Submodule.restrictScalars_lt K).mpr (strict n (by omega)))
      specialize ih (by omega)
      omega
  specialize bound (N+1) le_rfl
  omega

lemma pow_escape {R : Type} [CommRing R] [IsNoetherianRing R] (K : Type) [Field K]
    [Algebra K R] (J M : Ideal R) (g : R) (N : ℕ) (hJ : J ≤ M)
    (hM : M ≠ ⊤) (hcol : J.colon {g ^ N} ≤ M)
    [Module.Finite K (R ⧸ (J ⊔ M ^ (N+1)))]
    (hr : Module.finrank K (R ⧸ (J ⊔ M ^ (N+1))) ≤ N) : g ∉ M := by
  intro hg
  let I := J ⊔ M ^ (N+1)
  let π := Ideal.Quotient.mk I
  have hm : M ^ N ≤ I := by
    have hs := stabilize (M.map π) N hr
    rw [← Ideal.map_pow, ← Ideal.map_pow,
      (Ideal.map_eq_bot_iff_le_ker (I := M ^ (N+1)) π).mpr (by rw [Ideal.mk_ker]; exact le_sup_right)] at hs
    simpa [π, Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker π).mp (bot_unique hs)
  let q := Ideal.Quotient.mk J
  have hl : M.map q ^ N ≤ M.map q • (M.map q ^ N) := by
    change M.map q ^ N ≤ M.map q * M.map q ^ N
    rw [← pow_succ', ← Ideal.map_pow, ← Ideal.map_pow]
    have ht := Ideal.map_mono (f := q) hm
    rw [show I = J ⊔ M ^ (N+1) from rfl, Ideal.map_sup,
      (Ideal.map_eq_bot_iff_le_ker (I := J) q).mpr (by rw [Ideal.mk_ker]), bot_sup_eq] at ht
    exact ht
  obtain ⟨a, ha, he⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ (IsNoetherian.noetherian _) hl
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr' : r - 1 ∈ M := by
    have ht : r - 1 ∈ (M.map q).comap q := by
      rw [Ideal.mem_comap, map_sub, map_one]
      exact ha
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      show Ideal.comap q ⊥ = J from Ideal.mk_ker, sup_eq_left.mpr hJ] at ht
    exact ht
  have hrm : r ∈ M := by
    apply hcol
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    apply he
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem q (Ideal.pow_mem_pow hg N)
  exact hM ((Ideal.eq_top_iff_one M).mpr (by simpa using M.sub_mem hrm hr'))
end Orbit

open MvPolynomial Finset
namespace Orbit

lemma deriv_integral {R B : Type} [CommRing R] [CommRing B] [IsDomain B] [CharZero B]
    [Algebra R B] (D : Derivation R B B) (A : Subalgebra R B)
    (hD : ∀ a : A, D a = 0) (x : B) (hx : IsIntegral A x) : D x = 0 := by
  by_contra h
  obtain ⟨p, hp, he⟩ := hx
  suffices ∀ f : Polynomial A, Polynomial.aeval x f = 0 → f = 0 from hp.ne_zero (this p he)
  intro f
  induction f using WellFounded.induction (measure (fun f : Polynomial A => f.natDegree)).wf with
  | h f ih =>
    intro hf
    by_cases hz : f.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.aeval_C] at hf
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz,
        show f.coeff 0 = 0 from Subtype.ext hf, map_zero]
    have hd (q : Polynomial A) :
        D (Polynomial.aeval x q) = Polynomial.aeval x q.derivative * D x := by
      induction q using Polynomial.induction_on with
      | C a => simp [hD]
      | add a b ha hb => simp only [map_add, ha, hb, add_mul]
      | monomial n a ha =>
        rw [pow_succ, ← mul_assoc]
        rw [map_mul, Polynomial.aeval_X, D.leibniz, Polynomial.derivative_mul, ha,
          Polynomial.derivative_X, map_add, map_mul _ _ Polynomial.X, map_mul _ _ 1, Polynomial.aeval_X,
          map_one, smul_eq_mul, smul_eq_mul]
        ring
    have ht := hd f
    rw [hf, map_zero] at ht
    exact False.elim ((Polynomial.derivative_ne_zero.mpr hz)
      (ih f.derivative (Polynomial.natDegree_derivative_lt hz)
        ((mul_eq_zero.mp ht.symm).resolve_right h)))

variable {σ : Type} [Fintype σ] [DecidableEq σ]
noncomputable def jac (F : σ → MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  (Matrix.of fun i j => pderiv j (F i)).det

set_option maxHeartbeats 600000 in
lemma jac_ne (F : σ → MvPolynomial σ ℂ) (s : σ → ℕ) (G : σ → σ → MvPolynomial σ ℂ)
    (dg : ∀ i j, (G i j).totalDegree < s i)
    (rel : ∀ i, X i ^ s i = ∑ j, G i j * F j) : jac F ≠ 0 := by
  intro hz
  obtain ⟨v, hv, he⟩ := (Matrix.exists_mulVec_eq_zero_iff
    (M := Matrix.of fun i j => pderiv j (F i))).mpr hz
  let D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) := ∑ i, v i • pderiv i
  have hd (a : MvPolynomial σ ℂ) : D a = ∑ i, v i * pderiv i a := by
    unfold D
    generalize (univ : Finset σ) = u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => simp [sum_insert hi, ih]
  let A : Subalgebra ℂ (MvPolynomial σ ℂ) :=
    { carrier := {p | D p = 0}
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        simp only [Set.mem_ofPred_eq, map_add, ha, hb, add_zero]
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        simp only [Set.mem_ofPred_eq, D.leibniz, ha, hb, smul_zero, add_zero]
      algebraMap_mem' := fun a => D.map_algebraMap a }
  have hf (i) : F i ∈ A := by
    change D (F i) = 0
    rw [hd]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun he i
  have hspan := span_box (A := A) (RingHom.id _) Function.surjective_id
    (fun c => ⟨⟨C c, A.algebraMap_mem c⟩, rfl⟩) s G dg (fun _ j => ⟨F j, hf j⟩)
    (by
      intro i
      change X i ^ s i = _
      rw [rel]
      apply sum_congr rfl
      intro j _
      exact mul_comm _ _)
  have : Module.Finite A (MvPolynomial σ ℂ) := by
    constructor
    rw [← hspan]
    exact Submodule.fg_span ((box_finite s).image _)
  apply hv
  funext i
  have hh := deriv_integral D A (fun a => a.property) (X i) (Algebra.IsIntegral.isIntegral _)
  simpa [hd, pderiv_X, Pi.single_apply, mul_ite] using hh
end Orbit

open MvPolynomial Finset
namespace Orbit
variable {σ R : Type} [Fintype σ] [CommRing R] {d : ℕ}
noncomputable def step (F : σ → MvPolynomial σ R) (x : σ → R) : σ → R :=
  fun i => eval x (F i)

noncomputable def it (F : σ → MvPolynomial σ R) : ℕ → σ → MvPolynomial σ R
  | 0 => X
  | k+1 => fun i => aeval (it F k) (F i)

lemma cert (F : σ → MvPolynomial σ R) (hf : ∀ i, (F i).IsHomogeneous d)
    (hd : 2 ≤ d) (hr : ∀ i : σ, X i ∈ (Ideal.span (Set.range F)).radical) :
    ∃ (s : σ → ℕ) (G : σ → σ → MvPolynomial σ R),
      (∀ i j, (G i j).totalDegree + 1 < s i) ∧
      ∀ i, X i ^ s i = ∑ j, G i j * F j := by
  classical
  have h (i : σ) : ∃ (s : ℕ) (g : σ → MvPolynomial σ R),
      (∀ j, (g j).totalDegree + 1 < s) ∧ X i ^ s = ∑ j, g j * F j := by
    obtain ⟨n, hn⟩ := hr i
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show X i ^ (n+d) ∈ Ideal.span (Set.range F) by
        rw [pow_add]; exact Ideal.mul_mem_right _ _ hn)
    refine ⟨n+d, fun j => homogeneousComponent n (a j), fun j =>
      lt_of_le_of_lt (Nat.add_le_add_right (homogeneousComponent_isHomogeneous _ _).totalDegree_le 1)
        (by omega), ?_⟩
    have hh := congrArg (homogeneousComponent (n+d)) ha
    rw [map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow i _)] at hh
    rw [← hh]
    apply sum_congr rfl
    intro j _
    have key (p : MvPolynomial σ R) : homogeneousComponent (n+d) (p * F j) =
        homogeneousComponent n p * F j := by
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => rw [add_mul, map_add, map_add, add_mul, hp, hq]
      | monomial u c =>
        have hm := isHomogeneous_monomial (σ := σ) (d := u) c rfl
        rw [homogeneousComponent_of_mem (hm.mul (hf j)), homogeneousComponent_of_mem hm]
        simp [ite_mul]
    exact key _
  choose s G hg hG using h
  exact ⟨s, G, hg, hG⟩

lemma rad_it (F : σ → MvPolynomial σ R)
    (hr : ∀ i : σ, X i ∈ (Ideal.span (Set.range F)).radical) (k : ℕ) :
    ∀ i : σ, X i ∈ (Ideal.span (Set.range (it F k))).radical := by
  induction k with
  | zero =>
    intro i
    exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
  | succ k ih =>
    intro i
    rw [← Ideal.radical_idem]
    refine Ideal.radical_mono (show Ideal.span (Set.range (it F k)) ≤
      (Ideal.span (Set.range (it F (k+1)))).radical from ?_) (ih i)
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨n, hn⟩ := hr j
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
    refine ⟨n, Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun l => aeval (it F k) (a l), ?_⟩⟩
    simpa only [map_sum, map_mul, map_pow, aeval_X, it] using congrArg (aeval (it F k)) ha

omit [Fintype σ] in
lemma it_hom (F : σ → MvPolynomial σ R) (hf : ∀ i, (F i).IsHomogeneous d) (k : ℕ) :
    ∀ i, (it F k i).IsHomogeneous (d^k) := by
  induction k with
  | zero => simpa [it] using (fun i : σ => isHomogeneous_X (R := R) i)
  | succ k ih => intro i; rw [pow_succ]; exact (hf i).aeval _ ih

lemma finite_fix (F : σ → MvPolynomial σ R) (hf : ∀ i, (F i).IsHomogeneous d)
    (hd : 2 ≤ d) (hr : ∀ i : σ, X i ∈ (Ideal.span (Set.range F)).radical)
    (k : ℕ) (hk : 1 ≤ k) (P : Ideal (MvPolynomial σ R))
    (hp : ∀ i, it F k i - X i ∈ P) :
    Module.Finite R (MvPolynomial σ R ⧸ P) := by
  classical
  obtain ⟨s, G, dg, hg⟩ := cert _ (it_hom F hf k)
    (hd.trans (Nat.le_self_pow (by omega) _)) (rad_it F hr k)
  let q := Ideal.Quotient.mk P
  have he (i) : q (it F k i) = q (X i) := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp i)
  have hspan := span_box (A := R) q Ideal.Quotient.mk_surjective
    (fun c => ⟨c, rfl⟩) s (fun i j => G i j * X j) (fun i j =>
      lt_of_le_of_lt ((totalDegree_mul ..).trans (Nat.add_le_add_left
        (show (X j : MvPolynomial σ R).totalDegree ≤ 1 from (isHomogeneous_X R j).totalDegree_le)
          _)) (dg i j)) (fun _ _ => 1) (by
      intro i
      rw [hg, map_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul, he, one_smul, map_mul])
  constructor
  rw [← hspan]
  exact Submodule.fg_span ((box_finite s).image _)
end Orbit

open MvPolynomial Finset
namespace Orbit
variable {σ K : Type} [Fintype σ] [Field K] [IsAlgClosed K]

set_option maxHeartbeats 800000 in
theorem twisted (F : σ → MvPolynomial σ K) (s : σ → ℕ) (G : σ → σ → MvPolynomial σ K)
    (dg : ∀ i j, (G i j).totalDegree < s i)
    (rel : ∀ i, X i ^ s i = ∑ j, G i j * F j)
    (g : MvPolynomial σ K) (hne : g ≠ 0) (p t : ℕ) [ExpChar K p]
    (hf : ∀ i, (F i).totalDegree < p ^ t)
    (hN : (box s).ncard < p ^ t) (hg : (box s).ncard * g.totalDegree < p ^ t) :
    ∃ x : σ → K, (∀ i, eval x (F i) = x i ^ (p ^ t)) ∧ eval x g ≠ 0 := by
  classical
  let N := (box s).ncard
  let Q := p ^ t
  let J := Ideal.span (Set.range fun i => X i ^ Q - F i)
  have h : g ^ N ∉ J := low_not_mem hf ((totalDegree_pow ..).trans_lt hg) (pow_ne_zero N hne)
  obtain ⟨M, hM, hcol⟩ := Ideal.exists_le_maximal (J.colon {g ^ N}) (by
    intro eq
    have ht : (1 : MvPolynomial σ K) ∈ J.colon {g ^ N} := eq.symm ▸ Submodule.mem_top
    exact h (by simpa using Submodule.mem_colon_singleton.mp ht))
  have hJ : J ≤ M := fun a ha => hcol (Submodule.mem_colon_singleton.mpr
    (show a * g ^ N ∈ J from J.mul_mem_right _ ha))
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hm (a) : a ∈ M ↔ eval x a = 0 := by
    rw [hx, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  have hr (i) : X i ^ Q - F i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  refine ⟨x, fun i => ?_, fun he => ?_⟩
  · symm; simpa [Q, sub_eq_zero] using (hm _).mp (hJ (hr i))
  let I := J ⊔ M ^ (N+1)
  let π := Ideal.Quotient.mk I
  have heq (i) : π (F i) = algebraMap K _ (x i ^ Q) := by
    change π (F i) = π (C (x i ^ Q))
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have hm' : X i - C (x i) ∈ M := (hm _).mpr (by simp)
    have ha : (X i - C (x i)) ^ (p ^ t) ∈ I :=
      (le_sup_right : M ^ (N+1) ≤ I) (Ideal.pow_le_pow_right hN (Ideal.pow_mem_pow hm' _))
    rw [sub_pow_expChar_pow] at ha
    have hb : X i ^ Q - F i ∈ I := (le_sup_left : J ≤ I) (hr i)
    simpa only [Q, sub_sub_sub_cancel_left] using I.sub_mem ha hb
  have hspan := span_box (A := K) π Ideal.Quotient.mk_surjective
    (fun c => ⟨c, rfl⟩) s G dg (fun _ j => x j ^ Q) (by
      intro i
      rw [rel, map_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul, heq, Algebra.smul_def, mul_comm])
  let := (box_finite s).fintype
  have : Module.Finite K (MvPolynomial σ K ⧸ I) :=
    ⟨hspan ▸ Submodule.fg_span ((box_finite s).image (fun e => π (monomial e 1)))⟩
  have hd : Module.finrank K (MvPolynomial σ K ⧸ I) ≤ N := by
    rw [Set.image_eq_range] at hspan
    unfold N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact finrank_le_of_span_eq_top hspan
  exact pow_escape K J M g N hJ hM.ne_top hcol hd ((hm _).mpr he)
end Orbit

open MvPolynomial Finset
namespace Orbit
variable {σ R : Type} [Fintype σ] [CommRing R] [IsDomain R]

set_option maxHeartbeats 900000 in
lemma horizontal (P : Ideal (MvPolynomial σ R)) [P.IsPrime]
    [Module.Finite R (MvPolynomial σ R ⧸ P)]
    (h : P.height ≤ Fintype.card σ) :
    Function.Injective (algebraMap R (MvPolynomial σ R ⧸ P)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hn
  let B := MvPolynomial σ R ⧸ P
  let q := Ideal.Quotient.mk P
  let c := algebraMap R B
  let f (s : Finset σ) := eval₂Hom (C.comp c) (fun i => if i ∈ s then C (q (X i))
    else (X i : MvPolynomial σ B))
  have hprime (s : Finset σ) : (RingHom.ker (f s)).IsPrime := RingHom.ker_isPrime _
  have lower (s : Finset σ) : (s.card : ℕ∞) + 1 ≤ (RingHom.ker (f s)).height := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : (⊥ : Ideal (MvPolynomial σ R)) < RingHom.ker (f ∅) := by
        apply lt_of_le_not_ge bot_le
        intro he
        have hc : C a ∈ RingHom.ker (f ∅) := by
          rw [RingHom.mem_ker, show f ∅ = _ from rfl, eval₂Hom_C, RingHom.comp_apply,
            show c a = 0 from ha, map_zero]
        exact hn (by simpa using he hc)
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime ht
    | @insert i s hi ih =>
      let φ : MvPolynomial σ B →+* MvPolynomial σ B :=
        eval₂Hom C (fun j => if j = i then C (q (X i)) else X j)
      have hf : f (insert i s) = φ.comp (f s) := by
        apply ringHom_ext
        · intro r; simp [f, φ]
        · intro j
          by_cases hj : j = i
          · subst j; simp [f, φ, hi]
          · by_cases hu : j ∈ s <;> simp [f, φ, hj, hu]
      have ht : RingHom.ker (f s) < RingHom.ker (f (insert i s)) := by
        refine lt_of_le_not_ge ?_ ?_
        · rw [hf]
          intro p hp
          rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
        intro he
        obtain ⟨p, hp, hz⟩ := Algebra.IsIntegral.isIntegral (R := R) (q (X i))
        let w := p.eval₂ (C : R →+* MvPolynomial σ R) (X i)
        have hw : w ∈ RingHom.ker (f (insert i s)) := by
          rw [RingHom.mem_ker]
          unfold w
          rw [Polynomial.hom_eval₂, show (f (insert i s)).comp C = C.comp c by
            ext r; simp [f], show f (insert i s) (X i) = C (q (X i)) by simp [f],
            ← Polynomial.hom_eval₂, show p.eval₂ c (q (X i)) = 0 from hz, map_zero]
        have heq := RingHom.mem_ker.mp (he hw)
        let ψ : MvPolynomial σ B →+* Polynomial B :=
          eval₂Hom Polynomial.C (fun _ => Polynomial.X)
        have hh := congrArg ψ heq
        unfold w at hh
        rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, map_zero,
          show ψ.comp ((f s).comp C) = Polynomial.C.comp c by ext r; simp [ψ, f],
          show ψ (f s (X i)) = Polynomial.X by simp [ψ, f, hi]] at hh
        exact (hp.map c).ne_zero hh
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime ht)
  have hl : RingHom.ker (f univ) ≤ P := by
    have ht : f univ = C.comp q := by
      apply ringHom_ext
      · intro r; rw [RingHom.comp_apply, show f univ = _ from rfl, eval₂Hom_C]; rfl
      · intro i; simp [f]
    intro p hp
    simpa [ht, q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using hp
  have ht := (lower univ).trans ((Ideal.height_mono hl).trans h)
  rw [card_univ] at ht
  norm_cast at ht
  omega
end Orbit

open MvPolynomial
namespace Orbit
variable {σ R : Type} [Fintype σ] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra R ℂ] [Module.IsTorsionFree R ℂ]
lemma lift_solution (v : σ → MvPolynomial σ R)
    (hfin : ∀ P : Ideal (MvPolynomial σ R), (∀ i, v i ∈ P) →
      Module.Finite R (MvPolynomial σ R ⧸ P))
    {K : Type} [Field K] (f : MvPolynomial σ R →+* K) (hf : ∀ i, f (v i) = 0) :
    ∃ g : MvPolynomial σ R →+* ℂ, (∀ r, g (C r) = algebraMap R ℂ r) ∧
      (∀ i, g (v i) = 0) ∧ RingHom.ker g ≤ RingHom.ker f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  obtain ⟨P, hp, hl⟩ := Ideal.exists_minimalPrimes_le hle
  have := hp.1.1
  have hm (i) : v i ∈ P := hp.1.2 (Ideal.subset_span (Set.mem_range_self i))
  have := hfin P hm
  have ht : P.height ≤ Fintype.card σ := by
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range v) hp).trans
    have hh := Set.ncard_image_le (f := v) (Set.finite_univ (α := σ))
    rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at hh
    exact Nat.cast_le.mpr hh
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr (horizontal P ht)
  let l : (MvPolynomial σ R ⧸ P) →ₐ[R] ℂ := IsAlgClosed.lift
  have hi : Function.Injective l := by
    rw [← AlgHom.coe_toRingHom, RingHom.injective_iff_ker_eq_bot]
    apply Ideal.eq_bot_of_comap_eq_bot (R := R)
    apply bot_unique
    intro r hr
    change l (algebraMap R _ r) = 0 at hr
    rw [l.commutes] at hr
    exact (injective_iff_map_eq_zero _).mp
      (Module.isTorsionFree_iff_algebraMap_injective.mp ‹Module.IsTorsionFree R ℂ›) r hr
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk P), fun r => l.commutes r, ?_, ?_⟩
  · intro i
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hm i)]
  · intro a ha
    apply hl
    change l (Ideal.Quotient.mk P a) = 0 at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((injective_iff_map_eq_zero l).mp hi _ ha)
end Orbit

open MvPolynomial
namespace Orbit

lemma jacobson_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hp
  by_cases he : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    have h := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    change x = 0
    omega
  have := hp.isMaximal_of_ne_bot he
  exact Ideal.jacobson_eq_self_of_isMaximal

lemma finite_over_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have := jacobson_int
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  have : NeZero p := by
    constructor
    intro h
    subst p
    have := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField (R := ℤ) (S := K)
      Int.cast_injective (Field.toIsField K))
  let := ZMod.algebra K p
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (ZMod p)

lemma residue {R σ : Type} [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    (g : MvPolynomial σ R) (hg : g ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (f : R →+* K), map f g ≠ 0 := by
  classical
  have := jacobson_int
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨e, he⟩ := support_nonempty.mpr hg
  have hn : coeff e g ∉ (⊥ : Ideal R).jacobson := by
    rw [← Ideal.radical_eq_jacobson, (inferInstance : (⊥ : Ideal R).IsPrime).radical]
    exact mem_support_iff.mp he
  rw [Ideal.jacobson, Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨M, hm, ha⟩ := hn
  have := hm.2
  let := Ideal.Quotient.field M
  have hft : Algebra.FiniteType ℤ (R ⧸ M) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  refine ⟨R ⧸ M, inferInstance, @finite_over_int _ _ hft, Ideal.Quotient.mk M, ?_⟩
  intro eq
  have h := congrArg (coeff e) eq
  rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h
  exact ha h

lemma finite_period {σ K L : Type} [Fintype σ] [Field K] [Fintype K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : σ → L) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i, x i ^ ((Fintype.card K ^ t) ^ k) = x i := by
  classical
  let E := IntermediateField.adjoin K (Set.range x)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : Finite E := Module.finite_of_finite K
  let := Fintype.ofFinite E
  refine ⟨Module.finrank K E, Module.finrank_pos, fun i => ?_⟩
  let y : E := ⟨x i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have h := FiniteField.pow_card_pow t y
  rw [Module.card_eq_pow_finrank (K := K), ← pow_mul, mul_comm, pow_mul] at h
  exact congrArg (fun z : E => (z : L)) h
end Orbit

open MvPolynomial
namespace Orbit
variable {σ : Type} [Fintype σ]

lemma spread (F : σ → MvPolynomial σ ℂ) (G : σ → σ → MvPolynomial σ ℂ)
    (g : MvPolynomial σ ℂ) :
    ∃ (A : Subalgebra ℤ ℂ) (_ : Algebra.FiniteType ℤ A)
      (f : σ → MvPolynomial σ A) (b : σ → σ → MvPolynomial σ A)
      (a : MvPolynomial σ A),
      (∀ i, map (algebraMap A ℂ) (f i) = F i) ∧
      (∀ i j, map (algebraMap A ℂ) (b i j) = G i j) ∧
      map (algebraMap A ℂ) a = g := by
  classical
  let T := Set.range F ∪ Set.range (fun p : σ × σ => G p.1 p.2) ∪ {g}
  have ht : T.Finite := ((Set.finite_range F).union (Set.finite_range _)).union
    (Set.finite_singleton g)
  let S := ⋃ p ∈ T, (p.coeffs : Set ℂ)
  have hs : S.Finite := ht.biUnion fun p _ => p.coeffs.finite_toSet
  let A := Algebra.adjoin ℤ S
  have h (p : MvPolynomial σ ℂ) (hp : p ∈ T) :
      ∃ a : MvPolynomial σ A, map (algebraMap A ℂ) a = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have hcs : c ∈ S := Set.mem_iUnion₂.mpr ⟨p, hp, hc⟩
    exact ⟨⟨c, Algebra.subset_adjoin hcs⟩, rfl⟩
  choose f hf using fun i => h (F i) (Or.inl (Or.inl (Set.mem_range_self i)))
  choose b hb using fun i j => h (G i j) (Or.inl (Or.inr ⟨(i,j), rfl⟩))
  obtain ⟨a, ha⟩ := h g (Or.inr rfl)
  exact ⟨A, Algebra.FiniteType.adjoin_of_finite hs, f, b, a, hf, hb, ha⟩
end Orbit

open MvPolynomial
namespace Orbit
lemma large_pow {σ : Type} [Fintype σ] (q : ℕ) (hq : 1 < q) (b : σ → ℕ) (u v : ℕ) :
    ∃ t : ℕ, (∀ i, b i < q ^ t) ∧ u < q ^ t ∧ v < q ^ t := by
  let t := Finset.univ.sup b + u + v
  have h : t < q ^ t := t.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq _)
  refine ⟨t, fun i => ?_, ?_, ?_⟩
  · have := Finset.le_sup (f := b) (Finset.mem_univ i)
    unfold t at *
    omega
  · unfold t at *
    omega
  · unfold t at *
    omega
end Orbit

open MvPolynomial
namespace Orbit
variable {σ R : Type} [CommRing R]

lemma eval_subst {B : Type} [CommRing B] (f : MvPolynomial σ R →+* B)
    (z : σ → MvPolynomial σ R) (g : MvPolynomial σ R) :
    f (aeval z g) = eval₂Hom (f.comp C) (fun i => f (z i)) g := by
  have h : f.comp (aeval z).toRingHom =
      eval₂Hom (f.comp C) (fun i => f (z i)) := by
    apply ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun h g

lemma ff_key {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
    (r : R →+* K) (p n t : ℕ) [ExpChar L p] (he : Fintype.card K = p ^ n)
    (x : σ → L) (F : σ → MvPolynomial σ R)
    (hx : ∀ i, eval₂Hom ((algebraMap K L).comp r) x (F i) = x i ^ (Fintype.card K ^ t))
    (j : ℕ) (a : MvPolynomial σ R) :
    eval₂Hom ((algebraMap K L).comp r) x (aeval (it F j) a) =
      eval₂Hom ((algebraMap K L).comp r) x a ^ ((Fintype.card K ^ t) ^ j) := by
  let c := (algebraMap K L).comp r
  let f := eval₂Hom c x
  have aux (m : ℕ) (b : MvPolynomial σ R) :
      eval₂Hom c (fun i => x i ^ ((Fintype.card K ^ t) ^ m)) b =
        f b ^ ((Fintype.card K ^ t) ^ m) := by
    let φ := iterateFrobenius L p (n * (t*m))
    have hφ (z : L) : φ z = z ^ ((Fintype.card K ^ t) ^ m) := by
      rw [iterateFrobenius_def, pow_mul, ← he, pow_mul]
    have hc : φ.comp c = c := by
      ext z
      rw [RingHom.comp_apply, hφ]
      unfold c
      rw [RingHom.comp_apply, ← pow_mul, ← map_pow, FiniteField.pow_card_pow]
    rw [← hφ]
    unfold f
    rw [map_eval₂Hom, hc]
    simp only [hφ]
  have hv (m : ℕ) : (fun i => f (it F m i)) =
      fun i => x i ^ ((Fintype.card K ^ t) ^ m) := by
    induction m with
    | zero => funext i; simp [it, f]
    | succ m ih =>
      funext i
      rw [it, eval_subst, ih, show f.comp C = c from eval₂Hom_comp_C .., aux,
        show f (F i) = _ from hx i, pow_succ', pow_mul]
  change f (aeval (it F j) a) = _
  rw [eval_subst, hv, show f.comp C = c from eval₂Hom_comp_C ..]
  exact aux j a

variable [Fintype σ]

set_option maxHeartbeats 100000 in
lemma period {K : Type} [Field K] [Fintype K] (L : Type) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L] (r : R →+* K)
    (F : σ → MvPolynomial σ R) (s : σ → ℕ) (G : σ → σ → MvPolynomial σ R)
    (dg : ∀ i j, (G i j).totalDegree < s i)
    (rel : ∀ i, X i ^ s i = ∑ j, G i j * F j)
    (g : MvPolynomial σ R) (hg : map r g ≠ 0) :
    ∃ (k : ℕ) (f : MvPolynomial σ R →+* L), 1 ≤ k ∧
      (∀ i, f (it F k i - X i) = 0) ∧
      ∀ j : ℕ, f (aeval (it F j) g) ≠ 0 := by
  classical
  let c := (algebraMap K L).comp r
  let q := Fintype.card K
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨n, hn, he⟩ := FiniteField.card K p
  have : Fact p.Prime := ⟨hn⟩
  have : CharP L p := (Algebra.charP_iff K L p).mp hp
  obtain ⟨t, hf, hu, hv⟩ := large_pow (Fintype.card K) Fintype.one_lt_card
    (fun i => (map c (F i)).totalDegree) (box s).ncard ((box s).ncard * (map c g).totalDegree)
  have he' : Fintype.card K ^ t = p ^ (n.val * t) := by rw [pow_mul, he]
  rw [he'] at hf hu hv
  have hne : map c g ≠ 0 := by
    unfold c
    rw [← MvPolynomial.map_map]
    intro h
    apply hg
    apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    rw [h, map_zero]
  obtain ⟨x, hx, hv⟩ := twisted (fun i => map c (F i)) s (fun i j => map c (G i j))
    (fun i j => by apply lt_of_le_of_lt _ (dg i j); exact Finset.sup_mono (support_map_subset c (G i j)))
    (fun i => by simpa only [map_sum, map_mul, map_pow, map_X] using congrArg (map c) (rel i))
    _ hne p (n.val*t) hf hu hv
  let f := eval₂Hom c x
  have hfx (i) : f (F i) = x i ^ (q ^ t) := by
    have h := hx i
    rw [eval_map, ← he'] at h
    exact h
  have key := ff_key r p n.val t he x F hfx
  obtain ⟨k, hk, hkx⟩ := finite_period (K := K) x t
  refine ⟨k, f, hk, fun i => ?_, fun j => ?_⟩
  · rw [map_sub, sub_eq_zero]
    simpa only [aeval_X, eval₂Hom_X', hkx, f, c] using key k (X i)
  · unfold f c
    rw [key]
    apply pow_ne_zero
    rw [eval_map] at hv
    exact hv
end Orbit

open MvPolynomial
namespace Orbit
variable {σ : Type} [Fintype σ]

set_option maxHeartbeats 800000 in
lemma cycle {d : ℕ} (hd : 2 ≤ d) (F : σ → MvPolynomial σ ℂ)
    (hF : ∀ i, (F i).IsHomogeneous d) (s : σ → ℕ) (G : σ → σ → MvPolynomial σ ℂ)
    (dg : ∀ i j, (G i j).totalDegree < s i) (rel : ∀ i, X i ^ s i = ∑ j, G i j * F j)
    (g : MvPolynomial σ ℂ) (hg : g ≠ 0) :
    ∃ (k : ℕ) (x : σ → ℂ), 1 ≤ k ∧ (step F)^[k] x = x ∧
      ∀ j : ℕ, eval ((step F)^[j] x) g ≠ 0 := by
  classical
  obtain ⟨A, hA, f, b, a, hf, hb, ha⟩ := spread F G g
  let c := algebraMap A ℂ
  have hc : Function.Injective c := Subtype.val_injective
  have hhom (i) : (f i).IsHomogeneous d :=
    IsHomogeneous.of_map hc (by rw [show c = algebraMap A ℂ from rfl, hf]; exact hF i)
  have hdeg (i j) : (b i j).totalDegree < s i := by
    apply lt_of_le_of_lt _ (dg i j)
    rw [← hb]
    exact Finset.sup_mono (support_map_of_injective (b i j) hc).symm.subset
  have hrel (i) : X i ^ s i = ∑ j, b i j * f j := by
    apply map_injective c hc
    simp only [c, map_pow, map_X, map_sum, map_mul, hb, hf, rel]
  have hr (i) : X i ∈ (Ideal.span (Set.range f)).radical :=
    ⟨s i, Ideal.mem_span_range_iff_exists_fun.mpr ⟨b i, (hrel i).symm⟩⟩
  have hne : a ≠ 0 := fun h => hg (by rw [← ha, h, map_zero])
  obtain ⟨K, hK, hfi, r, hn⟩ := residue a hne
  let := Fintype.ofFinite K
  obtain ⟨k, v, hk, hv, hgood⟩ := period (AlgebraicClosure K) r f s b hdeg hrel a hn
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨w, hw, he, hl⟩ := lift_solution (fun i => it f k i - X i)
    (finite_fix f hhom hd hr k hk) v hv
  let x := fun i => w (X i)
  have hcomp : w.comp C = c := by ext z; exact hw z
  have hval (j : ℕ) (i : σ) : w (it f j i) = (step F)^[j] x i := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [it, eval_subst, hcomp, Function.iterate_succ_apply']
      simp only [ih]
      unfold step
      rw [← hf, eval_map]
      rfl
  refine ⟨k, x, hk, ?_, fun j hj => ?_⟩
  · funext i
    rw [← hval]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact he i)
  apply hgood j
  apply hl
  rw [RingHom.mem_ker, eval_subst, hcomp]
  simp only [hval]
  rw [← ha, eval_map] at hj
  exact hj
end Orbit

open MvPolynomial OMA.S_mo_217889

theorem OMA.solution : type_of% @OMA.S_mo_217889.main := by
  intro n d hd F hF
  have hr (i : Fin (n+1)) : X i ∈ (Ideal.span (Set.range F)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x hx
    have hx' := mem_zeroLocus_iff.mp hx
    have hzero : x = 0 := hF.2 x fun j => by
      rw [← aeval_eq_eval]
      exact hx' _ (Ideal.subset_span (Set.mem_range_self j))
    simp [hzero]
  obtain ⟨s, G, dg, rel⟩ := Orbit.cert F hF.1 hd hr
  have hl (i j) := (Nat.lt_succ_self _).trans (dg i j)
  have hj := Orbit.jac_ne F s G hl rel
  obtain ⟨k, x, hk, hx, hgood⟩ := Orbit.cycle hd F hF.1 s G hl rel
    (X 0 * Orbit.jac F) (mul_ne_zero (X_ne_zero _) hj)
  refine ⟨k, x, 1, hk, ?_, one_ne_zero, ?_, fun j _ => ?_⟩
  · intro h
    have := hgood 0
    simp [h] at this
  · rw [one_smul]
    exact hx
  let y := (Orbit.step F)^[j] x
  have he : eval y (Orbit.jac F) ≠ 0 := right_ne_zero_of_mul
    (by rw [← map_mul]; exact hgood j : eval y (X 0) * eval y (Orbit.jac F) ≠ 0)
  unfold Orbit.jac at he
  rw [RingHom.map_det] at he
  exact he
