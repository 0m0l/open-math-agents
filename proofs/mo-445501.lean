import OMAStatements.S_mo_445501
import Mathlib

open OMA.S_mo_445501 Finset
noncomputable section
namespace Segre

lemma nil (r : ℕ) : hClass r ^ (r+1) = 0 := by
  rw [hClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma inv (r : ℕ) : O_one r * O_minus_one r = 1 := by
  rw [O_one, O_minus_one, geom_sum_mul_neg, nil, sub_zero]

def u (r : ℕ) : (K0Proj r)ˣ :=
  ⟨O_one r, O_minus_one r, inv r, (mul_comm _ _).trans (inv r)⟩

lemma twist (r : ℕ) (a : ℤ) : lineBundleClass r a = ↑(u r ^ a) := by
  cases a with
  | ofNat k => simp [lineBundleClass, u]
  | negSucc k => simp [lineBundleClass, zpow_negSucc, ← inv_pow, u]

lemma add (r : ℕ) (a b : ℤ) :
    lineBundleClass r (a+b) = lineBundleClass r a * lineBundleClass r b := by
  simp only [twist, zpow_add, Units.val_mul]

lemma neg (r j : ℕ) : lineBundleClass r (-(j : ℤ)) = O_minus_one r ^ j := by
  rw [twist, zpow_neg, zpow_natCast, ← inv_pow]
  simp [u]

lemma kos (r : ℕ) (a : ℤ) :
    ∑ j ∈ range (r+2), ((-1 : ℤ)^j * (Nat.choose (r+1) j : ℤ)) •
      lineBundleClass r (a-j) = 0 := by
  have e := add_pow (-O_minus_one r) 1 (r+1)
  rw [O_minus_one, show -(1 - hClass r) + 1 = hClass r by ring, nil] at e
  rw [← mul_zero (lineBundleClass r a), e, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sub_eq_add_neg, add, neg, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, O_minus_one, ← neg_one_mul (1 - hClass r), mul_pow, one_pow]
  ring

lemma hp (r i t : ℕ) (hi : i ≤ r) :
    hilbertPoly r (hClass r ^ i) t = ((t+(r-i)).choose (r-i) : ℤ) := by
  rw [hClass, ← map_pow]
  change hilbertPolyPre r (Polynomial.X ^ i) t = _
  simp [hilbertPolyPre, Polynomial.coeff_X_pow, ite_mul, Nat.lt_succ_of_le hi]

lemma high (r i : ℕ) (hi : r < i) : hClass r ^ i = 0 :=
  pow_eq_zero_of_le hi (nil r)

abbrev V (r : ℕ) := Fin (r+1) → ℤ

def lin (r : ℕ) (f : Fin (r+1) → K0Proj r) : V r →ₗ[ℤ] K0Proj r where
  toFun a := ∑ i, a i • f i
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' c a := by simp [smul_sum, mul_smul]

def H (r : ℕ) := lin r (fun i => hClass r ^ i.val)

lemma onto (r : ℕ) : Function.Surjective (H r) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨fun i => p.coeff i.val, ?_⟩
  change ∑ i : Fin (r+1), p.coeff i.val • hClass r ^ i.val = _
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • hClass r ^ i)]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  simp only [map_mul, map_pow, zsmul_eq_mul, hClass]
  apply sum_congr_of_eq_on_inter
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
    simp
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    rw [show (Ideal.Quotient.mk (koszulIdeal r)) Polynomial.X = hClass r from rfl,
      high r i hi, mul_zero]
  · intro i _ _
    rfl

lemma diff (r : ℕ) (x : K0Proj r) (t : ℕ) :
    hilbertPoly r (hClass r * x) (t+1) =
      hilbertPoly r x (t+1) - hilbertPoly r x t := by
  obtain ⟨a, rfl⟩ := onto r x
  simp only [H, lin, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, mul_smul_comm,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ← sum_sub_distrib, ← smul_sub]
  apply sum_congr rfl
  intro i _
  rw [← pow_succ', hp r _ _ (by omega : i.val ≤ r), hp r _ _ (by omega : i.val ≤ r)]
  by_cases h : i.val = r
  · simp [h, nil]
  rw [hp r _ _ (by omega : i.val + 1 ≤ r)]
  generalize he : r - (i.val+1) = k
  rw [show r - i.val = k+1 by omega, show t+1+k = t+(k+1) by omega,
    show t+1+(k+1) = t+(k+1)+1 by omega, Nat.choose_succ_succ]
  simp

lemma vanish (r : ℕ) (x : K0Proj r) (hx : hilbertPoly r x = 0) (k t : ℕ) :
    hilbertPoly r (hClass r ^ k * x) (t+k) = 0 := by
  induction k generalizing t with
  | zero => simp [hx]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, diff, ih, show t+k+1 = t+1+k by omega,
      ih, sub_zero]

lemma kerH (r : ℕ) (a : V r) (hx : hilbertPoly r (H r a) = 0) : a = 0 := by
  funext i
  suffices ∀ j : Fin (r+1), j.val ≤ i.val → a j = 0 from this i le_rfl
  generalize i.val = n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have e := vanish r (H r a) hx (r-j.val) 0
    simp only [H, lin, LinearMap.coe_mk, AddHom.coe_mk, mul_sum, mul_smul_comm,
      ← pow_add, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] at e
    rw [sum_eq_single j, Nat.sub_add_cancel (by omega : j.val ≤ r), hp r r _ le_rfl] at e
    · simpa using e
    · intro b _ hb
      by_cases l : j.val < b.val
      · simp [high r _ (by omega : r < r - j.val + b.val)]
      · simp [ih b.val (by omega) b le_rfl]
    · simp

lemma inj (r : ℕ) : Function.Injective (hilbertPoly r) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨a, rfl⟩ := onto r x
  rw [kerH r a hx, map_zero]

lemma shift (r : ℕ) (x : K0Proj r) (a t : ℕ) :
    hilbertPoly r (lineBundleClass r a * x) t = hilbertPoly r x (t+a) := by
  change hilbertPoly r (O_one r ^ a * x) t = _
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    let y := O_one r ^ a * x
    have e := diff r (O_one r * y) t
    have f : hClass r * (O_one r * y) = O_one r * y - y := by
      have g := inv r
      unfold O_minus_one at g
      linear_combination -y * g
    rw [f, map_sub, Pi.sub_apply] at e
    rw [pow_succ', mul_assoc, show t + a.succ = t+1+a by omega, ← ih]
    change hilbertPoly r (O_one r * y) t = hilbertPoly r y (t+1)
    linarith

lemma conv (p q t : ℕ) :
    (∑ j ∈ range (min p q + 1), (-1 : ℤ)^j * ((p+q-j).choose p : ℤ) *
      (p.choose j : ℤ) * ((t+(p+q-j)).choose (p+q-j) : ℤ)) =
        ((t+p).choose p : ℤ) * ((t+q).choose q : ℤ) := by
  have fd : ∀ k : ℕ, (fwdDiff 1)^[k] (fun n : ℕ => (n.choose (t+k) : ℤ)) =
      (fun n => (n.choose t : ℤ)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      convert ih using 2
      funext n
      simp [fwdDiff, ← Nat.add_assoc, Nat.choose_succ_succ]
  have e := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun n => (n.choose (t+p) : ℤ)) p (t+q)
  rw [fd] at e
  dsimp only at e
  rw [← @Nat.choose_symm_add t p, ← @Nat.choose_symm_add t q, e, mul_sum,
    ← sum_range_reflect _ (p+1)]
  apply sum_congr_of_eq_on_inter
  · intro j hj hn
    simp only [mem_range] at *
    omega
  · intro j hj hn
    simp only [mem_range] at *
    simp only [smul_eq_mul, mul_one]
    rw [Nat.choose_eq_zero_of_lt (by omega : t+q+(p+1-1-j) < t+p)]
    simp
  intro j hj _
  simp only [mem_range] at hj
  have h := Nat.choose_mul (n := t+(p+q-j)) (k := t+p) (s := t) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
  simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one, Nat.sub_sub_self (by omega : j ≤ p),
    Nat.choose_symm (by omega : j ≤ p), show t+q+(p-j) = t+(p+q-j) by omega,
    ← @Nat.choose_symm_add t (p+q-j)]
  have hh := congrArg (fun z : ℕ => (z : ℤ)) h
  simp only [Nat.cast_mul] at hh
  linear_combination - ((-1 : ℤ)^j * (p.choose j : ℤ)) * hh

lemma basisHP (m n i j t : ℕ) :
    hilbertPoly (m*n+m+n) (segreBasisClass m n i j) t =
    ((t+(m-i)).choose (m-i) : ℤ) * ((t+(n-j)).choose (n-j) : ℤ) := by
  rw [← conv]
  simp only [segreBasisClass, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro k _
  rw [hp _ _ _ (Nat.sub_le _ _), Nat.sub_sub_self (by omega :
    m-i+(n-j)-k ≤ m*n+m+n)]

lemma prodHP (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (t : ℕ) :
    hilbertPoly (m*n+m+n) (segrePushforward m n x y) t =
      hilbertPoly m x t * hilbertPoly n y t := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  change hilbertPoly _ (segrePushforwardPre m n p q) t =
    hilbertPolyPre m p t * hilbertPolyPre n q t
  simp only [segrePushforwardPre, hilbertPolyPre, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisHP,
    sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma pos (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (a : ℕ) :
    segrePushforward m n (lineBundleClass m a * x) (lineBundleClass n a * y) =
      lineBundleClass (m*n+m+n) a * segrePushforward m n x y := by
  apply inj
  funext t
  rw [prodHP, shift, shift, shift, prodHP]

lemma cancel (r : ℕ) (c : ℤ) (x : K0Proj r) :
    lineBundleClass r c * (lineBundleClass r (-c) * x) = x := by
  rw [← mul_assoc, ← add, add_neg_cancel, twist, zpow_zero, Units.val_one, one_mul]

def L (r : ℕ) := lin r (fun i => lineBundleClass r i.val)

lemma span (r a i : ℕ) (hi : i ≤ a) (ha : a ≤ r) :
    O_one r ^ a * hClass r ^ i ∈ LinearMap.range (L r) := by
  induction i generalizing a with
  | zero =>
    refine ⟨Pi.single (⟨a, by omega⟩ : Fin (r+1)) (1 : ℤ), ?_⟩
    simp [L, lin, Pi.single_apply, lineBundleClass]
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      have e : O_one r ^ (a+1) * hClass r ^ (i+1) =
          O_one r ^ (a+1) * hClass r ^ i - O_one r ^ a * hClass r ^ i := by
        have g := inv r
        unfold O_minus_one at g
        rw [pow_succ, pow_succ]
        linear_combination -(O_one r ^ a * hClass r ^ i) * g
      rw [e]
      exact Submodule.sub_mem _ (ih _ (by omega) ha) (ih _ (by omega) (by omega))

lemma surL (r : ℕ) : Function.Surjective (L r) := by
  intro x
  change x ∈ LinearMap.range (L r)
  have e := cancel r r x
  rw [← e]
  obtain ⟨a, ha⟩ := onto r (lineBundleClass r (-(r : ℤ)) * x)
  rw [← ha]
  change O_one r ^ r * (∑ i : Fin (r+1), a i • hClass r ^ i.val) ∈ _
  rw [mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (span r r i.val (by omega) le_rfl)

lemma injL (r : ℕ) : Function.Injective (L r) := by
  have bi : Function.Bijective (H r) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, onto r⟩
    intro a ha
    apply kerH r a
    rw [ha, map_zero]
  let e := (LinearEquiv.ofBijective (H r) bi).symm
  have h := IsNoetherian.injective_of_surjective_endomorphism
    (e.toLinearMap.comp (L r)) (e.surjective.comp (surL r))
  exact fun _ _ he => h (congrArg e he)

lemma quad : segrePushforward 1 1 1 1 = 2 • hClass 3 - hClass 3 ^ 2 := by
  have h : segrePushforward 1 1 1 1 = segrePushforwardPre 1 1 1 1 := by
    rw [← map_one (Ideal.Quotient.mk (koszulIdeal 1))]
    rfl
  rw [h]
  norm_num [segrePushforwardPre, segreBasisClass, sum_range_succ, Polynomial.coeff_one,
    Nat.choose, zsmul_eq_mul, two_smul]
  ring

end Segre
open Segre

theorem OMA.solution : type_of% @OMA.S_mo_445501.main := by
  refine ⟨fun r => ⟨nil r, inv r, Segre.add r, kos r⟩,
    fun r => ⟨shift r, ?_, inj r⟩, fun m n => ⟨prodHP m n, ?_⟩, ?_, ?_, ?_, quad, ?_⟩
  · intro a t
    simpa using (shift r 1 a t).trans (by simpa using hp r 0 (t+a) (Nat.zero_le r) :
      hilbertPoly r 1 (t+a) = ((t+a+r).choose r : ℤ))
  · intro Φ h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply inj
    funext t
    rw [h, prodHP]
  · intro m n x y c
    cases c with
    | ofNat a => exact pos m n x y a
    | negSucc a =>
      let k := a+1
      change segrePushforward m n (lineBundleClass m (-(k : ℤ)) * x)
        (lineBundleClass n (-(k : ℤ)) * y) =
        lineBundleClass _ (-(k : ℤ)) * segrePushforward m n x y
      apply (u (m*n+m+n) ^ (k : ℤ)).isUnit.mul_right_inj.mp
      rw [← twist, cancel, ← pos, cancel, cancel]
  · intro r x
    obtain ⟨a, ha⟩ := surL r x
    exact ⟨a, ha.symm, fun b hb => injL r (hb.symm.trans ha.symm)⟩
  · intro m n x y α β hx hy
    rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_sum, mul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  · rw [quad, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, Segre.neg, O_minus_one, two_smul]
    ring
