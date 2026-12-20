import OMAStatements.S_mo_68595
import Mathlib

/-!
Proof of the generalised Tamarkin problem (mo-68595).

Write `N = 1 + S + ... + S^(p-1)` for the window-sum operator (`S` the shift) and `D = S - 1`.
1. `N = D^(p-1) + p * V` for an integer polynomial `V` in `S`, so `f` is `l`-average-integral
   iff `p^k` divides `D^(k(p-1)) f` pointwise for all `k ≤ l` (lemma `transfer`).
2. Fix a base point `n` and `1 ≤ k ≤ p`, `m = k(p-1) < p^2`. By Newton interpolation, `u * f(n+y)`
   agrees for `0 ≤ y ≤ m` with an integer polynomial `Q` (`u` prime to `p`) which is, modulo `p`,
   a combination of `(X^p - X)^q * X^r` with `q + r ≤ p - 2`.
3. `Q^p` is then, modulo `p`, a combination of `(X^p - X)^a * X^b` where either `a ≥ k` (all
   values divisible by `p^k`) or the degree is below `m` (the `m`-th difference vanishes), and the
   `m`-th difference of any integer polynomial is divisible by `m!`, hence by `p^(k-1)`.
-/

namespace OMA.P68595
open Polynomial Finset fwdDiff_aux

/-- Action of a polynomial in the shift operator on integer sequences. -/
noncomputable def act (P : ℤ[X]) : Module.End ℤ (ℤ → ℤ) := aeval (shiftₗ ℤ ℤ (1 : ℤ)) P

lemma act_mul (P Q : ℤ[X]) (f : ℤ → ℤ) : act (P * Q) f = act P (act Q f) := by
  simp [act, map_mul]

lemma act_add (P Q : ℤ[X]) (f : ℤ → ℤ) : act (P + Q) f = act P f + act Q f := by
  simp [act]

lemma act_C_mul (c : ℤ) (P : ℤ[X]) (f : ℤ → ℤ) (n : ℤ) : act (C c * P) f n = c * act P f n := by
  simp [act, map_mul]

lemma act_dvd (P : ℤ[X]) (d : ℤ) (g : ℤ → ℤ) (h : ∀ n, d ∣ g n) (n : ℤ) : d ∣ act P g n := by
  have e : g = d • (fun n => g n / d) := by
    ext n
    simp [Int.mul_ediv_cancel' (h n)]
  rw [e, map_smul]
  simp

lemma transfer (p : ℤ) (P P' V : ℤ[X]) (hP : P' = P + C p * V) (f : ℤ → ℤ) (l : ℕ)
    (h : ∀ k ≤ l, ∀ n, p ^ k ∣ act (P ^ k) f n) :
    ∀ k ≤ l, ∀ n, p ^ k ∣ act (P' ^ k) f n := by
  have key : ∀ j i, i + j ≤ l → ∀ n, p ^ (i + j) ∣ act (P' ^ j * P ^ i) f n := by
    intro j
    induction j with
    | zero =>
      intro i hi n
      simpa using h i (by omega) n
    | succ j ih =>
      intro i hi n
      have e : P' ^ (j + 1) * P ^ i = P' ^ j * P ^ (i + 1) + C p * (V * (P' ^ j * P ^ i)) := by
        rw [hP]; ring
      rw [e, act_add, Pi.add_apply, act_C_mul]
      apply dvd_add
      · have := ih (i + 1) (by omega) n
        rwa [show i + 1 + j = i + (j + 1) by ring] at this
      · rw [show i + (j + 1) = (i + j) + 1 by ring, pow_succ']
        apply mul_dvd_mul_left
        rw [act_mul]
        exact act_dvd V _ _ (ih i (by omega)) n
  intro k hk n
  simpa using key k 0 (by omega) n

lemma poly_id (p : ℕ) (hp : p.Prime) :
    ∃ V : ℤ[X], (∑ i ∈ range p, (X : ℤ[X]) ^ i) = (X - 1) ^ (p - 1) + C (p : ℤ) * V := by
  have : Fact p.Prime := Fact.mk hp
  have hd : C (p : ℤ) ∣ (∑ i ∈ range p, (X : ℤ[X]) ^ i) - (X - 1) ^ (p - 1) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : Polynomial.map (Int.castRingHom (ZMod p))
        ((∑ i ∈ range p, (X : ℤ[X]) ^ i) - (X - 1) ^ (p - 1)) = 0 := by
      have h1 : (X - 1 : (ZMod p)[X]) * (∑ i ∈ range p, X ^ i - (X - 1) ^ (p - 1)) = 0 := by
        rw [mul_sub, mul_geom_sum, ← pow_succ', Nat.sub_add_cancel hp.one_le, sub_pow_char,
          one_pow, sub_self]
      have h2 : (X - 1 : (ZMod p)[X]) ≠ 0 := by
        simpa using X_sub_C_ne_zero (1 : ZMod p)
      simpa [Polynomial.map_sum] using (mul_eq_zero.mp h1).resolve_left h2
    have h3 := congrArg (fun q => q.coeff i) hmap
    simpa only [coeff_map, coeff_zero, eq_intCast] using h3
  obtain ⟨V, hV⟩ := hd
  exact ⟨V, by rw [← hV]; ring⟩

lemma act_geom (p : ℕ) (g : ℤ → ℤ) (n : ℤ) :
    act (∑ i ∈ range p, X ^ i) g n = ∑ i ∈ range p, g (n + i) := by
  simp [act, map_sum, LinearMap.sum_apply, Finset.sum_apply, shiftₗ_pow_apply]

lemma act_diff (j : ℕ) (g : ℤ → ℤ) : act ((X - 1) ^ j) g = (fwdDiff (1 : ℤ))^[j] g := by
  have e : aeval (shiftₗ ℤ ℤ (1 : ℤ)) (X - 1 : ℤ[X]) = fwdDiffₗ ℤ ℤ (1 : ℤ) := by
    simp [shiftₗ]
  simp only [act, map_pow, e]
  rw [← coe_fwdDiffₗ_pow]

lemma avg_iter (p : ℕ) (f : ℤ → ℤ) (k : ℕ) (n : ℤ) :
    (OMA.S_mo_68595.avg p)^[k] (fun m => (f m : ℚ)) n =
      (act ((∑ i ∈ range p, X ^ i) ^ k) f n : ℚ) / (p : ℚ) ^ k := by
  induction k generalizing n with
  | zero => simp [act]
  | succ k ih =>
    rw [Function.iterate_succ_apply', OMA.S_mo_68595.avg]
    simp only [ih]
    rw [pow_succ', act_mul, act_geom, ← Finset.sum_div, div_div, ← pow_succ]
    push_cast
    rfl

lemma avgIntegral_iff (p : ℕ) (hp : p.Prime) (l : ℕ) (f : ℤ → ℤ) :
    OMA.S_mo_68595.AvgIntegral p l f ↔
      ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ act ((∑ i ∈ range p, X ^ i) ^ k) f n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold OMA.S_mo_68595.AvgIntegral
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun n => ?_
  rw [avg_iter]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [div_eq_iff (pow_ne_zero _ hp0)] at hz
    have : ((act ((∑ i ∈ range p, X ^ i) ^ k) f n : ℤ) : ℚ) = (((p : ℤ) ^ k * z : ℤ) : ℚ) := by
      rw [hz]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, div_eq_iff (pow_ne_zero _ hp0)]
    push_cast
    ring

lemma dvd_iter (d : ℤ) (g : ℤ → ℤ) (h : ∀ n, d ∣ g n) (s : ℕ) (n : ℤ) :
    d ∣ (fwdDiff (1 : ℤ))^[s] g n := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact Finset.dvd_sum fun k _ => by
    rw [smul_eq_mul]
    exact Dvd.dvd.mul_left (h _) _

lemma leibniz (g : ℤ → ℤ) (m : ℕ) (y : ℤ) :
    (fwdDiff (1 : ℤ))^[m + 1] (fun x => x * g x) y =
      (y + m + 1) * (fwdDiff (1 : ℤ))^[m + 1] g y + (m + 1) * (fwdDiff (1 : ℤ))^[m] g y := by
  induction m generalizing g y with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, fwdDiff, Nat.cast_zero]
    ring
  | succ m ih =>
    have e : fwdDiff (1 : ℤ) (fun x => x * g x) =
        (fun x => x * fwdDiff (1 : ℤ) g x) + (fun x => g (x + 1)) := by
      ext x
      simp only [fwdDiff, Pi.add_apply]
      ring
    have e2 : (fwdDiff (1 : ℤ))^[m + 1] g (y + 1) =
        (fwdDiff (1 : ℤ))^[m + 1 + 1] g y + (fwdDiff (1 : ℤ))^[m + 1] g y := by
      rw [Function.iterate_succ_apply' (fwdDiff (1 : ℤ)) (m + 1) g]
      simp only [fwdDiff]
      ring
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_add, Pi.add_apply, ih, fwdDiff_iter_comp_add,
      ← Function.iterate_succ_apply (fwdDiff (1 : ℤ)) (m + 1) g,
      ← Function.iterate_succ_apply (fwdDiff (1 : ℤ)) m g, e2]
    push_cast
    ring

lemma fact_dvd_pow (j : ℕ) : ∀ (m : ℕ) (y : ℤ),
    (m.factorial : ℤ) ∣ (fwdDiff (1 : ℤ))^[m] (fun x : ℤ => x ^ j) y := by
  induction j with
  | zero =>
    intro m y
    rcases m with _ | m
    · simp
    · have := fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) (j := 0) (n := m + 1) (by omega)
      rw [this]
      simp
  | succ j ih =>
    intro m y
    rcases m with _ | m
    · simp
    · have e : (fun x : ℤ => x ^ (j + 1)) = fun x => x * x ^ j := by
        ext x
        ring
      rw [e, leibniz]
      apply dvd_add
      · exact Dvd.dvd.mul_left (ih (m + 1) y) _
      · rw [Nat.factorial_succ]
        push_cast
        exact mul_dvd_mul_left _ (ih m y)

lemma fact_dvd (H : ℤ[X]) (m : ℕ) (y : ℤ) :
    (m.factorial : ℤ) ∣ (fwdDiff (1 : ℤ))^[m] (fun x => H.eval x) y := by
  have e : (fun x => H.eval x) =
      ∑ i ∈ range (H.natDegree + 1), H.coeff i • fun x : ℤ => x ^ i := by
    ext x
    rw [eval_eq_sum_range, Finset.sum_apply]
    simp
  rw [e, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine Finset.dvd_sum fun i _ => ?_
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  exact Dvd.dvd.mul_left (fact_dvd_pow i m y) _

lemma pow_dvd_fact (p : ℕ) (hp : p.Prime) (j : ℕ) : p ^ j ∣ (j * p).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (j * p).factorial * p.factorial ∣ ((j + 1) * p).factorial := by
      have := Nat.factorial_mul_factorial_dvd_factorial_add (j * p) p
      rwa [show j * p + p = (j + 1) * p by ring] at this
    have h2 : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    rw [pow_succ]
    exact (mul_dvd_mul ih h2).trans h1

lemma pow_dvd_fact' (p : ℕ) (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    p ^ (k - 1) ∣ (k * (p - 1)).factorial := by
  refine (pow_dvd_fact p hp (k - 1)).trans (Nat.factorial_dvd_factorial ?_)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- The target class: the `k(p-1)`-th difference at `0` is divisible by `p^k`. -/
def T (p k : ℕ) (h : ℤ[X]) : Prop :=
  (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] (fun x => h.eval x) 0

lemma T_add {p k : ℕ} {h1 h2 : ℤ[X]} (a : T p k h1) (b : T p k h2) : T p k (h1 + h2) := by
  unfold T at *
  have e : (fun x => (h1 + h2).eval x) = (fun x => h1.eval x) + (fun x => h2.eval x) := by
    ext x
    simp
  rw [e, fwdDiff_iter_add, Pi.add_apply]
  exact dvd_add a b

lemma T_smul {p k : ℕ} (c : ℤ) {h : ℤ[X]} (a : T p k h) : T p k (C c * h) := by
  unfold T at *
  have e : (fun x => (C c * h).eval x) = c • (fun x => h.eval x) := by
    ext x
    simp
  rw [e, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  exact Dvd.dvd.mul_left a _

lemma T_zero (p k : ℕ) : T p k 0 := by
  have := T_smul (p := p) (k := k) 0 (h := 0) (by unfold T; simp [fwdDiff_iter_eq_sum_shift])
  simpa using this

lemma T_sum {p k : ℕ} (s : Finset ℕ) (F : ℕ → ℤ[X]) (h : ∀ i ∈ s, T p k (F i)) :
    T p k (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T p k) (fun _ _ => T_add) (T_zero p k) h

lemma T_pmul {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) (H : ℤ[X]) :
    T p k (C (p : ℤ) * H) := by
  unfold T
  have e : (fun x => (C (p : ℤ) * H).eval x) = (p : ℤ) • (fun x => H.eval x) := by
    ext x
    simp
  rw [e, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  have h1 := fact_dvd H (k * (p - 1)) 0
  have h2 : ((p : ℤ) ^ (k - 1)) ∣ ((k * (p - 1)).factorial : ℤ) := by
    exact_mod_cast pow_dvd_fact' p hp k hk1 hkp
  have e3 : (p : ℤ) ^ k = p * p ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  rw [e3]
  exact mul_dvd_mul_left _ (h2.trans h1)

lemma fermat_dvd (p : ℕ) (hp : p.Prime) (x : ℤ) : (p : ℤ) ∣ x ^ p - x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

lemma T_gen1 {p k : ℕ} (hp : p.Prime) (a : ℕ) (hak : k ≤ a) (G : ℤ[X]) :
    T p k ((X ^ p - X) ^ a * G) := by
  unfold T
  apply dvd_iter
  intro x
  simp only [eval_mul, eval_pow, eval_sub, eval_X]
  exact Dvd.dvd.mul_right
    ((pow_dvd_pow _ hak).trans (pow_dvd_pow_of_dvd (fermat_dvd p hp x) a)) _

lemma T_gen2 {p k : ℕ} (h : ℤ[X]) (hd : h.natDegree < k * (p - 1)) : T p k h := by
  unfold T
  have := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd
  rw [this]
  simp

/-- The source class: the `p`-th power lies in the target class. -/
def S (p k : ℕ) (h : ℤ[X]) : Prop := T p k (h ^ p)

lemma S_pmul {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) (H : ℤ[X]) :
    S p k (C (p : ℤ) * H) := by
  unfold S
  have e : (C (p : ℤ) * H) ^ p = C (p : ℤ) * (C (p : ℤ) ^ (p - 1) * H ^ p) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
  rw [e]
  exact T_pmul hp hk1 hkp _

lemma S_add {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) {h1 h2 : ℤ[X]}
    (a : S p k h1) (b : S p k h2) : S p k (h1 + h2) := by
  unfold S at *
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp h1 h2
  have e : (h1 + h2) ^ p = h1 ^ p + h2 ^ p + C (p : ℤ) * (h1 * h2 * r) := by
    rw [hr]
    simp only [map_natCast]
    ring
  rw [e]
  exact T_add (T_add a b) (T_pmul hp hk1 hkp _)

lemma S_smul {p k : ℕ} (c : ℤ) {h : ℤ[X]} (a : S p k h) : S p k (C c * h) := by
  unfold S at *
  have e : (C c * h) ^ p = C (c ^ p) * h ^ p := by
    rw [mul_pow, C_pow]
  rw [e]
  exact T_smul _ a

lemma S_zero {p k : ℕ} (hp : p.Prime) : S p k 0 := by
  unfold S
  rw [zero_pow hp.ne_zero]
  exact T_zero p k

lemma S_sum {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) (s : Finset ℕ) (F : ℕ → ℤ[X])
    (h : ∀ i ∈ s, S p k (F i)) : S p k (∑ i ∈ s, F i) :=
  Finset.sum_induction F (S p k) (fun _ _ => S_add hp hk1 hkp) (S_zero hp) h

lemma S_gen {p k : ℕ} (hp : p.Prime) (hkp : k ≤ p) (q r : ℕ)
    (hqr : q + r + 2 ≤ p) : S p k ((X ^ p - X) ^ q * X ^ r) := by
  unfold S
  have e : (((X : ℤ[X]) ^ p - X) ^ q * X ^ r) ^ p =
      ∑ j ∈ range (r + 1),
        C ((r.choose j : ℕ) : ℤ) * ((X ^ p - X) ^ (p * q + j) * X ^ (r - j)) := by
    have e1 : ((X : ℤ[X]) ^ r) ^ p = ((X ^ p - X) + X) ^ r := by
      rw [← pow_mul, mul_comm r p, pow_mul]
      ring
    rw [mul_pow, e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_natCast]
    rw [pow_add, pow_mul' (X ^ p - X : ℤ[X]) p q]
    ring
  rw [e]
  refine T_sum _ _ fun j hj => T_smul _ ?_
  have hj' : j ≤ r := by
    have := Finset.mem_range.mp hj
    omega
  by_cases hak : k ≤ p * q + j
  · exact T_gen1 hp _ hak _
  · apply T_gen2
    have hq : q = 0 := by
      by_contra hq
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hq)
      omega
    subst hq
    have hjk : j < k := by omega
    have hW : (X ^ p - X : ℤ[X]).natDegree ≤ p :=
      (natDegree_sub_le _ _).trans (by
        rw [natDegree_X_pow, natDegree_X]
        exact max_le le_rfl hp.one_le)
    have hd : ((X ^ p - X : ℤ[X]) ^ (p * 0 + j) * X ^ (r - j)).natDegree ≤ j * p + (r - j) := by
      refine natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans ?_) ?_)
      · rw [Nat.mul_zero, Nat.zero_add]
        exact Nat.mul_le_mul_left j hW
      · rw [natDegree_X_pow]
    refine lt_of_le_of_lt hd ?_
    obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    have h3 : (j + 1) * P ≤ k * P := Nat.mul_le_mul_right P hjk
    have h4 : j * (P + 1) = j * P + j := Nat.mul_add_one j P
    have h5 : (j + 1) * P = j * P + P := by ring
    omega

lemma C_dvd_of_map_zero (p : ℕ) (h : ℤ[X]) (hm : h.map (Int.castRingHom (ZMod p)) = 0) :
    C (p : ℤ) ∣ h := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3 := congrArg (fun q => q.coeff i) hm
  simpa only [coeff_map, coeff_zero, eq_intCast] using h3

lemma desc_p (p : ℕ) [Fact p.Prime] : descPochhammer (ZMod p) p = X ^ p - X := by
  have hpp : Nat.Prime p := Fact.out
  have hm1 : (descPochhammer (ZMod p) p).Monic := monic_descPochhammer _ p
  have hd1 : (descPochhammer (ZMod p) p).natDegree = p := descPochhammer_natDegree _ p
  have hd2 : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ hpp.one_lt
  have hm2 : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hpp.one_lt)
  apply eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ : Finset (ZMod p))
  · rw [Finset.card_univ, ZMod.card]
    have h1 : (descPochhammer (ZMod p) p).degree = p := by
      rw [degree_eq_natDegree hm1.ne_zero, hd1]
    have h2 : (X ^ p - X : (ZMod p)[X]).degree = p := by
      rw [degree_eq_natDegree hm2.ne_zero, hd2]
    have := degree_sub_lt_left (h1.trans h2.symm) hm1.ne_zero (hm1.leadingCoeff.trans hm2.leadingCoeff.symm)
    rwa [h1] at this
  · intro x _
    have hx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    rw [eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, ← hx,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt (ZMod.val_lt x), Nat.cast_zero]

lemma desc_split (p : ℕ) [Fact p.Prime] (q r : ℕ) :
    descPochhammer (ZMod p) (q * p + r) = (X ^ p - X) ^ q * descPochhammer (ZMod p) r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : (q + 1) * p + r = p + (q * p + r) := by ring
    have e0 : ((p : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← map_natCast C]
      simp
    rw [e, ← descPochhammer_mul, ih, desc_p, e0, sub_zero, comp_X]
    ring

lemma desc_mod (p : ℕ) (hp : p.Prime) (q r : ℕ) :
    ∃ H : ℤ[X], descPochhammer ℤ (q * p + r) =
      (X ^ p - X) ^ q * descPochhammer ℤ r + C (p : ℤ) * H := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : C (p : ℤ) ∣ descPochhammer ℤ (q * p + r) - (X ^ p - X) ^ q * descPochhammer ℤ r := by
    apply C_dvd_of_map_zero
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      descPochhammer_map]
    rw [desc_split, sub_self]
  obtain ⟨H, hH⟩ := hd
  exact ⟨H, by rw [← hH]; ring⟩

lemma fact_split (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : i < p * p) :
    i.factorial = p ^ (i / p) * (ordCompl[p] i.factorial) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Nat.ordProj_mul_ordCompl_eq_self i.factorial p
  have h2 : i.factorial.factorization p = i / p := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2)]
    · rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · exact Nat.log_lt_of_lt_pow (by omega) (by rw [pow_two]; exact hi)
  rw [← h2]
  exact h1.symm

lemma kappa_exists (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : i < p * p) (u : ℕ)
    (hu : ordCompl[p] i.factorial ∣ u) (a : ℤ) (ha : (p : ℤ) ^ (i / (p - 1)) ∣ a) :
    ∃ κ : ℤ, κ * (i.factorial : ℤ) = u * a ∧ (p ≤ i / p + i % p + 1 → (p : ℤ) ∣ κ) := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨d, hd⟩ := hu
  have hfs := fact_split p hp i hi
  have hp2 := hp.two_le
  have hqe : i / p ≤ i / (p - 1) := Nat.div_le_div_left (by omega) (by omega)
  refine ⟨d * (p : ℤ) ^ (i / (p - 1) - i / p) * b, ?_, fun hheavy => ?_⟩
  · have e : (p : ℤ) ^ (i / (p - 1)) = (p : ℤ) ^ (i / (p - 1) - i / p) * (p : ℤ) ^ (i / p) := by
      rw [← pow_add, Nat.sub_add_cancel hqe]
    have e2 : (i.factorial : ℤ) = (p : ℤ) ^ (i / p) * ((ordCompl[p] i.factorial : ℕ) : ℤ) := by
      exact_mod_cast hfs
    have e3 : (u : ℤ) = ((ordCompl[p] i.factorial : ℕ) : ℤ) * (d : ℤ) := by
      exact_mod_cast hd
    rw [hb, e, e2, e3]
    ring
  · have hlt : i / p + 1 ≤ i / (p - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hdm := Nat.div_add_mod i p
      obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      nlinarith
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _) _

lemma key (p : ℕ) (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p) (m : ℕ)
    (hm : m = k * (p - 1)) (f : ℤ → ℤ) (n : ℤ)
    (h : ∀ i ≤ m, (p : ℤ) ^ (i / (p - 1)) ∣ (fwdDiff (1 : ℤ))^[i] f n) :
    (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[m] (fun x => f x ^ p) n := by
  have hp2 := hp.two_le
  have hmpp : m < p * p := by
    have h1 : k * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ hkp
    have h2 : p * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ∏ i ∈ range (m + 1), ordCompl[p] i.factorial := ⟨_, rfl⟩
  have hcu : Nat.Coprime p u := by
    rw [hu, Nat.coprime_prod_right_iff]
    exact fun i _ => Nat.coprime_ordCompl hp (Nat.factorial_ne_zero i)
  have hκ : ∀ i, ∃ κ : ℤ,
      (i ≤ m → κ * (i.factorial : ℤ) = u * (fwdDiff (1 : ℤ))^[i] f n) ∧
      (i ≤ m → p ≤ i / p + i % p + 1 → (p : ℤ) ∣ κ) := by
    intro i
    by_cases him : i ≤ m
    · have hdu : ordCompl[p] i.factorial ∣ u := by
        rw [hu]
        exact Finset.dvd_prod_of_mem (fun i => ordCompl[p] i.factorial)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
      obtain ⟨κ, h1, h2⟩ := kappa_exists p hp i (by omega) u hdu _ (h i him)
      exact ⟨κ, fun _ => h1, fun _ => h2⟩
    · exact ⟨0, fun h1 => absurd h1 him, fun h1 => absurd h1 him⟩
  choose κ hκ1 hκ2 using hκ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ[X], Q = ∑ i ∈ range (m + 1), C (κ i) * descPochhammer ℤ i := ⟨_, rfl⟩
  have hE : ∀ y : ℕ, y ≤ m → Q.eval (y : ℤ) = u * f (n + y) := by
    intro y hy
    have hN := shift_eq_sum_fwdDiff_iter (1 : ℤ) f y n
    have hext : ∑ i ∈ range (y + 1), y.choose i • (fwdDiff (1 : ℤ))^[i] f n =
        ∑ i ∈ range (m + 1), y.choose i • (fwdDiff (1 : ℤ))^[i] f n := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    have hy1 : n + (y : ℤ) = n + y • (1 : ℤ) := by simp
    rw [hy1, hN, hext, hQ, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := by
      have := Finset.mem_range.mp hi
      omega
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, hκ1 i him]
    ring
  have hF : (fwdDiff (1 : ℤ))^[m] (fun x => (Q ^ p).eval x) 0 =
      (u : ℤ) ^ p * (fwdDiff (1 : ℤ))^[m] (fun x => f x ^ p) n := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    have e1 : (0 : ℤ) + j • (1 : ℤ) = (j : ℤ) := by simp
    have e2 : n + j • (1 : ℤ) = n + (j : ℤ) := by simp
    simp only [e1, e2, eval_pow, hE j hjm, smul_eq_mul]
    ring
  have hS : S p k Q := by
    rw [hQ]
    refine S_sum hp hk1 hkp _ _ fun i hi => ?_
    have him : i ≤ m := by
      have := Finset.mem_range.mp hi
      omega
    by_cases hheavy : p ≤ i / p + i % p + 1
    · obtain ⟨κ', hκ'⟩ := hκ2 i him hheavy
      rw [hκ', C_mul, mul_assoc]
      exact S_pmul hp hk1 hkp _
    · obtain ⟨H, hH⟩ := desc_mod p hp (i / p) (i % p)
      rw [Nat.div_add_mod' i p] at hH
      have hsum := (descPochhammer ℤ (i % p)).as_sum_range_C_mul_X_pow' (n := i % p + 1)
        (by rw [descPochhammer_natDegree]; omega)
      have e1 : (X ^ p - X : ℤ[X]) ^ (i / p) * descPochhammer ℤ (i % p) =
          ∑ j ∈ range (i % p + 1),
            C ((descPochhammer ℤ (i % p)).coeff j) * ((X ^ p - X) ^ (i / p) * X ^ j) := by
        conv_lhs => rw [hsum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : C (κ i) * descPochhammer ℤ i =
          C (κ i) * ((X ^ p - X) ^ (i / p) * descPochhammer ℤ (i % p)) +
            C (p : ℤ) * (C (κ i) * H) := by
        rw [hH]
        ring
      rw [e2]
      refine S_add hp hk1 hkp (S_smul _ ?_) (S_pmul hp hk1 hkp _)
      rw [e1]
      refine S_sum hp hk1 hkp _ _ fun j hj => S_smul _ (S_gen hp hkp _ _ ?_)
      have := Finset.mem_range.mp hj
      omega
  have hT : T p k (Q ^ p) := hS
  unfold T at hT
  rw [← hm, hF] at hT
  have hcop : IsCoprime ((p : ℤ) ^ k) ((u : ℤ) ^ p) :=
    (Nat.isCoprime_iff_coprime.mpr hcu).pow
  exact hcop.dvd_of_dvd_mul_left hT

lemma core (p : ℕ) (hp : p.Prime) (l : ℕ) (hl : l ≤ p) (f : ℤ → ℤ)
    (h : ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] f n) :
    ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] (fun x => f x ^ p) n := by
  intro k hk n
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · have hp2 := hp.two_le
    apply key p hp k hk1 (hk.trans hl) _ rfl f n
    intro i hi
    have hj : i / (p - 1) ≤ k := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hi)
    have hji : i / (p - 1) * (p - 1) ≤ i := Nat.div_mul_le_self i (p - 1)
    have e : (fwdDiff (1 : ℤ))^[i] f n =
        (fwdDiff (1 : ℤ))^[i - i / (p - 1) * (p - 1)]
          ((fwdDiff (1 : ℤ))^[i / (p - 1) * (p - 1)] f) n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hji]
    rw [e]
    exact dvd_iter _ _ (h _ (hj.trans hk)) _ _

end OMA.P68595

open OMA.P68595 Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_68595.main := by
  intro p hp l hl f hf
  obtain ⟨V, hV⟩ := poly_id p hp
  rw [avgIntegral_iff p hp] at hf ⊢
  have hD : (X - 1 : ℤ[X]) ^ (p - 1) = (∑ i ∈ range p, X ^ i) + C (p : ℤ) * (-V) := by
    rw [hV]
    ring
  have hB := transfer (p : ℤ) _ _ (-V) hD f l hf
  have hB' : ∀ k ≤ l, ∀ n, (p : ℤ) ^ k ∣ (fwdDiff (1 : ℤ))^[k * (p - 1)] f n := by
    intro k hk n
    have h1 := hB k hk n
    rwa [← pow_mul, mul_comm (p - 1) k, act_diff] at h1
  have hC := core p hp l hl f hB'
  apply transfer (p : ℤ) _ _ V hV
  intro k hk n
  rw [← pow_mul, mul_comm (p - 1) k, act_diff]
  exact hC k hk n
