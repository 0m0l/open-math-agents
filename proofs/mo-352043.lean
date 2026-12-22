import OMAStatements.S_mo_352043
import Mathlib

-- Problem: mo-352043
-- Upstream: https://mathoverflow.net/questions/352043
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P352043
open OMA.S_mo_352043 Polynomial

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem natPrime_iff (p : ℕ) : NatPrime p ↔ p.Prime := by
  rw [Nat.prime_def]; rfl

section
variable {N : ℕ} {hN : 1 ≤ N}

theorem powne (hN : 1 ≤ N) (k : ℕ) : ((N : ℚ) ^ k) ≠ 0 := by
  have : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact pow_ne_zero _ this

theorem rel_iff (hN : 1 ≤ N) (x y : ZLocRaw) :
    zlocRel N x y ↔ (x.num : ℚ) / (N : ℚ) ^ x.exp = (y.num : ℚ) / (N : ℚ) ^ y.exp := by
  rw [div_eq_div_iff (powne hN _) (powne hN _)]
  unfold zlocRel
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

def io (N : ℕ) (hN : 1 ≤ N) : ZLoc N hN → ℚ :=
  Quotient.lift (fun x : ZLocRaw => (x.num : ℚ) / (N : ℚ) ^ x.exp)
    (fun x y h => (rel_iff hN x y).1 h)

theorem io_inj {a b : ZLoc N hN} (h : io N hN a = io N hN b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction b using Quotient.inductionOn with
  | _ b => exact Quotient.sound ((rel_iff hN a b).2 h)

theorem io_int (a : ℤ) : io N hN (zlocOfInt N hN a) = a := by
  change (a : ℚ) / (N : ℚ) ^ 0 = a
  simp

theorem io_nat (a : ℕ) : io N hN (zlocOfNat N hN a) = a := by
  rw [zlocOfNat, io_int]; simp

theorem io_zero : io N hN (zlocZero N hN) = 0 := by rw [zlocZero, io_int]; simp
theorem io_one : io N hN (zlocOne N hN) = 1 := by rw [zlocOne, io_int]; simp

theorem io_add (a b : ZLoc N hN) : io N hN (zlocAdd N hN a b) = io N hN a + io N hN b := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction b using Quotient.inductionOn with
  | _ b =>
    change (((a.num * ((N ^ b.exp : ℕ) : ℤ) + b.num * ((N ^ a.exp : ℕ) : ℤ) : ℤ)) : ℚ) /
      (N : ℚ) ^ (a.exp + b.exp) = (a.num : ℚ) / (N : ℚ) ^ a.exp + (b.num : ℚ) / (N : ℚ) ^ b.exp
    have h1 := powne hN a.exp
    have h2 := powne hN b.exp
    rw [div_add_div _ _ h1 h2, pow_add]
    push_cast
    ring

theorem io_neg (a : ZLoc N hN) : io N hN (zlocNeg N hN a) = - io N hN a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change (((-a.num : ℤ)) : ℚ) / (N : ℚ) ^ a.exp = - ((a.num : ℚ) / (N : ℚ) ^ a.exp)
    push_cast
    ring

theorem io_mul (a b : ZLoc N hN) : io N hN (zlocMul N hN a b) = io N hN a * io N hN b := by
  induction a using Quotient.inductionOn with
  | _ a =>
  induction b using Quotient.inductionOn with
  | _ b =>
    change (((a.num * b.num : ℤ)) : ℚ) / (N : ℚ) ^ (a.exp + b.exp) =
      (a.num : ℚ) / (N : ℚ) ^ a.exp * ((b.num : ℚ) / (N : ℚ) ^ b.exp)
    rw [div_mul_div_comm, pow_add]
    push_cast
    ring

theorem io_sum (f : ℕ → ZLoc N hN) (m : ℕ) :
    io N hN (zlocSum N hN f m) = ∑ j ∈ Finset.range m, io N hN (f j) := by
  induction m with
  | zero => simp [zlocSum, io_zero]
  | succ m ih => rw [zlocSum, io_add, ih, Finset.sum_range_succ]

theorem unit_iff (m : ℕ) :
    (∃ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN m) u = zlocOne N hN) ↔
      ∃ k : ℕ, m ∣ N ^ k := by
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg (io N hN) hu
    rw [io_mul, io_nat, io_one] at h
    clear hu
    induction u using Quotient.inductionOn with
    | _ u =>
      change (m : ℚ) * ((u.num : ℚ) / (N : ℚ) ^ u.exp) = 1 at h
      have h1 := powne hN u.exp
      rw [← mul_div_assoc, div_eq_one_iff_eq h1] at h
      refine ⟨u.exp, ?_⟩
      have h2 : (m : ℤ) * u.num = ((N ^ u.exp : ℕ) : ℤ) := by exact_mod_cast h
      exact Int.natCast_dvd_natCast.1 ⟨u.num, h2.symm⟩
  · rintro ⟨k, c, hc⟩
    obtain ⟨v, hv⟩ : ∃ v : ZLoc N hN, io N hN v = ((c : ℤ) : ℚ) / (N : ℚ) ^ k :=
      ⟨Quotient.mk (zlocSetoid N hN) ⟨(c : ℤ), k⟩, rfl⟩
    refine ⟨v, io_inj ?_⟩
    rw [io_mul, io_nat, io_one, hv]
    rw [← mul_div_assoc, div_eq_one_iff_eq (powne hN k)]
    exact_mod_cast hc.symm

theorem dvd_pow_of (n : ℕ) : n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p ∣ N) → ∃ k, n ∣ N ^ k := by
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact ⟨0, by simp⟩
  | prime p hp => intro _ h; exact ⟨1, by simpa using h p hp dvd_rfl⟩
  | mul a b iha ihb =>
    intro h0 h
    obtain ⟨k, hk⟩ := iha (left_ne_zero_of_mul h0) (fun p hp hd => h p hp (hd.mul_right _))
    obtain ⟨l, hl⟩ := ihb (right_ne_zero_of_mul h0) (fun p hp hd => h p hp (hd.mul_left _))
    exact ⟨k + l, by rw [pow_add]; exact mul_dvd_mul hk hl⟩

end

theorem part1 : Part1LocalizationCriterion := by
  refine ⟨fun N m hN _ => unit_iff m, fun N d hN => ?_, fun d => ?_⟩
  · rw [unit_iff, fact_eq]
    constructor
    · rintro ⟨k, hk⟩ p hp hpd
      rw [natPrime_iff] at hp
      exact hp.dvd_of_dvd_pow ((hp.dvd_factorial.2 hpd).trans hk)
    · intro h
      exact dvd_pow_of _ (Nat.factorial_ne_zero d)
        (fun p hp hd => h p ((natPrime_iff p).2 hp) (hp.dvd_factorial.1 hd))
  · have h1 : 1 ≤ fact d := by rw [fact_eq]; exact Nat.factorial_pos d
    obtain ⟨u, hu⟩ := (unit_iff (N := fact d) (hN := h1) (fact d)).2 ⟨1, by simp⟩
    exact ⟨fact d, h1, ⟨⟨u, hu⟩⟩⟩

/-! polynomial identities -/

noncomputable def E (d : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (d + 1), C ((k.factorial : ℚ)⁻¹) * X ^ k
noncomputable def L (d : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (d + 1), C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * X ^ k

theorem E_der (d : ℕ) : derivative (E d) = E d - C ((d.factorial : ℚ)⁻¹) * X ^ d := by
  induction d with
  | zero => simp [E]
  | succ d ih =>
    have h : E (d + 1) = E d + C (((d + 1).factorial : ℚ)⁻¹) * X ^ (d + 1) := by
      rw [E, Finset.sum_range_succ]; rfl
    rw [h, derivative_add, ih, derivative_C_mul_X_pow]
    have : (((d + 1).factorial : ℚ)⁻¹) * ((d + 1 : ℕ) : ℚ) = (d.factorial : ℚ)⁻¹ := by
      have h1 : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
      have h2 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [this, Nat.add_sub_cancel]
    ring

theorem L_der (d : ℕ) : derivative (L d) * (1 + X) = 1 - (-X) ^ d := by
  induction d with
  | zero => simp [L]
  | succ d ih =>
    have h : L (d + 1) = L d + C ((-1 : ℚ) ^ d * ((d + 1 : ℕ) : ℚ)⁻¹) * X ^ (d + 1) := by
      rw [L, Finset.sum_range_succ]; rfl
    rw [h, derivative_add, add_mul, ih, derivative_C_mul_X_pow]
    have : ((-1 : ℚ) ^ d * ((d + 1 : ℕ) : ℚ)⁻¹) * ((d + 1 : ℕ) : ℚ) = (-1) ^ d := by
      have h2 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      field_simp
    rw [this, Nat.add_sub_cancel]
    have e : (C ((-1 : ℚ) ^ d) : ℚ[X]) = (-1) ^ d := by simp
    rw [e, neg_pow (X : ℚ[X]) d, neg_pow (X : ℚ[X]) (d + 1)]
    ring

theorem E_zero (d : ℕ) : (E d).coeff 0 = 1 := by
  simp [E, finset_sum_coeff, coeff_X_pow]
theorem L_zero (d : ℕ) : (L d).coeff 0 = 0 := by
  simp [L, finset_sum_coeff, coeff_X_pow]

theorem comp_zero {p q : ℚ[X]} (hq : q.coeff 0 = 0) : (p.comp q).coeff 0 = p.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero q, hq,
    coeff_zero_eq_eval_zero]

theorem dvd_of_der {p : ℚ[X]} {d : ℕ} (h0 : p.coeff 0 = 0) (h : X ^ d ∣ derivative p) :
    X ^ (d + 1) ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  cases k with
  | zero => exact h0
  | succ k =>
    have := h k (by omega)
    rw [coeff_derivative] at this
    have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_right h2

theorem LE (d : ℕ) : X ^ (d + 1) ∣ (L d).comp (E d - 1) - X := by
  have hc : (E d - 1).coeff 0 = 0 := by simp [E_zero]
  have hX : (X : ℚ[X]) ∣ E d - 1 := X_dvd_iff.2 hc
  apply dvd_of_der
  · rw [coeff_sub, comp_zero hc, L_zero]; simp
  · have h1 := congrArg (fun p => p.comp (E d - 1)) (L_der d)
    simp only [mul_comp, add_comp, one_comp, X_comp, sub_comp, pow_comp, neg_comp] at h1
    obtain ⟨c, hcc⟩ : (X : ℚ[X]) ^ d ∣ (-(E d - 1)) ^ d := pow_dvd_pow_of_dvd (hX.neg_right) d
    rw [derivative_sub, derivative_comp, derivative_X, derivative_sub, derivative_one, E_der]
    refine ⟨-c - C ((d.factorial : ℚ)⁻¹) * (derivative (L d)).comp (E d - 1), ?_⟩
    rw [hcc] at h1
    linear_combination h1

theorem ode {G : ℚ[X]} {d : ℕ} (h0 : G.coeff 0 = 0)
    (h : X ^ d ∣ (1 + X) * derivative G - G) : X ^ (d + 1) ∣ G := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have h1 := h k (by omega)
    have h3 := ih (by omega)
    have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative, h3] at h1
    have h4 : (X * derivative G).coeff k = 0 := by
      cases k with
      | zero => simp
      | succ j => rw [coeff_X_mul, coeff_derivative, h3, zero_mul]
    rw [h4] at h1
    have h5 : G.coeff (k + 1) * ((k : ℚ) + 1) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right h2

theorem EL (d : ℕ) : X ^ (d + 1) ∣ (E d).comp (L d) - (1 + X) := by
  have hX : (X : ℚ[X]) ∣ L d := X_dvd_iff.2 (L_zero d)
  apply ode
  · rw [coeff_sub, comp_zero (L_zero d), E_zero]; simp
  · obtain ⟨c, hcc⟩ : (X : ℚ[X]) ^ d ∣ (L d) ^ d := pow_dvd_pow_of_dvd hX d
    have h1 := L_der d
    have h2 : (-X : ℚ[X]) ^ d = X ^ d * (-1) ^ d := by rw [neg_pow]; ring
    rw [h2] at h1
    rw [derivative_sub, derivative_comp, derivative_add, derivative_X, derivative_one, E_der]
    simp only [sub_comp, mul_comp, C_comp, pow_comp, X_comp]
    rw [hcc]
    refine ⟨-(-1) ^ d * (E d).comp (L d) - C ((d.factorial : ℚ)⁻¹) * c * (1 - X ^ d * (-1) ^ d), ?_⟩
    linear_combination ((E d).comp (L d) - C ((d.factorial : ℚ)⁻¹) * (X ^ d * c)) * h1

section
variable {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ}

theorem aev_dvd {a : A} (ha : a ^ (d + 1) = 0) {p q : ℚ[X]} (h : X ^ (d + 1) ∣ p - q) :
    aeval a p = aeval a q := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (aeval a) hc
  rw [map_sub, map_mul, map_pow, aeval_X, ha, zero_mul] at this
  exact sub_eq_zero.1 this

theorem aLE {a : A} (ha : a ^ (d + 1) = 0) : aeval (aeval a (E d) - 1) (L d) = a := by
  have := aev_dvd ha (LE d)
  rw [aeval_comp] at this
  simpa using this

theorem aEL {a : A} (ha : a ^ (d + 1) = 0) : aeval (aeval a (L d)) (E d) = 1 + a := by
  have := aev_dvd ha (EL d)
  rw [aeval_comp] at this
  simpa using this

theorem E_exp {a : A} (ha : a ^ (d + 1) = 0) : aeval a (E d) = IsNilpotent.exp a := by
  rw [IsNilpotent.exp_eq_sum ha, E, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem E_add {a b : A} (ha : a ^ (d + 1) = 0) (hb : b ^ (d + 1) = 0)
    (hab : (a + b) ^ (d + 1) = 0) :
    aeval (a + b) (E d) = aeval a (E d) * aeval b (E d) := by
  rw [E_exp ha, E_exp hb, E_exp hab]
  exact IsNilpotent.exp_add_of_commute (Commute.all a b) ⟨_, ha⟩ ⟨_, hb⟩

end

/-! the quotient ring -/

abbrev Q (d : ℕ) : Type := ℚ[X] ⧸ (Ideal.span {(X : ℚ[X]) ^ (d + 1)})

noncomputable def mk (d : ℕ) : ℚ[X] →ₐ[ℚ] Q d := Ideal.Quotient.mkₐ ℚ _

theorem mk_eq {d : ℕ} {p q : ℚ[X]} : mk d p = mk d q ↔ ∀ k < d + 1, p.coeff k = q.coeff k := by
  have : mk d p = mk d q ↔ X ^ (d + 1) ∣ p - q := by
    rw [← Ideal.mem_span_singleton]; exact Ideal.Quotient.eq
  rw [this, X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

section
variable {N : ℕ} {hN : 1 ≤ N} {d : ℕ}

def cf (x : TruncPoly N hN d) (k : ℕ) : ℚ :=
  if h : k < d + 1 then io N hN (x ⟨k, h⟩) else 0

noncomputable def P (x : TruncPoly N hN d) : ℚ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (cf x k) * X ^ k

theorem P_coeff (x : TruncPoly N hN d) (k : ℕ) : (P x).coeff k = cf x k := by
  simp only [P, finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · simp [cf, h]

noncomputable def J (x : TruncPoly N hN d) : Q d := mk d (P x)

theorem J_eq {x : TruncPoly N hN d} {p : ℚ[X]}
    (h : ∀ i : Fin (d + 1), io N hN (x i) = p.coeff i.val) : J x = mk d p := by
  rw [J, mk_eq]
  intro k hk
  rw [P_coeff, cf, dif_pos hk]
  exact h ⟨k, hk⟩

theorem cf_fin (x : TruncPoly N hN d) (i : Fin (d + 1)) : cf x i.val = io N hN (x i) := by
  rw [cf, dif_pos i.isLt]

theorem J_inj {x y : TruncPoly N hN d} (h : J x = J y) : x = y := by
  funext i
  apply io_inj
  have := mk_eq.1 h i.val i.isLt
  rwa [P_coeff, P_coeff, cf_fin, cf_fin] at this

theorem J_zero : J (tpZero N hN d) = 0 := by
  rw [J_eq (p := 0), map_zero]
  intro i; simp [tpZero, io_zero]

theorem J_one : J (tpOne N hN d) = 1 := by
  rw [J_eq (p := 1), map_one]
  intro i
  rw [tpOne, coeff_one]
  split_ifs <;> simp [io_zero, io_one]

theorem J_var : J (tpVar N hN d) = mk d X := by
  apply J_eq
  intro i
  rw [tpVar, coeff_X]
  by_cases h : i.val = 1
  · rw [if_pos h, if_pos h.symm, io_one]
  · rw [if_neg h, if_neg (Ne.symm h), io_zero]

theorem J_add (x y : TruncPoly N hN d) : J (tpAdd N hN d x y) = J x + J y := by
  rw [J_eq (p := P x + P y), map_add]; · rfl
  intro i
  rw [tpAdd, io_add, coeff_add, P_coeff, P_coeff, cf_fin, cf_fin]

theorem J_neg (x : TruncPoly N hN d) : J (tpNeg N hN d x) = - J x := by
  rw [J_eq (p := - P x), map_neg]; · rfl
  intro i
  rw [tpNeg, io_neg, coeff_neg, P_coeff, cf_fin]

theorem J_sub (x y : TruncPoly N hN d) : J (tpSub N hN d x y) = J x - J y := by
  rw [tpSub, J_add, J_neg, sub_eq_add_neg]

theorem J_scale (c : ZLoc N hN) (x : TruncPoly N hN d) :
    J (tpScale N hN d c x) = algebraMap ℚ (Q d) (io N hN c) * J x := by
  rw [J_eq (p := C (io N hN c) * P x), map_mul]
  · rfl
  intro i
  rw [tpScale, io_mul, coeff_C_mul, P_coeff, cf_fin]

theorem J_mul (x y : TruncPoly N hN d) : J (tpMul N hN d x y) = J x * J y := by
  rw [J_eq (p := P x * P y), map_mul]; · rfl
  intro i
  rw [tpMul, io_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P x).coeff a * (P y).coeff b)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i.val := by have := Finset.mem_range.1 hj; omega
  have hi := i.isLt
  rw [dif_pos hj', io_mul, P_coeff, P_coeff, cf, cf, dif_pos (by omega), dif_pos (by omega)]

theorem J_pow (x : TruncPoly N hN d) (k : ℕ) : J (tpPow N hN d x k) = J x ^ k := by
  induction k with
  | zero => rw [tpPow, J_one, pow_zero]
  | succ k ih => rw [tpPow, J_mul, ih]; exact (pow_succ' _ _).symm

theorem J_sum (F : ℕ → TruncPoly N hN d) (m : ℕ) :
    J (tpSum N hN d F m) = ∑ k ∈ Finset.range m, J (F k) := by
  induction m with
  | zero => simp [tpSum, J_zero]
  | succ m ih => rw [tpSum, J_add, ih, Finset.sum_range_succ]

theorem mkX_pow : (mk d X) ^ (d + 1) = 0 := by
  rw [← map_pow, ← map_zero (mk d), mk_eq]
  intro k hk
  rw [coeff_X_pow, if_neg (by omega), coeff_zero]

theorem nil_of {p : ℚ[X]} (h : p.coeff 0 = 0) : (mk d p) ^ (d + 1) = 0 := by
  obtain ⟨c, rfl⟩ := X_dvd_iff.2 h
  rw [map_mul, mul_pow, mkX_pow, zero_mul]

theorem P_zero {x : TruncPoly N hN d} (h : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (P x).coeff 0 = 0 := by
  rw [P_coeff, cf, dif_pos (Nat.zero_lt_succ d), h, io_zero]

theorem J_nil {x : TruncPoly N hN d} (h : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    J x ^ (d + 1) = 0 := nil_of (P_zero h)

theorem io_invFact (fi : FactInv N hN d) {k : ℕ} (hk : k ≤ d) :
    io N hN (invFact N hN d fi k) = (k.factorial : ℚ)⁻¹ := by
  have h := congrArg (io N hN) fi.hinv
  rw [io_mul, io_nat, io_one, fact_eq] at h
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [invFact, io_mul, io_nat, fact_eq, fact_eq,
    Nat.cast_div (Nat.factorial_dvd_factorial hk) h1, div_mul_eq_mul_div, h, one_div]

theorem io_invNat (fi : FactInv N hN d) {k : ℕ} (hk : k ≤ d) (h0 : k ≠ 0) :
    io N hN (invNat N hN d fi k) = (k : ℚ)⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [invNat, io_mul, io_nat, io_invFact fi hk, fact_eq, Nat.succ_sub_one, Nat.factorial_succ,
    Nat.cast_mul]
  have h1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Nat.succ_eq_add_one]
  field_simp

theorem J_exp (fi : FactInv N hN d) (x : TruncPoly N hN d) :
    J (tpExp N hN d fi x) = aeval (J x) (E d) := by
  rw [tpExp, J_sum, E, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := by have := Finset.mem_range.1 hk; omega
  rw [J_scale, J_pow, io_invFact fi hk', map_mul, aeval_C, map_pow, aeval_X]

theorem J_log (fi : FactInv N hN d) (x : TruncPoly N hN d) :
    J (tpLog N hN d fi x) = aeval (J x) (L d) := by
  rw [tpLog, J_sum, L, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := by have := Finset.mem_range.1 hk; omega
  by_cases h0 : k = 0
  · subst h0
    simp [J_zero]
  · rw [if_neg h0]
    have hs : io N hN (if (k - 1) % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN)) =
        (-1 : ℚ) ^ (k - 1) := by
      split_ifs with h
      · rw [io_one, (Nat.even_iff.2 h).neg_one_pow]
      · rw [io_neg, io_one, (Nat.odd_iff.2 (by omega)).neg_one_pow]
    have e : aeval (J x) (C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * X ^ k) =
        algebraMap ℚ (Q d) ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * J x ^ k := by
      rw [map_mul (aeval (J x)), aeval_C, map_pow (aeval (J x)), aeval_X]
    rw [e, ← hs, ← io_invNat fi hk' h0, ← io_mul, ← J_pow, ← J_scale]

theorem J_comp (f g : TruncPoly N hN d) : J (tpComp N hN d f g) = aeval (J g) (P f) := by
  rw [tpComp, J_sum, P, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [dif_pos hk', J_scale, J_pow, cf, dif_pos hk', map_mul, aeval_C, map_pow, aeval_X]

noncomputable def Phi (a : Q d) (ha : a ^ (d + 1) = 0) : Q d →ₐ[ℚ] Q d :=
  Ideal.Quotient.liftₐ _ (aeval a) (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, map_pow, aeval_X, ha, zero_mul])

theorem Phi_mk (a : Q d) (ha : a ^ (d + 1) = 0) (p : ℚ[X]) : Phi a ha (mk d p) = aeval a p := rfl

theorem J_comp' (f g : TruncPoly N hN d) (hg : J g ^ (d + 1) = 0) :
    J (tpComp N hN d f g) = Phi (J g) hg (J f) := by
  rw [J_comp]; rfl

theorem hom_id (F : Q d →ₐ[ℚ] Q d) (h : F (mk d X) = mk d X) (z : Q d) : F z = z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change F (mk d p) = mk d p
  have : F.comp (mk d) = mk d := Polynomial.algHom_ext h
  exact DFunLike.congr_fun this p

end

theorem part2 : Part2TruncExpLogIso := by
  intro N d hN fi
  refine ⟨fun x y hx hy => J_inj ?_, fun x hx => J_inj ?_, fun u hu => J_inj ?_⟩
  · rw [J_mul, J_exp, J_exp, J_exp, J_add]
    refine E_add (J_nil hx) (J_nil hy) ?_
    rw [J, J, ← map_add]
    apply nil_of
    rw [coeff_add, P_zero hx, P_zero hy, add_zero]
  · rw [J_log, J_sub, J_exp, J_one, aLE (J_nil hx)]
  · rw [J_exp, J_log, aEL (J_nil hu), J_add, J_one]

theorem part3 : Part3ProjSpaceChernIso := by
  refine ⟨fun N d hN fi => ?_, ?_⟩
  · have hm : (-(mk d X)) ^ (d + 1) = 0 := by
      rw [← map_neg]; exact nil_of (by simp)
    obtain ⟨g1, e1⟩ : ∃ g, g = tpSub N hN d (tpOne N hN d)
      (tpExp N hN d fi (tpNeg N hN d (tpVar N hN d))) := ⟨_, rfl⟩
    obtain ⟨g2, e2⟩ : ∃ g, g = tpNeg N hN d
      (tpLog N hN d fi (tpNeg N hN d (tpVar N hN d))) := ⟨_, rfl⟩
    have h1 : J g1 = 1 - aeval (-(mk d X)) (E d) := by
      rw [e1, J_sub, J_one, J_exp, J_neg, J_var]
    have h2 : J g2 = - aeval (-(mk d X)) (L d) := by
      rw [e2, J_neg, J_log, J_neg, J_var]
    have hh : ∀ p : ℚ[X], aeval (-(mk d X)) p = mk d (p.comp (-X)) := by
      intro p
      rw [← map_neg, aeval_algHom_apply]; rfl
    have hz : (-X : ℚ[X]).coeff 0 = 0 := by simp
    have n1 : J g1 ^ (d + 1) = 0 := by
      rw [h1, hh, ← map_one (mk d), ← map_sub]
      apply nil_of
      rw [coeff_sub, comp_zero hz, E_zero]; simp
    have n2 : J g2 ^ (d + 1) = 0 := by
      rw [h2, hh, ← map_neg]
      apply nil_of
      rw [coeff_neg, comp_zero hz, L_zero, neg_zero]
    have c1 : ∀ f, J (chProjSpace N hN d fi f) = Phi (J g1) n1 (J f) := fun f => by
      rw [chProjSpace, ← e1]; exact J_comp' f g1 n1
    have c2 : ∀ f, J (chProjSpaceInv N hN d fi f) = Phi (J g2) n2 (J f) := fun f => by
      rw [chProjSpaceInv, ← e2]; exact J_comp' f g2 n2
    refine ⟨fun f g => J_inj ?_, fun f g => J_inj ?_, fun f => J_inj ?_, fun f => J_inj ?_⟩
    · rw [c1, J_add, J_add, map_add, c1, c1]
    · rw [c1, J_mul, J_mul, map_mul, c1, c1]
    · rw [c2, c1]
      refine hom_id ((Phi (J g2) n2).comp (Phi (J g1) n1)) ?_ _
      have s1 : Phi (J g1) n1 (mk d X) = 1 - aeval (-(mk d X)) (E d) := by
        rw [Phi_mk, aeval_X, h1]
      have s2 : Phi (J g2) n2 (-(mk d X)) = aeval (-(mk d X)) (L d) := by
        rw [map_neg, Phi_mk, aeval_X, h2, neg_neg]
      rw [AlgHom.comp_apply, s1, map_sub, map_one, ← aeval_algHom_apply, s2, aEL hm]
      ring
    · rw [c1, c2]
      refine hom_id ((Phi (J g1) n1).comp (Phi (J g2) n2)) ?_ _
      have s1 : Phi (J g2) n2 (mk d X) = - aeval (-(mk d X)) (L d) := by
        rw [Phi_mk, aeval_X, h2]
      have s2 : Phi (J g1) n1 (-(mk d X)) = aeval (-(mk d X)) (E d) - 1 := by
        rw [map_neg, Phi_mk, aeval_X, h1, neg_sub]
      rw [AlgHom.comp_apply, s1, map_neg, ← aeval_algHom_apply, s2, aLE hm, neg_neg]
  · intro N d p hN hp _ hpN u hu
    obtain ⟨k, hk⟩ := (unit_iff p).1 ⟨u, hu⟩
    exact hpN (((natPrime_iff p).1 hp).dvd_of_dvd_pow hk)

theorem part4 : Part4ClassifyingStackObstruction := by
  intro m hm
  have a1 : cycXMinusOne m ≠ cycZero m := by
    intro h
    have := congrFun h ⟨1, by omega⟩
    simp [cycXMinusOne, cycZero] at this
  have a2 : cycNorm m ≠ cycZero m := by
    intro h
    have := congrFun h ⟨1, by omega⟩
    simp [cycNorm, cycZero] at this
  have a3 : cycMul m (Nat.le_trans (by decide) hm) (cycXMinusOne m) (cycNorm m) = cycZero m := by
    funext i
    have key : ∀ n, n ≤ m → cycSum (fun j =>
        if hj : j < m then
          let k := (i.val + m - j) % m
          cycXMinusOne m ⟨j, hj⟩ * cycNorm m ⟨k, Nat.mod_lt _ (by omega)⟩
        else 0) n = if n = 1 then -1 else 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [cycSum, ih (by omega), dif_pos (by omega)]
        simp only [cycXMinusOne, cycNorm, mul_one]
        split_ifs <;> first | omega | simp_all
    have := key m le_rfl
    rw [if_neg (by omega)] at this
    exact this
  refine ⟨a1, a2, a3, ?_⟩
  intro D zeroD mulD hD φ h0 hmul hinj
  have h := hmul (cycXMinusOne m) (cycNorm m)
  rw [a3, h0] at h
  rcases hD _ _ h.symm with h | h
  · exact a1 (hinj _ _ (h.trans h0.symm))
  · exact a2 (hinj _ _ (h.trans h0.symm))

end OMA.P352043

theorem OMA.solution : type_of% @OMA.S_mo_352043.main := by
  exact ⟨OMA.P352043.part1, OMA.P352043.part2, OMA.P352043.part3, OMA.P352043.part4⟩
