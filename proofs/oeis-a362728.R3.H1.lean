import OMAReductions.R_oeis_a362728_R3

/- TaylorCore -/
section


open PowerSeries Finset

namespace A362728Taylor

lemma coeff_mul_bound {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ} {s : ℚ}
    (hs : 0 ≤ s) (ha : ∀ k, padicNorm p (coeff k A) ≤ 1)
    (hb : ∀ k, padicNorm p (coeff k B) ≤ s) (k : ℕ) :
    padicNorm p (coeff k (A * B)) ≤ s := by
  rw [coeff_mul]
  apply padicNorm.sum_le' _ (by exact hs)
  intro i _
  rw [padicNorm.mul]
  simpa using mul_le_mul (ha i.1) (hb i.2) (padicNorm.nonneg _) (by norm_num : (0:ℚ) ≤ 1)

lemma coeff_pow_bound {p : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (ha : ∀ k, padicNorm p (coeff k A) ≤ 1) (j k : ℕ) :
    padicNorm p (coeff k (A ^ j)) ≤ 1 := by
  induction j generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]
  | succ j ih => rw [pow_succ]; exact coeff_mul_bound (by norm_num) ih ha k

lemma scalar_tail_bound {p n r j : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hn : 0 < n) (hr : 0 < r) (hj : 3 ≤ j) :
    padicNorm p (((n*p^r : ℕ) : ℚ)^j / j.factorial) ≤ (p : ℚ)^(-(3*r : ℕ) : ℤ) := by
  have hf := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show j ≠ 0 by omega)
  have hsmall : padicValNat p j.factorial ≤ j-3 := by
    have hmul := Nat.mul_le_mul_right (padicValNat p j.factorial) (show 6 ≤ p-1 by omega)
    omega
  have hexp : 3*r + padicValNat p j.factorial ≤ j*r := by
    have h := Nat.mul_le_mul_left (j-3) (show 1 ≤ r by omega)
    have hdecomp : j=3+(j-3) := by omega
    calc
      _ ≤ 3*r+(j-3)*r := by omega
      _ = j*r := by rw [← Nat.add_mul, ← hdecomp]
  have hpn : 0 < p := hp.out.pos
  have hfactor : (j.factorial : ℚ) ≠ 0 := by positivity
  have hN : ((n*p^r : ℕ) : ℚ) ≠ 0 := by positivity
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero (pow_ne_zero _ hN) hfactor),
    zpow_le_zpow_iff_right₀ (show (1:ℚ) < p by exact_mod_cast hp.out.one_lt),
    neg_le_neg_iff, padicValRat.div (pow_ne_zero _ hN) hfactor, padicValRat.pow, padicValRat.of_nat,
    padicValRat.of_nat, padicValNat.mul hn.ne' (pow_ne_zero _ hpn.ne'),
    padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]
  have hbig : 3*r+padicValNat p j.factorial ≤ j*(padicValNat p n+r) :=
    hexp.trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast (show (3*r : ℤ) ≤ (j : ℤ)*(padicValNat p n+r) - padicValNat p j.factorial by
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hbig))

lemma subst_bound {p : ℕ} [Fact p.Prime] {A F : PowerSeries ℚ} (hf : HasSubst F) {s : ℚ}
    (hs : 0 ≤ s) (hA : ∀ k, padicNorm p (coeff k A) ≤ s)
    (hF : ∀ k, padicNorm p (coeff k F) ≤ 1) (k : ℕ) :
    padicNorm p (coeff k (A.subst F)) ≤ s := by
  classical
  rw [coeff_subst' hf, finsum_def]
  split_ifs
  · apply padicNorm.sum_le' _ hs
    intro j _
    rw [smul_eq_mul, padicNorm.mul]
    simpa using mul_le_mul (hA j) (coeff_pow_bound hF j k) (padicNorm.nonneg _) hs
  · simpa using hs

lemma tail_series_bound {p n r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hn : 0 < n)
    (hr : 0 < r) (j : ℕ) :
    let N : ℚ := (n*p^r : ℕ)
    padicNorm p (coeff j (rescale N (exp ℚ) -
      (1 + C N * X + C (N^2/2) * X^2))) ≤ (p : ℚ)^(-(3*r : ℕ) : ℤ) := by
  dsimp only
  rw [map_sub, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_exp]
  simp only [Algebra.algebraMap_self_apply, coeff_one, coeff_X, coeff_X_pow]
  rcases j with _ | j
  · simp [padicNorm.zero]; positivity
  rcases j with _ | j
  · simp [padicNorm.zero]; positivity
  rcases j with _ | j
  · norm_num [Nat.factorial, padicNorm.zero]; first | positivity | (ring_nf; simp; positivity)
  · have h3 : 3 ≤ j+1+1+1 := by omega
    simpa [show j+1+1+1 ≠ 2 by omega, show 2 ≠ j+1+1+1 by omega, div_eq_mul_inv] using
      scalar_tail_bound (p:=p) hp7 hn hr h3

end A362728Taylor

end

/- Factor -/
section


open PowerSeries
namespace A362728Taylor

lemma euler_coeff (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ G) = coeff k G * k := by
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma expand_euler (G : PowerSeries ℚ) (p : ℕ) (hp : p ≠ 0) :
    X * derivative ℚ (expand p hp G) = C (p : ℚ) * expand p hp (X * derivative ℚ G) := by
  ext k
  rw [euler_coeff, coeff_C_mul]
  by_cases h : p ∣ k
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, euler_coeff, Nat.cast_mul]; ring
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h]; ring

lemma euler_pow {A V : PowerSeries ℚ} (h : X * derivative ℚ A = A * V) (j : ℕ) :
    X * derivative ℚ (A^j) = C (j:ℚ) * (A^j * V) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow]
    simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one, map_natCast, pow_succ]
    linear_combination (j+1 : PowerSeries ℚ) * A^j * h

lemma euler_unique {A B V : PowerSeries ℚ} (hA : X * derivative ℚ A = A * V)
    (hB : X * derivative ℚ B = B * V) (a0 : constantCoeff A=1) (b0 : constantCoeff B=1) : A=B := by
  obtain ⟨u,rfl⟩ := (isUnit_iff_constantCoeff.mpr (b0 ▸ isUnit_one) : IsUnit B)
  have hcross : derivative ℚ A * (u : PowerSeries ℚ) = A * derivative ℚ (u : PowerSeries ℚ) := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    linear_combination (u : PowerSeries ℚ)*hA - A*hB
  have hprod : A * (↑u⁻¹ : PowerSeries ℚ) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_inv, derivative_one]
      simp only [smul_eq_mul]
      have eq := congrArg (fun v : PowerSeries ℚ => v * (↑u⁻¹ : PowerSeries ℚ)^2) hcross
      simp only [pow_two, ← mul_assoc, Units.mul_inv_cancel_right] at eq
      linear_combination eq
    · simp [a0, b0]
  simpa [mul_assoc] using congrArg (fun v : PowerSeries ℚ => v * (u : PowerSeries ℚ)) hprod

lemma factor_powers {p : ℕ} (hp : p ≠ 0) (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p hp V) (f0 : constantCoeff F=0) (m : ℕ) :
    E^(p*m) = expand p hp (E^m) * (rescale ((p*m:ℕ):ℚ) (exp ℚ)).subst F := by
  have hf : HasSubst F := HasSubst.of_constantCoeff_zero f0
  let W : PowerSeries ℚ := (exp ℚ).subst F
  have w0 : constantCoeff W = 1 := by
    rw [show W = (exp ℚ).subst F by rfl, ← coeff_zero_eq_constantCoeff, coeff_subst' hf,
      finsum_eq_single _ 0]
    · simp
    · intro j hj; rw [coeff_zero_eq_constantCoeff, map_pow, f0, zero_pow hj, smul_zero]
  have hw : X*derivative ℚ W = W*(V-expand p hp V) := by
    change X*derivative ℚ ((exp ℚ).subst F) = _
    rw [derivative_subst hf, derivative_exp, ← hF]
    ring
  have hd : X*derivative ℚ (expand p hp E)= (expand p hp E)*(C (p:ℚ)*expand p hp V) := by
    rw [expand_euler, hE, map_mul]; ring
  have hw' := euler_pow hw p
  have hbase : E^p = expand p hp E * W^p := by
    apply euler_unique (V:=C (p:ℚ)*V)
    · rw [euler_pow hE]; ring
    · rw [Derivation.leibniz]; simp only [smul_eq_mul]
      linear_combination (W^p)*hd + (expand p hp E)*hw'
    · simp [e0]
    · simp [e0, w0]
  rw [pow_mul, hbase, mul_pow, ← map_pow, ← pow_mul, ← exp_pow_eq_rescale_exp,
    subst_pow hf]

end A362728Taylor

end

/- FinishCore -/
section


open PowerSeries
namespace A362728Taylor

lemma integrated_defect (p : ℕ) (hp : p ≠ 0) (V : PowerSeries ℚ) (v0 : constantCoeff V=0) :
    let F := PowerSeries.mk (fun k => coeff k (V - expand p hp V) / (k:ℚ))
    constantCoeff F=0 ∧ X*derivative ℚ F=V-expand p hp V := by
  dsimp only
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; norm_num
  · ext k
    rw [euler_coeff, coeff_mk]
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, v0]
    | succ j => field_simp

lemma estimate_delta {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    (hsmall :
      let N := n*p^r
      let U := expand p pp.out.ne_zero (E^(n*p^(r-1)))
      padicNorm p (coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ)) :
    padicNorm p (coeff (n*p^r) (E^(n*p^r))-coeff (n*p^(r-1)) (E^(n*p^(r-1)))) ≤
      (p:ℚ)^(-(3*r:ℕ):ℤ) := by
  let N := n*p^r
  let m := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^m)
  let T : PowerSeries ℚ := 1 + C (N:ℚ)*X + C ((N:ℚ)^2/2)*X^2
  let D := (rescale (N:ℚ) (exp ℚ)-T).subst F
  have hnpm : N=p*m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,m]; rw [pow_succ]; ring
  have hsubst : HasSubst F := HasSubst.of_constantCoeff_zero f0
  have hT : T.subst F=1+C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2 := by
    dsimp only [T]
    rw [subst_add hsubst, subst_add hsubst, subst_mul hsubst, subst_mul hsubst, subst_pow hsubst,
      subst_X hsubst]
    simp [← coe_substAlgHom hsubst]
    exact Or.inl rfl
  have hsplit : E^N - U =
      U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2) + U*D := by
    have h := factor_powers pp.out.ne_zero E V F hE e0 hF f0 m
    rw [← hnpm] at h
    change E^N = U*_ at h
    rw [h]
    dsimp only [D]
    rw [subst_sub hsubst, hT]
    ring
  have hconst : coeff N U = coeff m (E^m) := by
    dsimp only [U]; rw [hnpm, coeff_expand_mul]
  change padicNorm p (coeff N (E^N) - coeff m (E^m)) ≤ _
  rw [← hconst, ← map_sub, hsplit, map_add]
  refine padicNorm.nonarchimedean.trans (max_le hsmall ?_)
  have hp0 : (0:ℚ) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by positivity
  apply coeff_mul_bound hp0 _ _ N
  · intro k
    dsimp only [U]; rw [coeff_expand]
    split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  · exact subst_bound hsubst hp0 (tail_series_bound hp7 hn hr) fint

end A362728Taylor

end

/- renewed.QuadraticError -/
section


open PowerSeries

namespace A362728Taylor

/-- The error after the quadratic truncation has cubic precision. -/
lemma quadratic_remainder {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    :
    let N := n*p^r
    let m := n*p^(r-1)
    let U := expand p pp.out.ne_zero (E^m)
    padicNorm p ((coeff N (E^N) - coeff m (E^m)) -
      coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by
  let N := n*p^r
  let m := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^m)
  let T : PowerSeries ℚ := 1 + C (N:ℚ)*X + C ((N:ℚ)^2/2)*X^2
  let D := (rescale (N:ℚ) (exp ℚ)-T).subst F
  have hnpm : N=p*m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,m]; rw [pow_succ]; ring
  have hsubst : HasSubst F := HasSubst.of_constantCoeff_zero f0
  have hT : T.subst F=1+C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2 := by
    dsimp only [T]
    rw [subst_add hsubst, subst_add hsubst, subst_mul hsubst, subst_mul hsubst, subst_pow hsubst,
      subst_X hsubst]
    simp [← coe_substAlgHom hsubst]
    exact Or.inl rfl
  have hsplit : E^N - U =
      U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2) + U*D := by
    have h := factor_powers pp.out.ne_zero E V F hE e0 hF f0 m
    rw [← hnpm] at h
    change E^N = U*_ at h
    rw [h]
    dsimp only [D]
    rw [subst_sub hsubst, hT]
    ring
  have hconst : coeff N U = coeff m (E^m) := by
    dsimp only [U]; rw [hnpm, coeff_expand_mul]
  change padicNorm p ((coeff N (E^N) - coeff m (E^m)) -
    coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ _
  rw [← hconst, ← map_sub, hsplit, map_add, add_sub_cancel_left]
  have hp0 : (0:ℚ) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by positivity
  apply coeff_mul_bound hp0 _ _ N
  · intro k
    dsimp only [U]; rw [coeff_expand]
    split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  · exact subst_bound hsubst hp0 (tail_series_bound hp7 hn hr) fint

end A362728Taylor

end

/- base.QuadraticTransfer -/
section


/-! The product-pairing estimates are from the merged A362724 proof by Daniel Whorlow (@draonbioetl), commit 5bb2ccd096. -/
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction
namespace A362728Quad
namespace FilePrivate_base_QuadraticTransfer
end FilePrivate_base_QuadraticTransfer
open FilePrivate_base_QuadraticTransfer
private def FilePrivate_base_QuadraticTransfer.PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma FilePrivate_base_QuadraticTransfer.PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma FilePrivate_base_QuadraticTransfer.PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma FilePrivate_base_QuadraticTransfer.PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma FilePrivate_base_QuadraticTransfer.PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma FilePrivate_base_QuadraticTransfer.PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma FilePrivate_base_QuadraticTransfer.PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma FilePrivate_base_QuadraticTransfer.PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma FilePrivate_base_QuadraticTransfer.PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma FilePrivate_base_QuadraticTransfer.PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma FilePrivate_base_QuadraticTransfer.PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma FilePrivate_base_QuadraticTransfer.prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
      have hrew : (∏ i ∈ s, (1 + f i)) - 1 =
          ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + ∑ i ∈ s, f i := by ring
      rw [hrew]
      exact (hih.mono (by omega)).add hp (PDiv.sum hp s f hfs)
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma FilePrivate_base_QuadraticTransfer.factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ← ih]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma FilePrivate_base_QuadraticTransfer.ring_choose_succ_mul (r : ℤ) (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * Ring.choose (r + 1) (n + 1) = (r + 1) * Ring.choose r n := by
  have hf0 : (n.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hf0
  have h1 := factorial_mul_ring_choose (r + 1) (n + 1)
  have h2 := factorial_mul_ring_choose r n
  rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℤ) (n.factorial : ℤ), mul_assoc] at h1
  have hprod : (∏ i ∈ Finset.range (n + 1), (r + 1 - (i : ℤ))) =
      (r + 1) * ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, mul_comm (r + 1)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  calc (n.factorial : ℤ) * (((n + 1 : ℕ) : ℤ) * Ring.choose (r + 1) (n + 1))
      = ∏ i ∈ Finset.range (n + 1), (r + 1 - (i : ℤ)) := h1
    _ = (r + 1) * ∏ i ∈ Finset.range n, (r - (i : ℤ)) := hprod
    _ = (r + 1) * ((n.factorial : ℤ) * Ring.choose r n) := by rw [← h2]
    _ = (n.factorial : ℤ) * ((r + 1) * Ring.choose r n) := by ring

private lemma FilePrivate_base_QuadraticTransfer.ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine Finset.prod_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨l - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring

private lemma FilePrivate_base_QuadraticTransfer.prod_range_mul_split {R : Type*} [CommSemiring R] (p l : ℕ) (hp : 1 ≤ p) (f : ℕ → R) :
    (∏ t ∈ Finset.range (p * l), f t) =
      (∏ u ∈ Finset.range l, f (u * p)) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), f (u * p + j)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show p * (l + 1) = p * l + p by ring, Finset.prod_range_add, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hblock : (∏ t ∈ Finset.range p, f (p * l + t)) =
        f (l * p) * ∏ j ∈ Finset.Icc 1 (p - 1), f (l * p + j) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hp1]
      rw [Finset.prod_range_succ']
      simp only [add_zero]
      rw [mul_comm, mul_comm p l]
      congr 1
      refine Finset.prod_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _; rfl
    rw [hblock]; ring

private lemma FilePrivate_base_QuadraticTransfer.ring_choose_mul_p_eq_prod {p : ℕ} (hp : p.Prime) (X : ℤ) (l : ℕ) :
    ((Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) *
      ∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  have h1 := congrArg (Int.cast (R := ℚ)) (ring_choose_add_sub_one_eq_prod ((p : ℤ) * X) (p * l))
  have h2 := congrArg (Int.cast (R := ℚ)) (ring_choose_add_sub_one_eq_prod X l)
  have hpl_fac : ((p * l).factorial : ℚ) =
      (p : ℚ) ^ l * (l.factorial : ℚ) *
      ∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ) := by
    have hrec : ∀ k : ℕ, k.factorial = ∏ t ∈ Finset.range k, (t + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
    have hnat2 : ∀ m : ℕ, (p * m).factorial =
        (∏ u ∈ Finset.range m, ((u + 1) * p)) *
        (∏ u ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) := by
      have hshift : ∀ u : ℕ, (∏ t ∈ Finset.range p, (u * p + t + 1)) =
          ((u + 1) * p) * ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j) := by
        intro u
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
        conv_lhs => arg 1; rw [hp1]
        rw [Finset.prod_range_succ]
        rw [show u * p + (p - 1) + 1 = (u + 1) * p by
          rw [add_assoc, ← hp1]; ring]
        rw [mul_comm]
        congr 1
        refine Finset.prod_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t _; omega
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [hrec (p * (m + 1)), show p * (m + 1) = p * m + p by ring, Finset.prod_range_add,
          ← hrec (p * m), ihm]
        have hstep : (∏ t ∈ Finset.range p, (p * m + t + 1)) =
            ((m + 1) * p) * ∏ j ∈ Finset.Icc 1 (p - 1), (m * p + j) := by
          simpa [mul_comm p m] using hshift m
        rw [hstep, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
    rw [hnat2 l]
    push_cast
    have hfac_l : (∏ u ∈ Finset.range l, (((u : ℚ) + 1) * (p : ℚ))) = (p : ℚ) ^ l * (l.factorial : ℚ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_comm]
      congr 1
      clear h1 h2 hrec hnat2
      induction l with
      | zero => simp
      | succ l ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    rw [hfac_l]
  have hnum : (∏ t ∈ Finset.range (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ))) =
      (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) := by
    rw [prod_range_mul_split p l hp.one_le (fun t => (p : ℚ) * (X : ℚ) + (t : ℚ))]
    have h0 : (∏ u ∈ Finset.range l, ((p : ℚ) * (X : ℚ) + ((u * p : ℕ) : ℚ))) =
        (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) := by
      rw [show (p : ℚ) ^ l = ∏ _u ∈ Finset.range l, (p : ℚ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => by push_cast; ring
    rw [h0]
  have h1' : ((p * l).factorial : ℚ) * ((Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ∏ t ∈ Finset.range (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_add] using h1
  have h2' : (l.factorial : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ∏ t ∈ Finset.range l, ((X : ℚ) + (t : ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_add] using h2
  have hpl0 : ((p * l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp0 : (p : ℚ) ^ l ≠ 0 := pow_ne_zero l (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hden0 : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact Nat.cast_ne_zero.mpr (by omega)
  have hrat : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) =
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
      (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have h0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h0]; ring
  apply mul_left_cancel₀ hpl0
  rw [h1', hnum, hrat, hpl_fac]
  calc (p : ℚ) ^ l * (∏ u ∈ Finset.range l, ((X : ℚ) + (u : ℚ))) *
        ((∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))))
      = (p : ℚ) ^ l * ((l.factorial : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ)) *
        ((∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)))) := by
          rw [← h2']
    _ = _ := by ring

private lemma FilePrivate_base_QuadraticTransfer.sum_inv_block_pdiv {p : ℕ} (hp : p.Prime) (l : ℕ) :
    PDiv p (if p = 2 then 0 else 1)
      ((1 / (l : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  by_cases hl : l = 0
  · subst hl; simp; exact PDiv.zero p _
  have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have hcop : ∀ u : ℕ, ∀ j ∈ Finset.Icc 1 (p - 1), Nat.Coprime (u * p + j) p := by
    intro u j hj
    rw [Finset.mem_Icc] at hj
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hdj : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p u)).mp hd
    have := Nat.le_of_dvd (by omega) hdj
    omega
  set S : ℚ := ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)
  have hsym : S = ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
      (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) := by
    simp only [S]
    refine Finset.sum_bij (fun u _ => l - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range] at hu ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro u hu; rw [Finset.mem_range] at hu; exact ⟨l - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u hu
      rw [Finset.mem_range] at hu
      refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [show l - 1 - (l - 1 - u) = u by omega, show p - (p - j) = j by omega]
  have h2S : 2 * S = (l : ℚ) * (p : ℚ) *
      ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    calc 2 * S = S + S := by ring
      _ = (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) +
          (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by conv_rhs => rw [← hsym]
      _ = ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            ((1 : ℚ) / ((u * p + j : ℕ) : ℚ) +
             (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by
            simp only [← Finset.sum_add_distrib]
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hu; rw [Finset.mem_Icc] at hj
            have hadd : (u * p + j) + ((l - 1 - u) * p + (p - j)) = l * p := by
              have h1 : (l - 1 - u) * p + u * p + p = l * p := by
                rw [← add_mul, show l - 1 - u + u = l - 1 by omega, ← add_one_mul,
                  Nat.sub_add_cancel (by omega)]
              omega
            have hadd_q : ((u * p + j : ℕ) : ℚ) + (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) = (l : ℚ) * (p : ℚ) := by
              exact_mod_cast hadd
            have ha0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hb0 : (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_mul]
            field_simp [ha0, hb0]
            linarith
  have hsum_pdiv : PDiv p 0 (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
      (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ)) := by
    refine PDiv.sum hp _ _ fun u hu => PDiv.sum hp _ _ fun j hj => ?_
    rw [Finset.mem_range] at hu; rw [Finset.mem_Icc] at hj
    have hc1 := hcop u j (Finset.mem_Icc.mpr hj)
    have hc2 := hcop (l - 1 - u) (p - j) (Finset.mem_Icc.mpr (by omega))
    simpa using (PDiv.natCast p 1).div_nat_coprime (hc1.mul_left hc2)
  have hrew : (1 / (l : ℚ)) * S =
      ((p : ℚ) / 2) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    field_simp [hl0]
    linarith
  rw [hrew]
  split_ifs with hp2
  · subst hp2
    rw [show ((2 : ℕ) : ℚ) / 2 = 1 by norm_num, one_mul]
    exact hsum_pdiv
  · have h2cop : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))).symm
    have hp1' : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
    have hp1 : PDiv p 1 ((p : ℚ) / 2) := by
      simpa using hp1'.div_nat_coprime h2cop
    simpa using hp1.mul hsum_pdiv

theorem ring_choose_mul_p_sub_dvd {p v : ℕ} (hp : p.Prime)
    {X : ℤ} (hX : ((p : ℤ) ^ v) ∣ X) (l : ℕ) :
    ((p : ℤ) ^ ((if p = 2 then 1 else 2) + 2 * v)) ∣
      (Ring.choose ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) -
       Ring.choose (X + (l : ℤ) - 1) l) := by
  by_cases hl : l = 0
  · subst hl; simp
  have hl1 : 1 ≤ l := by omega
  apply PDiv.int_dvd_of_pdiv hp
  rw [Int.cast_sub]
  rw [ring_choose_mul_p_eq_prod hp X l]
  set I : Finset (ℕ × ℕ) := Finset.range l ×ˢ Finset.Icc 1 (p - 1)
  set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
  have hprod_eq : (∏ u ∈ Finset.range l, ∏ j ∈ Finset.Icc 1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
    rw [Finset.prod_product]
  have hsum_eq : (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
        (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
    rw [Finset.sum_product]
  have hf_pdiv : ∀ q ∈ I, PDiv p (v + 1) (f q) := by
    intro q hq
    simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
    have hcop : Nat.Coprime (q.1 * p + q.2) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hdj : p ∣ q.2 := (Nat.dvd_add_right (dvd_mul_left p q.1)).mp hd
      have := Nat.le_of_dvd (by omega) hdj
      omega
    have hpX : PDiv p (v + 1) ((p : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [add_comm] using hp1.mul hXv
    exact hpX.div_nat_coprime hcop
  have hquad : PDiv p (2 * (v + 1)) ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) :=
    prod_one_add_sub_linear hp I f hf_pdiv
  have hB : ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      (X : ℚ) / (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by
    have hmul_z : (l : ℤ) * Ring.choose (X + (l : ℤ) - 1) l =
        X * Ring.choose (X + (l : ℤ) - 1) (l - 1) := by
      have hf0 : ((l - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod X l
      have hb := ring_choose_add_sub_one_eq_prod (X + 1) (l - 1)
      rw [show (X + 1) + ((l - 1 : ℕ) : ℤ) - 1 = X + (l : ℤ) - 1 by
        rw [Nat.cast_sub hl1, Nat.cast_one]; ring] at hb
      have hfac : (l.factorial : ℤ) = ((l - 1).factorial : ℤ) * (l : ℤ) := by
        have : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hl1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hl1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range l, (X + (t : ℤ))) =
          X * ∏ t ∈ Finset.range (l - 1), ((X + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm X]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((l - 1).factorial : ℤ) * ((l : ℤ) * Ring.choose (X + (l : ℤ) - 1) l)
          = (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := ha
        _ = X * ∏ t ∈ Finset.range (l - 1), ((X + 1) + (t : ℤ)) := hprod
        _ = X * (((l - 1).factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) (l - 1)) := by rw [← hb]
        _ = ((l - 1).factorial : ℤ) * (X * Ring.choose (X + (l : ℤ) - 1) (l - 1)) := by ring
    have hmul_q : (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
        (X : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    field_simp [hl0]
    linarith
  have hsplit : ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∏ q ∈ I, (1 + f q)) -
        ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
      ((Ring.choose (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∑ q ∈ I, f q) := by ring
  rw [hprod_eq, hsplit]
  refine PDiv.add hp ?_ ?_
  · have hq := (PDiv.intCast p (Ring.choose (X + (l : ℤ) - 1) l)).mul hquad
    rw [zero_add] at hq
    exact hq.mono (by split_ifs <;> omega)
  · rw [← hsum_eq, hB]
    have hrew : (X : ℚ) / (l : ℚ) * ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) *
          (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
        ((Ring.choose (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) * ((p : ℚ) * (X : ℚ) * (X : ℚ)) *
          ((1 / (l : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
      have hfactor : (∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
          ((p : ℚ) * (X : ℚ)) * ∑ u ∈ Finset.range l, ∑ j ∈ Finset.Icc 1 (p - 1),
            (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]; ring
    rw [hrew]
    have hpXX : PDiv p (1 + 2 * v) ((p : ℚ) * (X : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [two_mul, add_assoc] using (hp1.mul hXv).mul hXv
    have hlin := ((PDiv.intCast p (Ring.choose (X + (l : ℤ) - 1) (l - 1))).mul hpXX).mul
      (sum_inv_block_pdiv hp l)
    exact hlin.mono (by split_ifs <;> omega)

-- ============================================================
-- Step 2: Franel number supercongruences `p ^ (2 * s) ∣ franel (m * p ^ s) - franel (m * p ^ (s - 1))`
-- ============================================================


theorem choose_dvd_of_not_dvd {p s m j : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ j) : p ^ s ∣ (m * p ^ s).choose j := by
  by_cases hj : j = 0
  · subst hj; exact absurd (dvd_zero p) hnd
  by_cases hle : j ≤ m * p ^ s
  · have hmul : m * p ^ s * (m * p ^ s - 1).choose (j - 1) = (m * p ^ s).choose j * j := by
      have h := Nat.add_one_mul_choose_eq (m * p ^ s - 1) (j - 1)
      have hmpos : 1 ≤ m * p ^ s := by omega
      rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      exact h
    have hdvd : p ^ s ∣ j * (m * p ^ s).choose j := by
      rw [mul_comm, ← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hcop : Nat.Coprime (p ^ s) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left s
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _




end A362728Quad

end

/- base.QuadraticAlt -/
section


/-! The telescoping identity below comes from the accepted A108628 proof at commit 5bb2ccd096. -/
namespace A362728Quad
def alternate (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2),
    (Nat.choose (n + 1) k) ^ 2 * (if k = 0 then 0 else Nat.choose (n + k) (k - 1))

theorem a108628_key (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) ^ 2 * Nat.choose (n + k + 1) k
      + Nat.choose n (k + 1) ^ 2 * Nat.choose (n + k + 2) (k + 1)
    = Nat.choose n (k + 1) * Nat.choose (n + 1) (k + 1) * Nat.choose (n + k + 2) (k + 1)
      + Nat.choose n k ^ 2 * Nat.choose (n + k + 1) k := by
  have hA : Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k :=
    by have := Nat.add_one_mul_choose_eq n k; linarith
  have hB : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := Nat.choose_succ_right_eq n k
  have hC : Nat.choose (n + k + 2) (k + 1) * (k + 1) = (n + k + 2) * Nat.choose (n + k + 1) k :=
    by have := Nat.add_one_mul_choose_eq (n + k + 1) k; linarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  set A := Nat.choose (n + 1) (k + 1)
  set B := Nat.choose n (k + 1)
  set C := Nat.choose (n + k + 2) (k + 1)
  set Xc := Nat.choose n k
  set Y := Nat.choose (n + k + 1) k
  calc (A ^ 2 * Y + B ^ 2 * C) * (k + 1) ^ 3
      = (A * (k + 1)) ^ 2 * Y * (k + 1) + (B * (k + 1)) ^ 2 * (C * (k + 1)) := by ring
    _ = ((n + 1) * Xc) ^ 2 * Y * (k + 1) + (Xc * (n - k)) ^ 2 * ((n + k + 2) * Y) := by
        rw [hA, hB, hC]
    _ = (Xc * (n - k)) * ((n + 1) * Xc) * ((n + k + 2) * Y) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rcases Nat.lt_or_ge n k with h | h
        · have : Xc = 0 := Nat.choose_eq_zero_of_lt h
          rw [this]; ring
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show k + m - k = m by omega]
          ring
    _ = (B * (k + 1)) * (A * (k + 1)) * (C * (k + 1)) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rw [hA, hB, hC]
    _ = (B * A * C + Xc ^ 2 * Y) * (k + 1) ^ 3 := by ring

theorem alternate_eq : ∀ n, alternate n = OMA.S_oeis_a362728.A108628 n := by
  intro n
  set u : ℕ → ℕ := fun j => Nat.choose n j ^ 2 * Nat.choose (n + j + 1) j with hu
  have tel : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, Nat.choose (n + 1) (j + 1) ^ 2 * Nat.choose (n + j + 1) j) + u N
        = (∑ j ∈ Finset.range N,
            Nat.choose n (j + 1) * Nat.choose (n + 1) (j + 1) * Nat.choose (n + j + 2) (j + 1)) + u 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := a108628_key n N
      simp only [hu] at ih ⊢
      rw [show n + (N + 1) + 1 = n + N + 2 by ring]
      linarith
  have h1 := tel (n + 1)
  have hu1 : u (n + 1) = 0 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  rw [hu1, hu0, add_zero] at h1
  unfold alternate OMA.S_oeis_a362728.A108628
  rw [Finset.sum_range_succ' _ (n + 1)]
  rw [Finset.sum_range_succ' (fun k => Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k) n]
  simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, if_true, mul_zero, add_zero, Nat.choose_zero_right]
  simp only [← add_assoc] at h1 ⊢
  rw [h1, Finset.sum_range_succ]
  simp
end A362728Quad

end

/- base.RawQuadratic -/
section


open Finset OMA.S_oeis_a362728

namespace A362728Quad
namespace FilePrivate_base_RawQuadratic
end FilePrivate_base_RawQuadratic
open FilePrivate_base_RawQuadratic

def weight (N j : ℕ) : ℤ :=
  if j = 0 then 0 else (N.choose j : ℤ)^2 * Ring.choose ((j:ℤ)+N-1) N

lemma c_sum {N : ℕ} (hN : 0 < N) :
    (A108628 (N-1) : ℤ) = ∑ j ∈ range (N+1), weight N j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [show n.succ-1=n by omega, ← alternate_eq, alternate, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hz : j = 0
  · simp [weight, hz]
  · have h1 : n+1 ≤ n+j := by omega
    have h2 : n+j-(n+1) = j-1 := by omega
    have he : (j:ℤ)+(n+1:ℕ)-1 = ((n+j:ℕ) : ℤ) := by push_cast; ring
    simp only [weight, if_neg hz, Nat.cast_mul, Nat.cast_pow, he, Ring.choose_natCast]
    rw [← h2, Nat.choose_symm h1]

private lemma FilePrivate_base_RawQuadratic.neg_choose_sq (a b : ℕ) :
    Ring.choose (-(a:ℤ)+b-1) b ^ 2 = (a.choose b : ℤ)^2 := by
  have h := Ring.choose_neg (-(a:ℤ)) b
  rw [neg_neg, Ring.choose_natCast] at h
  rcases Int.units_eq_one_or ((b:ℤ).negOnePow) with he | he <;> rw [he] at h <;>
    simp [h]

private lemma FilePrivate_base_RawQuadratic.square_step {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (m r j : ℕ) :
    (p:ℤ)^(2*(r+1)) ∣ ((p*(m*p^r)).choose (p*j) : ℤ)^2 - ((m*p^r).choose j : ℤ)^2 := by
  let M := m*p^r
  have hx : (p:ℤ)^r ∣ -(M:ℤ) := by
    apply dvd_neg.mpr
    exact_mod_cast (dvd_mul_left (p^r) m)
  have hd := ring_choose_mul_p_sub_dvd hp hx j
  rw [if_neg hodd] at hd
  have hd2 := hd.trans (sub_dvd_pow_sub_pow _ _ 2)
  rw [show (p:ℤ) * -(M:ℤ) + (p*j:ℕ) - 1 = -((p*M:ℕ):ℤ)+(p*j:ℕ)-1 by push_cast; ring,
    neg_choose_sq, neg_choose_sq] at hd2
  simpa only [M, show 2 + 2*r = 2*(r+1) by omega] using hd2

lemma choose_dvd_height {p M i r : ℕ} (hp : p.Prime) (hM : p^r ∣ M)
    (hi : 0 < i) (hiM : i ≤ M) : p^(r - padicValNat p i) ∣ M.choose i := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 := (Nat.choose_pos hiM).ne'
  have hv : p^r ∣ M.choose i * i := by
    have h := Nat.add_one_mul_choose_eq (M-1) (i-1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    rw [← h]
    exact dvd_mul_of_dvd_left hM _
  have h := (padicValNat_dvd_iff_le (mul_ne_zero h0 hi.ne')).mp hv
  rw [padicValNat.mul h0 hi.ne'] at h
  exact (padicValNat_dvd_iff_le h0).mpr (by omega)

private lemma FilePrivate_base_RawQuadratic.weight_step {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (m r i : ℕ) :
    (p:ℤ)^(2*(r+1)) ∣ weight (p*(m*p^r)) (p*i) - weight (m*p^r) i := by
  by_cases hi : i = 0
  · simp [weight, hi]
  let M := m * p^r
  by_cases hle : i ≤ M
  · have hsq := square_step hp hodd m r i
    let e := padicValNat p i
    have he : (p:ℤ)^e ∣ (i:ℤ) := by exact_mod_cast (pow_padicValNat_dvd : p^e ∣ i)
    have hshift := ring_choose_mul_p_sub_dvd hp he M
    rw [if_neg hodd] at hshift
    have hc : (p:ℤ)^(r-e) ∣ (M.choose i:ℤ) := by
      exact_mod_cast choose_dvd_height hp (dvd_mul_left (p^r) m) (Nat.pos_of_ne_zero hi) hle
    have hcs := mul_dvd_mul hc hc
    rw [← pow_add, ← sq] at hcs
    have hprod := mul_dvd_mul hcs hshift
    rw [← pow_add] at hprod
    change (p:ℤ)^(2*(r+1)) ∣ weight (p*M) (p*i) - weight M i
    simp only [weight, if_neg hi, if_neg (mul_ne_zero hp.ne_zero hi)]
    have hval : 2*(r+1) ≤ (r-e+(r-e))+(2+2*e) := by omega
    have hprod' := (pow_dvd_pow (p:ℤ) hval).trans hprod
    have hsplit (A B C D : ℤ) : A*C-B*D = (A-B)*C + B*(C-D) := by ring
    rw [hsplit]
    apply dvd_add (dvd_mul_of_dvd_left hsq _)
    simpa only [Nat.cast_mul] using hprod'
  · have hbig : M < i := by omega
    have hbig' := Nat.mul_lt_mul_of_pos_left hbig hp.pos
    change _ ∣ weight (p*M) (p*i) - weight M i
    simp [weight, hi, hp.ne_zero, Nat.choose_eq_zero_of_lt hbig, Nat.choose_eq_zero_of_lt hbig']

theorem raw_quadratic {p m : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hm : 0 < m) (r : ℕ) :
    (p : ℤ)^(2*(r+1)) ∣
      (A108628 (m*p^(r+1)-1) : ℤ) - (A108628 (m*p^r-1) : ℤ) := by
  let M := m*p^r
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m*p^(r+1) = p*M := by dsimp [M]; rw [pow_succ]; ring
  rw [hN, c_sum (Nat.mul_pos hp.pos hM), c_sum hM]
  rw [← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j) (weight (p*M))]
  have hdiv : (∑ j ∈ (range (p*M+1)).filter (fun j => p ∣ j), weight (p*M) j) =
      ∑ i ∈ range (M+1), weight (p*M) (p*i) := by
    apply sum_bij (fun j _ => j/p)
    · intro j hj
      obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
      simp only [mem_range, Nat.mul_div_cancel_left _ hp.pos] at hj ⊢
      exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (by omega) hp.pos)
    · intro a ha b hb hab
      have h1 := Nat.div_mul_cancel (mem_filter.mp ha).2
      have h2 := Nat.div_mul_cancel (mem_filter.mp hb).2
      rw [hab] at h1
      omega
    · intro i hi
      refine ⟨p*i, mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hp.pos⟩
      simp only [mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
    · intro j hj
      rw [Nat.mul_div_cancel' (mem_filter.mp hj).2]
  rw [hdiv, add_sub_right_comm, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro i hi
    exact weight_step hp hodd m r i
  · apply dvd_sum
    intro j hj
    have hnd := (mem_filter.mp hj).2
    have hj0 : j ≠ 0 := fun h => hnd (by simp [h])
    have hd : (p:ℤ)^(r+1) ∣ ((p*M).choose j : ℤ) := by
      rw [← hN]
      exact_mod_cast choose_dvd_of_not_dvd (s:=r+1) (m:=m) hp hnd
    have hs := mul_dvd_mul hd hd
    rw [← pow_add, ← sq] at hs
    simp only [weight, if_neg hj0]
    rw [show 2*(r+1) = r+1+(r+1) by omega]
    exact dvd_mul_of_dvd_left hs _

end A362728Quad

end

/- base.Kazandzidis -/
section


/-! The generalized Kazandzidis congruence below is from Daniel Whorlow (@draonbioetl), merged A362730 proof, commit 5bb2ccd096. -/
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction
namespace A362728Kaz
namespace FilePrivate_base_Kazandzidis
end FilePrivate_base_Kazandzidis
open FilePrivate_base_Kazandzidis
def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.p (p : ℕ) : PDiv p 1 (p : ℚ) := by
  simpa using PDiv.pow_p p 1

lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

lemma PDiv.natCast_pow_p (p k : ℕ) : PDiv p k (((p ^ k : ℕ) : ℚ)) := by
  simpa [Nat.cast_pow] using PDiv.pow_p p k

lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

lemma PDiv.mul_zero {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

lemma PDiv.zero_mul {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) : ∀ n : ℕ, PDiv p (n * k) (q ^ n)
  | 0 => by simpa using PDiv.intCast p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.intCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

lemma PDiv.inv_nat_coprime {p d : ℕ} (hd : Nat.Coprime d p) : PDiv p 0 ((d : ℚ)⁻¹) := by
  have h1 : PDiv p 0 ((1 : ℚ) / (d : ℚ)) := (PDiv.intCast p 1).div_nat_coprime hd
  simpa [one_div] using h1

lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

lemma PDiv.cancel_p_pow {p k m : ℕ} {q : ℚ} (hp : p.Prime)
    (h : PDiv p (k + m) ((p : ℚ) ^ m * q)) : PDiv p k q := by
  rcases h with ⟨a, b, hb, heq⟩
  have hp0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨a, b, hb, ?_⟩
  apply mul_left_cancel₀ hp0
  rw [heq, pow_add]
  ring

lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have h1 : PDiv p k ((f a - g a) * ∏ i ∈ s, f i) :=
      (hfg a (Finset.mem_insert_self a s)).mul_zero
        (PDiv.prod_zero s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : PDiv p k (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) :=
      (hg a (Finset.mem_insert_self a s)).zero_mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact h1.add hp h2

private lemma FilePrivate_base_Kazandzidis.prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma FilePrivate_base_Kazandzidis.prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := prod_one_add_sub_one hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma FilePrivate_base_Kazandzidis.prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_one_add_sub_linear hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) -
        ((f a + ∑ i ∈ s, f i) ^ 2 - (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) / 2 =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i -
          ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) / 2) +
        f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by ring
    rw [hrew]
    have hmul : PDiv p (3 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i)) := by
      have hm := hfa.mul hlin
      rwa [show k + 2 * k = 3 * k by omega] at hm
    exact hih.add hp hmul

private lemma FilePrivate_base_Kazandzidis.coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma FilePrivate_base_Kazandzidis.coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma FilePrivate_base_Kazandzidis.coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def FilePrivate_base_Kazandzidis.USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma FilePrivate_base_Kazandzidis.mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma FilePrivate_base_Kazandzidis.pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma FilePrivate_base_Kazandzidis.USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
    USet p 1 1 = Finset.Ico 1 p := by
  ext t
  simp only [USet, one_mul, pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hnd⟩
    refine ⟨?_, ht⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hnd (dvd_zero p)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma FilePrivate_base_Kazandzidis.sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet] at ht
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpe_dvd _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [mem_USet]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right hpe_dvd q
        exact hqs.2.2 ((Nat.dvd_add_right hmul).mp hd)
    · have hpe : 0 < p ^ e := by omega
      ext
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_div hpe, Nat.div_eq_of_lt hqs.2.1, add_zero]
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hqs.2.1]
  · intro t _
    dsimp
    rw [mul_comm (t / p ^ e) (p ^ e), Nat.div_add_mod]

private lemma FilePrivate_base_Kazandzidis.prod_USet_split_p {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    (∏ t ∈ USet p u 1, f t) =
      ∏ i ∈ Finset.range u, ∏ j ∈ Finset.Ico 1 p, f (p * i + j) := by
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun t _ => (t / p, t % p)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet, pow_one] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hp0 : 0 < p := hp.pos
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), ?_, Nat.mod_lt t hp0⟩
    by_contra h0
    have hmod0 : t % p = 0 := by omega
    exact ht.2 (Nat.dvd_of_mod_eq_zero hmod0)
  · intro a _ b _ hab
    have h1 : a / p = b / p := congrArg Prod.fst hab
    have h2 : a % p = b % p := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
  · intro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij
    refine ⟨p * i + j, ?_, ?_⟩
    · rw [mem_USet, pow_one]
      refine ⟨?_, ?_⟩
      · calc p * i + j < p * i + p := by omega
          _ = (i + 1) * p := by ring
          _ ≤ u * p := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hd' : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p i)).mp hd
        have := Nat.le_of_dvd (by omega) hd'
        omega
    · ext
      · dsimp
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hij.2.2, add_zero]
      · dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hij.2.2]
  · intro t _
    dsimp
    rw [Nat.div_add_mod]

private lemma FilePrivate_base_Kazandzidis.sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab
      rw [mem_USet] at ha hb
      omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht
      rw [mem_USet] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := mem_USet.mp ht
  have hcop_t : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
  have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
  have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d =
      (((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d) /
        (((t ^ d * (m * p ^ e - t) ^ d : ℕ) : ℚ)) := by
    rw [inv_pow, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    field_simp [ht0, hsub0]
  rw [hrew]
  have hdvd_nat : (m * p ^ e : ℤ) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d := by
    have hsum : ((m * p ^ e - t : ℕ) : ℤ) + (t : ℤ) = (m * p ^ e : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
    rw [← hsum]
    exact hd.add_dvd_pow_add_pow _ _
  have hpe_dvd_z : ((p : ℤ) ^ e) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d :=
    dvd_trans ⟨(m : ℤ), by ring⟩ hdvd_nat
  have hnum : PDiv p e ((((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d)) := by
    have := PDiv.intCast_pow_dvd hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma FilePrivate_base_Kazandzidis.sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
  have hcop_D : Nat.Coprime D p := by
    change Nat.Coprime (∏ s ∈ S, s ^ d) p
    exact Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left d
  have hD_pos : ∀ s ∈ S, s ^ d ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
  let A : ℕ := ∑ s ∈ S, D / s ^ d
  have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ d) = (A : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by exact_mod_cast h0
      rw [this] at hcop_D
      exact hp.ne_one (by simpa using hcop_D)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hmul : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
    have hmulq : ((D / s ^ d : ℕ) : ℚ) * (s : ℚ) ^ d = (D : ℚ) := by exact_mod_cast hmul
    rw [inv_pow, ← hmulq]
    field_simp [hs0]
  rw [hsum_eq]
  have hA_zmod : (A : ZMod (p ^ e)) = 0 := by
    have hbij : (A : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) *
          ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs =>
          ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab
          simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod : a % p ^ e = b % p ^ e := by
          have := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
          exact this
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro u _
        let s : ℕ := (u : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact u.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hu_val : (u : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_nat : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
        have hmul_z : ((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d =
            (D : ZMod (p ^ e)) := by
          rw [hu_val]
          have hcast : (((D / s ^ d) * s ^ d : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [hmul_nat]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ d : ℕ) : ZMod (p ^ e))
            = ((D / s ^ d : ℕ) : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) ^ d *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d) *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by ring
          _ = (D : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by
                rw [hmul_z]
    rw [hbij, hz, mul_zero]
  have hdvd : p ^ e ∣ A := (ZMod.natCast_eq_zero_iff A (p ^ e)).mp hA_zmod
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime hcop_D

private lemma FilePrivate_base_Kazandzidis.sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (coprime_three_of_ge_five hp hp5).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u3 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ e) :=
    ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 2) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by exact mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (u2 : ZMod (p ^ e)) ^ 2 = (4 : ZMod (p ^ e)) := by
    have : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by
      simp [u2]
    rw [this]; norm_num
  have h3S : (u3 : ZMod (p ^ e)) * S = 0 := by
    have hu3 : (u3 : ZMod (p ^ e)) = (3 : ZMod (p ^ e)) := by
      simp [u3]
    rw [hu3]
    rw [h4] at hshift
    have : (4 : ZMod (p ^ e)) * S - 1 * S = 0 := by rw [hshift, one_mul, sub_self]
    have h3 : ((4 : ZMod (p ^ e)) - 1) * S = 0 := by linear_combination this
    norm_num at h3
    exact h3
  have := congrArg (fun x => ((u3⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h3S
  simpa [← mul_assoc, ← Units.val_mul] using this


private def FilePrivate_base_Kazandzidis.E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def FilePrivate_base_Kazandzidis.S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma FilePrivate_base_Kazandzidis.sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [sum_USet_split_blocks p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := coprime_of_not_dvd hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hrew : (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((s : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (2 * e) * ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((s ^ 3 * (q * p ^ e + s) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hqs0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma FilePrivate_base_Kazandzidis.E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * (v + 1)) (2 * E1 p (m * p ^ v) +
      ((m : ℚ) ^ 2) * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
  let e := v + 1
  have he : 1 ≤ e := by omega
  have hUSet : USet p (m * p ^ v) 1 = USet p m e := by
    simp only [USet, e, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : E1 p (m * p ^ v) = ∑ t ∈ USet p m e, (t : ℚ)⁻¹ := by
    simp only [E1, hUSet]
  rw [hE1]
  have hpair : (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ∑ t ∈ USet p m e, ((m * p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet] at ha hb; omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((m * p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (m : ℚ) * (p : ℚ) ^ e := by
      have := Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
      exact_mod_cast this
    field_simp [ht0, hsub0]
    linarith
  have hterm_id : PDiv p (3 * e)
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) := by
    rw [h2E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((m * p ^ e - t : ℕ) : ℚ) = (m : ℚ) * (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ m * p ^ e)
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrew : (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ +
        (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (3 * e) * (m : ℚ) ^ 3 / (((t ^ 3 * (m * p ^ e - t) : ℕ) : ℚ)) := by
      push_cast
      field_simp [ht0, hsub0]
      rw [hsub_cast,
          show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact ((PDiv.pow_p p (3 * e)).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (sum_USet_inv_sq_blocks (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma FilePrivate_base_Kazandzidis.E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := E1_cong_general (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using h2E)


-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

private lemma FilePrivate_base_Kazandzidis.choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, ((n + i : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← ih]
    have hrec : (n + (u + 1)).choose (u + 1) * (u + 1) = (n + u).choose u * (n + u + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n + u) u
      have h2 : (n + u).choose u * (n + u + 1) = (n + u + 1) * (n + u).choose u := mul_comm _ _
      have h3 : (n + (u + 1)).choose (u + 1) * (u + 1) = (u + 1) * (n + u + 1).choose (u + 1) := by
        rw [mul_comm, Nat.add_assoc]
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * ((n + u + 1 : ℕ) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma FilePrivate_base_Kazandzidis.choose_sub_one_eq_prod (N u : ℕ) (hu : u < N) :
    (((N - 1).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, (((N : ℚ) - (i : ℚ)) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih (by omega)]
    have hrec : (N - 1).choose (u + 1) * (u + 1) = (N - 1).choose u * (N - (u + 1)) := by
      have h1 := Nat.choose_succ_right_eq (N - 1) u
      have hsub : N - 1 - u = N - (u + 1) := by omega
      rwa [hsub] at h1
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((N - 1).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((N - 1).choose u : ℕ) : ℚ) * ((N - (u + 1) : ℕ) : ℚ) := by
      exact_mod_cast hrec
    have hcast : ((N - (u + 1) : ℕ) : ℚ) = (N : ℚ) - ((u + 1 : ℕ) : ℚ) := by
      exact Nat.cast_sub (by omega)
    rw [hcast] at hrecQ
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma FilePrivate_base_Kazandzidis.Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 u, f i =
      (∏ t ∈ Finset.Icc 1 (u / p), f (p * t)) *
        (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i), f i) := by
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) f).symm
  rw [hpart]
  congr 1
  refine Finset.prod_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi.2 with ⟨k, rfl⟩
    have hk : 1 ≤ k := by nlinarith [hp.pos]
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdiv]
    exact ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    linarith [congrArg (p * ·) hab]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hle : p * t ≤ u := by
      have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2
      linarith
    refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.mul_div_cancel' hi.2]

private lemma FilePrivate_base_Kazandzidis.filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, pow_one]
  have hpb : b * p = p * b := mul_comm b p
  constructor
  · rintro ⟨⟨_, hle⟩, hnd⟩
    refine ⟨?_, hnd⟩
    have hne : t ≠ p * b := fun h => hnd (h ▸ dvd_mul_right p b)
    omega
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      exact hnd (this ▸ dvd_zero p)
    exact ⟨⟨ht1, by linarith⟩, hnd⟩

private lemma FilePrivate_base_Kazandzidis.choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, choose_add_eq_prod, choose_add_eq_prod]
  rw [Icc_split_dvd_prod p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, filter_Icc_p_mul_eq_USet p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma FilePrivate_base_Kazandzidis.card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, sum_USet_split_blocks p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [USet_one_eq_Ico hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma FilePrivate_base_Kazandzidis.prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have hpb_eq : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hle_tb : t ≤ p * b := by rw [pow_one] at htm; linarith
    have hcast1 : ((p * (a - b) : ℕ) : ℚ) = (p : ℚ) * ((a : ℚ) - (b : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba]
    have hcast2 : ((p * b - t : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub hle_tb, Nat.cast_mul]
    rw [hcast1, hcast2]
    field_simp [ht0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have hnum : (∏ t ∈ USet p b 1, ((p * a : ℚ) - ((p * b - t : ℕ) : ℚ))) =
      ∏ s ∈ USet p b 1, ((p * a : ℚ) - (s : ℚ)) := by
    refine Finset.prod_bij (fun t _ => p * b - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      rw [pow_one, hpb_eq] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [mem_USet, pow_one, hpb_eq] at hx hy; omega
    · intro s hs
      rw [mem_USet, pow_one, hpb_eq] at hs
      have hs1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, mem_USet.mpr ⟨by rw [pow_one, hpb_eq]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := card_USet_one_even p b hp hp5
  rw [hev.neg_one_pow, one_mul]

-- ============================================================
-- Step 8: Kazandzidis's congruence via PDiv
-- ============================================================

private lemma FilePrivate_base_Kazandzidis.prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hxy : x ≤ y)
    (hbx : p ^ x ∣ b) (hcy : (p : ℤ) ^ (y + 1) ∣ c) :
    PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p b 1, (1 + (c : ℚ) / (t : ℚ))) - 1) := by
  rcases hbx with ⟨m, rfl⟩
  have hbm : p ^ x * m = m * p ^ x := mul_comm _ _
  rw [hbm]
  have hUSet : USet p (m * p ^ x) 1 = USet p m (x + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hf : ∀ t ∈ USet p (m * p ^ x) 1, PDiv p (y + 1) ((c : ℚ) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    exact (PDiv.intCast_pow_dvd hcy).div_nat_coprime (coprime_of_not_dvd hp htm.2)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p (m * p ^ x) 1)
    (fun t => (c : ℚ) / (t : ℚ)) hf
  have hrem : PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) -
        ((∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2) / 2) :=
    hquad.mono (by omega)
  have hsum1 : ∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ) = (c : ℚ) * E1 p (m * p ^ x) := by
    simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]
  have hsum2 : ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2 =
      (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2 := by
    rw [hUSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := E1_pdiv_bound hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := PDiv.intCast_pow_dvd hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hq1 : PDiv p (2 * x + y + 3) (((c : ℚ) * E1 p (m * p ^ x)) ^ 2) := by
    have hp2 := hlin.pow 2
    exact hp2.mono (by omega)
  have hq2 : PDiv p (2 * x + y + 3)
      ((c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hc2 := hc.pow 2
    have hm := hc2.mul hE2
    exact hm.mono (by omega)
  have hq_div : PDiv p (2 * x + y + 3)
      ((((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) := by
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
  rw [hsum1, hsum2] at hrem
  have hdecomp : (∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 =
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (c : ℚ) * E1 p (m * p ^ x) -
        (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
          (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) +
      (c : ℚ) * E1 p (m * p ^ x) +
      (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hdecomp]
  exact (hrem.add hp hlin).add hp hq_div

lemma kazandzidis_choose_pdiv {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [choose_p_mul_eq_choose_mul_prod p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, prod_USet_pos_eq_neg p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [choose_p_mul_eq_choose_mul_prod p a (a - b) hp (Nat.sub_le a b)]
      exact mul_div_cancel_left₀ _ hne'
    rw [hratio', Nat.sub_sub_self hba]
    have hdx : p ^ x ∣ a - b := Nat.dvd_sub hax hbx
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * b : ℕ) : ℤ) := by
      rcases hyb with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast; ring
    have hcast : ∀ t ∈ USet p (a - b) 1,
        (1 + ((p * b : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * b : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hdx hcy
  · rw [hratio]
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * (a - b) : ℕ) : ℤ) := by
      rcases hyd with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      rw [hk]
      push_cast; ring
    have hcast : ∀ t ∈ USet p b 1,
        (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
          (1 + (((p * (a - b) : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy

-- ============================================================
end A362728Kaz

end

/- base.CubicDivisible -/
section


open A362728Quad A362728Kaz

namespace A362728Cubic
namespace FilePrivate_base_CubicDivisible
end FilePrivate_base_CubicDivisible
open FilePrivate_base_CubicDivisible

private lemma FilePrivate_base_CubicDivisible.shifted_nat {N j : ℕ} (hj : 0 < j) :
    Ring.choose ((j:ℤ)+N-1) N = ((N+j-1).choose (j-1) : ℤ) := by
  have he : (j:ℤ)+N-1 = ((N+j-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+j)]; push_cast; ring
  rw [he, Ring.choose_natCast, ← Nat.choose_symm (by omega : N ≤ N+j-1),
    show N+j-1-N = j-1 by omega]

/-- Clearing the j² denominator leaves a bounded integer binomial product. -/
theorem weight_mul_sq {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    (j:ℤ)^2 * weight N j =
      (N:ℤ)^2 * (((N-1).choose (j-1):ℤ)^2 * ((N+(j-1)).choose (j-1):ℤ)) := by
  have h := Nat.add_one_mul_choose_eq (N-1) (j-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hh := congrArg (fun a : ℕ => (a:ℤ)) h
  push_cast at hh
  simp only [weight, if_neg hj.ne', shifted_nat hj]
  rw [show N+(j-1) = N+j-1 by omega]
  linear_combination (norm := ring)
    -(((N:ℤ)*((N-1).choose (j-1):ℤ) + (N.choose j:ℤ)*j) * ((N+j-1).choose (j-1):ℤ)) * hh

private lemma FilePrivate_base_CubicDivisible.qweight {N j : ℕ} (hj : 0 < j) :
    (weight N j : ℚ) = (N.choose j : ℚ)^2 *
      ((j : ℚ) / (N+j:ℕ)) * ((N+j).choose j : ℚ) := by
  have hc := Nat.add_one_mul_choose_eq (N+j-1) (j-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hc
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hc
  rw [weight, if_neg hj.ne', shifted_nat hj, Int.cast_mul, Int.cast_pow]
  push_cast at hq ⊢
  field_simp
  linear_combination (norm := ring) (N.choose j : ℚ)^2 * hq

private lemma FilePrivate_base_CubicDivisible.ratio_depth {p d : ℕ} (hp : p.Prime) {A B : ℚ}
    (ha : PDiv p d (A-1)) (hb : PDiv p d (B-1)) : PDiv p d (A^2*B-1) := by
  have hone : PDiv p 0 1 := by simpa using PDiv.intCast p 1
  have ha0 : PDiv p 0 A := by
    convert (ha.mono (Nat.zero_le _)).add hp hone using 1; ring
  have hb0 : PDiv p 0 B := by
    convert (hb.mono (Nat.zero_le _)).add hp hone using 1; ring
  have h : PDiv p d ((A-1)*(A+1)*B) := by
    simpa only [Nat.add_zero] using (ha.mul (ha0.add hp hone)).mul hb0
  convert h.add hp hb using 1; ring

/-- The part of the shifted Apéry sum where the summation index rescales
contributes at the full cubic depth, for every scaled index separately. -/
theorem divisible_weight {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m r i : ℕ) :
    (p:ℤ)^(3*(r+1)) ∣ weight (p*(m*p^r)) (p*i) - weight (m*p^r) i := by
  by_cases hi0 : i = 0
  · simp [weight, hi0]
  let M := m*p^r
  change _ ∣ weight (p*M) (p*i) - weight M i
  by_cases hiM : i ≤ M
  · let x := min r (padicValNat p i)
    have hxr : x ≤ r := min_le_left .. 
    have hrM : p^r ∣ M := dvd_mul_left .. 
    have hxM : p^x ∣ M := (pow_dvd_pow p hxr).trans hrM
    have hxi : p^x ∣ i := (pow_dvd_pow p (min_le_right ..)).trans pow_padicValNat_dvd
    have ha := kazandzidis_choose_pdiv hp hp5 hiM hxr hxM hxi (Or.inl hrM)
    have hb := kazandzidis_choose_pdiv hp hp5 (Nat.le_add_left i M) hxr
      (dvd_add hxM hxi) hxi (Or.inr (Or.inr (by simpa using hrM)))
    let A : ℚ := ((p*M).choose (p*i):ℚ) / (M.choose i:ℚ)
    let B : ℚ := ((p*(M+i)).choose (p*i):ℚ) / ((M+i).choose i:ℚ)
    have hd : PDiv p (2*x+r+3) (A^2*B-1) := ratio_depth hp ha hb
    have hpow : (p:ℤ)^(r-x) ∣ (M.choose i:ℤ) := by
      have hx : r-x = r-padicValNat p i := by dsimp [x]; omega
      rw [hx]; exact_mod_cast choose_dvd_height hp hrM (Nat.pos_of_ne_zero hi0) hiM
    have hwt : PDiv p ((r-x)+(r-x)) (weight M i:ℚ) := by
      apply PDiv.intCast_pow_dvd
      rw [weight, if_neg hi0, pow_add, sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hpow hpow) _
    have hdiff : (weight (p*M) (p*i) : ℚ) - (weight M i : ℚ) =
        (A^2*B-1) * (weight M i:ℚ) := by
      rw [qweight (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hi0)), qweight (Nat.pos_of_ne_zero hi0)]
      dsimp [A, B]
      rw [← Nat.mul_add]
      have hb₁ : (M.choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hiM).ne'
      have hb₂ : ((M+i).choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_left ..)).ne'
      push_cast
      field_simp
    apply PDiv.int_dvd_of_pdiv hp
    rw [Int.cast_sub, hdiff]
    exact (hd.mul hwt).mono (by omega)
  · have hbig : M < i := by omega
    have hbig' := Nat.mul_lt_mul_of_pos_left hbig hp.pos
    simp [weight, hi0, hp.ne_zero, Nat.choose_eq_zero_of_lt hbig, Nat.choose_eq_zero_of_lt hbig']

end A362728Cubic

end

/- base.SeriesFrobenius -/
section


open PowerSeries

namespace A362728

theorem frobenius_dvd {p : ℕ} (hp : p.Prime) (Z : PowerSeries ℤ) :
    (p : PowerSeries ℤ) ∣ Z^p - expand p hp.ne_zero Z := by
  let : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have heq : expand p hp.ne_zero (map red Z) = (map red Z)^p := by
    have h := MvPowerSeries.map_frobenius_expand p hp.ne_zero (f := map red Z)
    rw [ZMod.frobenius_zmod] at h
    simpa only [MvPowerSeries.map_id, RingHom.id_apply, PowerSeries.expand] using h
  let G := Z^p - expand p hp.ne_zero Z
  have hzero : map red G = 0 := by simp only [G, map_sub, map_pow, map_expand, heq, sub_self]
  have hall (n : ℕ) : (p : ℤ) ∣ coeff n G := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change red (coeff n G) = 0
    rw [← coeff_map, hzero, map_zero]
  choose q hq using hall
  use PowerSeries.mk q
  change G = _
  have hcast : (p : PowerSeries ℤ) = C (p : ℤ) := by simp
  rw [hcast]
  ext n
  rw [coeff_C_mul, coeff_mk, hq]

end A362728

end

/- base.UnitBlockBinomial -/
section


open PowerSeries Finset

namespace A362728Blocks
namespace FilePrivate_base_UnitBlockBinomial
end FilePrivate_base_UnitBlockBinomial
open FilePrivate_base_UnitBlockBinomial

def hWeight (N u : ℕ) : ℤ := ((N-1).choose u : ℤ)^2 * ((N+u).choose u : ℤ)

private noncomputable def FilePrivate_base_UnitBlockBinomial.prefixSum (f : PowerSeries ℤ) (u : ℕ) : ℤ := ∑ k ∈ range (u+1), coeff k f

private theorem FilePrivate_base_UnitBlockBinomial.prefix_geom (f : PowerSeries ℤ) (u : ℕ) :
    prefixSum f u = coeff u (f * PowerSeries.mk 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [prefixSum]

private theorem FilePrivate_base_UnitBlockBinomial.prefix_expand {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ) (b i : ℕ) (hi : i < p) :
    prefixSum (expand p hp.ne_zero f) (p*b+i) = prefixSum f b := by
  unfold prefixSum
  trans ∑ j ∈ (range (b+1)).image (fun k => p*k), coeff j (expand p hp.ne_zero f)
  · symm
    apply sum_subset
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have h : k ≤ b := by have := mem_range.mp hk; omega
      exact mem_range.mpr (by have := Nat.mul_le_mul_left p h; omega)
    · intro j hj hnot
      apply coeff_expand_of_not_dvd
      rintro ⟨t,rfl⟩
      apply hnot
      refine mem_image.mpr ⟨t,mem_range.mpr ?_,rfl⟩
      by_contra! e
      have h := Nat.mul_le_mul_left p e
      rw [Nat.mul_succ] at h
      have := mem_range.mp hj
      omega
  · rw [sum_image (fun _ _ _ _ e => Nat.mul_left_cancel hp.pos e)]
    simp only [coeff_expand_mul]

private theorem FilePrivate_base_UnitBlockBinomial.prefix_step {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ)
    (m v b i : ℕ) (hi : i < p) :
    (p:ℤ)^(v+1) ∣ prefixSum (f^(p*(m*p^v))) (p*b+i) - prefixSum (f^(m*p^v)) b := by
  rw [← prefix_expand hp (f^(m*p^v)) b i hi]
  have h1 := dvd_sub_pow_of_dvd_sub (A362728.frobenius_dvd hp f) v
  have h2 := h1.trans (sub_dvd_pow_sub_pow _ _ m)
  have h : C ((p:ℤ)^(v+1)) ∣ f^(p*(m*p^v)) - expand p hp.ne_zero (f^(m*p^v)) := by
    simpa only [map_pow, map_natCast, ← pow_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using h2
  obtain ⟨Q,hQ⟩ := h
  unfold prefixSum
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro k _
  rw [← map_sub, hQ, coeff_C_mul]
  apply dvd_mul_right

private theorem FilePrivate_base_UnitBlockBinomial.coeff_one_sub_pow (n j : ℕ) :
    coeff j ((1-X : PowerSeries ℤ)^n) = (-1 : ℤ)^j * n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ j =>
      rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem FilePrivate_base_UnitBlockBinomial.prefix_weight {N : ℕ} (hN : 0 < N) (u : ℕ) :
    hWeight N u = (prefixSum ((1-X)^N) u)^2 * prefixSum ((PowerSeries.mk 1)^N) u := by
  rw [prefix_geom, prefix_geom, ← pow_succ, mk_one_pow_eq_mk_choose_add, coeff_mk,
    Nat.choose_symm_add]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have he : (1-X : PowerSeries ℤ)^(k+1) * PowerSeries.mk 1 = (1-X)^k := by
    rw [pow_succ, mul_assoc, mul_comm (1-X : PowerSeries ℤ) (PowerSeries.mk 1),
      mk_one_mul_one_sub_eq_one, mul_one]
  rw [he, coeff_one_sub_pow, mul_pow]
  have hsign : ((-1 : ℤ)^u)^2 = 1 := by
    calc
      _ = ((-1 : ℤ)^2)^u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm u 2]
      _ = 1 := by simp
  simp [hWeight, hsign]

/-- Removing one base-p digit from each index changes this binomial weight by a
multiple of the full p-part guaranteed in its first index. -/
theorem hWeight_step {p : ℕ} (hp : p.Prime) (m v b i : ℕ) (hm : 0 < m) (hi : i < p) :
    (p:ℤ)^(v+1) ∣ hWeight (p*(m*p^v)) (p*b+i) - hWeight (m*p^v) b := by
  have hM : 0 < m*p^v := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [prefix_weight (Nat.mul_pos hp.pos hM), prefix_weight hM]
  exact ((Int.modEq_iff_dvd.mpr (prefix_step hp (1-X) m v b i hi)).pow 2 |>.mul
    (Int.modEq_iff_dvd.mpr (prefix_step hp (PowerSeries.mk 1) m v b i hi))).dvd

end A362728Blocks

end

/- base.UnitBlockAveraging -/
section


open Finset

namespace A362728Blocks
namespace FilePrivate_base_UnitBlockAveraging
end FilePrivate_base_UnitBlockAveraging
open FilePrivate_base_UnitBlockAveraging

/-- Sum on the block starting at b*p^s, of length p^s. -/
def block (p : ℕ) (f : ℕ → ℤ) (s b : ℕ) : ℤ :=
  ∑ i ∈ range (p^s), f (p^s*b+i)

private theorem FilePrivate_base_UnitBlockAveraging.split_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d m : ℕ) :
    (∑ k ∈ range (d*m), f k) = ∑ i ∈ range m, ∑ j ∈ range d, f (d*i+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem block_succ (p : ℕ) (f : ℕ → ℤ) (s b : ℕ) :
    block p f (s+1) b = ∑ i ∈ range p, block p f s (p*b+i) := by
  unfold block
  rw [pow_succ, split_range]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- At each scale the change of the weight is a multiple of p^(r-s), and its
block sum is a multiple of p^s. Their joint contribution vanishes modulo p^r. -/
theorem weighted_sub {p r : ℕ} (w : ℕ → ℤ) (W : ℕ → ℕ → ℤ)
    (bdiv : ∀ s ≤ r, ∀ b, (p:ℤ)^s ∣ block p w s b)
    (step : ∀ s < r, ∀ b i, i < p → (p:ℤ)^(r-s) ∣ W s (p*b+i) - W (s+1) b)
    (s : ℕ) (hs : s ≤ r) (b : ℕ) :
    (p:ℤ)^r ∣ block p (fun j => W 0 j*w j) s b - W s b * block p w s b := by
  induction s generalizing b with
  | zero => simp [block]
  | succ s ih =>
    rw [block_succ, block_succ, mul_sum, ← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    let k := p*b+i
    have h₁ := ih (by omega) k
    have h₂ := mul_dvd_mul (step s (by omega) b i (mem_range.mp hi)) (bdiv s (by omega) k)
    rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ r)] at h₂
    convert dvd_add h₁ h₂ using 1
    dsimp only [k]
    ring

theorem weighted_total {p r : ℕ} (w : ℕ → ℤ) (W : ℕ → ℕ → ℤ)
    (bdiv : ∀ s ≤ r, ∀ b, (p:ℤ)^s ∣ block p w s b)
    (step : ∀ s < r, ∀ b i, i < p → (p:ℤ)^(r-s) ∣ W s (p*b+i) - W (s+1) b)
    (n : ℕ) : (p:ℤ)^r ∣ ∑ k ∈ range (p^r*n), W 0 k*w k := by
  rw [split_range]
  apply dvd_sum
  intro b _
  change (p:ℤ)^r ∣ block p (fun k => W 0 k*w k) r b
  have h := weighted_sub w W bdiv step r le_rfl b
  have hd := dvd_mul_of_dvd_right (bdiv r le_rfl b) (W r b)
  simpa only [sub_add_cancel] using dvd_add h hd

end A362728Blocks

end

/- base.UnitInverseSquares -/
section


open Finset

namespace A362728Blocks
namespace FilePrivate_base_UnitInverseSquares
end FilePrivate_base_UnitInverseSquares
open FilePrivate_base_UnitInverseSquares

/-- A positive exponent that represents inverse squares on all units modulo p^r
and vanishes there on multiples of p. -/
def powerIndex (p r : ℕ) : ℕ := (p^(r+1)).totient * (r+2) - 2

private theorem FilePrivate_base_UnitInverseSquares.index_size {p : ℕ} (hp : p.Prime) (r : ℕ) :
    r+2 ≤ (p^(r+1)).totient*(r+2) := by
  have h := Nat.totient_pos.mpr (pow_pos hp.pos (r+1))
  simpa using Nat.mul_le_mul_right (r+2) h

theorem le_powerIndex {p : ℕ} (hp : p.Prime) (r : ℕ) : r ≤ powerIndex p r := by
  have := index_size hp r
  unfold powerIndex
  omega

theorem pow_index_add_two {p a s r : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) (hs : s ≤ r) :
    (a : ZMod (p^s))^(powerIndex p r+2) = 1 := by
  have hc : a.Coprime (p^(r+1)) := ((hp.coprime_iff_not_dvd.mpr ha).symm).pow_right _
  have eqn := (Nat.ModEq.pow_totient hc).pow (r+2)
  rw [one_pow, ← pow_mul] at eqn
  have h2 : powerIndex p r+2 = (p^(r+1)).totient*(r+2) := by
    have := index_size hp r
    unfold powerIndex
    omega
  have hsmall := eqn.of_dvd (pow_dvd_pow p (show s ≤ r+1 by omega))
  rw [h2]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ (p^s)).mpr hsmall

private theorem FilePrivate_base_UnitInverseSquares.range_cast {M : ℕ} [NeZero M] (f : ZMod M → ZMod M) :
    (∑ i ∈ range M, f (i : ZMod M)) = ∑ i : ZMod M, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have eqv (i : Fin M) : (i.val : ZMod M) = ZMod.finEquiv M i := by
    cases M with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      change Fin.ofNat (m+1) i.val = i
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
  simp_rw [eqv]
  exact (ZMod.finEquiv M).toEquiv.sum_comp f

theorem power_block_dvd {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℕ) (hs : s ≤ r)
    (b : ℕ) : (p:ℤ)^s ∣ block p (fun j => ((j+1:ℕ):ℤ)^(powerIndex p r)) s b := by
  by_cases s0 : s=0
  · simp [s0]
  let M := p^s
  let : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d := powerIndex p r
  have h2 : ¬p ∣ 2 := fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have h3 : ¬p ∣ 3 := fun h => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) h)
  have hu : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero s0)).mpr h2
  have hv : IsUnit (3 : ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero s0)).mpr h3
  have hres : (2:ZMod M)^(d+2)=1 := pow_index_add_two hp h2 hs
  let S := ∑ x : ZMod M, x^d
  have hx : (2:ZMod M)^d * S = S := by
    obtain ⟨v,hv⟩ := hu
    rw [← hv]
    dsimp only [S]
    rw [mul_sum]
    simp_rw [← mul_pow]
    exact Equiv.sum_comp v.mulLeft (fun z : ZMod M => z^d)
  have hz : S=0 := by
    apply hv.mul_left_cancel
    rw [mul_zero]
    have h4 : (2:ZMod M)^d * 4 = 1 := by simpa only [pow_add, show (2:ZMod M)^2=4 by norm_num] using hres
    linear_combination -4 * hx + S*h4
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by
    unfold block
    push_cast
    rw [← Nat.cast_pow]
    change (∑ i ∈ range M, (((M : ZMod M)*(b : ZMod M)+(i : ZMod M))+1)^d) = 0
    simp only [ZMod.natCast_self, zero_mul, zero_add]
    rw [range_cast (fun x : ZMod M => (x+1)^d)]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun x : ZMod M => x^d)).trans hz)

end A362728Blocks

end

/- base.UnitShell -/
section


open Finset

namespace A362728Blocks

/-- The scaled inverse-square sum left by the p-unit terms in the raw
Apéry supercongruence. The exponent precision t can exceed r. -/
theorem weighted_unit_shell {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (m r t : ℕ) (hm : 0 < m) (hrt : r ≤ t) :
    (p:ℤ)^r ∣ ∑ k ∈ range (m*p^r),
      hWeight (m*p^r) k * ((k+1 : ℕ):ℤ)^(powerIndex p t) := by
  let W (s b : ℕ) := hWeight (m*p^(r-s)) b
  let w (k : ℕ) := ((k+1:ℕ):ℤ)^(powerIndex p t)
  have hdiv (s : ℕ) (hs : s ≤ r) (b : ℕ) : (p:ℤ)^s ∣ block p w s b :=
    power_block_dvd hp hp5 s (hs.trans hrt) b
  have hstep (s : ℕ) (hs : s < r) (b i : ℕ) (hi : i < p) :
      (p:ℤ)^(r-s) ∣ W s (p*b+i)-W (s+1) b := by
    let v := r-(s+1)
    have e : r-s=v+1 := by dsimp [v]; omega
    have en : m*p^(r-s)=p*(m*p^v) := by rw [e,pow_succ]; ring
    dsimp only [W]
    rw [en,e]
    exact hWeight_step hp m v b i hm hi
  simpa only [W, w, Nat.sub_zero, Nat.mul_comm (p^r) m] using
    weighted_total w W hdiv hstep m

end A362728Blocks

end

/- base.RawCubic -/
section


open Finset A362728Quad A362728Cubic A362728Blocks OMA.S_oeis_a362728

namespace A362728Cubic
namespace FilePrivate_base_RawCubic
end FilePrivate_base_RawCubic
open FilePrivate_base_RawCubic

private lemma FilePrivate_base_RawCubic.unit_slice {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 0 < m) (s : ℕ) :
    (p:ℤ)^(3*s) ∣ ∑ j ∈ (range (m*p^s+1)).filter (fun j => ¬p∣j), weight (m*p^s) j := by
  let N := m*p^s
  let t := 3*s
  let d := powerIndex p t
  have hN : 0 < N := Nat.mul_pos hm (pow_pos hp.pos _)
  have heq (j : ℕ) (hj : 0 < j) :
      (((if ¬p∣j then weight N j else 0):ℤ):(ZMod (p^t))) =
        (N:(ZMod (p^t)))^2 * ((hWeight N (j-1) : ℤ):(ZMod (p^t))) * (j:(ZMod (p^t)))^d := by
    by_cases h : p ∣ j
    · have he : p^t ∣ j^d :=
        (pow_dvd_pow p (le_powerIndex hp t)).trans (pow_dvd_pow_of_dvd h d)
      have he0 : (j:(ZMod (p^t)))^d = 0 := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr he
      simp [h, he0]
    · have he := pow_index_add_two hp h (le_refl t)
      have hh := congrArg (fun z : ℤ => (z:(ZMod (p^t)))) (weight_mul_sq hN hj)
      change _ = (N:(ZMod (p^t)))^2 * ((hWeight N (j-1):ℤ):(ZMod (p^t))) * (j:(ZMod (p^t)))^d
      rw [if_pos h]
      have he' : (j:(ZMod (p^t)))^(d+2)=1 := he
      have hbase : (j:(ZMod (p^t)))^2 * ((weight N j:ℤ):(ZMod (p^t))) =
          (N:(ZMod (p^t)))^2 * ((hWeight N (j-1):ℤ):(ZMod (p^t))) := by
        simpa only [hWeight, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hh
      rw [← hbase]
      calc
        _ = (j:(ZMod (p^t)))^(d+2) * ((weight N j:ℤ):(ZMod (p^t))) := by rw [he',one_mul]
        _ = _ := by rw [pow_add]; ring
  let W := ∑ k ∈ range N, hWeight N k * (((k+1:ℕ):ℤ)^d)
  have hw : (p:ℤ)^s ∣ W := weighted_unit_shell hp hp5 m s t hm (by dsimp [t]; omega)
  have hn : (p:ℤ)^s ∣ (N:ℤ) := by exact_mod_cast (dvd_mul_left (p^s) m)
  have hfinal : (p:ℤ)^t ∣ (N:ℤ)^2 * W := by
    simpa only [t, show 3*s = s+s+s by omega, pow_add, ← sq] using mul_dvd_mul (mul_dvd_mul hn hn) hw
  rw [show (p:ℤ)^(3*s) = ((p^t:ℕ):ℤ) by simp [t], ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((∑ j ∈ (range (N+1)).filter (fun j => ¬p∣j), weight N j : ℤ):(ZMod (p^t))) = 0
  rw [sum_filter, sum_range_succ']
  simp only [dvd_zero, not_true_eq_false, if_false, add_zero]
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range N, (N:(ZMod (p^t)))^2 * ((hWeight N k:ℤ):(ZMod (p^t))) * ((k+1:ℕ):(ZMod (p^t)))^d := by
      apply sum_congr rfl
      intro k hk
      simpa only [Nat.add_sub_cancel] using heq (k+1) (by omega)
    _ = (((N:ℤ)^2 * W : ℤ):(ZMod (p^t))) := by
      simp only [W, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hfinal)

/-- Cubic Gauss congruences for the shifted crystal-ball numbers before framing. -/
theorem raw_cubic {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (r : ℕ) :
    (p : ℤ)^(3*(r+1)) ∣
      (A108628 (m*p^(r+1)-1) : ℤ) - (A108628 (m*p^r-1) : ℤ) := by
  let M := m*p^r
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m*p^(r+1) = p*M := by dsimp [M]; rw [pow_succ]; ring
  rw [hN, c_sum (Nat.mul_pos hp.pos hM), c_sum hM]
  rw [← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j) (weight (p*M))]
  have hdiv : (∑ j ∈ (range (p*M+1)).filter (fun j => p ∣ j), weight (p*M) j) =
      ∑ i ∈ range (M+1), weight (p*M) (p*i) := by
    apply sum_bij (fun j _ => j/p)
    · intro j hj
      obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
      simp only [mem_range, Nat.mul_div_cancel_left _ hp.pos] at hj ⊢
      exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (by omega) hp.pos)
    · intro a ha b hb hab
      have h1 := Nat.div_mul_cancel (mem_filter.mp ha).2
      have h2 := Nat.div_mul_cancel (mem_filter.mp hb).2
      rw [hab] at h1
      omega
    · intro i hi
      refine ⟨p*i, mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hp.pos⟩
      simp only [mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
    · intro j hj
      rw [Nat.mul_div_cancel' (mem_filter.mp hj).2]
  rw [hdiv, add_sub_right_comm, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun i _ => divisible_weight hp hp5 m r i) ?_
  rw [← hN]
  exact unit_slice hp hp5 hm (r+1)

end A362728Cubic

end

/- Target -/
section


/-!
# A second-order reduction for A362728

The first two hypotheses concern the integer series and the untransformed
input. The third uses a quadratic polynomial in its Frobenius logarithmic
defect. At degree n*p^r, the only coefficients of E used in that hypothesis
are those of E^(n*p^(r-1)) up to degree n*p^(r-1). The higher Taylor terms
are discharged below the level of all three hypotheses by Legendre's bound.

The second-order method is related to the framing estimates of L. Felipe
Müller, arXiv:2104.10754. The cube for this nonperiodic input requires the
specific cancellation in H3. For the input see Straub, arXiv:1401.0854.
-/

namespace OMA.R_oeis_a362728_R1

open PowerSeries OMA.S_oeis_a362728 A362728Taylor

/-- Integral coefficients of the exponential series before taking a diagonal. -/
def H1 : Prop := ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∃ Z : PowerSeries ℤ, E = PowerSeries.map (Int.castRingHom ℚ) Z

/-- Ordinary Gauss divisibility for the source binomial sum. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ k : ℕ, 0 < k → p ∣ k →
    ((p ^ padicValNat p k : ℕ) : ℤ) ∣ (A108628 (k-1) : ℤ) - (A108628 (k/p-1) : ℤ)

/-- The linear and quadratic terms of the defect cancel together to cubic precision. -/
def H3 : Prop :=
  let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
  ∀ E : PowerSeries ℚ, constantCoeff E=1 → X*derivative ℚ E=E*V →
  ∀ p : ℕ, ∀ hp : p.Prime, 7 ≤ p →
    let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
    ∀ n r : ℕ, 0<n → 0<r →
      let N := n*p^r
      let U := expand p hp.ne_zero (E^(n*p^(r-1)))
      padicNorm p (coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ)

lemma defect_integral {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (raw : H2) (k : ℕ) :
    let V := PowerSeries.mk fun j => if j=0 then (0:ℚ) else (A108628 (j-1):ℚ)
    padicNorm p (coeff k (V-expand p hp.ne_zero V)/(k:ℚ)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  by_cases hk : k=0
  · simp [hk]
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk
  rw [map_sub, coeff_expand, coeff_mk, if_neg hk, padicNorm.div]
  apply (div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq)))).mpr
  by_cases hpk : p ∣ k
  · have hkdiv : k/p ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hpk) hp.pos)
    rw [if_pos hpk, coeff_mk, if_neg hkdiv, padicNorm.eq_zpow_of_nonzero hkq, padicValRat.of_nat]
    have h := (padicNorm.dvd_iff_norm_le (p:=p)).mp (raw p hp hp7 k (Nat.pos_of_ne_zero hk) hpk)
    simpa using h
  · rw [if_neg hpk, sub_zero, (padicNorm.nat_eq_one_iff k).mpr hpk]
    exact padicNorm.of_nat _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362728.main := by
  intro h1 h2 h3 E e0 eDiff p hp hp7 n hn r hr
  let : Fact p.Prime := ⟨hp⟩
  let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
  let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
  obtain ⟨Z,hZ⟩ := h1 E e0 eDiff
  have hem (j k : ℕ) : coeff k (E^j) = ((coeff k (Z^j) : ℤ) : ℚ) := by
    rw [hZ, ← map_pow, coeff_map]; rfl
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    have h := hem 1 k
    rw [pow_one, pow_one] at h
    rw [h]; exact padicNorm.of_int _
  have v0 : constantCoeff V=0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [V]
  obtain ⟨f0,hF⟩ := integrated_defect p hp.ne_zero V v0
  have bound := estimate_delta hp7 hn hr E V F eDiff e0 hF f0 he
    (fun k => by simpa only [F, coeff_mk] using defect_integral hp hp7 h2 k)
    (h3 E e0 eDiff p hp hp7 n r hn hr)
  rw [hem, hem, ← Int.cast_sub] at bound
  obtain ⟨z,hz⟩ := (padicNorm.dvd_iff_norm_le (p:=p)).mpr bound
  refine ⟨z,?_⟩
  unfold OMA.S_oeis_a362728.diag
  rw [hem, hem, ← Int.cast_sub, hz]
  push_cast
  rfl

end OMA.R_oeis_a362728_R1

end

/- cartier.GaussMobius -/
section


/-!
The Möbius and truncated Euler-product arguments adapt Daniel Whorlow's
proof of A362731 to an arbitrary natural-valued source with first-order
Gauss congruences. Source:
https://github.com/lefttosolve2/open-math-agents/blob/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52/proofs/oeis-a362731.lean
-/

namespace A362728Integral
namespace FilePrivate_cartier_GaussMobius
end FilePrivate_cartier_GaussMobius
open FilePrivate_cartier_GaussMobius
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

def OrdinaryGauss (u : ℕ → ℕ) : Prop := ∀ {p : ℕ}, p.Prime → ∀ {m : ℕ}, 0 < m →
    ∀ s : ℕ, 1 ≤ s → ((p : ℤ)^s) ∣ (u (m*p^s) : ℤ) - (u (m*p^(s-1)) : ℤ)

section Mobius
variable (u : ℕ → ℕ) (hg : OrdinaryGauss u)

private def FilePrivate_cartier_GaussMobius.S_mob (k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (u x.2 : ℤ)

include hg

private lemma FilePrivate_cartier_GaussMobius.S_mob_dvd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ (padicValNat p k)) ∣ S_mob u k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · rw [hs, pow_zero]; exact one_dvd _
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  -- Split divisorsAntidiagonal of k = m0 * p^s: μ(x.1) = 0 unless p^2 ∤ x.1!
  have hsum_eq : S_mob u k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((u (y.2 * p ^ s) : ℤ) -
        (u (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hcop_m0 : ∀ a ∈ m0.divisors, Nat.Coprime a p := fun a ha => by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd (Nat.dvd_of_mem_divisors ha))
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (u x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (u x.2 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_union, Finset.mem_image,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1], mul_assoc] at h1
            have h2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a * b0 * p ^ s = a * (p ^ s * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
      · rintro (⟨a0, b0, ⟨hab0, _⟩, heq⟩ | ⟨a0, b0, ⟨hab0, _⟩, heq⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hk_eq, ← hab0]; ring
          · intro hd
            have hpa : p ∣ a0 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · calc a0 * p * (b0 * p ^ (s - 1)) = (a0 * b0) * (p * p ^ (s - 1)) := by ring
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', Nat.sub_add_cancel hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Nat.mem_divisorsAntidiagonal, Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, Finset.sum_union hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos h1) (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h2)
    rw [Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hcop_y : Nat.Coprime y.1 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_y,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right
    (hg hp (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)) s hs1) _

private lemma FilePrivate_cartier_GaussMobius.S_mob_dvd_self (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob u k := by
  by_cases h0 : S_mob u k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob u k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hd1 := S_mob_dvd_prime_pow u hg hp hk
      have hd_nat : p ^ padicValNat p k ∣ (S_mob u k).natAbs := by
        rwa [← Int.natCast_dvd, Int.natCast_pow]
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.mpr habs

private def FilePrivate_cartier_GaussMobius.b (k : ℕ) : ℤ := S_mob u k / (k : ℤ)

private lemma FilePrivate_cartier_GaussMobius.mul_b_eq_S_mob (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) * b u k = S_mob u k :=
  Int.mul_ediv_cancel' (S_mob_dvd_self u hg k hk)

private lemma FilePrivate_cartier_GaussMobius.sum_divisors_mul_b (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (d : ℤ) * b u d = (u m : ℤ) := by
  have h1 : ∀ n > 0, ∑ d ∈ n.divisors, S_mob u d = (u n : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mpr (fun n _ => rfl)
  rw [← h1 m (by omega)]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact mul_b_eq_S_mob u hg d (Nat.pos_of_mem_divisors hd)


theorem euler_exponents_of_gauss : ∃ B : ℕ → ℤ, ∀ m : ℕ, 1 ≤ m →
    ∑ d ∈ m.divisors, (d : ℤ)*B d = (u m : ℤ) :=
  ⟨b u, fun m hm => sum_divisors_mul_b u hg m hm⟩
end Mobius
end A362728Integral

end

/- cartier.GaussIntegral -/
section


/-!
The Möbius and truncated Euler-product arguments adapt Daniel Whorlow's
proof of A362731 to an arbitrary natural-valued source with first-order
Gauss congruences. Source:
https://github.com/lefttosolve2/open-math-agents/blob/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52/proofs/oeis-a362731.lean
-/

namespace A362728Integral
namespace FilePrivate_cartier_GaussIntegral
end FilePrivate_cartier_GaussIntegral
open FilePrivate_cartier_GaussIntegral
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

private lemma FilePrivate_cartier_GaussIntegral.factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ← ih]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma FilePrivate_cartier_GaussIntegral.ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine Finset.prod_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨l - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring

private noncomputable def FilePrivate_cartier_GaussIntegral.negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((Ring.choose (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma FilePrivate_cartier_GaussIntegral.negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma FilePrivate_cartier_GaussIntegral.hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, Ring.choose (c + (t : ℤ) - 1) t = Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := Ring.choose_succ_succ (c + (m : ℤ) - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega] at h1
      have h2 : c + (m : ℤ) - 1 + 1 = c + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h2] at h1
      rw [show m + 1 - 1 = m by omega]
      linarith

private lemma FilePrivate_cartier_GaussIntegral.negBinomSeries_logDeriv (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k) =
      negBinomSeries c k * PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hcast_n : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [Nat.mul_div_cancel_left m (by omega : 0 < k)]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ Finset.range m, ((Ring.choose (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      have hfilter : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have hka : k ∣ a.1 := (Nat.dvd_add_left ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (Nat.dvd_add_left hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← Nat.mul_div_cancel' hka, ← Nat.mul_div_cancel' hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(k * t, k * (m - t)), ?_, Nat.mul_div_cancel_left t (by omega : 0 < k)⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, Nat.add_sub_of_le (by omega)],
          ⟨Nat.mul_pos (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hkp1 : k ∣ p.1 := (Nat.dvd_add_left hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← Int.cast_sum, hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m =
        c * Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range m, (c + (t : ℤ))) =
          c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm c]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · exact absurd (hp.symm ▸ dvd_add h1 h2.2) hkn
    · simp
    · simp
    · simp

private lemma FilePrivate_cartier_GaussIntegral.logDeriv_unique_up_to {E₁ E₂ G₁ G₂ : PowerSeries ℚ} (N : ℕ)
    (hc1 : PowerSeries.constantCoeff E₁ = 1) (hc2 : PowerSeries.constantCoeff E₂ = 1)
    (hD1 : PowerSeries.X * PowerSeries.derivative ℚ E₁ = E₁ * G₁)
    (hD2 : PowerSeries.X * PowerSeries.derivative ℚ E₂ = E₂ * G₂)
    (hG0 : PowerSeries.constantCoeff G₁ = 0)
    (hGeq : ∀ m ≤ N, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) :
    ∀ m ≤ N, PowerSeries.coeff m E₁ = PowerSeries.coeff m E₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc1, hc2]
    · have h1 := congrArg (PowerSeries.coeff m) hD1
      have h2 := congrArg (PowerSeries.coeff m) hD2
      have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma FilePrivate_cartier_GaussIntegral.derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring

theorem coeff_integral_of_exponents (u : ℕ → ℕ) (b : ℕ → ℤ)
    (hexp : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ m.divisors, (d : ℤ)*b d = (u m : ℤ))
    {E : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff E = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ E =
      E * (PowerSeries.mk fun k => if k=0 then (0 : ℚ) else (u k : ℚ)))
    (N : ℕ) : ∃ z : ℤ, PowerSeries.coeff N E = (z : ℚ) := by
  set E_tr : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k
  have hE_tr_c : PowerSeries.constantCoeff E_tr = 1 := by
    simp only [E_tr, map_prod]
    exact Finset.prod_eq_one fun k _ => negBinomSeries_constantCoeff (b k) k
  have hE_tr_D : PowerSeries.X * PowerSeries.derivative ℚ E_tr =
      E_tr * ∑ k ∈ Finset.Icc 1 N,
        PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0) :=
    derivative_finset_prod (Finset.Icc 1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (b k) k (Finset.mem_Icc.mp hk).1
  have hE_agree : ∀ m ≤ N, PowerSeries.coeff m E = PowerSeries.coeff m E_tr := by
    refine logDeriv_unique_up_to N hc hE_tr_c hD hE_tr_D ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    · intro m hm
      rw [PowerSeries.coeff_mk, map_sum]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]
        have hsum : (∑ k ∈ Finset.Icc 1 N,
              PowerSeries.coeff m (PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * b k : ℤ) : ℚ) else 0)) =
            ∑ k ∈ m.divisors, (((k : ℤ) * b k : ℤ) : ℚ) := by
          simp only [PowerSeries.coeff_mk]
          have hsub : m.divisors ⊆ Finset.Icc 1 N := by
            intro k hk
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors hk, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hk)) hm⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [if_pos ⟨by omega, Nat.dvd_of_mem_divisors hk⟩]
          · intro k _ hk_not
            rw [if_neg]
            intro ⟨_, hdiv⟩
            exact hk_not (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩)
        rw [hsum, ← Int.cast_sum, hexp m (by omega)]
        simp

  rw [hE_agree N le_rfl, show E_tr = ∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k by rfl,
    PowerSeries.coeff_prod]
  refine ⟨∑ l ∈ Finset.finsuppAntidiag (Finset.Icc 1 N) N, ∏ k ∈ Finset.Icc 1 N,
    if k ∣ l k then Ring.choose (b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0, ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

theorem integral_of_gauss (u : ℕ → ℕ) (hg : OrdinaryGauss u) {E : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff E = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ E =
      E * (PowerSeries.mk fun k => if k=0 then (0 : ℚ) else (u k : ℚ))) :
    ∃ Z : PowerSeries ℤ, E = PowerSeries.map (Int.castRingHom ℚ) Z := by
  obtain ⟨b, hb⟩ := euler_exponents_of_gauss u hg
  choose z hz using coeff_integral_of_exponents u b hb hc hD
  refine ⟨PowerSeries.mk z, ?_⟩
  ext n
  simpa using hz n

end A362728Integral

end

/- harmonic.SignedCoeffCore -/
section


open Polynomial Finset OMA.S_oeis_a362728

namespace A362728
namespace FilePrivate_harmonic_SignedCoeffCore
end FilePrivate_harmonic_SignedCoeffCore
open FilePrivate_harmonic_SignedCoeffCore

/-- The signed two-variable polynomial whose horizontal coefficient prefixes
reproduce the registered binomial sum. The outer variable is X. -/
noncomputable def rawQ : Polynomial (Polynomial ℤ) :=
  -((1-X) * (1+C X) * (1-X+C X))

private theorem FilePrivate_harmonic_SignedCoeffCore.prefix_first_difference {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) :
    (∑ j ∈ range (n+1), ((1-X)*f).coeff j) = f.coeff n := by
  rw [sub_mul, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, coeff_sub, coeff_X_mul]
    abel

private theorem FilePrivate_harmonic_SignedCoeffCore.coeff_one_sub_X_pow {R : Type*} [CommRing R] (n j : ℕ) :
    ((1-X : Polynomial R)^n).coeff j = (-1 : R)^j * n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem FilePrivate_harmonic_SignedCoeffCore.signed_term (r : Polynomial ℤ) (n a j : ℕ) (h : j ≤ n) :
    ((-1 : Polynomial ℤ)^j * a * (r^n * ((-r)^(n-(n-j)) * n.choose (n-j)))) =
      (a : Polynomial ℤ) * ((n.choose j : Polynomial ℤ) * r^(n+j)) := by
  rw [Nat.sub_sub_self h, Nat.choose_symm h, pow_add]
  have hs : (-1 : Polynomial ℤ)^j * (-r)^j = r^j := by rw [← mul_pow]; simp
  linear_combination ((a : Polynomial ℤ) * (n.choose j : Polynomial ℤ) * r^n) * hs

/-- Direct extraction of the signed coefficient prefix, before identifying it
with the named slice in the polynomial Frobenius argument. -/
theorem rawQ_prefix (k : ℕ) :
    (∑ j ∈ range (k+1+1), ((rawQ^(k+1)).coeff j).coeff (k+1)) = (A108628 k : ℤ) := by
  let r : Polynomial ℤ := 1 + X
  let g : Polynomial (Polynomial ℤ) := (1-X)^k * (C (r^(k+1)) * (X+C (-r))^(k+1))
  have hQ : rawQ = (1-X) * C r * (X+C (-r)) := by
    simp only [rawQ, r, map_add, map_one, map_neg]
    ring
  have hg : rawQ^(k+1) = (1-X)*g := by
    rw [hQ]
    simp only [g, mul_pow, map_pow, pow_succ (1-X : Polynomial (Polynomial ℤ))]
    ring
  rw [hg, ← finsetSum_coeff, prefix_first_difference]
  dsimp only [g]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, finsetSum_coeff]
  simp only [coeff_one_sub_X_pow, coeff_C_mul, coeff_X_add_C_pow]
  unfold A108628
  push_cast
  rw [Finset.sum_range_succ _ (k+1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, mul_zero,
    zero_mul, coeff_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k+1 := by have := mem_range.mp hj; omega
  rw [signed_term r _ _ _ hj', coeff_natCast_mul, coeff_natCast_mul]
  simp only [r, coeff_one_add_X_pow]
  rw [show k+1+j = k+j+1 by omega,
    ← Nat.choose_symm (by omega : j ≤ k+j+1), show k+j+1-j = k+1 by omega]
  ring

end A362728

end

/- base.PolynomialSlice -/
section

open Polynomial Finset
namespace A362728

abbrev BiPoly := Polynomial (Polynomial ℤ)

/-- Sum of coefficients [x^j y^n] for 0 ≤ j ≤ n. -/
noncomputable def slice (f : BiPoly) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), ((f.coeff j).coeff n)

end A362728

end

/- harmonic.RawQSlice -/
section


open OMA.S_oeis_a362728

namespace A362728

theorem rawQ_slice {n : ℕ} (hn : 0 < n) :
    slice (rawQ^n) n = (A108628 (n-1) : ℤ) := by
  cases n with
  | zero => omega
  | succ k => exact rawQ_prefix k

end A362728

end

/- base.PolynomialGauss -/
section


open Polynomial Finset

namespace A362728
namespace FilePrivate_base_PolynomialGauss
end FilePrivate_base_PolynomialGauss
open FilePrivate_base_PolynomialGauss

noncomputable def expandBoth (p : ℕ) : BiPoly →+* BiPoly :=
  (mapRingHom (expand ℤ p).toRingHom).comp (expand (Polynomial ℤ) p).toRingHom

private theorem FilePrivate_base_PolynomialGauss.dvd_coeff₂ {m : ℤ} {f : BiPoly} :
    C (C m) ∣ f ↔ ∀ j k, m ∣ (f.coeff j).coeff k := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [C_dvd_iff_dvd_coeff]

private theorem FilePrivate_base_PolynomialGauss.first_frobenius {p : ℕ} (hp : p.Prime) (f : BiPoly) :
    (p : BiPoly) ∣ f^p - expandBoth p f := by
  let : Fact p.Prime := ⟨hp⟩
  let red : Polynomial ℤ →+* Polynomial (ZMod p) := mapRingHom (Int.castRingHom (ZMod p))
  let red₂ := mapRingHom red
  have frob_poly : frobenius (Polynomial (ZMod p)) p = (expand (ZMod p) p).toRingHom := by
    apply RingHom.ext
    intro q
    change q ^ p = expand (ZMod p) p q
    rw [← map_frobenius_expand p q, ZMod.frobenius_zmod, map_id]
  have hr (q : Polynomial ℤ) : red (expand ℤ p q) = expand (ZMod p) p (red q) :=
    map_expand
  have hh : (red₂ (f^p - expandBoth p f)) = 0 := by
    rw [map_sub, map_pow, ← map_frobenius_expand p _, frob_poly, sub_eq_zero]
    apply Polynomial.ext
    intro j
    change ((expand _ p (f.map red)).map (expand (ZMod p) p).toRingHom).coeff j =
      ((expandBoth p f).map red).coeff j
    simp only [coeff_map, coeff_expand hp.pos, expandBoth, RingHom.comp_apply,
      coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases h : p ∣ j <;> simp [h, hr]
  rw [show (p : BiPoly) = C (C (p : ℤ)) by simp, dvd_coeff₂]
  intro j k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h := congrArg (fun q : Polynomial (Polynomial (ZMod p)) => (q.coeff j).coeff k) hh
  change (((f^p - expandBoth p f).map red).coeff j).coeff k =
    ((0 : Polynomial (Polynomial (ZMod p))).coeff j).coeff k at h
  simpa only [coeff_map, red, coe_mapRingHom, Int.coe_castRingHom, coeff_zero] using h

private theorem FilePrivate_base_PolynomialGauss.slice_expand {p : ℕ} (hp : 0 < p) (f : BiPoly) (m : ℕ) :
    slice (expandBoth p f) (m*p) = slice f m := by
  unfold slice
  trans ∑ j ∈ (range (m+1)).image (fun i => i*p), (((expandBoth p f).coeff j).coeff (m*p))
  · symm
    apply sum_subset
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simp only [mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
    · intro j hj hnot
      have hdiv : ¬p ∣ j := by
        rintro ⟨k,rfl⟩
        apply hnot
        refine mem_image.mpr ⟨k, ?_, by ring⟩
        simp only [mem_range] at hj ⊢
        rw [mul_comm p k] at hj
        exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right (by omega) hp)
      simp [expandBoth, coeff_map, coeff_expand hp, hdiv]
  · rw [sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)]
    apply sum_congr rfl
    intro i hi
    simp [expandBoth, coeff_map, coeff_expand_mul hp]

/-- A two-variable polynomial with integer coefficients has Gauss congruences
for its partial diagonal slice. -/
theorem slice_gauss (f : BiPoly) {p : ℕ} (hp : p.Prime) (m r : ℕ) :
    (p : ℤ)^(r+1) ∣ slice (f^(m*p^(r+1))) (m*p^(r+1))
       - slice (f^(m*p^r)) (m*p^r) := by
  have he := dvd_sub_pow_of_dvd_sub (first_frobenius hp f) r
  have he' := he.trans (sub_dvd_pow_sub_pow _ _ m)
  let n := m * p^r
  have h : (p : BiPoly)^(r+1) ∣ f^(n*p) - expandBoth p (f^n) := by
    simpa only [n, map_pow, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using he'
  have hh : C (C ((p : ℤ)^(r+1))) ∣ f^(n*p) - expandBoth p (f^n) := by
    simpa only [map_pow, map_natCast] using h
  have hz := dvd_coeff₂.mp hh
  rw [show m*p^(r+1) = n*p by simp [n, pow_succ, mul_assoc],
    ← slice_expand hp.pos (f^n) n]
  unfold slice
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  simpa only [coeff_sub] using hz j (n*p)

end A362728

end

/- harmonic.RawGauss -/
section


open OMA.S_oeis_a362728

namespace A362728

/-- The integer binomial input satisfies the first-order Gauss congruences
at every prime and every height. -/
theorem a108628_gauss {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (p : ℤ)^(r+1) ∣
      (A108628 (m*p^(r+1)-1) : ℤ) - (A108628 (m*p^r-1) : ℤ) := by
  have h := slice_gauss rawQ hp m r
  rwa [rawQ_slice (Nat.mul_pos hm (pow_pos hp.pos _)),
    rawQ_slice (Nat.mul_pos hm (pow_pos hp.pos _))] at h

end A362728

end

/- cartier.IntegralH1 -/
section


open OMA.S_oeis_a362728

namespace A362728

theorem integral_H1 : OMA.R_oeis_a362728_R1.H1 := by
  intro E e0 hE
  apply A362728Integral.integral_of_gauss (fun k => A108628 (k-1)) ?_ e0 hE
  intro p hp m hm s hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simpa using a108628_gauss hp hm r

end A362728

end

/- base.H2Audit -/
section


namespace A362728

/-- The registered reduction's ordinary input divisibility follows at every positive index. -/
theorem rawGauss_H2 : OMA.R_oeis_a362728_R1.H2 := by
  intro p hp _ k hk hpk
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p k ≠ 0 := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m * p^(r+1) := by rwa [hr, mul_comm] at hm
  have hmpos : 0 < m := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hkm
    omega
  have hdiv : k / p = m * p^r := by
    rw [hkm, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  have h := a108628_gauss hp hmpos r
  rw [hr, Int.natCast_pow, hdiv, hkm]
  exact h

end A362728

end

/- Remaining -/
section


namespace A362728

/-- The quadratic coefficient bound alone implies the registered cubic tower. -/
theorem supercongruence_of_quadratic_bound :
    OMA.R_oeis_a362728_R1.H3 → type_of% @OMA.S_oeis_a362728.main :=
  OMA.R_oeis_a362728_R1.main integral_H1 rawGauss_H2

end A362728

end

/- PrimeInput -/
section


open Finset

namespace A362728Prime

/-- The adjacent-binomial product is an alternating sign modulo the square of p. -/
theorem product_mod_square (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j < p) :
    (((p-1).choose j : ZMod (p^2)) * ((p+j).choose j : ZMod (p^2))) = (-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos := hp.pos
    have hjp : j < p := by omega
    have hj1 : j + 1 < p := hj
    have hu : IsUnit ((j + 1 : ℕ) : ZMod (p^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hj1)
    have h1 := congrArg (fun z : ℕ => (z : ZMod (p^2))) (Nat.choose_succ_right_eq (p-1) j)
    have h2 := congrArg (fun z : ℕ => (z : ZMod (p^2))) (Nat.add_one_mul_choose_eq (p+j) j)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : j ≤ p-1),
      Nat.cast_sub (by omega : 1 ≤ p)] at h1 h2
    have hp2 : (p : ZMod (p^2))^2 = 0 := by
      exact_mod_cast (ZMod.natCast_self (p^2))
    apply (hu.pow 2).mul_right_cancel
    push_cast
    rw [pow_succ (-1 : ZMod (p^2)) j, ← ih hjp]
    rw [show p + (j + 1) = p+j+1 by omega]
    calc
      _ = ((((p-1).choose (j+1) : ZMod (p^2)) * (j+1)) *
          (((p+j+1).choose (j+1) : ZMod (p^2)) * (j+1))) := by ring
      _ = _ := by
        rw [h1, ← h2]
        linear_combination (((p-1).choose j : ZMod (p^2)) * ((p+j).choose j : ZMod (p^2))) * hp2

/-- For odd prime p the raw A108628 coefficient at p−1 is 1 modulo p³. -/
theorem raw_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ)^3 ∣
    (∑ j ∈ range p, (((p-1).choose j : ℤ) * (p.choose j : ℤ) * ((p+j).choose j : ℤ))) - 1 := by
  have alt := Int.alternating_sum_range_choose_of_ne hp.ne_zero
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, hodd.neg_one_pow] at alt
  rw [show (1 : ℤ) = ∑ j ∈ range p, (-1 : ℤ)^j * p.choose j by omega, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have hjp := mem_range.mp hj
  by_cases h0 : j = 0
  · simp [h0]
  have hc : (p : ℤ) ∣ (p.choose j : ℤ) := by exact_mod_cast hp.dvd_choose_self h0 hjp
  have hs : (p : ℤ)^2 ∣
      (((p-1).choose j : ℤ) * ((p+j).choose j : ℤ) - (-1 : ℤ)^j) := by
    have h := product_mod_square p hp j hjp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((p-1).choose j : ℤ) * ((p+j).choose j : ℤ) - (-1 : ℤ)^j) (p^2)).mp
      (by push_cast; exact sub_eq_zero.mpr h)
    simpa using hz
  convert mul_dvd_mul hs hc using 1 <;> ring

end A362728Prime

end

/- harmonic.PrimeDefect -/
section


open PowerSeries Finset OMA.S_oeis_a362728

namespace A362728.PrimeIndex
namespace FilePrivate_harmonic_PrimeDefect
end FilePrivate_harmonic_PrimeDefect
open FilePrivate_harmonic_PrimeDefect

def source : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1) : ℚ)

noncomputable def defect (p : ℕ) (hp : p.Prime) : PowerSeries ℚ :=
  PowerSeries.mk fun k => coeff k (source - expand p hp.ne_zero source) / (k : ℚ)

theorem defect_zero (p : ℕ) (hp : p.Prime) : constantCoeff (defect p hp) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, defect, coeff_mk]; simp

theorem defect_int {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (k : ℕ) :
    padicNorm p (coeff k (defect p hp)) ≤ 1 := by
  rw [defect, coeff_mk]
  exact OMA.R_oeis_a362728_R1.defect_integral hp hp7 rawGauss_H2 k

theorem raw_cube {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ)^3 ∣ (A108628 (p-1) : ℤ)-1 := by
  have hp1 : p-1+1 = p := by have := hp.pos; omega
  unfold A108628
  push_cast
  rw [hp1]
  convert A362728Prime.raw_prime p hp hodd using 2
  apply sum_congr rfl
  intro j _
  rw [show p-1+j+1 = p+j by omega]

private theorem FilePrivate_harmonic_PrimeDefect.strip_expand {p : ℕ} (hp : p.Prime) (E W : PowerSeries ℚ)
    (e0 : constantCoeff E=1) (w0 : constantCoeff W=0) :
    coeff p ((expand p hp.ne_zero E)*W) = coeff p W := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_eq_single 0]
  · simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      e0, one_mul]
  · intro j hj hj0
    by_cases h : j=p
    · simp [h, coeff_zero_eq_constantCoeff_apply, w0]
    have hjp : j < p := by have := mem_range.mp hj; omega
    rw [coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hjp),
      zero_mul]
  · simp

theorem quadratic_digit (p : ℕ) (hp : p.Prime) (E : PowerSeries ℚ) (e0 : constantCoeff E=1) :
    coeff p (expand p hp.ne_zero E * (C (p:ℚ) * defect p hp +
      C ((p:ℚ)^2/2) * (defect p hp)^2)) =
        ((A108628 (p-1) : ℚ)-1) + ((p:ℚ)^2/2) * coeff p ((defect p hp)^2) := by
  rw [strip_expand hp _ _ e0 (by simp [map_add, map_mul, map_pow, defect_zero]), map_add,
    coeff_C_mul, coeff_C_mul]
  congr 1
  rw [defect, coeff_mk, map_sub, coeff_expand, if_pos dvd_rfl, Nat.div_self hp.pos,
    source, coeff_mk, coeff_mk, if_neg hp.ne_zero]
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  norm_num [A108628] at *; field_simp

end A362728.PrimeIndex

end

/- cartier.CubePrecision -/
section


open PowerSeries OMA.S_oeis_a362728

namespace A362728.PrimeIndex

theorem defect_quotient_strict {p l : ℕ} [pp : Fact p.Prime] (hp5 : 5≤p) (hl : 0<l) :
    padicNorm p (coeff (p*l) (defect p pp.out) / (p*l:ℕ)) ≤ (p:ℚ)⁻¹ := by
  let k := p*l
  have hk : 0<k := Nat.mul_pos pp.out.pos hl
  have hpk : p ∣ k := dvd_mul_right _ _
  have hv : padicValNat p k ≠ 0 := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m * p^(r+1) := by rwa [hr, mul_comm] at hm
  have hmpos : 0 < m := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hkm
    omega
  have hdiv : k/p = m*p^r := by
    rw [hkm,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pp.out.pos]
  have hdl : k/p=l := Nat.mul_div_cancel_left _ pp.out.pos
  have h3 := A362728Cubic.raw_cubic pp.out hp5 hmpos r
  have hz : ((p^(1+2*padicValNat p k):ℕ):ℤ) ∣
      (A108628 (k-1):ℤ) - (A108628 (l-1):ℤ) := by
    rw [hr, Int.natCast_pow, ← hdl, hdiv, hkm]
    exact dvd_trans (pow_dvd_pow _ (by omega)) h3
  have hnorm := (padicNorm.dvd_iff_norm_le (p:=p)).mp hz
  have hnorm' : padicNorm p ((A108628 (k-1):ℚ)-A108628 (l-1)) ≤
      (p:ℚ)^(-(1+2*padicValNat p k:ℕ):ℤ) := by simpa using hnorm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  change padicNorm p (coeff (p*l) (defect p pp.out) / (k:ℚ)) ≤ _
  rw [defect, coeff_mk, map_sub, coeff_expand_mul, source, coeff_mk, coeff_mk,
    if_neg hk.ne', if_neg hl.ne', div_div]
  change padicNorm p (((A108628 (k-1):ℚ)-A108628 (l-1))/((k:ℚ)*(k:ℚ))) ≤ _
  rw [padicNorm.div, padicNorm.mul]
  have hpkn : 0 < padicNorm p (k:ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq))
  apply (div_le_iff₀ (mul_pos hpkn hpkn)).mpr
  rw [padicNorm.eq_zpow_of_nonzero hkq, padicValRat.of_nat, ← zpow_add₀ hpq,
    ← zpow_neg_one, ← zpow_add₀ hpq]
  apply hnorm'.trans_eq
  congr 1
  push_cast
  ring

theorem defect_multiple_strict {p : ℕ} [pp : Fact p.Prime] (hp5 : 5≤p) (l : ℕ) :
    padicNorm p (coeff (p*l) (defect p pp.out)) ≤ (p:ℚ)⁻¹ := by
  by_cases h : l=0
  · simp [h, coeff_zero_eq_constantCoeff_apply, defect_zero]
  have hpl : ((p*l:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero pp.out.ne_zero h
  rw [← div_mul_cancel₀ (coeff (p*l) (defect p pp.out)) hpl, padicNorm.mul]
  simpa using mul_le_mul (defect_quotient_strict hp5 (Nat.pos_of_ne_zero h))
    (padicNorm.of_nat (p:=p) (p*l)) (padicNorm.nonneg _) (by positivity : 0≤(p:ℚ)⁻¹)

end A362728.PrimeIndex

end

/- harmonic.Block -/
section


open Finset OMA.S_oeis_a362728

namespace A362728.Harmonic
namespace FilePrivate_harmonic_Block
end FilePrivate_harmonic_Block
open FilePrivate_harmonic_Block

/-- The unit-denominator part of the quadratic harmonic kernel. Division by zero
in the residue field makes the multiples of the characteristic contribute zero. -/
def depleted (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) (m : ℕ) : ZMod p :=
  ∑ k ∈ range (p*m), c k * c (p*m-k) / (k : ZMod p)^2

private theorem FilePrivate_harmonic_Block.split_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    (∑ k ∈ range (p*m), f k) =
      ∑ t ∈ range m, ∑ i ∈ range p, f (p*t+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem depleted_factor {p : ℕ} [Fact p.Prime] (c B : ℕ → ZMod p)
    (hc : ∀ t i, 0 < i → i < p → c (p*t+i) = B t * c i) (m : ℕ) :
    depleted p c m = (∑ t ∈ range m, B t * B (m-1-t)) * depleted p c 1 := by
  unfold depleted
  simp only [mul_one]
  rw [split_blocks, sum_mul]
  apply sum_congr rfl
  intro t ht
  have htm : t < m := mem_range.mp ht
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hip : i < p := mem_range.mp hi
  have hx : ((p*t+i : ℕ) : ZMod p) = (i : ZMod p) := by push_cast; simp
  rw [hx]
  by_cases h0 : i = 0
  · simp [h0]
  have hpos : 0 < i := Nat.pos_of_ne_zero h0
  have ht' : (m-1-t)+1+t = m := by omega
  have htop := congrArg (p * ·) ht'
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at htop
  have hcomp : p*m-(p*t+i) = p*(m-1-t)+(p-i) := by omega
  rw [hcomp, hc t i hpos hip, hc (m-1-t) (p-i) (by omega) (by omega)]
  ring

def raw (p : ℕ) (k : ℕ) : ZMod p := A108628 (k-1)

private theorem FilePrivate_harmonic_Block.raw_digit_moment (p : ℕ) [Fact p.Prime] :
    depleted p (raw p) 1 =
      ∑ k ∈ range p,
        (((∑ j ∈ range (k-1+1), Nat.fast_choose (k-1) j * Nat.fast_choose (k-1+1) j *
            Nat.fast_choose (k-1+j+1) j) : ℕ) : ZMod p) *
        (((∑ j ∈ range (p-k-1+1), Nat.fast_choose (p-k-1) j * Nat.fast_choose (p-k-1+1) j *
            Nat.fast_choose (p-k-1+j+1) j) : ℕ) : ZMod p) / (k : ZMod p)^2 := by
  simp only [depleted, raw, A108628, mul_one, Nat.choose_eq_fast_choose]

theorem moment_seven :
    @depleted 7 ⟨by decide⟩ (raw 7) 1 = 0 := by
  rw [raw_digit_moment]
  decide +kernel

end A362728.Harmonic

end

/- harmonic.PowerSeries -/
section


open Finset

namespace A362728.Harmonic

/-- The logarithm with multiples of the characteristic omitted. -/
def unitLog (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) : PowerSeries (ZMod p) :=
  PowerSeries.mk (fun k => c k / (k : ZMod p))

theorem coeff_unitLog_sq {p : ℕ} [Fact p.Prime] (c : ℕ → ZMod p) (m : ℕ) :
    PowerSeries.coeff (p*m) ((unitLog p c)^2) = - depleted p c m := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  simp only [unitLog, PowerSeries.coeff_mk, Nat.sub_self, Nat.cast_zero, div_zero,
    mul_zero, add_zero, depleted, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ p*m := (mem_range.mp hk).le
  rw [Nat.cast_sub hk', Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
  simp only [div_neg, mul_neg, neg_inj]
  rw [div_mul_div_comm, sq]

end A362728.Harmonic

end

/- harmonic.Certificates -/
section


open OMA.S_oeis_a362728

namespace A362728.Harmonic
namespace FilePrivate_harmonic_Certificates
end FilePrivate_harmonic_Certificates
open FilePrivate_harmonic_Certificates

private theorem FilePrivate_harmonic_Certificates.evaluate_moment (p : ℕ) [Fact p.Prime] (h :
    (∑ k ∈ Finset.range p,
      (((∑ j ∈ Finset.range (k-1+1), Nat.fast_choose (k-1) j * Nat.fast_choose (k-1+1) j *
        Nat.fast_choose (k-1+j+1) j) : ℕ) : ZMod p) *
      (((∑ j ∈ Finset.range (p-k-1+1), Nat.fast_choose (p-k-1) j * Nat.fast_choose (p-k-1+1) j *
        Nat.fast_choose (p-k-1+j+1) j) : ℕ) : ZMod p) / (k : ZMod p)^2) = 0) :
    depleted p (raw p) 1 = 0 := by
  simpa only [depleted, raw, A108628, mul_one, Nat.choose_eq_fast_choose] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in

/-- The registered binomial sum has vanishing first block at every prime from
seven to twenty-three. -/
theorem moments_through_23 {p : ℕ} [Fact p.Prime]
    (hp : p ∈ [7, 11, 13, 17, 19, 23]) : depleted p (raw p) 1 = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact moment_seven
  · exact @evaluate_moment 11 ⟨by decide⟩ (by decide +kernel)
  · exact @evaluate_moment 13 ⟨by decide⟩ (by decide +kernel)
  · exact @evaluate_moment 17 ⟨by decide⟩ (by decide +kernel)
  · exact @evaluate_moment 19 ⟨by decide⟩ (by decide +kernel)
  · exact @evaluate_moment 23 ⟨by decide⟩ (by decide +kernel)

end A362728.Harmonic

end

/- base.AperyBridge -/
section


open Finset OMA.S_oeis_a362728

namespace A362728
namespace FilePrivate_base_AperyBridge
end FilePrivate_base_AperyBridge
open FilePrivate_base_AperyBridge

/-- The Apéry numbers for ζ(2). -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), n.choose j ^ 2 * (n + j).choose j

private def FilePrivate_base_AperyBridge.mixed (m j : ℕ) : ℕ :=
  m.choose j * (m + 1).choose j * (m + j + 1).choose j

private def FilePrivate_base_AperyBridge.ordinary (n j : ℕ) : ℕ :=
  n.choose j ^ 2 * (n + j).choose j

private def FilePrivate_base_AperyBridge.boundary (m j : ℕ) : ℕ :=
  m.choose j ^ 2 * (m + j + 1).choose j

private theorem FilePrivate_base_AperyBridge.bridge_step (m k : ℕ) :
    5 * mixed m (k + 1) + ordinary m (k + 1) + 4 * boundary m k =
      2 * ordinary (m + 1) (k + 1) + 4 * boundary m (k + 1) := by
  let X := m.choose k
  let Y := (m + k + 1).choose k
  let A := m.choose (k + 1)
  let B := (m + 1).choose (k + 1)
  let C := (m + k + 2).choose (k + 1)
  let E := (m + k + 1).choose (k + 1)
  have ha : A * (k + 1) = X * (m - k) := Nat.choose_succ_right_eq m k
  have hb : B * (k + 1) = (m + 1) * X := by
    exact (Nat.add_one_mul_choose_eq m k).symm
  have hc : C * (k + 1) = (m + k + 2) * Y := by
    exact (Nat.add_one_mul_choose_eq (m + k + 1) k).symm
  have he : E * (k + 1) = Y * (m + 1) := by
    simpa [E, Y, show m + k + 1 - k = m + 1 by omega]
      using Nat.choose_succ_right_eq (m + k + 1) k
  change 5 * (A * B * C) + A ^ 2 * E + 4 * (X ^ 2 * Y) =
    2 * (B ^ 2 * ((m + 1 + (k + 1)).choose (k + 1))) + 4 * (A ^ 2 * C)
  rw [show m + 1 + (k + 1) = m + k + 2 by omega]
  change _ = 2 * (B ^ 2 * C) + 4 * (A ^ 2 * C)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  calc
    _ = 5 * (A * (k + 1)) * (B * (k + 1)) * (C * (k + 1)) +
        (A * (k + 1)) ^ 2 * (E * (k + 1)) + 4 * X ^ 2 * Y * (k + 1) ^ 3 := by ring
    _ = 2 * (B * (k + 1)) ^ 2 * (C * (k + 1)) +
        4 * (A * (k + 1)) ^ 2 * (C * (k + 1)) := by
      rw [ha, hb, hc, he]
      by_cases h : k ≤ m
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
        simp only [Nat.add_sub_cancel_left]
        ring
      · have hx : X = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hx]
    _ = _ := by ring

private theorem FilePrivate_base_AperyBridge.bridge_sum (m N : ℕ) :
    5 * (∑ j ∈ range (N + 1), mixed m j) +
        (∑ j ∈ range (N + 1), ordinary m j) =
      2 * (∑ j ∈ range (N + 1), ordinary (m + 1) j) + 4 * boundary m N := by
  induction N with
  | zero => simp [mixed, ordinary, boundary]
  | succ N ih =>
    simp only [sum_range_succ _ (N + 1), Nat.mul_add]
    have hs := bridge_step m N
    omega

/-- Peter Bala's expression of the crystal-ball row by adjacent Apéry numbers, listed in A108628. -/
theorem five_mul_a108628 (m : ℕ) :
    5 * A108628 m + aperyZetaTwo m = 2 * aperyZetaTwo (m + 1) := by
  have h := bridge_sum m (m + 1)
  have hm : mixed m (m + 1) = 0 := by simp [mixed]
  have ho : ordinary m (m + 1) = 0 := by simp [ordinary]
  have hq : boundary m (m + 1) = 0 := by simp [boundary]
  rw [hq, mul_zero, add_zero] at h
  rw [sum_range_succ (mixed m) (m + 1), sum_range_succ (ordinary m) (m + 1), hm, ho,
    add_zero, add_zero] at h
  exact h

end A362728

end

/- base.BinomialLucas -/
section


open Finset

namespace A362728
namespace FilePrivate_base_BinomialLucas
end FilePrivate_base_BinomialLucas
open FilePrivate_base_BinomialLucas

private theorem FilePrivate_base_BinomialLucas.choose_digits {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    (a + p * s).choose (b + p * t) ≡ a.choose b * s.choose t [MOD p] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := a + p*s) (k := b + p*t)
  have hp := (Fact.out : p.Prime).pos
  simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] using h

private theorem FilePrivate_base_BinomialLucas.choose_with_carry {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    (a + b + p * (s + t)).choose (b + p * t) ≡
      (a + b).choose b * (s + t).choose t [MOD p] := by
  by_cases h : a + b < p
  · exact choose_digits h hb (s+t) t
  let u := a + b - p
  have hu : u < b := by dsimp [u]; omega
  have hup : u < p := hu.trans hb
  have h0 : u.choose b = 0 := Nat.choose_eq_zero_of_lt hu
  have h₁ := choose_digits hup hb (s+t+1) t
  have h₂ := choose_digits hup hb 1 0
  have huv : a + b = u + p := by dsimp [u]; omega
  rw [show u + p * (s + t + 1) = a + b + p * (s+t) by rw [huv]; ring, h0, zero_mul] at h₁
  rw [mul_one, ← huv, mul_zero, add_zero, h0, zero_mul] at h₂
  exact h₁.trans (by simpa using (h₂.mul_right ((s + t).choose t)).symm)

def kernel (x y j : ℕ) : ℕ :=
  x.choose j * y.choose j * (y + j).choose j

def rowSum (x y : ℕ) : ℕ := ∑ j ∈ range (x + 1), kernel x y j

private theorem FilePrivate_base_BinomialLucas.kernel_digits {p : ℕ} [Fact p.Prime] {a b j : ℕ}
    (ha : a < p) (hb : b < p) (hj : j < p) (s t k : ℕ) :
    kernel (a + p*s) (b + p*t) (j + p*k) ≡ kernel a b j * kernel s t k [MOD p] := by
  have h := ((choose_digits ha hj s k).mul (choose_digits hb hj t k)).mul
    (choose_with_carry hb hj t k)
  unfold kernel
  rw [show b + p*t + (j + p*k) = b + j + p*(t+k) by ring]
  convert h using 1; ring

private theorem FilePrivate_base_BinomialLucas.sum_modEq {p : ℕ} (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [MOD p]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD p] := by
  induction n with
  | zero => simp only [sum_range_zero]; rfl
  | succ n ih =>
    simpa only [sum_range_succ] using
      (ih (fun i hi => h i (by omega))).add (h n (by omega))

private theorem FilePrivate_base_BinomialLucas.sum_by_blocks (f : ℕ → ℕ) (p s : ℕ) :
    (∑ j ∈ range (p*s), f j) = ∑ k ∈ range s, ∑ j ∈ range p, f (j + p*k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

private theorem FilePrivate_base_BinomialLucas.rowSum_pad {x y n : ℕ} (h : x < n) :
    rowSum x y = ∑ j ∈ range n, kernel x y j := by
  apply sum_subset (range_mono (by omega : x + 1 ≤ n))
  intro j hj hjs
  have hjx : x < j := by simpa using hjs
  simp [kernel, Nat.choose_eq_zero_of_lt hjx]

theorem rowSum_lucas {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    rowSum (a + p*s) (b + p*t) ≡ rowSum a b * rowSum s t [MOD p] := by
  have hcut : a + p*s < p*(s+1) := by rw [Nat.mul_succ]; omega
  rw [rowSum_pad hcut, sum_by_blocks]
  calc
    _ ≡ ∑ k ∈ range (s+1), ∑ j ∈ range p, kernel a b j * kernel s t k [MOD p] := by
      apply sum_modEq
      intro k hk
      apply sum_modEq
      intro j hj
      exact kernel_digits ha hb hj s t k
    _ = rowSum a b * rowSum s t := by
      rw [rowSum_pad ha, rowSum, mul_sum]
      simp only [sum_mul]

end A362728

end

/- base.TwistedLucas -/
section


open Finset OMA.S_oeis_a362728

namespace A362728

/-- A nonzero last base-p digit leaves an ordinary Apéry number as the upper-digit factor. -/
theorem a108628_twisted_lucas {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 1 ≤ i)
    (hip : i < p) (t : ℕ) :
    A108628 (p*t+i-1) ≡ A108628 (i-1) * aperyZetaTwo t [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := rowSum_lucas (by omega : i-1 < p) hip t t
  have hc (x : ℕ) : rowSum x (x+1) = A108628 x := by
    unfold rowSum A108628 kernel
    congr 1; funext j; rw [show x + 1 + j = x + j + 1 by omega]
  have hb : rowSum t t = aperyZetaTwo t := by simp [rowSum, kernel, aperyZetaTwo, sq]
  rw [← hc (p*t+i-1), ← hc (i-1), ← hb]
  rw [show p * t + i - 1 + 1 = i + p*t by omega,
    show i - 1 + 1 = i by omega, show p*t + i - 1 = i - 1 + p*t by omega]
  exact h

end A362728

end

/- harmonic.RawBlocks -/
section


open Finset OMA.S_oeis_a362728

namespace A362728.Harmonic

/-- The depleted quadratic convolution of the registered sequence factors at
every positive block through its first block. -/
theorem a108628_depleted_factor {p : ℕ} [Fact p.Prime] (m : ℕ) :
    depleted p (raw p) m = (∑ t ∈ range m,
      (aperyZetaTwo t : ZMod p) * (aperyZetaTwo (m-1-t) : ZMod p)) *
          depleted p (raw p) 1 := by
  apply depleted_factor
  intro t i hi hip
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (a108628_twisted_lucas (Fact.out : p.Prime) hi hip t)
  simpa only [raw, Nat.cast_mul, mul_comm] using h

/-- At these primes every depleted convolution coefficient at a multiple of
the characteristic is zero. -/
theorem a108628_depleted_zero_through_23 {p : ℕ} [Fact p.Prime]
    (hp : p ∈ [7, 11, 13, 17, 19, 23]) (m : ℕ) : depleted p (raw p) m = 0 := by
  rw [a108628_depleted_factor, moments_through_23 hp, mul_zero]

end A362728.Harmonic

end

/- cartier.CubeResidue -/
section


open PowerSeries Finset OMA.S_oeis_a362728

namespace A362728.PrimeIndex

/-- Reduction of the coefficient of the squared logarithmic defect is a single
finite-field moment of the original binomial input. -/
theorem residue_square_all {p : ℕ} [pp : Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) :
    padicNorm p (coeff (p*m) ((defect p pp.out)^2)) ≤ (p:ℚ)⁻¹ ↔
      Harmonic.depleted p (Harmonic.raw p) m = 0 := by
  let F := defect p pp.out
  let g : ℕ → ℤ_[p] := fun k =>
    ⟨((coeff k F : ℚ) : ℚ_[p]), by
      rw [Padic.eq_padicNorm]; exact_mod_cast (defect_int pp.out hp7 k)⟩
  let G : PowerSeries ℤ_[p] := PowerSeries.mk g
  have g_coeff (k : ℕ) : ((coeff k G : ℤ_[p]) : ℚ_[p]) = ((coeff k F : ℚ) : ℚ_[p]) := by
    rw [show coeff k G = g k by exact coeff_mk _ _]
  let L := Harmonic.unitLog p (Harmonic.raw p)
  have liftG : map (PadicInt.Coe.ringHom (p:=p)) G = map (Rat.castHom ℚ_[p]) F := by
    ext k; rw [coeff_map, coeff_map]; exact g_coeff k
  have hsq : ((coeff (p*m) (G^2) : ℤ_[p]) : ℚ_[p]) = ((coeff (p*m) (F^2) : ℚ) : ℚ_[p]) := by
    have h := congrArg (fun T : PowerSeries ℚ_[p] => coeff (p*m) (T^2)) liftG
    simp only [← map_pow, coeff_map] at h
    exact h
  have reduce_all (k : ℕ) : PadicInt.toZMod (coeff k G)=coeff k L := by
    by_cases hnd : p ∣ k
    · obtain ⟨j,rfl⟩ := hnd
      have hnG : ‖coeff (p*j) G‖ = (padicNorm p (coeff (p*j) F) : ℝ) := by
        rw [PadicInt.norm_def, g_coeff, Padic.eq_padicNorm]
      have hsmall : ‖coeff (p*j) G‖ ≤ (p:ℝ)⁻¹ := by
        rw [hnG]
        have h := (Rat.cast_le (K:=ℝ)).mpr (defect_multiple_strict (p:=p) (by omega) j)
        simpa only [F, Rat.cast_inv, Rat.cast_natCast] using h
      have hker := PadicInt.norm_le_pow_iff_mem_span_pow (coeff (p*j) G) 1
      simp only [Nat.cast_one, zpow_neg_one, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker] at hker
      rw [hker.mp hsmall]
      simp [L, Harmonic.unitLog]
    · have hk : 0 < k := Nat.pos_of_ne_zero (fun hk => hnd (by simp [hk]))
      have hkn : (k : ZMod p) ≠ 0 := by
        simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hnd
      have hF : coeff k F*(k:ℚ) = A108628 (k-1) := by
        rw [show F=defect p pp.out by rfl, defect, coeff_mk, map_sub,
          coeff_expand_of_not_dvd _ _ _ hnd, sub_zero, source, coeff_mk, if_neg hk.ne']
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
      have hG : coeff k G*(k:ℤ_[p]) = (A108628 (k-1):ℤ_[p]) := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast, g_coeff]
        simpa only [Rat.cast_mul, Rat.cast_natCast] using
          congrArg (fun x : ℚ => (x : ℚ_[p])) hF
      have hL : coeff k L = Harmonic.raw p k / (k : ZMod p) := coeff_mk _ _
      rw [hL]
      apply (eq_div_iff hkn).mpr
      simpa only [map_mul, map_natCast, Harmonic.raw] using congrArg PadicInt.toZMod hG
  have red : map PadicInt.toZMod G = L := by
    ext k; rw [coeff_map]; exact reduce_all k
  have hmod : PadicInt.toZMod (coeff (p*m) (G^2)) = coeff (p*m) (L^2) := by
    rw [← red, ← map_pow, coeff_map]
  have hM := Harmonic.coeff_unitLog_sq (Harmonic.raw p) m
  change coeff (p*m) (L^2) = _ at hM
  have hn : ‖coeff (p*m) (G^2)‖ = (padicNorm p (coeff (p*m) (F^2)) : ℝ) := by
    rw [PadicInt.norm_def, hsq, Padic.eq_padicNorm]
  have hker := PadicInt.norm_le_pow_iff_mem_span_pow (coeff (p*m) (G^2)) 1
  simp only [Nat.cast_one, zpow_neg_one, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, hn, hmod, hM, neg_eq_zero] at hker
  change padicNorm p (coeff (p*m) (F^2)) ≤ (p:ℚ)⁻¹ ↔ _
  rw [← Rat.cast_le (K:=ℝ), Rat.cast_inv, Rat.cast_natCast]
  exact hker

end A362728.PrimeIndex

end

/- cartier.QuadraticTransfer -/
section


open PowerSeries Finset A362728Taylor

namespace A362728Quadratic
namespace FilePrivate_cartier_QuadraticTransfer
end FilePrivate_cartier_QuadraticTransfer
open FilePrivate_cartier_QuadraticTransfer

private lemma FilePrivate_cartier_QuadraticTransfer.reflected_coeff (E V : PowerSeries ℚ) (M j l : ℕ) (hjl : j+l=M)
    (hE : X*derivative ℚ E=E*V) :
    (l:ℚ)*coeff j (E^M) =
      (M:ℚ)*(coeff j (E^M) - coeff j (E^M*V)) := by
  have h := congrArg (coeff j) (euler_pow hE M)
  rw [euler_coeff, coeff_C_mul] at h
  have hcast : (j:ℚ)+(l:ℚ)=(M:ℚ) := by exact_mod_cast hjl
  linear_combination coeff j (E^M)*hcast - h

private lemma FilePrivate_cartier_QuadraticTransfer.linear_pair {p : ℕ} [pp : Fact p.Prime] (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1)
    (vint : ∀ k, padicNorm p (coeff k V) ≤ 1)
    (fquad : ∀ l, 0<l → padicNorm p (coeff (p*l) F / (p*l:ℕ)) ≤ 1)
    (f0 : constantCoeff F=0) (M j l : ℕ) (hjl : j+l=M) :
    padicNorm p (coeff j (E^M)*((p*M:ℕ):ℚ)*coeff (p*l) F) ≤
      (padicNorm p ((p*M:ℕ):ℚ))^2 := by
  by_cases hl : l=0
  · subst l
    simp [coeff_zero_eq_constantCoeff_apply, f0, sq_nonneg]
  have hout := reflected_coeff E V M j l hjl hE
  have hlq : (l:ℚ) ≠ 0 := by exact_mod_cast hl
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  have he : padicNorm p (coeff j (E^M) - coeff j (E^M*V)) ≤ 1 := by
    apply padicNorm.sub.trans
    exact max_le (coeff_pow_bound eint M j)
      (coeff_mul_bound (by norm_num) (coeff_pow_bound eint M) vint j)
  have heq : coeff j (E^M)*((p*M:ℕ):ℚ)*coeff (p*l) F =
      ((p*M:ℕ):ℚ)^2 * ((coeff (p*l) F / (p*l:ℕ)) *
          (coeff j (E^M) - coeff j (E^M*V))) := by
    push_cast
    field_simp
    linear_combination (M:ℚ)*coeff (p*l) F*hout
  rw [heq, padicNorm.mul, IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.mul]
  have hu := mul_le_mul (fquad l (Nat.pos_of_ne_zero hl)) he
    (padicNorm.nonneg _) (by norm_num : (0:ℚ) ≤ 1)
  simpa using mul_le_mul_of_nonneg_left hu (sq_nonneg (padicNorm p ((p*M:ℕ):ℚ)))

theorem linear_term {p : ℕ} [pp : Fact p.Prime] (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1)
    (vint : ∀ k, padicNorm p (coeff k V) ≤ 1)
    (fquad : ∀ l, 0<l → padicNorm p (coeff (p*l) F / (p*l:ℕ)) ≤ 1)
    (f0 : constantCoeff F=0) (M : ℕ) :
    padicNorm p (coeff (p*M) ((expand p pp.out.ne_zero (E^M)) * (C ((p*M:ℕ):ℚ)*F))) ≤
      (padicNorm p ((p*M:ℕ):ℚ))^2 := by
  rw [coeff_mul]
  apply padicNorm.sum_le' _ (sq_nonneg _)
  intro a ha
  obtain ⟨i,k⟩ := a
  have hik : i+k=p*M := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  simp only [coeff_C_mul]
  by_cases hi : p ∣ i
  · obtain ⟨j,rfl⟩ := hi
    have hk : p ∣ k := (Nat.dvd_add_right (dvd_mul_right p j)).mp (hik ▸ dvd_mul_right p M)
    obtain ⟨l,rfl⟩ := hk
    have hjl : j+l = M := Nat.eq_of_mul_eq_mul_left pp.out.pos (by rw [Nat.mul_add]; exact hik)
    rw [coeff_expand_mul]
    simpa only [mul_assoc] using linear_pair E V F hE eint vint fquad f0 M j l hjl
  · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul, padicNorm.zero]
    exact sq_nonneg _

end A362728Quadratic

end

/- cartier.QuadraticFinish -/
section

open PowerSeries A362728Taylor
namespace A362728Quadratic
lemma estimate_any {p n r t : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (ht : t ≤ 3*r) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    (hsmall :
      let N := n*p^r
      let U := expand p pp.out.ne_zero (E^(n*p^(r-1)))
      padicNorm p (coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(t:ℕ):ℤ)) :
    padicNorm p (coeff (n*p^r) (E^(n*p^r))-coeff (n*p^(r-1)) (E^(n*p^(r-1)))) ≤
      (p:ℚ)^(-(t:ℕ):ℤ) := by
  let N := n*p^r
  let m := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^m)
  let T : PowerSeries ℚ := 1 + C (N:ℚ)*X + C ((N:ℚ)^2/2)*X^2
  let D := (rescale (N:ℚ) (exp ℚ)-T).subst F
  have hnpm : N=p*m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,m]; rw [pow_succ]; ring
  have hsubst : HasSubst F := HasSubst.of_constantCoeff_zero f0
  have hT : T.subst F=1+C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2 := by
    dsimp only [T]
    rw [subst_add hsubst, subst_add hsubst, subst_mul hsubst, subst_mul hsubst, subst_pow hsubst,
      subst_X hsubst]
    simp [← coe_substAlgHom hsubst]
    exact Or.inl rfl
  have hsplit : E^N - U =
      U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2) + U*D := by
    have h := factor_powers pp.out.ne_zero E V F hE e0 hF f0 m
    rw [← hnpm] at h
    change E^N = U*_ at h
    rw [h]
    dsimp only [D]
    rw [subst_sub hsubst, hT]
    ring
  have hconst : coeff N U = coeff m (E^m) := by
    dsimp only [U]; rw [hnpm, coeff_expand_mul]
  change padicNorm p (coeff N (E^N) - coeff m (E^m)) ≤ _
  rw [← hconst, ← map_sub, hsplit, map_add]
  refine padicNorm.nonarchimedean.trans (max_le hsmall ?_)
  have hp0 : (0:ℚ) ≤ (p:ℚ)^(-(t:ℕ):ℤ) := by positivity
  apply coeff_mul_bound hp0 _ _ N
  · intro k
    dsimp only [U]; rw [coeff_expand]
    split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  · have hcast : (t:ℤ) ≤ (3*r : ℕ) := by exact_mod_cast ht
    exact subst_bound hsubst hp0 (fun j => (tail_series_bound hp7 hn hr j).trans
      (zpow_le_zpow_right₀ (by exact_mod_cast pp.out.one_le) (neg_le_neg hcast))) fint

/-- A second-order bound on the raw input gives a second-order bound on the exponential diagonal. -/
theorem quadratic_transfer {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hn : 0<n) (hr : 0<r) (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (vint : ∀ k, padicNorm p (coeff k V) ≤ 1)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    (fquad : ∀ l, 0<l → padicNorm p (coeff (p*l) F / (p*l:ℕ)) ≤ 1) :
    padicNorm p (coeff (n*p^r) (E^(n*p^r)) - coeff (n*p^(r-1)) (E^(n*p^(r-1)))) ≤
       (p:ℚ)^(-(2*r:ℕ):ℤ) := by
  let N := n*p^r
  let M := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^M)
  have hNM : N=p*M := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,M]; rw [pow_succ]; ring
  have hN : padicNorm p (N:ℚ) ≤ (p:ℚ)^(-(r:ℤ)) := by
    have hd : (p^r : ℕ) ∣ N := dvd_mul_left _ _
    have hdint : ((p^r : ℕ) : ℤ) ∣ (N:ℤ) := by exact_mod_cast hd
    simpa using (padicNorm.dvd_iff_norm_le (p:=p)).mp hdint
  have hN2 : (padicNorm p (N:ℚ))^2 ≤ (p:ℚ)^(-(2*r:ℕ):ℤ) := by
    rw [two_mul, Nat.cast_add, neg_add, zpow_add₀ (by exact_mod_cast pp.out.ne_zero)]
    rw [pow_two]
    exact mul_le_mul hN hN (padicNorm.nonneg _) (by positivity)
  have hp2 : ¬ p ∣ 2 := fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have h2 : padicNorm p 2 = 1 := by exact_mod_cast (padicNorm.nat_eq_one_iff 2).mpr hp2
  have uint (k : ℕ) : padicNorm p (coeff k U) ≤ 1 := by
    dsimp only [U]; rw [coeff_expand]; split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  apply estimate_any hp7 (by omega) hn hr E V F hE e0 hF f0 eint fint
  change padicNorm p (coeff N (U*(C (N:ℚ)*F + C ((N:ℚ)^2/2)*F^2))) ≤ _
  rw [mul_add, map_add]
  apply padicNorm.nonarchimedean.trans (max_le _ _)
  · apply le_trans _ hN2
    change padicNorm p (coeff N (expand p pp.out.ne_zero (E^M) * (C (N:ℚ)*F))) ≤ _
    rw [hNM]
    exact linear_term E V F hE eint vint fquad f0 M
  · apply le_trans _ hN2
    apply coeff_mul_bound (sq_nonneg _) uint _ N
    intro k
    rw [coeff_C_mul, padicNorm.mul, padicNorm.div, h2, div_one, IsAbsoluteValue.abv_pow (padicNorm p)]
    simpa using mul_le_mul_of_nonneg_left (coeff_pow_bound fint 2 k) (sq_nonneg (padicNorm p (N:ℚ)))

end A362728Quadratic

end

/- cartier.CubeTransfer -/
section


open PowerSeries Finset A362728Taylor A362728Quadratic

namespace A362728Quadratic
namespace FilePrivate_cartier_CubeTransfer
end FilePrivate_cartier_CubeTransfer
open FilePrivate_cartier_CubeTransfer

private lemma FilePrivate_cartier_CubeTransfer.projected_mul_bound {p : ℕ} [pp : Fact p.Prime]
    {E W : PowerSeries ℚ} (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) {B : ℚ}
    (hB : 0≤B) (wb : ∀ j, padicNorm p (coeff (p*j) W) ≤ B) (m : ℕ) :
    padicNorm p (coeff (p*m) ((expand p pp.out.ne_zero E)*W)) ≤ B := by
  rw [coeff_mul]
  apply padicNorm.sum_le' _ hB
  rintro ⟨i,k⟩ hik
  have hik := Finset.HasAntidiagonal.mem_antidiagonal.mp hik
  by_cases hi : p ∣ i
  · obtain ⟨j,rfl⟩ := hi
    have hk : p ∣ k := (Nat.dvd_add_right (dvd_mul_right p j)).mp (hik ▸ dvd_mul_right p m)
    obtain ⟨l,rfl⟩ := hk
    rw [coeff_expand_mul, padicNorm.mul]
    simpa only [one_mul] using mul_le_mul (eint j) (wb l) (padicNorm.nonneg _) zero_le_one
  · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul, padicNorm.zero]
    exact hB

theorem transfer_extra {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ) (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (vint : ∀ k, padicNorm p (coeff k V) ≤ 1)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    (fstrict : ∀ j, 0<j → padicNorm p (coeff (p*j) F / (p*j:ℕ)) ≤ (p:ℚ)⁻¹)
    (sqstrict : ∀ j, padicNorm p (coeff (p*j) (F^2)) ≤ (p:ℚ)⁻¹) :
    padicNorm p (coeff (n*p^r) (E^(n*p^r))-coeff (n*p^(r-1)) (E^(n*p^(r-1)))) ≤
      (p:ℚ)^(-(2*r+1:ℕ):ℤ) := by
  let M := n*p^(r-1)
  let N := p*M
  let U := expand p pp.out.ne_zero (E^M)
  have hNM : n*p^r=N := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,M]; rw [pow_succ]; ring
  have hpp : (0:ℚ)<p := by exact_mod_cast pp.out.pos
  have hpq := hpp.ne'
  have hN : padicNorm p (N:ℚ) ≤ (p:ℚ)^(-(r:ℤ)) := by
    have hd : p^r ∣ N := hNM ▸ dvd_mul_left _ _
    have hdi : ((p^r:ℕ):ℤ) ∣ (N:ℤ) := by exact_mod_cast hd
    simpa using (padicNorm.dvd_iff_norm_le (p:=p)).mp hdi
  have hN3 : (padicNorm p (N:ℚ))^2*(p:ℚ)⁻¹ ≤ (p:ℚ)^(-(2*r+1:ℕ):ℤ) := by
    rw [two_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, neg_add, neg_add, zpow_add₀ hpq,
      zpow_add₀ hpq, zpow_neg_one, pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hN hN (padicNorm.nonneg _) (by positivity))
      (by positivity)
  have hpN : padicNorm p (p:ℚ) = (p:ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime
  have hlin : padicNorm p (coeff N (U*(C (N:ℚ)*F))) ≤ (padicNorm p (N:ℚ))^2*(p:ℚ)⁻¹ := by
    let S : PowerSeries ℚ := C (p:ℚ)⁻¹*F
    have sqb (j : ℕ) (hj : 0<j) : padicNorm p (coeff (p*j) S / (p*j:ℕ)) ≤ 1 := by
      dsimp only [S]; rw [coeff_C_mul, mul_div_assoc, padicNorm.mul, ← one_div (p:ℚ),
        padicNorm.div, hpN, padicNorm.one, one_div, inv_inv]
      simpa [hpq] using mul_le_mul_of_nonneg_left (fstrict j hj) hpp.le
    have sb := linear_term E V S hE eint vint sqb (by simp [S, f0]) M
    have hs : F=C (p:ℚ)*S := by
      dsimp only [S]; rw [←mul_assoc, ←map_mul, mul_inv_cancel₀ hpq, map_one, one_mul]
    have heq : U*(C (N:ℚ)*F)=C (p:ℚ)*(U*(C (N:ℚ)*S)) := by
      nth_rw 1 [hs]; ring
    rw [heq, coeff_C_mul, padicNorm.mul, hpN, mul_comm]
    exact mul_le_mul_of_nonneg_right sb (by positivity)
  have h2 : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply estimate_any hp7 (by omega) hn hr E V F hE e0 hF f0 eint fint
  change padicNorm p (coeff (n*p^r) (U*(C ((n*p^r:ℕ):ℚ)*F+
    C (((n*p^r:ℕ):ℚ)^2/2)*F^2))) ≤ _
  rw [hNM,mul_add,map_add]
  apply padicNorm.nonarchimedean.trans (max_le (hlin.trans hN3) _)
  rw [show U*(C ((N:ℚ)^2/2)*F^2) = C ((N:ℚ)^2/2)*(U*F^2) by ring,
    coeff_C_mul, padicNorm.mul, padicNorm.div, h2, div_one, IsAbsoluteValue.abv_pow (padicNorm p)]
  apply le_trans _ hN3
  exact mul_le_mul_of_nonneg_left
    (projected_mul_bound (coeff_pow_bound eint M) (by positivity) sqstrict M) (sq_nonneg _)

end A362728Quadratic

end

/- cartier.CubeAll -/
section


open PowerSeries OMA.S_oeis_a362728 A362728Taylor A362728Quadratic

namespace A362728.PrimeIndex

/-- One finite harmonic test implies an extra factor of p at every level and multiplier. -/
theorem diagonal_extra_of_moment {p : ℕ} (hp : p.Prime) (hp7 : 7≤p)
    (hm : by letI : Fact p.Prime := ⟨hp⟩; exact Harmonic.depleted p (Harmonic.raw p) 1=0)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (n r : ℕ) (hn : 0<n) (hr : 0<r) :
    ∃ z : ℤ, diag E (n*p^r)-diag E (n*p^(r-1))=(p:ℚ)^(2*r+1)*z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
  have hem (j k : ℕ) : coeff k (E^j) = ((coeff k (Z^j) : ℤ) : ℚ) := by
    rw [hZ, ← map_pow, coeff_map]; rfl
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    rw [hZ, coeff_map]; exact padicNorm.of_int _
  have hv (k : ℕ) : padicNorm p (coeff k source) ≤ 1 := by
    rw [source, coeff_mk]
    split_ifs <;> first | simp | exact padicNorm.of_nat _
  have v0 : constantCoeff source=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [source]
  obtain ⟨f0,hF⟩ := integrated_defect p hp.ne_zero source v0
  have hsq (j : ℕ) : padicNorm p (coeff (p*j) ((defect p hp)^2)) ≤ (p:ℚ)⁻¹ := by
    apply (residue_square_all hp7 j).mpr
    rw [Harmonic.a108628_depleted_factor, hm, mul_zero]
  have hb := transfer_extra hp7 hn hr E source (defect p hp) hE e0 hF f0 he hv
    (defect_int hp hp7) (fun _ hj => defect_quotient_strict (by omega) hj) hsq
  rw [hem, hem, ← Int.cast_sub] at hb
  obtain ⟨z,hz⟩ := (padicNorm.dvd_iff_norm_le (p:=p)).mpr hb
  refine ⟨z,?_⟩
  rw [diag,diag,hem,hem,← Int.cast_sub,hz]
  push_cast
  rfl

theorem diagonal_extra_six {p : ℕ} (hp : p.Prime) (hp7 : 7≤p)
    (hs : p ∈ [7,11,13,17,19,23])
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (n r : ℕ) (hn : 0<n) (hr : 0<r) :
    ∃ z : ℤ, diag E (n*p^r)-diag E (n*p^(r-1))=(p:ℚ)^(2*r+1)*z := by
  let : Fact p.Prime := ⟨hp⟩
  exact diagonal_extra_of_moment hp hp7 (Harmonic.moments_through_23 hs) E e0 hE n r hn hr

end A362728.PrimeIndex

end

/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← Nat.cast_one (R:=R),← Nat.cast_add,← Nat.cast_add,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

end A362728.Deform

end

/- moment.BoundaryCore -/
section


open Finset
namespace A362728.Deform.Boundary
namespace FilePrivate_moment_BoundaryCore
end FilePrivate_moment_BoundaryCore
open FilePrivate_moment_BoundaryCore

variable {R : Type*} [CommRing R]

def prodA (t : R) (k : ℕ) : R := ∏ i ∈ range k, (((i : R)+1)^2-t)
def b (u : ℕ → R) (k : ℕ) : R := u k * up 0 k
def P (t : R) (u : ℕ → R) (k : ℕ) := b u k * prodA t k
private def FilePrivate_moment_BoundaryCore.H (t : R) (u : ℕ → R) (k : ℕ) := b u (k+1) * prodA t k

private lemma FilePrivate_moment_BoundaryCore.b_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    b u (k+1)*(((k:R)+1)^2+t)=b u k := by
  dsimp [b,up]
  rw [prod_range_succ,←hu]
  simp only [zero_add]
  ring

lemma P_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    P t u (k+1)*(((k:R)+1)^2+t) = P t u k * (((k:R)+1)^2-t) := by
  dsimp [P]
  rw [show prodA t (k+1)=prodA t k*(((k:R)+1)^2-t) from prod_range_succ _ _]
  linear_combination (prodA t k*(((k:R)+1)^2-t))*b_step t u k hu

private lemma FilePrivate_moment_BoundaryCore.sides (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    P t u (k+1)=H t u k*(((k:R)+1)^2-t) ∧
    P t u k=H t u k*(((k:R)+1)^2+t) := by
  dsimp [P,H]
  rw [show prodA t (k+1)=prodA t k*(((k:R)+1)^2-t) from prod_range_succ _ _]
  rw [←b_step t u k hu]
  constructor <;> ring

private lemma FilePrivate_moment_BoundaryCore.down_neg_one (t : R) (k : ℕ) : down (-1:R) t k=prodA t k := by
  apply prod_congr rfl
  intro i _
  ring

private lemma FilePrivate_moment_BoundaryCore.down_zero (t : R) (k : ℕ) : down (0:R) t (k+1)=(-t)*prodA t k := by
  dsimp [down,prodA]
  rw [prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_sub,Nat.cast_add,Nat.cast_one,neg_sq]
  ring

private lemma FilePrivate_moment_BoundaryCore.down_one (t : R) (k : ℕ) :
    down (1:R) t (k+1+1)=(1-t)*(-t)*prodA t k := by
  calc
    _ = (1-t)*down 0 t (k+1) := by
      dsimp [down]
      rw [prod_range_succ']
      simp only [Nat.cast_zero,sub_zero,one_pow,Nat.cast_add,Nat.cast_one]
      simp_rw [show ∀ i:R, 1-(i+1)=0-i by intro i; ring]
      ring
    _ = _ := by rw [down_zero]; ring

private lemma FilePrivate_moment_BoundaryCore.up_one (k : ℕ) : up (1:R) k = up (0:R) k * ((k:R)+1) := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [show up (1:R) (k+1)=up (1:R) k*(1+k+1) from prod_range_succ _ _,
      show up (0:R) (k+1)=up (0:R) k*(0+k+1) from prod_range_succ _ _,ih]
    push_cast
    ring

private lemma FilePrivate_moment_BoundaryCore.zero_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    2*term 0 t u (k+1)=P t u (k+1)-P t u k := by
  obtain ⟨a,c⟩ := sides t u k hu
  rw [a,c]
  dsimp [term,H,b]
  rw [down_zero]
  ring

theorem zero_sum (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    2*(∑ k ∈ range (N+1), term 0 t u k)=1+P t u N := by
  induction N with
  | zero => norm_num [term,P,b,prodA,down,up,hu0]
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih (fun k h => hu k (by omega)),zero_step t u N (hu N (by omega))]
    ring

private def FilePrivate_moment_BoundaryCore.K (t x : R) : R :=
  -2*x^2*t+3*x^2+4*x*t^2-6*x*t+6*t^2+t

private def FilePrivate_moment_BoundaryCore.D (t : R) : R := 2*(1+4*t^2)

private def FilePrivate_moment_BoundaryCore.anti (t : R) (u : ℕ → R) (j : ℕ) : R :=
  (1-t)*K t ((j:R)+1)*H t u j

private lemma FilePrivate_moment_BoundaryCore.one_step (t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1+1)*((j+1:ℕ)+1:R)*(((j+1:ℕ)+1:R)^2+t)=u (j+1)) :
    D t * term 1 t u (j+1+1)=anti t u (j+1)-anti t u j := by
  have be := b_step t u (j+1) hu
  simp only [Nat.cast_add,Nat.cast_one] at be
  rw [term,up_one,down_one]
  rw [show u (j+1+1)*((1-t)*-t*prodA t j)*(up 0 (j+1+1)*((j+1+1:ℕ)+1:R)) =
    b u (j+1+1)*(1-t)*(-t)*prodA t j*((j+1+1:ℕ)+1:R) by dsimp [b]; ring]
  dsimp [anti,H,D,K]
  rw [show prodA t (j+1)=prodA t j*(((j:R)+1)^2-t) from prod_range_succ _ _,←be]
  push_cast
  ring

private lemma FilePrivate_moment_BoundaryCore.one_start (t : R) (u : ℕ → R) (hu0 : u 0=1)
    (hu : u 1*(1+t)=1) :
    D t*(term 1 t u 0+term 1 t u 1)= (1+t)*(3+2*t)+anti t u 0 := by
  simp only [D,term,down,up,anti,K,H,b,prodA,prod_range_zero,prod_range_one,hu0,
    Nat.cast_zero,zero_add,sub_zero,one_pow,mul_one]
  linear_combination (-6*t^2+5*t+1)*hu

theorem one_sum (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N+1, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    D t*(∑ k ∈ range (N+1+1), term 1 t u k)= (1+t)*(3+2*t)+anti t u N := by
  induction N with
  | zero =>
    have e := hu 0 (by omega)
    simp only [Nat.cast_zero,zero_add,mul_one,one_pow,hu0] at e
    simpa only [sum_range_succ,sum_range_zero,zero_add] using one_start t u hu0 e
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih (fun k h => hu k (by omega)),one_step t u N (hu (N+1) (by omega))]
    ring

theorem one_sum_end (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N+1, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k)
    (hN : (N:R)+1=-1) :
    2*(1+4*t^2)*(∑ k ∈ range (N+1+1), term 1 t u k) =
      (1+P t u (N+1))*(1+t)*(3+2*t) := by
  rw [←D,one_sum t u N hu0 hu]
  rw [(sides t u N (hu N (by omega))).1]
  dsimp only [anti,K]
  rw [hN]
  ring

end A362728.Deform.Boundary

end

/- moment.DeformedSeries -/
section


open Finset PowerSeries
namespace A362728.Deform

noncomputable def norm (p : ℕ) [Fact p.Prime] : ℕ → PowerSeries (ZMod p)
  | 0 => 1
  | j+1 => norm p j *
      ((((j : PowerSeries (ZMod p))+1)*(((j : PowerSeries (ZMod p))+1)^2+X))⁻¹)

@[simp] theorem norm_zero (p : ℕ) [Fact p.Prime] : norm p 0=1 := rfl

theorem norm_step {p j : ℕ} [Fact p.Prime] (hj : j+1 < p) :
    norm p (j+1)*((j : PowerSeries (ZMod p))+1)*
      (((j : PowerSeries (ZMod p))+1)^2+X)=norm p j := by
  have hn : (j : ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj
  rw [norm,mul_assoc,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hn]),mul_one]

noncomputable def row (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries (ZMod p) :=
  ∑ k ∈ range p, term (n : PowerSeries (ZMod p)) X (norm p) k

noncomputable def ratio (p : ℕ) [Fact p.Prime] (j : ℕ) : PowerSeries (ZMod p) :=
  ∏ i ∈ range j, ((((i : PowerSeries (ZMod p))+1)^2-X) *
    (((i : PowerSeries (ZMod p))+1)^2+X)⁻¹)

end A362728.Deform

end

/- moment.RatioJets -/
section


open Finset PowerSeries
namespace A362728.Deform
namespace FilePrivate_moment_RatioJets
end FilePrivate_moment_RatioJets
open FilePrivate_moment_RatioJets

private noncomputable def FilePrivate_moment_RatioJets.hs (p : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
  ∑ i ∈ range k, (((i : ZMod p)+1)^2)⁻¹

theorem ratio_step {p k : ℕ} [Fact p.Prime] (hk : k+1 < p) :
    ratio p (k+1) * (C (((k:ZMod p)+1)^2)+X) =
      ratio p k * (C (((k:ZMod p)+1)^2)-X) := by
  have hu : (k:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hk
  rw [ratio,prod_range_succ]
  simp only [map_pow,map_add,map_natCast,map_one]
  rw [mul_assoc,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hu]),mul_one]
  rfl

private theorem FilePrivate_moment_RatioJets.coeffs_ratio {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    coeff 0 (ratio p k)=1 ∧ coeff 1 (ratio p k)= -2*hs p k ∧
      coeff 2 (ratio p k)=2*(hs p k)^2 := by
  induction k with
  | zero => simp [ratio,hs,coeff_one]
  | succ k ih =>
    have ⟨z,l,q⟩ := ih (by omega)
    let a := ((k:ZMod p)+1)^2
    have ha : a ≠ 0 := by
      apply pow_ne_zero
      rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk
    have e : ratio p (k+1) * C a + ratio p (k+1) * X =
        ratio p k * C a - ratio p k * X := by
      simpa only [mul_add,mul_sub,a] using (ratio_step (p:=p) hk)
    have e0 := congrArg (coeff (R:=ZMod p) 0) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_zero_mul_X,add_zero,sub_zero,z,one_mul] at e0
    have z' : coeff 0 (ratio p (k+1))=1 := (mul_right_cancel₀ ha) (e0.trans (one_mul a).symm)
    have e1 := congrArg (coeff (R:=ZMod p) 1) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_succ_mul_X,z',z,l] at e1
    have hnext : hs p (k+1) = hs p k + a⁻¹ := by rw [hs, sum_range_succ]; rfl
    have l' : coeff 1 (ratio p (k+1))= -2*hs p (k+1) := by
      rw [hnext]
      apply mul_right_cancel₀ ha
      field_simp [ha] at e1 ⊢
      linear_combination e1
    have e2 := congrArg (coeff (R:=ZMod p) 2) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_succ_mul_X,l',l,q,hnext] at e2
    refine ⟨z',l',?_⟩
    rw [hnext]
    field_simp [ha] at e2 ⊢
    linear_combination e2

private theorem FilePrivate_moment_RatioJets.hs_full {p : ℕ} [pp : Fact p.Prime] (hp : 7 ≤ p) : hs p (p-1)=0 := by
  let f := fun x : ZMod p => (x^2)⁻¹
  have hr : (∑ i ∈ range p, f (i:ZMod p)) = ∑ x : ZMod p, f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h (i : Fin p) : (i.val : ZMod p)=ZMod.finEquiv p i := by
      cases p with
      | zero => exact (pp.out.ne_zero rfl).elim
      | succ _ => exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp_rw [h]
    exact (ZMod.finEquiv p).toEquiv.sum_comp f
  have hinv : (∑ x : ZMod p, f x) = ∑ x : ZMod p, x^2 := by
    let I : ZMod p ≃ ZMod p := ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩
    calc
      _ = ∑ x : ZMod p, x⁻¹ ^ 2 := sum_congr rfl (fun x _ => (inv_pow x 2).symm)
      _ = _ := I.sum_comp (fun x : ZMod p => x^2)
  have hz : ∑ x : ZMod p, x^2=0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using (show 2 < p-1 by omega))
  -- Split the range without rewriting the modulus of the residue field.
  have hcut : (∑ i ∈ range ((p-1)+1), f (i:ZMod p))=0 := by
    simpa only [show p-1+1=p by omega] using hr.trans (hinv.trans hz)
  rw [sum_range_succ'] at hcut
  simpa [hs,f] using hcut

theorem ratio_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 0 (ratio p (p-1))=1 ∧ coeff 1 (ratio p (p-1))=0 ∧ coeff 2 (ratio p (p-1))=0 := by
  simpa only [hs_full hp,mul_zero,zero_pow (by decide : 2≠0)] using
    (coeffs_ratio (p:=p) (p-1) (by omega))

end A362728.Deform

end

/- moment.Boundary -/
section


open Finset PowerSeries
namespace A362728.Deform
namespace FilePrivate_moment_Boundary
end FilePrivate_moment_Boundary
open FilePrivate_moment_Boundary

private theorem FilePrivate_moment_Boundary.product_agrees {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : j < p) :
    Boundary.P X (norm p) j=ratio p j := by
  induction j with
  | zero => simp [Boundary.P,Boundary.b,Boundary.prodA,up,ratio]
  | succ j ih =>
    have e := Boundary.P_step X (norm p) j (norm_step hj)
    have f := ratio_step (p:=p) (k:=j) hj
    simp only [map_pow,map_add,map_natCast,map_one] at f
    have hn : (j:ZMod p)+1 ≠ 0 := by
      rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hj
    have h : ((((j : PowerSeries (ZMod p))+1)^2+X) : PowerSeries (ZMod p)) ≠ 0 := by
      intro hz
      have bad := congrArg constantCoeff hz
      simp [hn] at bad
    apply mul_right_cancel₀ h
    rw [e,ih (by omega),f]

/-- Telescope the bottom boundary of the deformed binomial sum. -/
theorem lower_row_zero {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2*row p 0 = 1+ratio p (p-1) := by
  have h := Boundary.zero_sum X (norm p) (p-1) (norm_zero p)
    (fun j hj => norm_step (by omega))
  rw [show p-1+1=p by omega,product_agrees _ (by omega)] at h
  simpa only [row,Nat.cast_zero] using h

/-- A Gosper certificate gives the row at index one. -/
theorem lower_row_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2*(1+4*X^2)*row p 1 = (1+ratio p (p-1))*(1+X)*(3+2*X) := by
  have hpcast : (p : PowerSeries (ZMod p))=0 := by
    rw [←map_natCast (PowerSeries.C (R:=ZMod p)),ZMod.natCast_self,map_zero]
  have hn : ((p-2 : ℕ) : PowerSeries (ZMod p))+1=-1 := by
    rw [Nat.cast_sub (by omega : 2≤p),hpcast]; push_cast; ring
  have h := Boundary.one_sum_end X (norm p) (p-2) (norm_zero p)
    (fun j hj => norm_step (by omega)) hn
  rw [show p-2+1=p-1 by omega,show p-1+1=p by omega,product_agrees _ (by omega)] at h
  simpa only [row,Nat.cast_one] using h

/-- The quadratic coefficients of the first two deformed rows. -/
theorem lower_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 2 (row p 0) = 0 ∧ coeff 2 (row p 1) = -10 := by
  obtain ⟨r0,r1,r2⟩ := ratio_jets hp
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff _ _).mp (show ((2:ℕ):ZMod p)=0 from z))
  have cm (i a : ℕ) (f : PowerSeries (ZMod p)) :
      coeff i ((a:PowerSeries (ZMod p))*f)=(a:ZMod p)*coeff i f := by
    simpa only [map_natCast] using coeff_C_mul i f (a:ZMod p)
  have c2 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (2*f)=2*coeff i f := cm i 2 f
  have c3 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (3*f)=3*coeff i f := cm i 3 f
  have c5 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (5*f)=5*coeff i f := cm i 5 f
  have c8 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (8*f)=8*coeff i f := cm i 8 f
  constructor
  · have e := congrArg (coeff (R:=ZMod p) 2) (lower_row_zero hp)
    simpa [c2,r2,two] using e
  · let w := 1+ratio p (p-1)
    have w0 : coeff 0 w=2 := by dsimp [w]; rw [map_add,r0]; norm_num
    have w1 : coeff 1 w=0 := by simp [w,r1]
    have w2 : coeff 2 w=0 := by simp [w,r2]
    let y := row p 1
    have e : 2*y + 8*((y*X)*X)=3*w + 5*(w*X) + 2*((w*X)*X) := by
      dsimp only [y,w]; linear_combination lower_row_one hp
    have z := congrArg (coeff (R:=ZMod p) 0) e
    have q := congrArg (coeff (R:=ZMod p) 2) e
    simp only [map_add,c2,c3,c5,c8,coeff_zero_mul_X,coeff_succ_mul_X,w0,w1,w2] at z q
    apply mul_left_cancel₀ two
    change 2*coeff 2 y = _
    linear_combination q-4*z

end A362728.Deform

end

/- moment.UpperRows -/
section


open Finset PowerSeries
namespace A362728.Deform
namespace FilePrivate_moment_UpperRows
end FilePrivate_moment_UpperRows
open FilePrivate_moment_UpperRows

private lemma FilePrivate_moment_UpperRows.last_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((p-1:ℕ) : PowerSeries (ZMod p)) = -1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  simp
  rw [←map_natCast (PowerSeries.C (R:=ZMod p)), ZMod.natCast_self, map_zero]

private lemma FilePrivate_moment_UpperRows.penultimate_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((p-2:ℕ) : PowerSeries (ZMod p)) = -2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ p)]
  simp
  rw [←map_natCast (PowerSeries.C (R:=ZMod p)), ZMod.natCast_self, map_zero]

/-- At row −1 all positive-index summands have a zero rising factor. -/
theorem last_row {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : row p (p-1)=1 := by
  unfold row
  rw [last_cast hp, sum_eq_single 0]
  · simp [term,down,up]
  · intro k _ h
    have z : up (-1 : PowerSeries (ZMod p)) k = 0 := by
      unfold up
      apply prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero h) : 0∈range k)
      simp
    simp [term,z]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

/-- At row −2 only indices zero and one remain. -/
theorem penultimate_row {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    row p (p-2)*(1+X) = -3+2*(X : PowerSeries (ZMod p)) := by
  have hrow : row p (p-2) = 1 + norm p 1 * (4-X)*(-1) := by
    unfold row
    rw [penultimate_cast hp]
    have cut : (∑ k ∈ range p, term (-2) X (norm p) k) =
        ∑ k ∈ range 2, term (-2) X (norm p) k := by
      symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k _ h
      have hk : 1<k := by simp only [mem_range] at h; omega
      have z : up (-2 : PowerSeries (ZMod p)) k = 0 := by
        unfold up
        apply prod_eq_zero (mem_range.mpr hk : 1∈range k)
        norm_num
      simp [term,z]
    rw [cut]
    simp only [sum_range_succ, sum_range_zero, zero_add, term, down, up,prod_range_zero,
      prod_range_one, Nat.cast_zero, sub_zero, add_zero, norm_zero, mul_one]
    ring
  have u := norm_step (p:=p) (j:=0) (by omega)
  simp only [Nat.cast_zero,zero_add,mul_one,one_pow,norm_zero] at u
  rw [hrow]
  linear_combination (X-4)*u

theorem upper_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 2 (row p (p-2)) = -5 ∧ coeff 2 (row p (p-1)) = 0 := by
  have e : row p (p-2) + row p (p-2)*X = -C (3:ZMod p)+C (2:ZMod p)*X := by
    simpa only [mul_add,mul_one,map_ofNat] using (penultimate_row hp)
  have z := congrArg (coeff (R:=ZMod p) 0) e
  have l := congrArg (coeff (R:=ZMod p) 1) e
  have q := congrArg (coeff (R:=ZMod p) 2) e
  simp only [map_add,map_neg,coeff_zero_mul_X,coeff_succ_mul_X,coeff_C] at z l q
  norm_num at z l q
  constructor
  · linear_combination q-l+z
  · rw [last_row hp]; simp

end A362728.Deform

end

/- moment.InteriorCoeff -/
section


open Finset Polynomial
namespace A362728.Deform

variable {R S : Type*} [CommRing R] [CommRing S]

theorem up_nat (n k : ℕ) : up (n:R) k =
    (k.factorial:R) * ((n+k).choose k : R) := by
  have h := congrArg (fun m : ℕ => (m:R)) (Nat.ascFactorial_eq_factorial_mul_choose n k)
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_mul] at h
  unfold up
  rw [← h]
  apply prod_congr rfl
  intro i hi
  push_cast
  ring

theorem down_zero (n k : ℕ) : down (n:R) 0 k =
    ((k.factorial:R)*(n.choose k:R))^2 := by
  have h (d : ℕ) : (∏ j ∈ range d, ((n:R)-j)) = (descPochhammer R d).eval (n:R) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [prod_range_succ,ih,descPochhammer_succ_right]
      simp
  unfold down
  simp only [sub_zero,prod_pow, h,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

theorem down_project_zero (m : R →+* S) {t : R} (ht : m t=0) (n k : ℕ) :
    m (down (n:R) t k) = ((k.factorial:S)*(n.choose k:S))^2 := by
  rw [← down_zero]
  simp [down,ht,map_prod]

theorem term_project_zero (m : R →+* S) {t : R} (ht : m t=0) (u : ℕ→R) (n k : ℕ)
    (hu : m (u k) * (k.factorial:S)^3=1) :
    m (term (n:R) t u k) = (n.choose k:S)^2 * ((n+k).choose k:S) := by
  rw [term,map_mul,map_mul,down_project_zero m ht,up_nat,map_mul,map_natCast,map_natCast]
  linear_combination ((n.choose k:S)^2 * ((n+k).choose k:S)) * hu

theorem normalization_project_zero (m : R →+* S) {t : R} (ht : m t=0)
    (u : ℕ→R) {N : ℕ} (hu0 : m (u 0) = 1)
    (hu : ∀ j<N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) {k : ℕ} (hk : k ≤ N) :
    m (u k) * (k.factorial:S)^3 = 1 := by
  induction k with
  | zero => simpa using hu0
  | succ k ih =>
    have h := congrArg m (hu k (by omega))
    simp only [map_mul,map_add,map_pow,map_natCast,map_one,ht,add_zero] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
    calc
      _ = (m (u (k+1))*((k:S)+1)*((k:S)+1)^2)*(k.factorial:S)^3 := by ring
      _ = _ := by rw [h,ih (by omega)]

end A362728.Deform

end

/- moment.RowValues -/
section


open Finset PowerSeries
namespace A362728.Deform

theorem row_constant {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    constantCoeff (row p n) = (aperyZetaTwo n : ZMod p) := by
  unfold row aperyZetaTwo
  push_cast
  rw [map_sum]
  calc
    _ = ∑ k ∈ range p, (n.choose k : ZMod p)^2 * ((n+k).choose k : ZMod p) := by
      apply sum_congr rfl
      intro k hk
      apply term_project_zero (PowerSeries.constantCoeff (R:=ZMod p)) PowerSeries.constantCoeff_X (norm p) n k
      apply normalization_project_zero (PowerSeries.constantCoeff (R:=ZMod p)) PowerSeries.constantCoeff_X (norm p) (N:=p-1)
      · simp
      · intro j hj
        exact norm_step (by omega)
      · have := mem_range.mp hk
        omega
    _ = _ := by
      apply Eq.symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k hk hcut
      simp only [mem_range] at hcut
      simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem row_equation {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hlt : n+1 < p) :
    ca (C (n:ZMod p)) X * row p (n+1) =
      cb (C (n:ZMod p)) X * row p n + cc (C (n:ZMod p)) X * row p (n-1) := by
  let : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have h := recurrence (n:PowerSeries (ZMod p)) X (norm p) (p-1)
    (fun j hj => norm_step (by omega)) (last_zero hn (by omega : n<p) X (norm p))
  simpa only [row, map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn,
    show p-1+1=p by omega] using h

end A362728.Deform

end

/- moment.RowJet -/
section


open PowerSeries
namespace A362728.Deform

/-- Extracting the quadratic coefficient of the deformed recurrence gives
the inhomogeneous recurrence whose alternating Wronskian is the moment. -/
theorem row_second {K : Type*} [Field K] (x : K) (hx : x≠0) (hx1 : x+1≠0)
    (a b c : PowerSeries K)
    (hr : ca (C x) X * a = cb (C x) X * b + cc (C x) X * c) :
    (x+1)^2*coeff 2 a - (11*x*(x+1)+3)*coeff 2 b - x^2*coeff 2 c =
      -(4/(x+1)^2*constantCoeff a -
        2*(1/(x+1)^2+1/x^2)*constantCoeff b + 1/x^2*constantCoeff c) := by
  let d := x^2*(x+1)^3
  have hd : d≠0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx1)
  have hA : ca (C x) X = C (d*(x+1)^2)+C (4*x^2*(x+1))*X^2 := by
    simp [ca,d,map_mul,map_pow,map_add,map_ofNat]; ring
  have hB : cb (C x) X = C (d*(11*x*(x+1)+3))+C (2*((x+1)^3+x^2*(x+1)))*X^2 := by
    simp [cb,d,map_mul,map_pow,map_add,map_ofNat]; ring
  have hC : cc (C x) X = C (d*x^2)+C (-(x+1)^3)*X^2 := by
    simp [cc,d,map_mul,map_pow,map_add]; ring
  have hh := congrArg (fun F : PowerSeries K => coeff 2 F) hr
  simp only [hA,hB,hC,add_mul,mul_assoc,map_add,coeff_C_mul] at hh
  have shift (f : PowerSeries K) : coeff 2 (X^2*f) = constantCoeff f := by
    exact (coeff_X_pow_mul f 2 0).trans (coeff_zero_eq_constantCoeff_apply _)
  simp only [shift] at hh
  have ea : 4*x^2*(x+1) = d*(4/(x+1)^2) := by
    dsimp [d]; field_simp
  have eb : 2*((x+1)^3+x^2*(x+1)) = d*(2*(1/(x+1)^2+1/x^2)) := by
    dsimp [d]; field_simp; ring
  have ec : -(x+1)^3 = -(d*(1/x^2)) := by
    dsimp [d]; field_simp

  apply (mul_left_cancel₀ hd)
  linear_combination hh - constantCoeff a * ea + constantCoeff b * eb + constantCoeff c * ec

end A362728.Deform

end

/- wz.Reflection -/
section


open Finset Polynomial
namespace A362728.Reflection
namespace FilePrivate_wz_Reflection
end FilePrivate_wz_Reflection
open FilePrivate_wz_Reflection

private abbrev FilePrivate_wz_Reflection.P2 (R : Type*) [CommRing R] := Polynomial (Polynomial R)

private noncomputable def FilePrivate_wz_Reflection.diag₂ {R : Type*} [CommRing R] (n : ℕ) (F : P2 R) : R :=
  (F.coeff n).coeff n

private lemma FilePrivate_wz_Reflection.diag_sep {R : Type*} [CommRing R] (n h m i j : ℕ) (c : R)
    (hi : i ≤ n) (hj : j ≤ n) :
    diag₂ n (C (C c * ((1+X)^h * X^i)) * ((1+X)^m * X^j)) =
      c * (h.choose (n-i) : R) * (m.choose (n-j) : R) := by
  simp only [diag₂, coeff_C_mul, coeff_mul_X_pow', if_pos hi, if_pos hj, coeff_one_add_X_pow,
    Polynomial.coeff_mul_natCast]

/-- The signed and unsigned binomial sums are two expansions of the same
diagonal coefficient of a bivariate polynomial. -/
theorem signed_sum (R : Type*) [CommRing R] (n : ℕ) :
    (∑ k ∈ range (n+1),
      (-1 : R)^k * (n.choose k : R) * ((n+k).choose k : R)^2) =
        (-1 : R)^n * (aperyZetaTwo n : R) := by
  let x : P2 R := C X
  let y : P2 R := X
  let W := (1+x)*(1+y)
  let H := W^n * ((1+x)+y)^n
  have alt : W^n * ((-W)+(x*y))^n = (-1)^n * H := by
    have e : (-W)+(x*y) = (-1)*((1+x)+y) := by dsimp [W]; ring
    rw [e, mul_pow (-1)]; dsimp only [H]; ring
  have dist (A B F : P2 R) : diag₂ n (F*(A+B)^n) =
      ∑ k ∈ range (n+1), diag₂ n (F*(A^k*B^(n-k)*(n.choose k : P2 R))) := by
    simp only [add_pow, mul_sum, diag₂, finsetSum_coeff]
  have left : diag₂ n (W^n*((-W)+(x*y))^n) =
      ∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*((n+k).choose k:R)^2 := by
    rw [dist]; apply sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hh := diag_sep (R:=R) n (n+k) (n+k) (n-k) (n-k)
      ((-1:R)^k*(n.choose k:R)) (by omega) (by omega)
    rw [show n-(n-k)=k by omega] at hh
    convert hh using 1
    · congr 1
      rw [show -W = (-1)*W by ring]
      dsimp [W,x,y]
      simp only [map_mul, map_add, map_pow, map_one, map_neg, map_natCast, pow_add, mul_pow]
      ring
    · ring
  have right : diag₂ n H = (aperyZetaTwo n:R) := by
    dsimp only [H]; rw [dist]; simp only [aperyZetaTwo, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    apply sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hh := diag_sep (R:=R) n (n+k) n 0 (n-k) (n.choose k:R) (by omega) (by omega)
    rw [Nat.sub_zero, show n-(n-k)=k by omega, Nat.choose_symm_add] at hh
    convert hh using 1
    · congr 1
      dsimp [W,x,y]
      simp only [map_mul, map_add, map_pow, map_one, map_natCast, pow_add, mul_pow, pow_zero]
      ring
    · ring
  rw [← left, alt, ← right]
  rw [show ((-1 : P2 R)^n) = C (C ((-1:R)^n)) by simp]
  simp only [diag₂, coeff_C_mul]

private lemma FilePrivate_wz_Reflection.lower_step {R : Type*} [CommRing R] (n k : ℕ) :
    (n.choose (k+1) : R) * ((k:R)+1) = ((n:R)-k) * (n.choose k:R) := by
  by_cases h : k ≤ n
  · have e := congrArg (fun j : ℕ => (j : R)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    simpa only [mul_comm] using e
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),
      Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

private lemma FilePrivate_wz_Reflection.complement {p : ℕ} [Fact p.Prime] (a b : ℕ) (hab : a+b+1=p)
    (k : ℕ) (hk : k < p) :
    (a.choose k : ZMod p) = (-1)^k*((b+k).choose k : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hs : (a : ZMod p)+(b : ZMod p)+1=0 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) hab
    have hn : ((k+1:ℕ):ZMod p) ≠ 0 := by
      exact fun e => Nat.not_dvd_of_pos_of_lt (by omega) hk
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have hu := congrArg (fun j : ℕ => (j : ZMod p)) (Nat.add_one_mul_choose_eq (b+k) k)
    push_cast at hu
    apply mul_right_cancel₀ hn
    push_cast
    rw [lower_step, h, pow_succ]
    rw [show b+(k+1)=b+k+1 by omega]
    calc
      _ = (-1:ZMod p)^k * (-((b:ZMod p)+k+1) * ((b+k).choose k : ZMod p)) := by
        rw [show (a:ZMod p)-k = -((b:ZMod p)+k+1) by linear_combination hs]; ring
      _ = _ := by linear_combination -(-1:ZMod p)^k * hu

private lemma FilePrivate_wz_Reflection.sign_sq (R : Type*) [CommRing R] (k : ℕ) : ((-1:R)^k)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- Reflection of the finite Apéry row across its midpoint in characteristic p. -/
theorem apery_reflect {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (aperyZetaTwo (p-1-n) : ZMod p) = (-1)^n * (aperyZetaTwo n : ZMod p) := by
  let a := p-1-n
  have h : a+n+1=p := by dsimp [a]; omega
  have h' : n+a+1=p := by omega
  let f (k : ℕ) : ZMod p := (a.choose k : ZMod p)^2 *((a+k).choose k : ZMod p)
  let g (k : ℕ) : ZMod p := (-1)^k*(n.choose k : ZMod p)*((n+k).choose k:ZMod p)^2
  have hfg (k : ℕ) (hk : k < p) : f k = g k := by
    have u := complement a n h k hk
    have v := complement n a h' k hk
    have hs := sign_sq (ZMod p) k
    dsimp only [f,g]; rw [u, v]; ring
  have he (k : ℕ) (hk : k∈range p) (ha : k∉range (a+1)) : f k = 0 := by
    simp only [mem_range] at ha
    simp [f, Nat.choose_eq_zero_of_lt (show a<k by omega)]
  have he' (k : ℕ) (hk : k∈range p) (ha : k∉range (n+1)) : g k = 0 := by
    simp only [mem_range] at ha
    simp [g, Nat.choose_eq_zero_of_lt (show n<k by omega)]
  calc
    _ = ∑ k ∈ range (a+1), f k := by simp [a, aperyZetaTwo, f]
    _ = ∑ k ∈ range p, f k := sum_subset (range_subset_range.mpr (by omega)) he
    _ = ∑ k ∈ range p, g k := sum_congr rfl (fun k hk => hfg k (mem_range.mp hk))
    _ = ∑ k ∈ range (n+1), g k := (sum_subset (range_subset_range.mpr (by omega)) he').symm
    _ = _ := signed_sum (ZMod p) n

/-- The reflected product of raw digits uses only neighboring Apéry numbers. -/
theorem raw_pair {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0<k) (hkp : k<p) :
    25 * Harmonic.raw p k * Harmonic.raw p (p-k) =
      (-1 : ZMod p)^(k-1) *
      (2*(aperyZetaTwo k : ZMod p)-(aperyZetaTwo (k-1) : ZMod p)) *
      ((aperyZetaTwo k : ZMod p)+2*(aperyZetaTwo (k-1) : ZMod p)) := by
  have raw_eq (j : ℕ) (hj : 0<j) :
      5 * Harmonic.raw p j = 2*(aperyZetaTwo j : ZMod p)-(aperyZetaTwo (j-1) : ZMod p) := by
    have h := congrArg (fun a : ℕ => (a : ZMod p)) (five_mul_a108628 (j-1))
    rw [show j-1+1=j by omega] at h
    push_cast at h
    dsimp only [Harmonic.raw]
    linear_combination h
  have r := apery_reflect (p:=p) k hkp
  have r' := apery_reflect (p:=p) (k-1) (by omega)
  rw [show p-1-k=p-k-1 by omega] at r
  rw [show p-1-(k-1)=p-k by omega] at r'
  have e : (-1:ZMod p)^k = -((-1:ZMod p)^(k-1)) := by
    calc (-1:ZMod p)^k = (-1)^(k-1+1) := congrArg _ (by omega : k=k-1+1)
         _ = _ := by rw [pow_succ]; ring
  calc
    _ = (5*Harmonic.raw p k)*(5*Harmonic.raw p (p-k)) := by ring
    _ = _ := by rw [raw_eq k hk, raw_eq (p-k) (by omega), r, r', e]; ring

theorem reflected_moment {p : ℕ} [Fact p.Prime] :
    25 * Harmonic.depleted p (Harmonic.raw p) 1 =
      ∑ k ∈ range p, (-1 : ZMod p)^(k-1) *
        (2*(aperyZetaTwo k : ZMod p)-(aperyZetaTwo (k-1) : ZMod p)) *
        ((aperyZetaTwo k : ZMod p)+2*(aperyZetaTwo (k-1) : ZMod p)) / (k:ZMod p)^2 := by
  simp only [Harmonic.depleted, mul_one, mul_sum]; apply sum_congr rfl
  intro k hkp
  by_cases hz : k=0
  · simp [hz]
  · rw [mul_div_assoc', ← mul_assoc, raw_pair (Nat.pos_of_ne_zero hz) (mem_range.mp hkp)]

end A362728.Reflection

end

/- finitefield.MidRec -/
section


open Finset

namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec

private def FilePrivate_finitefield_MidRec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem FilePrivate_finitefield_MidRec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def FilePrivate_finitefield_MidRec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

end A362728.MidRec

end

/- moment.Green -/
section


open Finset

namespace A362728.Green
namespace FilePrivate_moment_Green
end FilePrivate_moment_Green
open FilePrivate_moment_Green

abbrev B (p n : ℕ) : ZMod p := aperyZetaTwo n

/-- The inhomogeneous equation for the first surviving deformation coefficient. -/
def recurrence (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : Prop :=
  ((n:ZMod p)+1)^2 * v (n+1) - (11*n*(n+1)+3 : ZMod p)*v n -
    (n:ZMod p)^2 * v (n-1) =
    -(4*B p (n+1) / ((n:ZMod p)+1)^2 -
      2*B p n * (1/((n:ZMod p)+1)^2 + 1/(n:ZMod p)^2) +
      B p (n-1)/(n:ZMod p)^2)

private def FilePrivate_moment_Green.weight (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  (-1:ZMod p)^(n-1) * (2*B p n - B p (n-1)) *
    (B p n + 2*B p (n-1)) / (n:ZMod p)^2

private def FilePrivate_moment_Green.boundary (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  (-1:ZMod p)^n * (n:ZMod p)^2 * (B p (n-1)*v n-B p n*v (n-1)) -
    (-1:ZMod p)^(n-1) * (4*B p (n-1)*B p n-2*B p (n-1)^2)/(n:ZMod p)^2

/-- A Green identity for one interior index. The second term of the boundary
is the forward-index part of the inhomogeneous equation. -/
private theorem FilePrivate_moment_Green.green_step {p k : ℕ} [Fact p.Prime] (v : ℕ → ZMod p) (hv : recurrence p v (k+1)) :
    weight p (k+1) = boundary p v (k+1+1) - boundary p v (k+1) := by
  have hb := congrArg (fun t : ℕ => (t:ZMod p)) (MidRec.apery_recurrence k)
  push_cast at hb
  change ((k:ZMod p)+2)^2 * B p (k+2) =
    (11*((k:ZMod p)+1)^2+11*(k+1)+3)*B p (k+1) + ((k:ZMod p)+1)^2*B p k at hb
  dsimp only [recurrence] at hv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] at hv
  unfold weight boundary
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (-1:ZMod p),
    div_eq_mul_inv]
  linear_combination -((-1:ZMod p)^k) * (B p (k+1) * hv - v (k+1)*hb)

/-- A solution of the scalar deformation recurrence with these four boundary
values proves the original first moment at every prime at least seven. -/
theorem moment_of_recurrence {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (v : ℕ → ZMod p) (v0 : v 0=0) (v1 : v 1 = -10)
    (vh : v (p-2) = -5) (ve : v (p-1)=0)
    (hrec : ∀ n : ℕ, 0<n → n+1<p → recurrence p v n) :
    Harmonic.depleted p (Harmonic.raw p) 1 = 0 := by
  have b0 : B p 0=1 := by simp [B,aperyZetaTwo]
  have b1 : B p 1=3 := by
    change (aperyZetaTwo 1 : ZMod p)=3
    rw [show aperyZetaTwo 1=3 by decide +kernel]; norm_num
  have be : B p (p-1)=1 := by
    simpa only [Nat.sub_zero,pow_zero,one_mul,b0] using
      (Reflection.apery_reflect (p:=p) 0 (by omega))
  have bh : B p (p-2) = -3 := by
    have h := Reflection.apery_reflect (p:=p) 1 (by omega)
    rw [show p-1-1=p-2 by omega] at h
    change B p (p-2) = _ * B p 1 at h
    simpa only [pow_one,b1,neg_one_mul] using h
  have hsg : (-1:ZMod p)^(p-1)=1 := by
    obtain ⟨t,ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact (show Even (p-1) from ⟨t,by omega⟩).neg_one_pow
  have hsg' : (-1:ZMod p)^(p-2) = -1 := by
    obtain ⟨t,ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact (show Odd (p-2) from ⟨t-1,by omega⟩).neg_one_pow
  have hc : ((p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1≤p)]; simp
  have lo : boundary p v 1 = 0 := by
    norm_num [boundary, v0, v1, b0, b1]
  have hi : boundary p v (p-1) = -25 := by
    simp only [boundary, show p-1-1=p-2 by omega,hsg,hsg',hc,bh,be,ve,vh]
    norm_num
  have last : weight p (p-1)=25 := by
    simp only [weight, show p-1-1=p-2 by omega,hsg',hc,bh,be]
    norm_num
  have bulk : (∑ k ∈ range (p-2), weight p (k+1)) = -25 := by
    calc
      _ = ∑ k ∈ range (p-2), (boundary p v (k+1+1) - boundary p v (k+1)) := by
        apply sum_congr rfl
        intro k hk
        have hl := mem_range.mp hk
        exact green_step v (hrec (k+1) (by omega) (by omega))
      _ = boundary p v (p-2+1)-boundary p v 1 := sum_range_sub (fun k => boundary p v (k+1)) _
      _ = _ := by rw [show p-2+1=p-1 by omega,hi,lo,sub_zero]
  have res := Reflection.reflected_moment (p:=p)
  change 25*Harmonic.depleted p (Harmonic.raw p) 1 = ∑ k ∈ range p, weight p k at res
  have total : (∑ k ∈ range p, weight p k)=0 := by
    calc
      _ = (∑ k ∈ range (p-1+1), weight p k) := by rw [show p-1+1=p by omega]
      _ = (∑ k ∈ range (p-1), weight p (k+1)) + weight p 0 := sum_range_succ' _ _
      _ = (∑ k ∈ range (p-2), weight p (k+1)) + weight p (p-1) := by
        simp only [weight, Nat.cast_zero, zero_pow (by decide : 2≠0), div_zero,add_zero]
        conv_lhs => rw [show p-1=p-2+1 by omega,sum_range_succ]
        rw [show p-2+1=p-1 by omega]
      _ = _ := by rw [bulk,last]; ring
  rw [total] at res
  have h5 : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ):ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact (mul_eq_zero.mp res).resolve_left (by
    rw [show (25:ZMod p)=5^2 by norm_num]; exact pow_ne_zero _ h5)

end A362728.Green

end

/- moment.RowInterior -/
section


open PowerSeries
namespace A362728.Deform

theorem row_interior {p : ℕ} [Fact p.Prime] (_hp : 7 ≤ p) (n : ℕ)
    (hn : 0 < n) (hnp : n+1 < p) :
    Green.recurrence p (fun i => coeff 2 (row p i)) n := by
  have hx : (n:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt hn (by omega))
  have hx1 : (n:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hnp)
  have hh := row_second (n:ZMod p) hx hx1 (row p (n+1)) (row p n) (row p (n-1)) (row_equation hn hnp)
  rw [row_constant hnp,row_constant (by omega : n<p),row_constant (by omega : n-1<p)] at hh
  unfold Green.recurrence Green.B
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination hh

end A362728.Deform

end

/- moment.UniversalMoment -/
section


open Finset PowerSeries OMA.S_oeis_a362728

namespace A362728

/-- The first A362728 harmonic moment vanishes in the prime field.
The k=0 term is zero under the field convention for division by zero. -/
theorem first_moment_zero {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (∑ k ∈ range p, (A108628 (k-1) : ZMod p) * (A108628 (p-k-1) : ZMod p)
      / (k:ZMod p)^2) = 0 := by
  obtain ⟨v0,v1⟩ := Deform.lower_jets hp
  obtain ⟨vhi,vend⟩ := Deform.upper_jets hp
  simpa only [Harmonic.depleted,Harmonic.raw,mul_one] using
    Green.moment_of_recurrence hp (fun n => coeff 2 (Deform.row p n)) v0 v1 vhi vend
      (fun n hn hnp => Deform.row_interior hp n hn hnp)

/-- The same identity with each denominator explicitly indexed from 1 to p-1. -/
theorem first_moment_zero_Ico {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (∑ k ∈ Ico 1 p, (A108628 (k-1) : ZMod p) * (A108628 (p-k-1) : ZMod p)
      / (k:ZMod p)^2) = 0 := by
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ p), first_moment_zero hp]
  simp

end A362728

end

/- heighttwo.defect.Cartier -/
section


open PowerSeries Finset

namespace A362728.HeightTwo

noncomputable def sectionZero (p : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => coeff (p*k) A

theorem coeff_sectionZero (p k : ℕ) (A : PowerSeries ℚ) :
    coeff k (sectionZero p A) = coeff (p*k) A := coeff_mk _ _

theorem sectionZero_add (p : ℕ) (A B : PowerSeries ℚ) :
    sectionZero p (A+B) = sectionZero p A + sectionZero p B := by
  ext k
  simp only [coeff_sectionZero,map_add]

theorem sectionZero_C_mul (p : ℕ) (a : ℚ) (A : PowerSeries ℚ) :
    sectionZero p (C a * A) = C a * sectionZero p A := by
  ext k
  simp only [coeff_sectionZero,coeff_C_mul]

theorem sectionZero_expand_mul {p : ℕ} (hp : 0 < p) (A B : PowerSeries ℚ) :
    sectionZero p (expand p hp.ne' A * B) = A * sectionZero p B := by
  ext m
  simp only [coeff_sectionZero,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_of_injOn (fun i => p*i)
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_left hp hij
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp hi))))
  · intro j hj hnot
    have hnd : ¬ p ∣ j := by
      rintro ⟨i,rfl⟩
      apply hnot
      refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (mem_range.mp hj)) hp
    rw [coeff_expand_of_not_dvd _ _ _ hnd,zero_mul]
  · intro i hi
    rw [coeff_expand_mul,← Nat.mul_sub]

/-- Every coefficient has p-adic valuation at least t. -/
def bound (p : ℕ) [Fact p.Prime] (t : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∀ k, padicNorm p (coeff k A) ≤ (p:ℚ)^(-(t:ℤ))

theorem bound_add {p t : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (a : bound p t A) (b : bound p t B) : bound p t (A+B) := by
  intro k
  rw [map_add]
  exact padicNorm.nonarchimedean.trans (max_le (a k) (b k))

theorem bound_mul {p s t : ℕ} [pp : Fact p.Prime] {A B : PowerSeries ℚ}
    (a : bound p s A) (b : bound p t B) : bound p (s+t) (A*B) := by
  intro k
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  rw [coeff_mul,Nat.cast_add,neg_add,zpow_add₀ hp]
  apply padicNorm.sum_le' _ (by positivity)
  intro i hi
  rw [padicNorm.mul]
  exact mul_le_mul (a i.1) (b i.2) (padicNorm.nonneg _) (by positivity)

theorem bound_weaken {p s t : ℕ} [pp : Fact p.Prime] {A : PowerSeries ℚ}
    (a : bound p s A) (h : t ≤ s) : bound p t A := fun k =>
  (a k).trans (zpow_le_zpow_right₀ (by exact_mod_cast pp.out.one_le) (neg_le_neg (by exact_mod_cast h)))

theorem bound_sectionZero {p t : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (a : bound p t A) : bound p t (sectionZero p A) := by
  intro k
  rw [coeff_sectionZero]
  exact a (p*k)

theorem bound_C_nat_scale {p : ℕ} [pp : Fact p.Prime] (a : ℕ) (s : ℕ)
    (q : ℚ) (hq : padicNorm p q ≤ 1) :
    bound p s (C ((p:ℚ)^s * a * q)) := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast pp.out.pos
  rintro (_|k)
  · rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_C,padicNorm.mul,padicNorm.mul,
      IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime,
      zpow_neg,zpow_natCast,inv_pow]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (padicNorm.of_nat a) (by positivity :
      0 ≤ (p:ℚ)⁻¹^s)) hq (padicNorm.nonneg _) (by positivity)
  · simp only [coeff_C,Nat.succ_ne_zero,if_false,padicNorm.zero]
    exact (zpow_pos hp _).le

end A362728.HeightTwo

end

/- heighttwo.defect.RawBounds -/
section


open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex

namespace A362728.HeightTwo
namespace FilePrivate_heighttwo_defect_RawBounds
end FilePrivate_heighttwo_defect_RawBounds
open FilePrivate_heighttwo_defect_RawBounds

private theorem FilePrivate_heighttwo_defect_RawBounds.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
    padicNorm p (coeff (p*j) (defect p pp.out)) ≤ (padicNorm p ((p*j : ℕ):ℚ))^2 := by
  let k := p*j
  have hk : 0<k := Nat.mul_pos pp.out.pos hj
  have hpk : p ∣ k := dvd_mul_right _ _
  have hv := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m*p^(r+1) := by rwa [hr,mul_comm] at hm
  have hmpos : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hkm; omega
  have hdiv : k/p=m*p^r := by
    rw [hkm,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pp.out.pos]
  have hdj : k/p=j := Nat.mul_div_cancel_left _ pp.out.pos
  have hraw : (p:ℤ)^(3*(r+1)) ∣ (A108628 (k-1):ℤ) - (A108628 (j-1):ℤ) := by
    rw [←hdj,hdiv,hkm]
    exact A362728Cubic.raw_cubic pp.out (by omega) hmpos r
  have hrawnorm : padicNorm p ((A108628 (k-1):ℚ)-A108628 (j-1)) ≤
      (p:ℚ)^(-(3*(r+1):ℕ):ℤ) := by
    simpa using (padicNorm.dvd_iff_norm_le (p:=p)).mp hraw
  have heq : coeff (p*j) (defect p pp.out) = ((A108628 (k-1):ℚ)-A108628 (j-1)) / k := by
    rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,if_neg hk.ne',if_neg hj.ne']
  rw [heq,padicNorm.div]
  change _ / padicNorm p (k:ℚ) ≤ (padicNorm p (k:ℚ))^2
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  apply (div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq)))).mpr
  apply hrawnorm.trans_eq
  rw [←pow_succ,padicNorm.eq_zpow_of_nonzero hkq,padicValRat.of_nat,hr]
  rw [←zpow_natCast ((p:ℚ)^(-(↑(r+1):ℤ))) 3,←zpow_mul]
  congr 1
  push_cast
  ring

theorem defect_section_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 2 (sectionZero p (defect p pp.out)) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,defect_zero,padicNorm.zero]
    positivity
  rw [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.pos_of_ne_zero h)).trans
  rw [Nat.cast_mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime,mul_pow]
  have hj := pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) j) 2
  simpa [zpow_neg] using mul_le_mul_of_nonneg_left hj (sq_nonneg ((p:ℚ)⁻¹))

theorem defect_double_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 4 (sectionZero p (sectionZero p (defect p pp.out))) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,
      defect_zero,padicNorm.zero]
    positivity
  simp only [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.mul_pos pp.out.pos (Nat.pos_of_ne_zero h))).trans
  rw [Nat.cast_mul,Nat.cast_mul,padicNorm.mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime]
  have hj := pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) j) 2
  calc
    _ = ((p:ℚ)⁻¹)^4 * (padicNorm p (j:ℚ))^2 := by ring
    _ ≤ ((p:ℚ)⁻¹)^4 * 1^2 := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by simp [zpow_neg]

theorem square_section_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 1 (sectionZero p (defect p pp.out ^2)) := by
  intro k
  rw [coeff_sectionZero]
  have hm : Harmonic.depleted p (Harmonic.raw p) 1=0 := by
    simpa only [Harmonic.depleted,Harmonic.raw,mul_one] using A362728.first_moment_zero hp7
  simpa only [Nat.cast_one,zpow_neg_one] using (residue_square_all hp7 k).mpr (by
    rw [Harmonic.a108628_depleted_factor,hm,mul_zero])

end A362728.HeightTwo

end

/- heighttwo.defect.FirstOrder -/
section


open PowerSeries A362728Taylor

namespace A362728.HeightTwo

theorem first_order {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E V F : PowerSeries ℚ) (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1) :
    ∃ R : PowerSeries ℚ, bound p 2 R ∧
      E^(n*p) = expand p pp.out.ne_zero (E^n) * (1+C ((n:ℚ)*p)*F+R) := by
  let x : ℚ := (n:ℚ)*p
  let U := rescale x (exp ℚ)
  let A : PowerSeries ℚ := U - (1+C x*X)
  let D : PowerSeries ℚ := U - (1+C x*X+C (x^2/2)*X^2)
  have hd : bound p 3 D := by
    intro k
    simpa only [D,U,x,pow_one,mul_one,Nat.cast_mul] using tail_series_bound (p:=p) (n:=n) (r:=1)
      hp7 hn (by decide) k
  have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : padicNorm p (1/2:ℚ) ≤ 1 := by rw [padicNorm.div,padicNorm.one,two]; norm_num
  have hx2 : bound p 2 (C (x^2/2)*X^2) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 2 _ hhalf
    rw [show (p:ℚ)^2*(n^2:ℕ)*(1/2)=x^2/2 by dsimp [x]; push_cast; ring] at h
    have hX : bound p 0 (X^2) := by
      intro k
      rw [coeff_X_pow]
      split_ifs <;> simp [padicNorm.zero]
    exact bound_mul (p:=p) (s:=2) (t:=0) (A:=C (x^2/2)) (B:=X^2) h hX
  have ha : bound p 2 A := by
    rw [show A=D+C (x^2/2)*X^2 by dsimp [A,D]; ring]
    exact bound_add (bound_weaken hd (by decide)) hx2
  have hs : HasSubst F := HasSubst.of_constantCoeff_zero f0
  refine ⟨A.subst F,fun k => subst_bound hs (by positivity) ha fint k, ?_⟩
  have ef := factor_powers pp.out.ne_zero E V F hE e0 hF f0 n
  rw [Nat.mul_comm p n,Nat.cast_mul] at ef
  rw [ef]
  congr 1
  dsimp only [A]
  rw [subst_sub hs,subst_add hs,subst_mul hs,subst_X hs]
  simp [←coe_substAlgHom hs,U,x]

end A362728.HeightTwo

end

/- heighttwo.defect.Residual -/
section


open PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728

namespace A362728.HeightTwo

noncomputable def kernel (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((p:ℚ)^2)⁻¹ * sectionZero p (F*sectionZero p F) +
  C (1/(2*(p:ℚ))) * sectionZero p (sectionZero p (F^2))

theorem kernel_coeff (p m : ℕ) (F : PowerSeries ℚ) :
    coeff m (kernel p F) = ((p:ℚ)^2)⁻¹ *
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p*m), coeff ij.1 F * coeff (p*ij.2) F) +
      1/(2*(p:ℚ)) *
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p*(p*m)), coeff ij.1 F * coeff ij.2 F) := by
  unfold kernel
  rw [map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero,coeff_sectionZero,
    coeff_mul,pow_two F,coeff_mul]
  simp only [coeff_sectionZero]

set_option maxHeartbeats 1400000 in
/-- The height-two defect modulo p^6 equals p^5 n² times an explicit
Cartier coefficient. The formula retains the interaction between the two
Frobenius levels. -/
theorem residual {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1)
    (hE : X*derivative ℚ E=E*source) :
    padicNorm p ((diag E (n*p^2) - diag E (n*p)) -
      (p:ℚ)^5*n^2 * coeff n (E^n * kernel p (defect p pp.out))) ≤
      (p:ℚ)^(-(6:ℤ)) := by
  let F := defect p pp.out
  let G := sectionZero p F
  let H := sectionZero p (F^2)
  let P : ℚ := p
  let M : ℚ := n*P
  let N : ℚ := n*P^2
  let S := C N * G + C (N^2/2) * H
  have hP : P ≠ 0 := by dsimp [P]; exact_mod_cast pp.out.ne_zero
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
    rw [hZ,coeff_map]
    exact padicNorm.of_int _
  have hFp : ∀ k, padicNorm p (coeff k F)≤1 := defect_int pp.out hp7
  have hf0 : bound p 0 F := by simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using hFp
  have hG : bound p 2 G := defect_section_bound hp7
  have hH : bound p 1 H := square_section_bound hp7
  have hDG : bound p 4 (sectionZero p G) := defect_double_bound hp7
  have halfUnit : padicNorm p (1/2:ℚ) ≤ 1 := by
    have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [padicNorm.div,padicNorm.one,two]
    norm_num
  have bN : bound p 2 (C N) := by
    have h := bound_C_nat_scale (p:=p) n 2 1 padicNorm.one.le
    rwa [show (p:ℚ)^2*n*1=N by dsimp [N,P]; ring] at h
  have bQ : bound p 4 (C (N^2/2)) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 4 _ halfUnit
    rwa [show (p:ℚ)^4*((n^2:ℕ):ℚ)*(1/2)=N^2/2 by dsimp [N,P]; push_cast; ring] at h
  have bMQ : bound p 5 (C (M*(N^2/2))) := by
    have h := bound_C_nat_scale (p:=p) (n^3) 5 _ halfUnit
    rwa [show (p:ℚ)^5*((n^3:ℕ):ℚ)*(1/2)=M*(N^2/2) by dsimp [M,N,P]; push_cast; ring] at h
  have bS : bound p 4 S := bound_add (bound_mul (s:=2) (t:=2) bN hG)
      (bound_weaken (bound_mul (s:=4) (t:=1) bQ hH) (by decide))
  have v0 : constantCoeff source = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [source]
  obtain ⟨f0,hF⟩ := integrated_defect p pp.out.ne_zero source v0
  obtain ⟨R,bR,eR⟩ := first_order hp7 hn E source F hE e0 hF f0 hFp
  let W := C (M*(N^2/2))*(F*H) + R*S
  have bW : bound p 6 W := bound_add (bound_mul (s:=5) (t:=1) bMQ (bound_mul (s:=0) (t:=1) hf0 hH))
      (bound_mul (s:=2) (t:=4) bR bS)
  let D := C N*sectionZero p G + sectionZero p W
  have bD : bound p 6 D := bound_add (bound_mul (s:=2) (t:=4) bN hDG) (bound_sectionZero bW)
  have ident : (1+C M*F+R)*S =
      C N*G + C (M*N)*(F*G) + C (N^2/2)*H + W := by
    dsimp only [S,W]
    simp only [map_mul]
    ring
  have eMN : (P^5*n^2)*(P^2)⁻¹ = M*N := by dsimp [M,N]; field_simp
  have eQ : (P^5*n^2)*(1/(2*P)) = N^2/2 := by dsimp [N]; field_simp
  have hmul (a b : ℚ) (T : PowerSeries ℚ) : C a*(C b*T)=C (a*b)*T := by rw [←mul_assoc,map_mul]
  have red : sectionZero p ((1+C M*F+R)*S) = C (P^5*n^2)*kernel p F + D := by
    rw [ident]
    simp only [sectionZero_add,sectionZero_C_mul]
    dsimp only [kernel,D]
    change _ = C (P^5*n^2)*(C (P^2)⁻¹*sectionZero p (F*G)+C (1/(2*P))*sectionZero p H)+_
    rw [mul_add,hmul (P^5*n^2) (P^2)⁻¹,hmul (P^5*n^2) (1/(2*P)),eMN,eQ]
    ring
  have h1 : coeff (n*p^2)
      (expand p pp.out.ne_zero (E^(n*p))*(C N*F+C (N^2/2)*F^2)) =
      coeff (n*p) (E^(n*p)*S) := by
    rw [show n*p^2=p*(n*p) by ring,←coeff_sectionZero,sectionZero_expand_mul pp.out.pos]
    simp only [sectionZero_add,sectionZero_C_mul,S,G,H]
  have h2 : coeff (n*p) (E^(n*p)*S) =
      (P^5*n^2)*coeff n (E^n*kernel p F) + coeff n (E^n*D) := by
    rw [eR,show n*p=p*n by ring,mul_assoc,←coeff_sectionZero,sectionZero_expand_mul pp.out.pos]
    change coeff n (E^n*sectionZero p ((1+C M*F+R)*S))=_
    rw [red,mul_add,map_add,mul_left_comm (E^n),coeff_C_mul]
  have err := quadratic_remainder (p:=p) (n:=n) (r:=2) hp7 hn (by decide) E source F
    hE e0 hF f0 he hFp
  change padicNorm p ((diag E (n*p^2)-diag E (n*p^1)) -
    coeff (n*p^2) (expand p pp.out.ne_zero (E^(n*p^1)) *
      (C ((n*p^2:ℕ):ℚ)*F+C (((n*p^2:ℕ):ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(6:ℤ)) at err
  rw [pow_one,Nat.cast_mul,Nat.cast_pow] at err
  change padicNorm p ((diag E (n*p^2)-diag E (n*p)) - coeff (n*p^2) _)
      ≤ (p:ℚ)^(-(6:ℤ)) at err
  rw [h1,h2] at err
  have hu : bound p 0 (E^n) := by
    simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using coeff_pow_bound he n
  have ew := bound_mul hu bD n
  have heq (a b c : ℚ) : a-b = a-(b+c)+c := by ring
  change padicNorm p ((diag E (n*p^2)-diag E (n*p))-(P^5*n^2)*coeff n (E^n*kernel p F)) ≤ _
  rw [heq _ _ (coeff n (E^n*D))]
  exact padicNorm.nonarchimedean.trans (max_le err ew)

end A362728.HeightTwo

end

/- heighttwo.defect.Criterion -/
section


open PowerSeries A362728.PrimeIndex OMA.S_oeis_a362728

namespace A362728.HeightTwo

/-- For multipliers prime to p, the stated coefficient condition is also
necessary. -/
theorem unit_multiplier_iff {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (hpn : ¬p∣n) (E : PowerSeries ℚ) (e0 : constantCoeff E=1)
    (hE : X*derivative ℚ E=E*source) :
    (∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z) ↔
      padicNorm p (coeff n (E^n*kernel p (defect p pp.out))) ≤ (p:ℚ)⁻¹ := by
  let x := diag E (n*p^2)-diag E (n*p)
  let v := coeff n (E^n*kernel p (defect p pp.out))
  let y := (p:ℚ)^5*n^2*v
  have herr : padicNorm p (x-y) ≤ (p:ℚ)^(-(6:ℤ)) := residual hp7 hn E e0 hE
  have hxy : padicNorm p x ≤ (p:ℚ)^(-(6:ℤ)) ↔ padicNorm p y ≤ (p:ℚ)^(-(6:ℤ)) := by
    constructor
    · intro hx
      have hid : y=x-(x-y) := by ring
      rw [hid]
      exact padicNorm.sub.trans (max_le hx herr)
    · intro hy
      have hid : x=(x-y)+y := by ring
      rw [hid]
      exact padicNorm.nonarchimedean.trans (max_le herr hy)
  have hWitness : (∃ z : ℤ, x=(p:ℚ)^6*z) ↔ padicNorm p x ≤ (p:ℚ)^(-(6:ℤ)) := by
    obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
    have he (j : ℕ) : diag E j = ((coeff j (Z^j):ℤ):ℚ) := by
      rw [OMA.S_oeis_a362728.diag,hZ,←map_pow,coeff_map]; rfl
    dsimp only [x]
    rw [he,he,←Int.cast_sub]
    change _ ↔ _ ≤ (p:ℚ)^(-(6:ℕ):ℤ)
    rw [←padicNorm.dvd_iff_norm_le (p:=p) (n:=6)]
    constructor <;> rintro ⟨z,hz⟩ <;> refine ⟨z,?_⟩ <;> exact_mod_cast hz
  change (∃ z : ℤ, x=_) ↔ padicNorm p v ≤ _
  rw [hWitness,hxy]
  dsimp only [y]
  rw [padicNorm.mul,padicNorm.mul,IsAbsoluteValue.abv_pow (padicNorm p),
    IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff n).mpr hpn,one_pow,mul_one]
  have hP : 0 < (p:ℚ) := by exact_mod_cast pp.out.pos
  rw [show (p:ℚ)^(-(6:ℤ))=((p:ℚ)⁻¹)^5*(p:ℚ)⁻¹ by rw [←pow_succ,inv_pow]; rfl]
  exact mul_le_mul_iff_of_pos_left (by positivity)

/-- A zero reduction of the height-two kernel yields the cubic congruence for
every multiplier. -/
theorem cubic_of_kernel {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (hk : bound p 1 (kernel p (defect p pp.out))) :
    ∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z := by
  obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    rw [hZ, coeff_map]; exact padicNorm.of_int _
  have hpE : bound p 0 (E^n) := by
    simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using A362728Taylor.coeff_pow_bound he n
  have hs : bound p 5 (C ((p:ℚ)^5*n^2)) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 5 1 padicNorm.one.le
    rw [show (p:ℚ)^5* ((n^2:ℕ):ℚ)*1=(p:ℚ)^5*n^2 by push_cast; ring] at h
    exact h
  have hmain := bound_mul hs (bound_mul hpE hk) n
  rw [coeff_C_mul] at hmain
  have herr := residual hp7 hn E e0 hE
  have hdiag : padicNorm p (diag E (n*p^2)-diag E (n*p)) ≤ (p:ℚ)^(-(6:ℤ)) := by
    have hh := padicNorm.nonarchimedean.trans (max_le herr hmain)
    rwa [sub_add_cancel] at hh
  have hem (j : ℕ) : diag E j = ((coeff j (Z^j):ℤ):ℚ) := by
    rw [OMA.S_oeis_a362728.diag,hZ,←map_pow,coeff_map]; rfl
  rw [hem,hem,←Int.cast_sub] at hdiag
  obtain ⟨z,hz⟩ := (padicNorm.dvd_iff_norm_le (p:=p) (n:=6)).mpr hdiag
  refine ⟨z,?_⟩
  rw [hem,hem,←Int.cast_sub,hz]
  push_cast
  rfl

end A362728.HeightTwo


namespace A362728.HeightTwo.Blocks

open Finset
variable {R : Type*} [CommRing R]

def pair (m : ℕ) (f g : ℕ → R) : R := ∑ i ∈ range m, f i*g (m-1-i)

def conv (k : ℕ) (f g : ℕ → R) : R := ∑ i ∈ range k, f i*g (k-i)

def unitPair (p : ℕ) (f g : ℕ → R) : R := pair (p-1) (fun i => f (i+1)) (fun i => g (i+1))

private theorem sum_blocks {S : Type*} [AddCommMonoid S] (f : ℕ → S) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ t ∈ range m, ∑ j ∈ range p, f (p*t+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem pair_comm (m : ℕ) (a b : ℕ → R) : pair m a b=pair m b a := by
  unfold pair
  nth_rw 1 [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show m-1-(m-1-i)=i by omega,mul_comm]

theorem pair_congr {m : ℕ} {a b f g : ℕ → R}
    (h : ∀ i, i < m → a i = f i) (h' : ∀ i, i < m → b i=g i) : pair m a b = pair m f g := by
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [h i hlt,h' _ (by omega)]

private theorem pair_scale (m : ℕ) (a b : ℕ → R) (x y : R) :
    pair m (fun i => x*a i) (fun i => y*b i) = x*y*pair m a b := by
  unfold pair
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem pair_affine (m : ℕ) (a d : ℕ → R) (x y : R) (hxy : x*y=0) :
    pair m (fun i => a i+x*d i) (fun i => a i+y*d i) =
      pair m a a + (x+y)*pair m a d := by
  calc
    _ = pair m a a + x*pair m d a+y*pair m a d := by
      unfold pair
      rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      linear_combination d i*d (m-1-i)*hxy
    _ = _ := by rw [pair_comm m d a]; ring

theorem decompose (p m : ℕ) (hp : 0 < p) (f g : ℕ → R) (hf : ∀ t, f (p*t)=0) :
    conv (p*m) f g = ∑ t ∈ range m,
      pair (p-1) (fun i => f (p*t+(i+1))) (fun i => g (p*(m-1-t)+(i+1))) := by
  rw [conv,sum_blocks]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  unfold pair
  rw [show range p=range (p-1+1) from congrArg range (by omega),sum_range_succ']
  simp only [add_zero,hf,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  rw [show p*m-(p*t+(i+1))=p*(m-1-t)+(p-1-1-i+1) by omega]

theorem mixed {p : ℕ} (hp : 0 < p) (m : ℕ) (B f g a d : ℕ → R)
    (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*a i)
    (hg : ∀ t i, 0 < i → i < p → g (p*t+i)=B t*d i) :
    conv (p*m) f g = pair m B B * unitPair p a d := by
  rw [decompose p m hp f g hf0,pair,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [unitPair,←pair_scale]
  apply pair_congr
  · intro i hi; exact hf t (i+1) (by omega) (by omega)
  · intro i hi; exact hg (m-1-t) (i+1) (by omega) (by omega)

theorem square {p : ℕ} (hp : 0 < p) (m : ℕ) (B f a d : ℕ → R) (e : R)
    (he : e^2=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i)) :
    conv (p*m) f f = pair m B B * (unitPair p a a + e*(m-1:ℕ)*unitPair p a d) := by
  rw [decompose p m hp f f hf0,pair,sum_mul]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  let v := m-1-t
  let A (i : ℕ) := a (i+1)
  let D (i : ℕ) := d (i+1)
  have hpair := pair_congr (m:=p-1)
    (a:=fun i => f (p*t+(i+1))) (f:=fun i => B t*(A i+e*t*D i))
    (b:=fun i => f (p*v+(i+1))) (g:=fun i => B v*(A i+e*v*D i))
    (fun i hi => hf t (i+1) (by omega) (by omega)) (fun i hi => hf v (i+1) (by omega) (by omega))
  rw [hpair,pair_scale,pair_affine (p-1) A D]
  · have hv : t+v=m-1 := by dsimp [v]; omega
    rw [←mul_add,←Nat.cast_add,hv]
    rfl
  · linear_combination (t:R)*(v:R)*he

/-- The weighted Lucas relation suffices over a ring of characteristic p².
For the second height the weight is p. -/
theorem weighted_lucas {p : ℕ} (m : ℕ) (B : ℕ → R) (e : R)
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) :
    e*pair (p*m) B B = e * (pair m B B * pair p B B) := by
  unfold pair
  rw [sum_blocks,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have htm := mem_range.mp ht
  have hip := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  have hcomp : p*m-1-(p*t+i)=p*(m-1-t)+(p-1-i) := by omega
  rw [hcomp,←mul_assoc,hb t i hip]
  linear_combination B t*B i*(hb (m-1-t) (p-1-i) (by omega))

/-- At a double multiple the scalar surviving the square is the centered
moment. The multiplier dependence is the same Apéry convolution as in `mixed`. -/
theorem square_double {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (B f a d : ℕ → R) (e q : R)
    (he : e^2=0) (hep : e*(p:R)=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i))
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) (hw : unitPair p a a=e*q) :
    conv (p*(p*m)) f f = e * (pair m B B * pair p B B) * (q-unitPair p a d) := by
  have hc : e*((p*m-1:ℕ):R) = -e := by
    rw [Nat.cast_sub (Nat.mul_pos hp hm),Nat.cast_mul,Nat.cast_one,mul_sub,←mul_assoc,hep]
    ring
  rw [square hp (p*m) B f a d e he hf0 hf,hw,hc,←weighted_lucas m B e hb]
  ring

private theorem weighted_pair_congr {m : ℕ} {a b f g : ℕ → R} (e : R)
    (hf : ∀ i, i < m → e*f i=e*a i) (hg : ∀ i, i < m → e*g i=e*b i) :
    e*pair m f g=e*pair m a b := by
  unfold pair
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [←mul_assoc,hf i hlt]
  linear_combination a i*(hg (m-1-i) (by omega))

theorem weighted_mixed {p : ℕ} (hp : 0 < p) (m : ℕ) (B f g a d : ℕ → R) (e : R)
    (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → e*f (p*t+i)=e*(B t*a i))
    (hg : ∀ t i, 0 < i → i < p → e*g (p*t+i)=e*(B t*d i)) :
    e*conv (p*m) f g = e*(pair m B B * unitPair p a d) := by
  rw [decompose p m hp f g hf0,pair,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [unitPair,←pair_scale]
  apply weighted_pair_congr
  · intro i hi; exact hf t (i+1) (by omega) (by omega)
  · intro i hi; exact hg (m-1-t) (i+1) (by omega) (by omega)

/-- In Z/p² take e=p, f_i equal to the defect coefficient at i and g_i
equal to the defect coefficient at pi divided by p². This identity factors
twice p times the height-two kernel through a single, multiplier-independent
scalar. Only the reduction of B modulo the annihilator of e enters the
factor and the Lucas hypothesis. -/
theorem combined {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (B f g a d raw : ℕ → R) (e q : R)
    (he : e^2=0) (hep : e*(p:R)=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i))
    (hg : ∀ t i, 0 < i → i < p → e*g (p*t+i)=e*(B t*raw i))
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) (hw : unitPair p a a=e*q) :
    2*e*conv (p*m) f g + conv (p*(p*m)) f f =
      e*pair m B B*(2*unitPair p a raw + pair p B B*(q-unitPair p a d)) := by
  have hwf (t i : ℕ) (hi : 0 < i) (hip : i < p) : e*f (p*t+i)=e*(B t*a i) := by
    rw [hf t i hi hip]
    linear_combination B t*(t:R)*d i*he
  rw [mul_assoc,weighted_mixed hp m B f g a raw e hf0 hwf hg,
    square_double hp hm B f a d e q he hep hf0 hf hb hw]
  ring

end A362728.HeightTwo.Blocks


namespace A362728.HeightTwo

open Finset Blocks

private theorem norm_section_quotient {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) :
    padicNorm p (coeff (p*k) (defect p pp.out) / (p:ℚ)^2) ≤ 1 := by
  have h := defect_section_bound hp7 k
  rw [coeff_sectionZero] at h
  rw [padicNorm.div,IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime]
  apply (div_le_one (by positivity)).mpr
  simpa only [Nat.cast_ofNat,zpow_neg,zpow_ofNat,inv_pow] using h

noncomputable def liftF {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ℤ_[p] :=
  ⟨((coeff k (defect p pp.out) : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]; exact_mod_cast defect_int pp.out hp7 k⟩

noncomputable def liftG {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ℤ_[p] :=
  ⟨((coeff (p*k) (defect p pp.out) / (p:ℚ)^2 : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]; exact_mod_cast norm_section_quotient hp7 k⟩

noncomputable def modF {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ZMod (p^2) :=
  PadicInt.toZModPow 2 (liftF hp7 k)

noncomputable def modG {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ZMod (p^2) :=
  PadicInt.toZModPow 2 (liftG hp7 k)

private theorem modpow_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (s : ℕ) :
    PadicInt.toZModPow s x=0 ↔ ‖x‖ ≤ (p:ℝ)^(-(s:ℤ)) := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow]

theorem modF_zero {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : modF hp7 (p*k)=0 := by
  apply (modpow_iff _ 2).mpr
  rw [PadicInt.norm_def]
  change ‖((coeff (p*k) (defect p pp.out):ℚ):ℚ_[p])‖≤_
  rw [Padic.eq_padicNorm]
  have h := defect_section_bound hp7 k
  rw [coeff_sectionZero] at h
  simpa only [Rat.cast_zpow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr h

private theorem map_conv {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (k : ℕ) (a b : ℕ → R) : h (conv k a b)=conv k (fun i => h (a i)) (fun i => h (b i)) := by
  simp only [conv,map_sum,map_mul]

private theorem coeff_conv (A B : PowerSeries ℚ) (k : ℕ) (b0 : coeff 0 B=0) :
    coeff k (A*B)=conv k (fun j => coeff j A) (fun j => coeff j B) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,b0,mul_zero,add_zero,conv]

private theorem twice_kernel (p m : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) (f0 : coeff 0 F=0) :
    2*(p:ℚ)*coeff m (kernel p F) =
      2*p*conv (p*m) (fun i => coeff i F) (fun j => coeff (p*j) F/(p:ℚ)^2) +
        conv (p*(p*m)) (fun i => coeff i F) (fun j => coeff j F) := by
  have hP : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have g0 : coeff 0 (sectionZero p F)=0 := by rw [coeff_sectionZero,mul_zero,f0]
  rw [kernel,map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero,coeff_sectionZero,
    coeff_conv _ _ _ g0,pow_two F,coeff_conv _ _ _ f0]
  have hs : conv (p*m) (fun j => coeff j F) (fun j => coeff (p*j) F/(p:ℚ)^2) =
      ((p:ℚ)^2)⁻¹*conv (p*m) (fun j => coeff j F) (fun j => coeff j (sectionZero p F)) := by
    rw [conv,conv,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_sectionZero,div_eq_mul_inv]
    ring
  rw [hs]
  field_simp

/-- Detect the height-two kernel modulo p by one computation in Z/p². -/
theorem coeff_kernel_mod_iff {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (m : ℕ) :
    padicNorm p (coeff m (kernel p (defect p pp.out))) ≤ (p:ℚ)⁻¹ ↔
      2*(p:ZMod (p^2))*conv (p*m) (modF hp7) (modG hp7) +
        conv (p*(p*m)) (modF hp7) (modF hp7)=0 := by
  let F := defect p pp.out
  let u (i : ℕ) := coeff i F
  let v (i : ℕ) := coeff (p*i) F/(p:ℚ)^2
  let P : ℚ := p
  let W : ℤ_[p] := 2*p*conv (p*m) (liftF hp7) (liftG hp7)+conv (p*(p*m)) (liftF hp7) (liftF hp7)
  have hw : PadicInt.toZModPow 2 W = 2*(p:ZMod (p^2))*conv (p*m) (modF hp7) (modG hp7)+
      conv (p*(p*m)) (modF hp7) (modF hp7) := by
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_conv]
    rfl
  have hq : 2*P*coeff m (kernel p F) = 2*P*conv (p*m) u v + conv (p*(p*m)) u u :=
    twice_kernel p m pp.out.pos F (by rw [coeff_zero_eq_constantCoeff_apply,defect_zero])
  have hcast : (W:ℚ_[p])=((2*P*coeff m (kernel p F):ℚ):ℚ_[p]) := by
    rw [hq]
    change (PadicInt.Coe.ringHom (p:=p)) W = (Rat.castHom ℚ_[p]) _
    simp only [W,P,map_add,map_mul,map_ofNat,map_natCast,map_conv]
    rfl
  rw [←hw,modpow_iff,PadicInt.norm_def,hcast,Padic.eq_padicNorm]
  have h2 : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hpq : (0:ℚ)<p := by exact_mod_cast pp.out.pos
  change _ ↔ (↑(padicNorm p (2*(p:ℚ)*coeff m (kernel p F))):ℝ) ≤ _
  have heq : (p:ℝ)^(-(2:ℕ):ℤ)=(((p:ℚ)⁻¹*(p:ℚ)⁻¹:ℚ):ℝ) := by
    rw [zpow_neg,zpow_natCast,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,←inv_pow,pow_two]
  rw [heq,Rat.cast_le,padicNorm.mul,padicNorm.mul,h2,padicNorm.padicNorm_p_of_prime,one_mul]
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hpq)).symm

/-- The two digit identities and a single scalar identity imply the full
height-two congruence for the prime and every positive multiplier. -/
theorem cubic_of_digits {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0 < n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (B a d raw : ℕ → ZMod (p^2)) (q : ZMod (p^2))
    (hf : ∀ t i, 0 < i → i < p → modF hp7 (p*t+i)=B t*(a i+(p:ZMod (p^2))*(t:ZMod (p^2))*d i))
    (hg : ∀ t i, 0 < i → i < p → (p:ZMod (p^2))*modG hp7 (p*t+i)=(p:ZMod (p^2))*(B t*raw i))
    (hb : ∀ t i, i < p → (p:ZMod (p^2))*B (p*t+i)=(p:ZMod (p^2))*(B t*B i))
    (hw : unitPair p a a=(p:ZMod (p^2))*q)
    (hscalar : (p:ZMod (p^2))*(2*unitPair p a raw+pair p B B*(q-unitPair p a d))=0) :
    ∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z := by
  apply cubic_of_kernel hp7 hn E e0 hE
  intro m
  simp only [Nat.cast_one,zpow_neg_one]
  rw [coeff_kernel_mod_iff hp7 m]
  rcases m with _|m
  · simp [conv]
  have he : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hep : (p:ZMod (p^2))*(p:ZMod (p^2))=0 := by rwa [←sq]
  rw [combined pp.out.pos (Nat.succ_pos m) B (modF hp7) (modG hp7) a d raw (p:ZMod (p^2)) q
    he hep (modF_zero hp7) hf hg hb hw]
  linear_combination pair (m+1) B B*hscalar

end A362728.HeightTwo


namespace A362728.HeightTwo.Bridge

abbrev rawC (i : ℕ) : ℕ := A108628 (i-1)
abbrev B (p t : ℕ) : ZMod (p^2) := aperyZetaTwo (p*t)
abbrev a (p i : ℕ) : ZMod (p^2) := (rawC i : ZMod (p^2))*(i:ZMod (p^2))⁻¹
abbrev d (p : ℕ) (jet : ℕ → ZMod (p^2)) (i : ℕ) : ZMod (p^2) :=
  jet i*(i:ZMod (p^2))⁻¹-(rawC i:ZMod (p^2))*((i:ZMod (p^2))⁻¹)^2
abbrev raw (p K i : ℕ) : ZMod (p^2) := -(K:ZMod (p^2))*(i:ZMod (p^2))^2*aperyZetaTwo i

private theorem p_square_zero (p : ℕ) : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem unit_index {p j : ℕ} (hp : Nat.Prime p) (hj : ¬ p ∣ j) : IsUnit (j:ZMod (p^2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hj

private theorem nondiv {p i : ℕ} (hi : 0 < i) (hip : i < p) (t : ℕ) : ¬p ∣ p*t+i := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt hi hip ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr h)

theorem coeffF_unit {p j : ℕ} [pp : Fact p.Prime] (hj : ¬p ∣ j) :
    coeff j (defect p pp.out) * (j:ℚ)=rawC j := by
  have hj0 : j≠0 := by rintro rfl; simp at hj
  rw [defect,coeff_mk,map_sub,coeff_expand_of_not_dvd _ _ _ hj,sub_zero,source,coeff_mk,
    if_neg hj0,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hj0)]

theorem modF_unit {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : ¬p ∣ j) :
    modF hp7 j*(j:ZMod (p^2))=rawC j := by
  have hz : liftF hp7 j*(j:ℤ_[p])=rawC j := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_natCast]
    change ((coeff j (defect p pp.out):ℚ):ℚ_[p])*(j:ℚ_[p])=(rawC j:ℚ_[p])
    simpa only [Rat.cast_mul,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℚ_[p])) (coeffF_unit hj)
  simpa only [map_mul,map_natCast,modF] using congrArg (PadicInt.toZModPow 2) hz

/-- Dividing a translated raw digit by the full index produces the jet of c/i. -/
theorem f_digit {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (jet : ℕ → ZMod (p^2))
    (hc : ∀ t i, 0 < i → i < p → (rawC (p*t+i):ZMod (p^2)) =
      B p t * ((rawC i:ZMod (p^2))+(p:ZMod (p^2))*(t:ZMod (p^2))*jet i))
    (t i : ℕ) (hi : 0 < i) (hip : i < p) : modF hp7 (p*t+i)=
      B p t*(a p i+(p:ZMod (p^2))*(t:ZMod (p^2))*d p jet i) := by
  let R := ZMod (p^2)
  have hj := nondiv hi hip t
  apply (unit_index pp.out hj).mul_right_cancel
  rw [modF_unit hp7 hj,hc t i hi hip,Nat.cast_add,Nat.cast_mul]
  have hui := ZMod.mul_inv_of_unit (i:ZMod (p^2)) (unit_index pp.out (Nat.not_dvd_of_pos_of_lt hi hip))
  unfold a d
  calc
    _ = B p t * ((rawC i : R)+(p:R)*(t:R)*jet i) := rfl
    _ = _ := by
      linear_combination (norm := (ring_nf; first | assumption | rfl | skip))
        -B p t*((rawC i:R)+(p:R)*(t:R)*jet i - (rawC i:R)*(p:R)*(t:R)*(i:R)⁻¹)*hui
        + B p t*(t:R)^2*((rawC i:R)*((i:R)⁻¹)^2-jet i*(i:R)⁻¹)*p_square_zero p

theorem apery_lucas {p : ℕ} [pp : Fact p.Prime] (t i : ℕ) (hi : i < p) :
    aperyZetaTwo (p*t+i) ≡ aperyZetaTwo t*aperyZetaTwo i [MOD p] := by
  have hb (k : ℕ) : A362728.rowSum k k = aperyZetaTwo k := by
    simp [A362728.rowSum,A362728.kernel,aperyZetaTwo,sq]
  rw [Nat.add_comm,Nat.mul_comm (aperyZetaTwo t),←hb,←hb,←hb]
  exact A362728.rowSum_lucas hi hi t t

theorem weight_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) :
    (p:ZMod (p^2))*(a:ZMod (p^2))=(p:ZMod (p^2))*(b:ZMod (p^2)) := by
  rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  simpa only [sq] using h.mul_left' p

theorem B0 {p : ℕ} [pp : Fact p.Prime] (k : ℕ) : aperyZetaTwo (p*k) ≡ aperyZetaTwo k [MOD p] := by
  have h := apery_lucas k 0 pp.out.pos
  simpa [aperyZetaTwo] using h

theorem B_lucas {p : ℕ} [pp : Fact p.Prime] (t i : ℕ) (hi : i < p) :
    (p:ZMod (p^2))*B p (p*t+i)=(p:ZMod (p^2))*(B p t*B p i) := by
  have h := (B0 (p:=p) (p*t+i)).trans ((apery_lucas t i hi).trans ((B0 t).mul (B0 i)).symm)
  simpa only [B,Nat.cast_mul] using weight_modEq h

private theorem liftG_eq {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0 < j) :
    (p:ℤ_[p])^3*j*liftG hp7 j = (rawC (p*j):ℤ_[p])-rawC j := by
  have hpj := Nat.mul_pos pp.out.pos hj
  have hq : (p:ℚ)^3*j*(coeff (p*j) (defect p pp.out)/(p:ℚ)^2)=
      (rawC (p*j):ℚ)-rawC j := by
    rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,
      if_neg hpj.ne',if_neg hj.ne',Nat.cast_mul]
    have hp0 : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
    have hj0 : (j:ℚ)≠0 := Nat.cast_ne_zero.mpr hj.ne'
    unfold rawC
    field_simp
  apply PadicInt.ext
  simp only [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,PadicInt.coe_sub]
  change (p:ℚ_[p])^3*j*((coeff (p*j) (defect p pp.out)/(p:ℚ)^2:ℚ):ℚ_[p]) = _
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub] using
    congrArg (fun v : ℚ => (v:ℚ_[p])) hq

private theorem weighted_g {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0 < j)
    (hnd : ¬p ∣ j) (K : ℕ)
    (hr : (rawC (p*j):ZMod (p^4))-rawC j=-(p:ZMod (p^4))^3*(K:ZMod (p^4))*
      (j:ZMod (p^4))^3*aperyZetaTwo j) :
    (p:ZMod (p^2))*modG hp7 j=(p:ZMod (p^2))*(-(K:ZMod (p^2))*(j:ZMod (p^2))^2*aperyZetaTwo j) := by
  let z : ℤ := rawC (p*j)- (rawC j:ℤ)+(p:ℤ)^3*K*j^3*aperyZetaTwo j
  have hz0 : (z:ZMod (p^4))=0 := by
    dsimp [z]
    push_cast
    linear_combination hr
  obtain ⟨w,hw⟩ := (CharP.intCast_eq_zero_iff (ZMod (p^4)) (p^4) z).mp hz0
  have hw' : (rawC (p*j):ℤ_[p])-rawC j+(p:ℤ_[p])^3*K*j^3*aperyZetaTwo j=(p:ℤ_[p])^4*w := by
    have hc := congrArg (fun v : ℤ => (v:ℤ_[p])) hw
    dsimp [z] at hc
    push_cast at hc
    exact hc
  have hG := liftG_eq hp7 hj
  have hlow : (j:ℤ_[p])*(liftG hp7 j+(K:ℤ_[p])*j^2*aperyZetaTwo j)=(p:ℤ_[p])*w := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr pp.out.ne_zero : (p:ℤ_[p])≠0))
    linear_combination hw'+hG
  have hm := congrArg (PadicInt.toZModPow 2) hlow
  simp only [map_add,map_mul,map_natCast,map_intCast,map_pow] at hm
  apply (unit_index pp.out hnd).mul_left_cancel
  change _ * (_ * (PadicInt.toZModPow 2) (liftG hp7 j)) = _
  linear_combination (p:ZMod (p^2))*hm+(w:ZMod (p^2))*p_square_zero p

/-- The first raw error of a cubic lift gives the opposite-digit coefficients
in the mixed term. Its statement uses just an ordinary integer lift of K. -/
theorem g_digit {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (K : ℕ)
    (hr : ∀ j : ℕ, 0 < j → ¬p ∣ j → (rawC (p*j):ZMod (p^4))-rawC j=
      -(p:ZMod (p^4))^3*(K:ZMod (p^4))*(j:ZMod (p^4))^3*aperyZetaTwo j)
    (t i : ℕ) (hi : 0 < i) (hip : i < p) :
    (p:ZMod (p^2))*modG hp7 (p*t+i)=(p:ZMod (p^2))*(B p t*raw p K i) := by
  have hj := nondiv hi hip t
  have hpos : 0 < p*t+i := by omega
  rw [weighted_g hp7 hpos hj K (hr _ hpos hj)]
  have hB : (p:ZMod (p^2))*(aperyZetaTwo (p*t+i):ZMod (p^2))=
      (p:ZMod (p^2))*(B p t*(aperyZetaTwo i:ZMod (p^2))) := by
    have h := (apery_lucas t i hip).trans ((B0 (p:=p) t).symm.mul_right (aperyZetaTwo i))
    simpa only [B,Nat.cast_mul] using weight_modEq h
  unfold raw
  rw [Nat.cast_add,Nat.cast_mul]
  linear_combination (norm := ring_nf) -(K:ZMod (p^2))*(i:ZMod (p^2))^2*hB -
    (K:ZMod (p^2))*(t:ZMod (p^2))*aperyZetaTwo (p*t+i)*
      ((t:ZMod (p^2))*(p:ZMod (p^2))+2*(i:ZMod (p^2)))*p_square_zero p

theorem q_exists {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    ∃ q : ZMod (p^2), Blocks.unitPair p (a p) (a p)=(p:ZMod (p^2))*q := by
  let F := defect p pp.out
  let W : ℤ_[p] := Blocks.conv p (liftF hp7) (liftF hp7)
  have f0 : coeff 0 F=0 := by rw [coeff_zero_eq_constantCoeff_apply,defect_zero]
  have hcast : (W:ℚ_[p])=((coeff p (F^2):ℚ):ℚ_[p]) := by
    rw [pow_two F,coeff_conv F F p f0]
    change (PadicInt.Coe.ringHom (p:=p)) W=(Rat.castHom ℚ_[p]) _
    simp only [W,map_conv]
    rfl
  have hn : ‖W‖≤(p:ℝ)^(-(1:ℕ):ℤ) := by
    rw [PadicInt.norm_def,hcast,Padic.eq_padicNorm]
    have h := square_section_bound hp7 1
    rw [coeff_sectionZero,mul_one] at h
    simpa only [Rat.cast_zpow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr h
  have hd : (p:ℤ_[p])∣W := by
    simpa only [pow_one,Ideal.mem_span_singleton] using (PadicInt.norm_le_pow_iff_mem_span_pow W 1).mp hn
  obtain ⟨v,hv⟩ := hd
  have hs (i : ℕ) (hi : 0 < i) (hip : i < p) : modF hp7 i=a p i := by
    have hnd := Nat.not_dvd_of_pos_of_lt hi hip
    rw [a,←modF_unit hp7 hnd,mul_assoc,ZMod.mul_inv_of_unit _ (unit_index pp.out hnd),mul_one]
  have hu : Blocks.conv p (modF hp7) (modF hp7)=Blocks.unitPair p (a p) (a p) := by
    have h := Blocks.decompose p 1 pp.out.pos (modF hp7) (modF hp7) (modF_zero hp7)
    simp only [mul_one,Finset.sum_range_one,mul_zero,zero_add,Nat.sub_self,Nat.zero_sub] at h
    rw [h]
    apply Blocks.pair_congr <;> intro i hi <;> exact hs (i+1) (by omega) (by omega)
  refine ⟨PadicInt.toZModPow 2 v,?_⟩
  rw [←hu]
  calc
    _ = PadicInt.toZModPow 2 W := by dsimp only [W]; rw [map_conv]; rfl
    _ = _ := by rw [hv,map_mul,map_natCast]

theorem divide_five {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (h : ℕ → ZMod (p^2))
    (hc : ∀ t i, 0 < i → i < p → 5*(rawC (p*t+i):ZMod (p^2)) =
      B p t * (5*(rawC i:ZMod (p^2))+((p*t:ℕ):ZMod (p^2))*h i))
    (t i : ℕ) (hi : 0 < i) (hip : i < p) : (rawC (p*t+i):ZMod (p^2))=
      B p t*((rawC i:ZMod (p^2))+(p:ZMod (p^2))*(t:ZMod (p^2))*((5:ZMod (p^2))⁻¹*h i)) := by
  have h5 : IsUnit (5:ZMod (p^2)) := unit_index (j:=5) pp.out (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hc' := hc t i hi hip
  rw [Nat.cast_mul] at hc'
  apply h5.mul_left_cancel
  linear_combination hc' - B p t*(p:ZMod (p^2))*(t:ZMod (p^2))*h i*(ZMod.mul_inv_of_unit _ h5)

/-- All global reductions have been applied. Only the raw mod-p⁴ digit, the
first-order raw digit, and their explicit one-block scalar need be supplied. -/
theorem from_scalar {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0 < n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (K : ℕ) (jet5 : ℕ → ZMod (p^2))
    (hc : ∀ t i, 0 < i → i < p → 5*(rawC (p*t+i):ZMod (p^2)) =
      B p t * (5*(rawC i:ZMod (p^2))+((p*t:ℕ):ZMod (p^2))*jet5 i))
    (hr : ∀ j : ℕ, 0 < j → ¬p ∣ j → (rawC (p*j):ZMod (p^4))-rawC j=
      -(p:ZMod (p^4))^3*(K:ZMod (p^4))*(j:ZMod (p^4))^3*aperyZetaTwo j)
    (hscalar : 2*(p:ZMod (p^2))*Blocks.unitPair p (a p) (raw p K) +
      Blocks.pair p (B p) (B p)*(Blocks.unitPair p (a p) (a p) -
        (p:ZMod (p^2))*Blocks.unitPair p (a p) (d p (fun i => (5:ZMod (p^2))⁻¹*jet5 i)))=0) :
    ∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z := by
  obtain ⟨q,hq⟩ := q_exists hp7
  apply cubic_of_digits hp7 hn E e0 hE (B p) (a p) (d p (fun i => (5:ZMod (p^2))⁻¹*jet5 i))
      (raw p K) q (f_digit hp7 _ (divide_five hp7 jet5 hc)) (g_digit hp7 K hr) B_lucas hq
  rw [hq] at hscalar
  linear_combination hscalar

abbrev signedWeight (p i : ℕ) : ZMod (p^2) := (-1:ZMod (p^2))^(i-1)*
  (2*(aperyZetaTwo i:ZMod (p^2))-aperyZetaTwo (i-1))*
  ((aperyZetaTwo i:ZMod (p^2))+2*aperyZetaTwo (i-1))*((i:ZMod (p^2))⁻¹)^2

theorem five_raw {R : Type*} [CommRing R] {i : ℕ} (hi : 0 < i) :
    5*(rawC i:R)=2*(aperyZetaTwo i:R)-aperyZetaTwo (i-1) := by
  have h := congrArg (fun k : ℕ => (k:R)) (five_mul_a108628 (i-1))
  rw [show i-1+1=i by omega] at h
  push_cast at h
  unfold rawC
  linear_combination h

private theorem opposite_inverse {p i : ℕ} [pp : Fact p.Prime] (hi : 0 < i) (hip : i < p) :
    ((p-i:ℕ):ZMod (p^2))⁻¹ = -(i:ZMod (p^2))⁻¹-(p:ZMod (p^2))*((i:ZMod (p^2))⁻¹)^2 := by
  rw [Nat.cast_sub hip.le]
  apply ZMod.inv_eq_of_mul_eq_one
  have hu := ZMod.mul_inv_of_unit (i:ZMod (p^2)) (unit_index pp.out (Nat.not_dvd_of_pos_of_lt hi hip))
  linear_combination (1+(p:ZMod (p^2))*(i:ZMod (p^2))⁻¹)*hu-((i:ZMod (p^2))⁻¹)^2*p_square_zero p

private theorem opposite_digit {p i : ℕ} [pp : Fact p.Prime] (hi : 0 < i) (hip : i < p)
    (jet : ℕ → ZMod (p^2)) :
    a p (p-i)-(p:ZMod (p^2))*d p jet (p-i)=
      -((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))*(i:ZMod (p^2))⁻¹ := by
  unfold a d
  rw [opposite_inverse hi hip]
  have h2 := p_square_zero p
  have h3 : (p:ZMod (p^2))^3=0 := by rw [show (p:ZMod (p^2))^3=(p:ZMod (p^2))^2*p by ring,h2,zero_mul]
  ring_nf
  simp [h2,h3]

/-- The first-order denominator term converts exactly to the reflected
terminating deformation, including its sign. -/
theorem square_signed {p : ℕ} [pp : Fact p.Prime] (jet : ℕ → ZMod (p^2))
    (hrev : ∀ i : ℕ, 0 < i → i < p → 5*((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))=
      (-1:ZMod (p^2))^(i-1)*((aperyZetaTwo i:ZMod (p^2))+2*(aperyZetaTwo (i-1):ZMod (p^2)))) :
    25*(Blocks.unitPair p (a p) (a p)-(p:ZMod (p^2))*Blocks.unitPair p (a p) (d p jet))=
      -(∑ j ∈ Finset.range (p-1),signedWeight p (j+1)) := by
  unfold Blocks.unitPair Blocks.pair
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let i := j+1
  have hjp := Finset.mem_range.mp hj
  have hi : 0 < i := Nat.succ_pos j
  have hip : i < p := by dsimp [i]; omega
  dsimp only
  rw [show p-1-1-j+1=p-i by dsimp [i]; omega]
  change 25*(a p i*a p (p-i)-(p:ZMod (p^2))*(a p i*d p jet (p-i)))= -signedWeight p i
  rw [mul_left_comm (p:ZMod (p^2)) (a p i),←mul_sub,opposite_digit hi hip]
  calc
    _ = -((5*(rawC i:ZMod (p^2)))*(5*((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))))*
        ((i:ZMod (p^2))⁻¹)^2 := by unfold a; ring
    _ = _ := by rw [five_raw hi,hrev i hi hip]; unfold signedWeight; ring

theorem square_signed_rows {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (D : ℕ → ZMod (p^2))
    (hrev : ∀ i : ℕ, 0 < i → i < p →
      2*((aperyZetaTwo (p-i):ZMod (p^2)) + (-(p:ZMod (p^2)))*D (p-i)) -
        ((aperyZetaTwo (p-i-1):ZMod (p^2)) + (-(p:ZMod (p^2)))*D (p-i-1)) =
          (-1:ZMod (p^2))^(i-1)*((aperyZetaTwo i:ZMod (p^2))+2*(aperyZetaTwo (i-1):ZMod (p^2)))) :
    25*(Blocks.unitPair p (a p) (a p)-(p:ZMod (p^2))*
      Blocks.unitPair p (a p) (d p (fun i => (5:ZMod (p^2))⁻¹*(2*D i-D (i-1)))))=
      -(∑ j ∈ Finset.range (p-1),signedWeight p (j+1)) := by
  apply square_signed
  intro i hi hip
  have h5 := ZMod.mul_inv_of_unit (5:ZMod (p^2)) (unit_index (j:=5) pp.out
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  linear_combination hrev i hi hip + five_raw (R:=ZMod (p^2)) (show 0 < p-i by omega) -
    (p:ZMod (p^2))*(2*D (p-i)-D (p-i-1))*h5

end A362728.HeightTwo.Bridge

end

/- heighttwo.HarmonicAlgebra -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_HarmonicAlgebra
end FilePrivate_heighttwo_HarmonicAlgebra
open FilePrivate_heighttwo_HarmonicAlgebra
variable {R : Type*} [CommRing R]

def S (u : ℕ → R) (d n : ℕ) : R := ∑ i ∈ range n, (u i)^d
def h (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i
def e2 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * h u i
def e3 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * e2 u i
def b (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, (u i)^2 * h u i

theorem newton (u : ℕ → R) (n : ℕ) :
    (h u n)^2 = S u 2 n + 2*e2 u n ∧
    (h u n)^3 - 3*h u n*S u 2 n + 2*S u 3 n = 6*e3 u n := by
  induction n with
  | zero => simp [S,h,e2,e3]
  | succ n ih =>
    obtain ⟨a,b'⟩ := ih
    simp only [show ∀ d, S u d (n+1)=S u d n+(u n)^d from fun d => sum_range_succ _ _,
      show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _,
      show e3 u (n+1)=e3 u n+u n*e2 u n from sum_range_succ _ _]
    constructor
    · linear_combination a
    · linear_combination b' + 3*u n*a

private theorem FilePrivate_heighttwo_HarmonicAlgebra.binom_change (u : ℕ → R) (n : ℕ) (hu : ∀ i<n+1, ((i:R)+1)*u i=1) :
    (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i) = u n := by
  have altZ := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  rw [sum_range_succ'] at altZ
  have alt := congrArg (fun x : ℤ => (x:R)) altZ
  push_cast at alt
  have a : (∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R))=1 := by
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at alt
    linear_combination -alt
  have w (i : ℕ) (hi : i<n+1) :
      ((n:R)+1)*((-1:R)^i*(n.choose i:R)*u i) = (-1:R)^i*((n+1).choose (i+1):R) := by
    have eqn := congrArg (fun z : ℕ => (z:R)) (Nat.add_one_mul_choose_eq n i)
    push_cast at eqn
    linear_combination (-1:R)^i*u i*eqn + (-1:R)^i*((n+1).choose (i+1):R)*hu i hi
  have e : ((n:R)+1)*(∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)=1 := by
    rw [mul_sum]
    apply Eq.trans (b := ∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R)) _ a
    exact sum_congr rfl (fun i hi => w i (mem_range.mp hi))
  linear_combination u n*e - (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)*hu n (by omega)

/-- Alternating binomial transform of the reciprocal sequence. -/
theorem harmonic_transform (u : ℕ → R) (n : ℕ) (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    (∑ i ∈ range n, (-1:R)^i*(n.choose (i+1):R)*u i) = h u n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have hu' (i : ℕ) (hi : i<n) := hu i (by omega)
    have base : (∑ i ∈ range (n+1), (-1:R)^i*(n.choose (i+1):R)*u i)=h u n := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
      simpa using ih hu'
    have diff := binom_change u n hu
    have eqt (i : ℕ) : (-1:R)^i*((n+1).choose (i+1):R)*u i =
        (-1:R)^i*(n.choose (i+1):R)*u i+(-1:R)^i*(n.choose i:R)*u i := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    simp_rw [eqt]
    rw [sum_add_distrib,base,diff]
    exact (sum_range_succ _ _).symm

theorem signed_prefix (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ) (h0 : P 0=1)
    (hr : ∀ i<n, P (i+1)=P i*(1-z*u i)) :
    z*P n = z-z^2*h u n+z^3*e2 u n := by
  induction n with
  | zero => simp [h0,h,e2]
  | succ n ih =>
    rw [hr n (by omega),←mul_assoc,ih (fun i hi => hr i (by omega))]
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _]
    linear_combination -u n*e2 u n*hz

theorem expanded_transform (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ)
    (h0 : P 0=1) (hr : ∀ i<n, P (i+1)=P i*(1-z*u i))
    (ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n) :
    2*z*h u n=z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) := by
  have t (i : ℕ) (hi : i<n) : z*(-P (i+1)*u i) =
      -z*u i + z^2*(u i*h u i+(u i)^2) - z^3*(u i*e2 u i+(u i)^2*h u i) := by
    have e := signed_prefix z hz u P (i+1) h0 (fun j hj => hr j (by omega))
    rw [show h u (i+1)=h u i+u i from sum_range_succ _ _,
      show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _] at e
    linear_combination -u i*e
  have eqn := sum_congr rfl (fun i hi => t i (mem_range.mp hi))
  rw [←mul_sum,ht,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_add_distrib,sum_add_distrib] at eqn
  change z*h u n = -z*h u n + z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) at eqn
  linear_combination eqn

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.HarmonicLift -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_HarmonicLift
end FilePrivate_heighttwo_HarmonicLift
open FilePrivate_heighttwo_HarmonicLift

abbrev R4 (p : ℕ) := ZMod (p^4)
def U (p i : ℕ) : R4 p := ((i:R4 p)+1)⁻¹

theorem nat_unit {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0<j) (hlt : j<p) :
    IsUnit (j:R4 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).mpr
      (Nat.not_dvd_of_pos_of_lt hj hlt)

theorem U_inv {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i<p-1) :
    ((i:R4 p)+1)*U p i=1 := by
  have hu := nat_unit hp (Nat.succ_pos i) (show i+1<p by omega)
  simpa only [Nat.cast_succ,U] using ZMod.mul_inv_of_unit _ hu

private theorem FilePrivate_heighttwo_HarmonicLift.pairing {R : Type*} [CommRing R] (z u v : R) (hz : z^4=0)
    (e : u+v=z*u*v) : z*v = -z*u-z^2*u^2-z^3*u^3 ∧ z^3*v^3 = -z^3*u^3 := by
  constructor
  · linear_combination (z+z^2*u+z^3*u^2)*e + u^3*v*hz
  · linear_combination z^3*(u^2-u*v+v^2)*e + u*v*(u^2-u*v+v^2)*hz

theorem harmonic_data {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (p:R4 p)^3*S (U p) 3 (p-1)=0 ∧
    3*(p:R4 p)^2*S (U p) 2 (p-1)=2*(p:R4 p)^3*b (U p) (p-1) ∧
    3*(p:R4 p)*h (U p) (p-1) = -(p:R4 p)^3*b (U p) (p-1) ∧
    2*(p:R4 p)^2*e2 (U p) (p-1)= -(p:R4 p)^2*S (U p) 2 (p-1) ∧
    (p:R4 p)^3*e3 (U p) (p-1)=0 := by
  let z : R4 p := p
  let n := p-1
  let u := U p
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) := U_inv (Fact.out : p.Prime) i hi
  have hu2 : IsUnit (2:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<2) (by omega : 2<p)
  have hu6 : IsUnit (6:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p)
  have pairs (i : ℕ) (hi : i<n) :
      z*u (n-1-i)= -z*u i-z^2*(u i)^2-z^3*(u i)^3 ∧
      z^3*(u (n-1-i))^3= -z^3*(u i)^3 := by
    have a : ((i:R4 p)+1)*u i=1 := hu i hi
    have b' := hu (n-1-i) (by dsimp [n] at *; omega)
    have cx : ((n-1-i:ℕ):R4 p)+1 = z-((i:R4 p)+1) := by
      dsimp only [n,z]; dsimp only [n] at hi
      rw [Nat.cast_sub (by omega : i≤p-1-1),Nat.cast_sub (by omega : 1≤p-1),
        Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      ring
    rw [cx] at b'
    apply pairing z _ _ hz
    change (z-((i:R4 p)+1))*u (n-1-i)=1 at b'
    linear_combination -u i*b' - u (n-1-i)*a
  have sr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).2)
  have pr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).1)
  simp only [←mul_sum, sum_sub_distrib] at sr pr
  rw [sum_range_reflect (fun i => (u i)^3) n] at sr
  rw [sum_range_reflect u n] at pr
  change z^3*S u 3 n= -z^3*S u 3 n at sr
  change z*h u n= -z*h u n-z^2*S u 2 n-z^3*S u 3 n at pr
  have s3 : z^3*S u 3 n=0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination sr
  have pr' : 2*z*h u n = -z^2*S u 2 n := by linear_combination pr-s3
  let P (i : ℕ) : R4 p := (-1)^i*(n.choose i:R4 p)
  have step (i : ℕ) (hi : i<n) : P (i+1)=P i*(1-z*u i) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    have hn : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
    rw [hn] at a
    have un : ((i:R4 p)+1)*u i=1 := hu i hi
    simp only [P,pow_succ]
    linear_combination -(-1:R4 p)^i*u i*a + (-1:R4 p)^i*(((n.choose i:R4 p))+((n.choose (i+1):R4 p)))*un
  have tr := harmonic_transform u n (fun i hi => hu i hi)
  have ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n := by
    simpa only [P,pow_succ,mul_neg_one,neg_mul,neg_neg] using tr
  have tx := expanded_transform z hz u P n (by simp [P]) step ht
  obtain ⟨n2,n3⟩ := newton u n
  have prod0 : z^3*h u n*S u 2 n = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z^2*S u 2 n*pr' - (S u 2 n)^2*hz
  have square0 : z^2*(h u n)^2 = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z*h u n*pr' - prod0
  have en3 : z^3*e3 u n=0 := by
    apply hu6.mul_left_cancel
    rw [mul_zero]
    linear_combination -z^3*n3 + z*h u n*square0 - 3*prod0 + 2*s3
  have en2 : 2*z^2*e2 u n = -z^2*S u 2 n := by
    linear_combination square0-z^2*n2
  have res : 3*z^2*S u 2 n=2*z^3*b u n := by
    linear_combination -2*tx+2*pr'-en2+2*en3
  refine ⟨s3,res,?_,en2,en3⟩
  change 3*z*h u n = -z^3*b u n
  apply hu2.mul_left_cancel
  linear_combination 3*pr'-res

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.AdjacentBoundary -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_AdjacentBoundary
end FilePrivate_heighttwo_AdjacentBoundary
open FilePrivate_heighttwo_AdjacentBoundary

private theorem FilePrivate_heighttwo_AdjacentBoundary.boundary_algebra {R : Type*} [CommRing R] (z : R) (u C V : ℕ → R)
    (n : ℕ) (hz : z^4=0) (hc0 : C 0=1) (hv0 : V 0=1)
    (hc : ∀ i<n, C (i+1)=C i*(1+z*u i))
    (hv : ∀ i<n, V (i+1)=V i*(1-z*u i)^2*(1+z*u i))
    (hend : V n=C n) :
    2*C n-2 + (∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2)) =
      z*h u n+z^2*e2 u n+z^3*e3 u n - 2*z^2*S u 2 n + 2*z^3*b u n+3*z^3*S u 3 n := by
  have cp (i : ℕ) (hi : i≤n) :
      C i=1+z*h u i+z^2*e2 u i+z^3*e3 u i := by
    induction i with
    | zero => simp [hc0,h,e2,e3]
    | succ i ih =>
      rw [hc i (by omega),ih (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _,
        show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
        show e3 u (i+1)=e3 u i+u i*e2 u i from sum_range_succ _ _]
      linear_combination u i*e3 u i*hz
  have vp (i : ℕ) (hi : i≤n) : z^2*V i=z^2-z^3*h u i := by
    induction i with
    | zero => simp [hv0,h]
    | succ i ih =>
      have eqn := ih (by omega)
      rw [hv i (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _]
      linear_combination ((1-z*u i)^2*(1+z*u i))*eqn +
        (-(u i)^2 + h u i*u i + z*(u i)^3 + z*h u i*(u i)^2-z^2*h u i*(u i)^3)*hz
  have row (i : ℕ) (hi : i<n) :
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) =
        (V i - V (i+1)) - 2*z^2*(u i)^2 + 2*z^3*((u i)^2*h u i)+3*z^3*(u i)^3 := by
    rw [hv i hi]
    linear_combination (-2*(u i)^2+3*z*(u i)^3)*vp i (by omega) -
      3*(u i)^3*h u i*hz
  have sums := sum_congr rfl (fun i hi => row i (mem_range.mp hi))
  have tel : (∑ i ∈ range n, (V i-V (i+1)))=V 0-V n := by
    have t := sum_range_sub V n
    rw [sum_sub_distrib] at t ⊢
    linear_combination -t
  rw [sums,sum_add_distrib,sum_add_distrib,sum_sub_distrib,tel,hv0,hend,
    ←mul_sum,←mul_sum,←mul_sum,cp n le_rfl]
  unfold S b
  ring

private lemma FilePrivate_heighttwo_AdjacentBoundary.kup {R : Type*} [CommRing R] (p i : ℕ) (v : R) (hv : ((i:R)+1)*v=1) :
    ((p+(i+1)).choose (i+1) : R)=((p+i).choose i:R)*(1+(p:R)*v) := by
  have a := congrArg (fun n : ℕ => (n:R)) (Nat.add_one_mul_choose_eq (p+i) i)
  push_cast at a
  rw [show p+(i+1)=p+i+1 by omega]
  linear_combination -v*a + (((p+i).choose i:R)-((p+i+1).choose (i+1):R))*hv

theorem sum_adjacent {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (aperyZetaTwo p:R4 p)+(aperyZetaTwo (p-1):R4 p)=4 := by
  let n := p-1
  let z : R4 p := p
  let u := U p
  let A (i : ℕ) : R4 p := n.choose i
  let C (i : ℕ) : R4 p := (p+i).choose i
  let V (i : ℕ) := (A i)^2*C i
  have nz : n+1=p := by dsimp [n]; omega
  have cz : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) : ((i:R4 p)+1)*u i=1 := U_inv Fact.out i hi
  have hc (i : ℕ) (hi : i<n) : C (i+1)=C i*(1+z*u i) := kup p i _ (hu i hi)
  have ha (i : ℕ) (hi : i<n) : A (i+1)= A i*(z*u i-1) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    rw [cz] at a
    dsimp only [A]
    linear_combination u i*a - ((n.choose i:R4 p)+ (n.choose (i+1):R4 p))*hu i hi
  have hv (i : ℕ) (hi : i<n) : V (i+1)=V i*(1-z*u i)^2*(1+z*u i) := by
    simp only [V,hc i hi,ha i hi]; ring
  have vz : V n=C n := by simp [V,A]
  have iz : V 0=1 := by simp [V,A,C]
  have terms (i : ℕ) (hi : i<n) :
      (p.choose (i+1):R4 p)^2 * ((p+(i+1)).choose (i+1):R4 p) +
      (n.choose (i+1):R4 p)^2 * ((n+(i+1)).choose (i+1):R4 p) =
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    have s : (p.choose (i+1):R4 p)=z*u i*A i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.add_one_mul_choose_eq n i)
      rw [nz] at eqn
      push_cast at eqn
      dsimp only [A,z]
      linear_combination -u i*eqn - (p.choose (i+1):R4 p)*hu i hi
    have t : ((n+(i+1)).choose (i+1):R4 p) = z*u i*C i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq (p+i) i)
      rw [show p+i-i=p by omega] at eqn
      push_cast at eqn
      rw [show n+(i+1)=p+i by omega]
      dsimp only [C,z]
      linear_combination u i*eqn - ((p+i).choose (i+1):R4 p)*hu i hi
    change _^2*C (i+1) + (A (i+1))^2*_ = _
    rw [s,t,hc i hi,ha i hi]
    dsimp [V]; ring
  have last : ((p+p).choose p:R4 p) = 2*C n := by
    have eqn := Nat.choose_succ_succ (p+n) n
    change (p+n+1).choose (n+1)=(p+n).choose n + (p+n).choose (n+1) at eqn
    rw [nz,show p+n+1=p+p by omega] at eqn
    have sym : (p+n).choose p=(p+n).choose n := by
      have e := Nat.choose_symm (Nat.le_add_right p n)
      simpa only [Nat.add_sub_cancel_left] using e.symm
    rw [sym] at eqn
    dsimp [C]
    have v := congrArg (fun r : ℕ => (r:R4 p)) (show (p+p).choose p=2*(p+n).choose n by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using v
  let F (m i : ℕ) := (m.choose i:R4 p)^2*((m+i).choose i:R4 p)
  have row (m : ℕ) : (aperyZetaTwo m:R4 p)=1+∑ i ∈ range m, F m (i+1) := by
    simp only [aperyZetaTwo,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_range_succ']
    simp [F,add_comm]
  have sum : (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p) =
      2 + 2*C n + ∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    rw [row,row,show range p=range (n+1) from congrArg range nz.symm,sum_range_succ]
    have v : F p (n+1)=2*C n := by rw [nz]; simp only [F,Nat.choose_self,Nat.cast_one,one_pow,one_mul,last]
    rw [v,←sum_congr rfl (fun i hi => terms i (mem_range.mp hi)),sum_add_distrib]
    dsimp only [F]; ring
  have bound := boundary_algebra z u C V n hz (by simp [C]) iz hc hv vz
  obtain ⟨h3,h2,h1,he2,he3⟩ := harmonic_data hp7
  change z^3*S u 3 n=0 at h3
  change 3*z^2*S u 2 n=2*z^3*b u n at h2
  change 3*z*h u n= -z^3*b u n at h1
  change 2*z^2*e2 u n= -z^2*S u 2 n at he2
  change z^3*e3 u n=0 at he3
  change (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p)=4
  apply (nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p) : IsUnit (6:R4 p)).mul_left_cancel
  linear_combination 6*sum + 6*bound + 2*h1 + 3*he2 + 6*he3 - 5*h2 + 18*h3

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.Endpoint -/
section


open OMA.S_oeis_a362728
namespace A362728.HeightTwo.HarmonicLift

/-- The integer representative gives one common lift to all three moduli. -/
def kappa (p : ℕ) : ℕ := ((3:R4 p)⁻¹*b (U p) (p-1)).val

theorem adjacent_residue {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (hraw : (A108628 (p-1):R4 p)-1= -(p:R4 p)^3*
      ((3:R4 p)⁻¹*b (U p) (p-1))*3) :
    (p:ℤ)^4 ∣ ((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5) -
      (p:ℤ)^2*(5*p*(kappa p:ℤ)) := by
  have h := hraw
  have hb := congrArg (fun n : ℕ => (n:R4 p)) (five_mul_a108628 (p-1))
  rw [show p-1+1=p by omega] at hb
  push_cast at hb
  have hk : (kappa p:R4 p)=(3:R4 p)⁻¹*b (U p) (p-1) := ZMod.natCast_zmod_val _
  have adj := sum_adjacent (p:=p) hp
  have hh : (aperyZetaTwo p:R4 p)+2*(aperyZetaTwo (p-1):R4 p)-5 =
      (p:R4 p)^2*(5*p*(kappa p:R4 p)) := by
    rw [hk]
    apply (nat_unit (Fact.out : p.Prime) (by decide : 0<3) (by omega : 3<p) :
      IsUnit (3:R4 p)).mul_left_cancel
    linear_combination hb + 5*adj - 5*h
  have hz : ((((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5)-
      (p:ℤ)^2*(5*p*(kappa p:ℤ)):ℤ):R4 p)=0 := by push_cast; exact sub_eq_zero.mpr hh
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^4)).mp hz
  exact_mod_cast hz'

theorem prev_two {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (hraw : (A108628 (p-1):R4 p)-1= -(p:R4 p)^3*
      ((3:R4 p)⁻¹*b (U p) (p-1))*3) : (aperyZetaTwo (p-1):ZMod (p^2))=1 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2≤4)) (ZMod (p^2))
  have adj := congrArg f (sum_adjacent hp)
  have h := congrArg f hraw
  have z2 : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  simp only [map_add,map_natCast,map_ofNat] at adj
  simp only [map_sub,map_one,map_mul,map_neg,map_pow,map_natCast,pow_succ (p:ZMod (p^2)) 2,
    z2,zero_mul,neg_zero] at h
  have hb := congrArg (fun n : ℕ => (n:ZMod (p^2))) (five_mul_a108628 (p-1))
  rw [show p-1+1=p by omega] at hb
  push_cast at hb
  have u3 : IsUnit (3:ZMod (p^2)) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
  apply u3.mul_left_cancel
  linear_combination hb + 2*adj - 5*h

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.RawPairing -/
section


open Finset
namespace A362728.HeightTwo

/-- Pairing the coefficient of the raw cubic error with its opposite digit
leaves the signed square sum of one Apéry block. -/
theorem raw_cubic_pairing {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    10 * (∑ i ∈ range (p-1), ((i:ZMod p)+1) *
      Harmonic.raw p (i+1) * (aperyZetaTwo (p-1-i):ZMod p)) =
        -∑ i ∈ range p, (-1:ZMod p)^i * (aperyZetaTwo i:ZMod p)^2 := by
  let B (i : ℕ) : ZMod p := aperyZetaTwo i
  let f (i : ℕ) := ((i:ZMod p)+1)*B (i+1)*B (p-1-i)
  let g (i : ℕ) := ((i:ZMod p)+1)*B i*B (p-1-i)
  let h (i : ℕ) := B i*B (p-1-i)
  have fr (i : ℕ) (hi : i<p-1) : f (p-1-1-i) = -f i := by
    have ix : p-1-1-i+1=p-1-i := by omega
    have iy : p-1-(p-1-1-i)=i+1 := by omega
    have ic : ((p-1-1-i:ℕ):ZMod p)+1 = -((i:ZMod p)+1) := by
      rw [Nat.cast_sub (by omega : i ≤ p-1-1), Nat.cast_sub (by omega : 1 ≤ p-1),
        Nat.cast_sub (by omega : 1 ≤ p)]
      simp
      ring
    simp only [f,ix,iy,ic]
    ring
  have sumf : (∑ i ∈ range (p-1), f i) = 0 := by
    have e := Finset.sum_range_reflect f (p-1)
    have v : (∑ i ∈ range (p-1), f (p-1-1-i)) = -∑ i ∈ range (p-1), f i := by
      rw [←Finset.sum_neg_distrib]
      exact sum_congr rfl (fun i hi => fr i (mem_range.mp hi))
    rw [e] at v
    have u : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply (mul_eq_zero.mp (show (2:ZMod p) * (∑ i ∈ range (p-1), f i)=0 by
      linear_combination v)).resolve_left u
  have gr (i : ℕ) (hi : i<p) : g i + g (p-1-i)=h i := by
    have ix : p-1-(p-1-i)=i := by omega
    have ic : ((p-1-i:ℕ):ZMod p)+1 = -(i:ZMod p) := by
      rw [Nat.cast_sub (by omega : i ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp
      ring
    simp only [g,h,ix,ic]
    ring
  have sumg : 2*(∑ i ∈ range (p-1), g i) = ∑ i ∈ range p, h i := by
    have e : (∑ i ∈ range p, (g i + g (p-1-i))) = ∑ i ∈ range p, h i :=
      sum_congr rfl (fun i hi => gr i (mem_range.mp hi))
    rw [sum_add_distrib, Finset.sum_range_reflect] at e
    have ge : (∑ i ∈ range p, g i) = ∑ i ∈ range (p-1), g i := by
      rw [show range p=range (p-1+1) from congrArg range (by omega), sum_range_succ]
      simp [g,Nat.cast_sub (by omega : 1 ≤ p)]
    rw [ge] at e
    linear_combination e
  have raw (i : ℕ) : 5*Harmonic.raw p (i+1)=2*B (i+1)-B i := by
    have e := congrArg (fun k : ℕ => (k:ZMod p)) (five_mul_a108628 i)
    push_cast at e
    dsimp [Harmonic.raw,B]
    linear_combination e
  have sums : 5*(∑ i ∈ range (p-1), ((i:ZMod p)+1)*Harmonic.raw p (i+1)*B (p-1-i)) =
      2*(∑ i ∈ range (p-1), f i) - ∑ i ∈ range (p-1), g i := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [f,g]
    linear_combination ((i:ZMod p)+1)*B (p-1-i)*raw i
  have reflected : (∑ i ∈ range p, h i) =
      ∑ i ∈ range p, (-1:ZMod p)^i*(aperyZetaTwo i:ZMod p)^2 := by
    apply sum_congr rfl
    intro i hi
    dsimp [h,B]
    rw [Reflection.apery_reflect i (mem_range.mp hi)]
    ring
  rw [←reflected,←sumg]
  change 10*(_ : ZMod p) = _
  rw [sumf] at sums
  linear_combination 2*sums

end A362728.HeightTwo

end

/- heighttwo.Scalar -/
section


open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.Scalar

abbrev R (p : ℕ) := ZMod (p^2)
def proj (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

theorem lift_eq {p : ℕ} (x y : R p) (h : proj p x=proj p y) :
    (p:R p)*x=(p:R p)*y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast] at h
  have hz : ((a-b:ℤ):ZMod p)=0 := by push_cast; exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply sub_eq_zero.mp
  have e : ((p:ℤ)^2 : ℤ) ∣ (p:ℤ)*a-p*b := ⟨v,by linear_combination (p:ℤ)*hv⟩
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr (by exact_mod_cast e)
  push_cast at hh
  exact hh

def seed (i : ℕ) : ℕ := A108628 (i-1)
def B (p t : ℕ) : R p := aperyZetaTwo (p*t)
def a (p i : ℕ) : R p := (seed i:R p)*(i:R p)⁻¹
def raw (p : ℕ) (kappa : R p) (i : ℕ) : R p :=
  -kappa*(i:R p)^2*(aperyZetaTwo i:R p)
def pairs {S : Type*} [CommRing S] (m : ℕ) (f g : ℕ → S) :=
  ∑ i ∈ range m, f i*g (m-1-i)
def units {S : Type*} [CommRing S] (p : ℕ) (f g : ℕ → S) :=
  pairs (p-1) (fun i => f (i+1)) (fun i => g (i+1))

theorem B_reduce {p : ℕ} [Fact p.Prime] (i : ℕ) :
    proj p (B p i) = (aperyZetaTwo i:ZMod p) := by
  have h := rowSum_lucas (p:=p) (show 0<p from (Fact.out : p.Prime).pos)
    (show 0<p from (Fact.out : p.Prime).pos) i i
  have e (k : ℕ) : rowSum k k=aperyZetaTwo k := by simp [rowSum,A362728.kernel,aperyZetaTwo,sq]
  simp only [zero_add,e] at h
  have e0 : aperyZetaTwo 0=1 := by decide +kernel
  rw [e0,one_mul] at h
  simp only [B,map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem proj_inv {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : 0<j) (hpj : j<p) :
    proj p (j:R p)⁻¹=(j:ZMod p)⁻¹ := by
  have u : IsUnit (j:R p) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt hj hpj)
  have v := congrArg (proj p) (ZMod.mul_inv_of_unit _ u)
  simp only [map_mul,map_natCast,map_one] at v
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using v)

/-- The mixed term in the kernel, with the outer-digit correlation retained. -/
theorem mixed {p : ℕ} [Fact p.Prime] (hp : 7≤p) (kappa : R p) :
    (p:R p)*(10*units p (a p) (raw p kappa)) =
      (p:R p)*(kappa*pairs p (B p) (B p)) := by
  apply lift_eq
  simp only [map_mul,map_ofNat]
  have pr := raw_cubic_pairing (p:=p) hp
  have ea : proj p (units p (a p) (raw p kappa)) =
      -(proj p kappa)*(∑ i ∈ range (p-1), ((i:ZMod p)+1)*Harmonic.raw p (i+1)*
          (aperyZetaTwo (p-1-i):ZMod p)) := by
    simp only [units,pairs,map_sum,map_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have hi' : i+1<p := by omega
    have hsub : p-1-1-i+1=p-1-i := by omega
    have hcast : ((p-1-i:ℕ):ZMod p)= -((i:ZMod p)+1) := by
      rw [Nat.cast_sub (by omega : i≤p-1),Nat.cast_sub (by omega : 1≤p)]
      simp; ring
    have nz : ((i:ZMod p)+1) ≠ 0 := by
      rw [←Nat.cast_succ]; exact fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi'
        ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [hsub]
    simp only [a,raw,map_mul,map_natCast,map_neg,map_pow]
    rw [proj_inv (Nat.succ_pos i) hi']
    simp only [Nat.cast_succ,hcast]
    change _ = -proj p kappa * (((i:ZMod p)+1)*(seed (i+1):ZMod p)*_)
    field_simp
  have eb : proj p (pairs p (B p) (B p)) =
      ∑ i ∈ range p, (-1:ZMod p)^i*(aperyZetaTwo i:ZMod p)^2 := by
    simp only [pairs,map_sum,map_mul,B_reduce]
    apply sum_congr rfl
    intro i hi
    rw [Reflection.apery_reflect i (mem_range.mp hi)]
    ring
  rw [ea,eb]
  linear_combination -(proj p kappa)*pr

theorem cancel {p : ℕ} [Fact p.Prime] (hp : 7≤p) (kappa q : R p) (d : ℕ → R p)
    (hw : units p (a p) (a p)=(p:R p)*q)
    (hm : 5*(units p (a p) (a p)-(p:R p)*units p (a p) d)= -(p:R p)*kappa) :
    (p:R p)*(2*units p (a p) (raw p kappa)+pairs p (B p) (B p)*(q-units p (a p) d))=0 := by
  have u5 : IsUnit (5:R p) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p))
  apply u5.mul_left_cancel
  rw [mul_zero]
  linear_combination mixed hp kappa + pairs p (B p) (B p)*hm - 5*pairs p (B p) (B p)*hw

end A362728.HeightTwo.Scalar

end

/- heighttwo.lifting.RefinedBinomial -/
section


open Finset
namespace A362728.HeightTwo.Binomial
namespace FilePrivate_heighttwo_lifting_RefinedBinomial
end FilePrivate_heighttwo_lifting_RefinedBinomial
open FilePrivate_heighttwo_lifting_RefinedBinomial

def block (p t : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (p*t+r)
def freeFact (p m : ℕ) : ℕ := ∏ t ∈ range m, block p t

private lemma FilePrivate_heighttwo_lifting_RefinedBinomial.fact_split (p m : ℕ) (hp : 0 < p) :
    (p*m).factorial = p^m * m.factorial * freeFact p m := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have hb : (p*m).factorial * block p m = (p*m+(p-1)).factorial := by
      rw [← Nat.factorial_mul_ascFactorial,Nat.ascFactorial_eq_prod_range,
        block,prod_Ico_eq_prod_range]
      congr 1
      apply prod_congr rfl
      intro i _
      omega
    have h : p*(m+1)=(p*m+(p-1))+1 := by rw [Nat.mul_succ]; omega
    rw [h,Nat.factorial_succ,← hb,ih,pow_succ,Nat.factorial_succ]
    simp only [freeFact,prod_range_succ]
    rw [show p*m+(p-1)+1=p*(m+1) by omega]
    ring

theorem choose_cross (p a b : ℕ) (hp : 0 < p) :
    (p*(a+b)).choose (p*b) * (freeFact p a * freeFact p b) =
      (a+b).choose b * freeFact p (a+b) := by
  let k := p^(a+b) * a.factorial * b.factorial
  have hk : 0 < k := by dsimp [k]; positivity
  apply Nat.eq_of_mul_eq_mul_right hk
  have hf := Nat.add_choose_mul_factorial_mul_factorial (p*a) (p*b)
  rw [←Nat.mul_add,fact_split p a hp,fact_split p b hp,fact_split p (a+b) hp,
    ←Nat.add_choose_mul_factorial_mul_factorial a b,pow_add] at hf
  dsimp [k]
  rw [pow_add]
  linear_combination (norm := ring) hf

theorem shifted_cross (p a b : ℕ) (hp : 0 < p) (hab : 0 < a+b) :
    (p*(a+b)-1).choose (p*b) * (freeFact p a * freeFact p b) =
      (a+b-1).choose b * freeFact p (a+b) := by
  have hn : 0 < p*(a+b) := Nat.mul_pos hp hab
  have hlo := Nat.choose_mul_succ_eq (a+b-1) b
  have hhi := Nat.choose_mul_succ_eq (p*(a+b)-1) (p*b)
  rw [Nat.sub_add_cancel hab, Nat.add_sub_cancel_right] at hlo
  rw [Nat.sub_add_cancel hn, Nat.mul_add,Nat.add_sub_cancel_right,← Nat.mul_add] at hhi
  apply Nat.eq_of_mul_eq_mul_right hn
  calc
    _ = ((p*(a+b)-1).choose (p*b) * (p*(a+b))) * (freeFact p a * freeFact p b) := by ring
    _ = _ := by rw [hhi]
    _ = ((a+b).choose b*freeFact p (a+b))*(p*a) := by rw [←choose_cross p a b hp]; ring
    _ = _ := by
      calc
        _ = ((a+b).choose b * a)*(p*freeFact p (a+b)) := by ring
        _ = _ := by rw [←hlo]; ring

/-- Newton's identities through degree three over any commutative ring. -/
theorem product_cubic {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    (z : R) (hz : z^4=0) :
    6*(∏ i ∈ s, (1+z*f i)) =
      6+6*z*(∑ i ∈ s, f i) +
      3*z^2*((∑ i ∈ s, f i)^2-∑ i ∈ s, f i^2) +
      z^3*((∑ i ∈ s, f i)^3-3*(∑ i ∈ s, f i)*(∑ i ∈ s, f i^2)+2*∑ i ∈ s, f i^3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha,prod_insert ha]
    linear_combination (norm := (ring_nf; simp [hz])) (1+z*f a)*ih

abbrev R4 (p : ℕ) := ZMod (p^4)
def harmonic (p s : ℕ) : R4 p := ∑ r ∈ Ico 1 p, (r:R4 p)⁻¹ ^ s

theorem small_unit {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    IsUnit (r : R4 p) := by
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)]
  exact Nat.not_dvd_of_pos_of_lt hr hrp

theorem block_formula {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0) (t : ℕ) :
    (block p t : R4 p) = (block p 0 : R4 p) *
      (1-(3:R4 p)⁻¹*(p:R4 p)^3*b*((t:R4 p)+(t:R4 p)^2)) := by
  let z : R4 p := p
  let v : R4 p := t
  have hz : z^4=0 := by change (p:R4 p)^4=0; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hv : (z*v)^4=0 := by rw [mul_pow,hz,zero_mul]
  have hp3 := small_unit hp (by decide : 0 < 3) (by omega : 3 < p)
  have hp6 := small_unit hp (by decide : 0 < 6) (by omega : 6 < p)
  have hi3 : (3:R4 p)*(3:R4 p)⁻¹=1 := ZMod.mul_inv_of_unit _ hp3
  have h := product_cubic (Ico 1 p) (fun i => (i:R4 p)⁻¹) (z*v) hv
  change 3*z*harmonic p 1 = -z^3*b at h1
  change 3*z^2*harmonic p 2 = 2*z^3*b at h2
  change z^3*harmonic p 3 = 0 at h3
  have h1' : z*harmonic p 1 = -(3:R4 p)⁻¹*z^3*b := by
    linear_combination (3:R4 p)⁻¹*h1 - (z*harmonic p 1)*hi3
  have h2' : z^2*harmonic p 2 = 2*(3:R4 p)⁻¹*z^3*b := by
    linear_combination (3:R4 p)⁻¹*h2 - (z^2*harmonic p 2)*hi3
  have hcalc : (∏ i ∈ Ico 1 p, (1+(z*v)*(i:R4 p)⁻¹)) =
      1-(3:R4 p)⁻¹*z^3*b*(v+v^2) := by
    apply hp6.mul_left_cancel
    change 6*_ = 6*_
    have H (s : ℕ) : (∑ i ∈ Ico 1 p, (i:R4 p)⁻¹ ^ s) = harmonic p s := rfl
    rw [show (∑ i ∈ Ico 1 p, (i:R4 p)⁻¹) = harmonic p 1 by simp [harmonic],H 2,H 3] at h
    rw [h]
    have h11 : z^2*(harmonic p 1)^2=0 := by
      rw [←mul_pow,h1',mul_pow,mul_pow,←pow_mul,show 3*2=4+2 by decide,pow_add,hz]
      ring
    have h111 : z^3*(harmonic p 1)^3=0 := by
      calc _ = (z^2*(harmonic p 1)^2)*(z*harmonic p 1) := by ring
           _ = 0 := by rw [h11,zero_mul]
    have h12 : z^3*harmonic p 1*harmonic p 2=0 := by
      calc _ = (z*harmonic p 1)*(z^2*harmonic p 2) := by ring
           _ = 0 := by
             rw [h1',h2']
             linear_combination -2*(3:R4 p)⁻¹^2*b^2*z^2*hz
    linear_combination 6*v*h1' - 3*v^2*h2' + 3*v^2*h11 + v^3*h111 -
      3*v^3*h12 + 2*v^3*h3
  rw [←hcalc]
  unfold block
  push_cast
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  have hunit := ZMod.mul_inv_of_unit (i:R4 p) (small_unit hp hi'.1 hi'.2)
  dsimp [z,v]
  linear_combination -(p:R4 p)*(t:R4 p)*hunit

private lemma FilePrivate_heighttwo_lifting_RefinedBinomial.freed {p : ℕ} (g : R4 p) (hg : g^2=0)
    (h : ∀ t : ℕ, (block p t:R4 p) = (block p 0:R4 p)*
      (1-3*g*((t:R4 p)+(t:R4 p)^2))) (m : ℕ) :
    (freeFact p m:R4 p)=(block p 0:R4 p)^m *
      (1-g*((m:R4 p)^3-(m:R4 p))) := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have eqn : freeFact p (m+1) = freeFact p m * block p m := by
      simp only [freeFact,prod_range_succ]
    rw [eqn,Nat.cast_mul,ih,h m,pow_succ (block p 0:R4 p) m,Nat.cast_succ]
    ring_nf
    simp [hg]

private theorem FilePrivate_heighttwo_lifting_RefinedBinomial.resolve_cross {p : ℕ} (a b high low : ℕ) (g : R4 p) (hg : g^2=0)
    (hunit : IsUnit (block p 0:R4 p))
    (hfree : ∀ m : ℕ, (freeFact p m:R4 p)=(block p 0:R4 p)^m *
      (1-g*((m:R4 p)^3-(m:R4 p))))
    (hc : high*(freeFact p a*freeFact p b)=low*freeFact p (a+b)) :
    (high:R4 p) = (low:R4 p)*(1-3*g*(a:R4 p)*b*((a:R4 p)+b)) := by
  have h := congrArg (fun n : ℕ => (n:R4 p)) hc
  simp only [Nat.cast_mul,hfree,Nat.cast_add] at h
  have hh : (high:R4 p)*(1-g*((a:R4 p)^3-a))*(1-g*((b:R4 p)^3-b)) =
      (low:R4 p)*(1-g*(((a:R4 p)+(b:R4 p))^3-((a:R4 p)+(b:R4 p)))) := by
    apply (hunit.pow (a+b)).mul_left_cancel
    rw [pow_add] at h ⊢
    linear_combination h
  have hg3 : g^3=0 := by rw [pow_succ,hg,zero_mul]
  linear_combination (norm := (ring_nf; simp [hg,hg3]))
    (1+g*((a:R4 p)^3-a+(b:R4 p)^3-b))*hh

theorem refined_chooses {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0) (a c : ℕ) :
    let factor := 1-(3:R4 p)⁻¹*(p:R4 p)^3*b*a*c*((a:R4 p)+c)
    ((p*(a+c)).choose (p*c):R4 p) = ((a+c).choose c:R4 p) * factor ∧
    (0 < a+c → ((p*(a+c)-1).choose (p*c):R4 p)=((a+c-1).choose c:R4 p)*factor) := by
  let g := (3:R4 p)⁻¹^2*(p:R4 p)^3*b
  have hi : (3:R4 p)*(3:R4 p)⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (small_unit hp (by decide) (by omega : 3 < p))
  have hz : (p:R4 p)^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hg : g^2=0 := by
    dsimp [g]
    ring_nf
    rw [show (p:R4 p)^6=(p:R4 p)^4*(p:R4 p)^2 by ring,hz]
    ring
  have h3g : 3*g = (3:R4 p)⁻¹*(p:R4 p)^3*b := by
    dsimp [g]
    linear_combination (3:R4 p)⁻¹*(p:R4 p)^3*b*hi
  have hb (t : ℕ) : (block p t:R4 p) = (block p 0:R4 p)*
      (1-3*g*((t:R4 p)+(t:R4 p)^2)) := by
    rw [h3g,block_formula hp h7 b h1 h2 h3 t]
  have hu : IsUnit (block p 0:R4 p) := by
    have ht : block p 0 = (p-1).factorial := by
      simp only [block,Nat.mul_zero,zero_add]
      simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using prod_Ico_id_eq_factorial (p-1)
    rw [ht,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4),hp.dvd_factorial]
    omega
  dsimp only
  rw [←h3g]
  exact ⟨resolve_cross a c _ _ g hg hu (freed g hg hb) (choose_cross p a c hp.pos),
    fun hac => resolve_cross a c _ _ g hg hu (freed g hg hb) (shifted_cross p a c hp.pos hac)⟩

end A362728.HeightTwo.Binomial

end

/- heighttwo.lifting.RawWeights -/
section


open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.Weights
namespace FilePrivate_heighttwo_lifting_RawWeights
end FilePrivate_heighttwo_lifting_RawWeights
open FilePrivate_heighttwo_lifting_RawWeights

def W (j a : ℕ) : ℕ := (j.choose a)^2*(j+a-1).choose j
def T (j a : ℕ) : ℕ := (j.choose a)^2*(j+a).choose a
def H (j a : ℕ) : ℕ := ((j-1).choose a)^2*(j+a).choose a

theorem W_sum {j : ℕ} (hj : 0 < j) : A108628 (j-1)=∑ a ∈ range (j+1),W j a := by
  rw [← A362728Quad.alternate_eq,A362728Quad.alternate,show j-1+2=j+1 by omega]
  refine sum_congr rfl fun a _ => ?_
  rw [show j-1+1=j by omega]
  cases a with
  | zero => simp [W,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
  | succ a =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,W]
    rw [show j-1+(a+1)=j+a by omega,show j+(a+1)-1=j+a by omega,
      ← Nat.choose_symm (show a ≤ j+a by omega),Nat.add_sub_cancel_right]

theorem T_sum (j : ℕ) : aperyZetaTwo j=∑ a ∈ range (j+1),T j a := rfl

private theorem FilePrivate_heighttwo_lifting_RawWeights.up_right {R : Type*} [CommRing R] (j a : ℕ) :
    ((a:R)+1)*(j.choose (a+1):R)=((j:R)-a)*(j.choose a:R) := by
  by_cases h : a ≤ j
  · have h' := congrArg (fun k : ℕ => (k:R)) (Nat.choose_succ_right_eq j a)
    push_cast [h] at h'
    linear_combination h'
  · simp [Nat.choose_eq_zero_of_lt (show j<a by omega),Nat.choose_eq_zero_of_lt (show j<a+1 by omega)]

private theorem FilePrivate_heighttwo_lifting_RawWeights.low_top {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    (j:R)*((j-1).choose a:R)=((j:R)-a)*(j.choose a:R) := by
  by_cases h : a ≤ j
  · have h' := congrArg (fun k : ℕ => (k:R)) (Nat.choose_mul_succ_eq (j-1) a)
    rw [show j-1+1=j by omega] at h'
    push_cast [h] at h'
    linear_combination h'
  · simp [Nat.choose_eq_zero_of_lt (show j<a by omega),Nat.choose_eq_zero_of_lt (show j-1<a by omega)]

theorem w_succ {R : Type*} [CommRing R] (j a : ℕ) :
    ((a:R)+1)^2*(W j (a+1):R)=((j:R)-a)^2*(T j a:R) := by
  unfold W T
  rw [show j+(a+1)-1=j+a by omega,Nat.choose_symm_add (a:=j) (b:=a)]
  push_cast
  have h := up_right (R:=R) j a
  linear_combination (((a:R)+1)*(j.choose (a+1):R)+((j:R)-a)*(j.choose a:R))*
    ((j+a).choose a:R)*h

theorem h_deg {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    (j:R)^2*(H j a:R)=((j:R)-a)^2*(T j a:R) := by
  unfold H T
  push_cast
  have h := low_top (R:=R) hj a
  linear_combination ((j:R)*((j-1).choose a:R)+((j:R)-a)*(j.choose a:R))*
    ((j+a).choose a:R)*h

theorem w_deg {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((j:R)+a)*(W j a:R) = (a:R)*(T j a:R) := by
  have h := congrArg (fun k : ℕ => (k:R)) (Nat.choose_mul_succ_eq (j+a-1) j)
  rw [show j+a-1+1=j+a by omega,Nat.add_sub_cancel_left] at h
  rw [Nat.choose_symm_add (a:=j) (b:=a)] at h
  unfold W T
  push_cast at h ⊢
  linear_combination (j.choose a:R)^2*h

theorem W_next {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((a:R)+1)^2*(W j (a+1):R)=(j:R)^2*(H j a:R) :=
  (w_succ j a).trans (h_deg hj a).symm

theorem H_step {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((a:R)+1)^3*(H j (a+1):R) =
      ((j:R)-a-1)^2*((j:R)+a+1)*(H j a:R) := by
  have f := up_right (R:=R) (j-1) a
  rw [Nat.cast_sub hj,Nat.cast_one] at f
  have g := congrArg (fun k : ℕ => (k:R)) (Nat.add_one_mul_choose_eq (j+a) a)
  unfold H
  rw [show j+(a+1)=j+a+1 by omega]
  push_cast at g ⊢
  linear_combination (((a:R)+1)*((j-1).choose (a+1):R)+((j:R)-a-1)*((j-1).choose a:R))*
    ((j:R)+a+1)*((j+a).choose a:R)*f - ((j-1).choose (a+1):R)^2*((a:R)+1)^2*g

private def FilePrivate_heighttwo_lifting_RawWeights.cert {R : Type*} [CommRing R] (j a : ℕ) : R :=
  2*((j:R)-a)*(a:R)^2*(W j a:R)

theorem correction_sum {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    (∑ a ∈ range (j+1), ((j:R)*a*(3*(j:R)-a)*(W j a:R) +
       (3*(j:R)-2)*(j:R)^2*(H j a:R))) = (j:R)^3*(aperyZetaTwo j:R) := by
  have step (a : ℕ) : (j:R)*a*(3*(j:R)-a)*(W j a:R) +
      (3*(j:R)-2)*(j:R)^2*(H j a:R) - (j:R)^3*(T j a:R) =
      cert j (a+1)-cert j a := by
    unfold cert
    push_cast
    linear_combination (a:R)*(3*(j:R)-2*a)*w_deg (R:=R) hj a +
      (3*(j:R)-2)*h_deg (R:=R) hj a - 2*((j:R)-a-1)*w_succ (R:=R) j a
  have h := sum_congr (s₁:=range (j+1)) rfl (fun a _ => step a)
  rw [sum_range_sub,sum_sub_distrib,← mul_sum,←Nat.cast_sum,←T_sum] at h
  have hz : cert (R:=R) j (j+1)=0 := by simp [cert,W]
  have h0 : cert (R:=R) j 0=0 := by simp [cert]
  rw [hz,h0,sub_zero] at h
  exact sub_eq_zero.mp h

end A362728.HeightTwo.Weights

end

/- heighttwo.lifting.RawBlocks -/
section


open Finset
open A362728.HeightTwo.Binomial A362728.HeightTwo.Weights
namespace A362728.HeightTwo.RawBlocks
namespace FilePrivate_heighttwo_lifting_RawBlocks
end FilePrivate_heighttwo_lifting_RawBlocks
open FilePrivate_heighttwo_lifting_RawBlocks

def pref (p r : ℕ) : R4 p := ∑ i ∈ Ico 1 r, (i:R4 p)⁻¹
def scale (p : ℕ) (d : R4 p) (a c : ℕ) : R4 p :=
  1-(p:R4 p)^3*d*a*c*((a:R4 p)+c)

structure LiftData (p : ℕ) (d : R4 p) : Prop where
  ordinary (a c : ℕ) :
    ((p*(a+c)).choose (p*c):R4 p)=((a+c).choose c:R4 p)*scale p d a c
  shifted (a c : ℕ) (h : 0 < a+c) :
    ((p*(a+c)-1).choose (p*c):R4 p)=((a+c-1).choose c:R4 p)*scale p d a c
  squares : (p:R4 p)^2*harmonic p 2=2*(p:R4 p)^3*d
  cubes : (p:R4 p)^3*harmonic p 3=0
  doubles : (p:R4 p)^3*(∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2)=3*(p:R4 p)^3*d

private lemma FilePrivate_heighttwo_lifting_RawBlocks.nil4 (p : ℕ) : (p:R4 p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private lemma FilePrivate_heighttwo_lifting_RawBlocks.nil_ge (p k : ℕ) (h : 4 ≤ k) : (p:R4 p)^k=0 := by
  rw [←Nat.add_sub_of_le h,pow_add,nil4,zero_mul]

private lemma FilePrivate_heighttwo_lifting_RawBlocks.base_hat {p : ℕ} (d : R4 p) (h : LiftData p d) {j a : ℕ} (ha : a<j) :
    (p:R4 p)^2*(H (p*j) (p*a):R4 p)=(p:R4 p)^2*(H j a:R4 p) := by
  have hs := h.shifted (j-a) a (by omega)
  rw [Nat.sub_add_cancel (by omega : a≤j)] at hs
  have hu := h.ordinary j a
  unfold H
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hs,hu]
  unfold scale
  ring_nf
  simp [nil_ge p 5 (by decide),nil_ge p 8 (by decide),nil_ge p 11 (by decide)]

private theorem FilePrivate_heighttwo_lifting_RawBlocks.block_unit {p : ℕ} (hp : p.Prime) (a r : ℕ) (hr : 0 < r) (hrp : r<p) :
    IsUnit ((p:R4 p)*(a:R4 p)+(r:R4 p)) := by
  rw [← Nat.cast_mul,←Nat.cast_add,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4),
    Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt hr hrp

private theorem FilePrivate_heighttwo_lifting_RawBlocks.prefix_hat {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (ha : a<j) (k : ℕ) (hk : k < p) :
    (p:R4 p)^2*(H (p*j) (p*a+k):R4 p) =
      (p:R4 p)^2*(H j a:R4 p)*(1-(p:R4 p)*j*pref p (k+1)) := by
  induction k with
  | zero => simpa [pref] using base_hat d h ha
  | succ k ih =>
    let s : R4 p := (k:R4 p)+1
    let z : R4 p := p
    let A : R4 p := H j a
    let x : R4 p := j
    let y : R4 p := a
    let V : R4 p := H (p*j) (p*a+k)
    let V' : R4 p := H (p*j) (p*a+(k+1))
    let L : R4 p := pref p (k+1)
    have hsUnit : IsUnit s := by
      change IsUnit ((k:R4 p)+1)
      rw [← Nat.cast_succ]
      exact small_unit hp (by omega) hk
    have hs := ZMod.mul_inv_of_unit s hsUnit
    have hu : IsUnit (z*y+s) := by
      simpa only [s,z,y,Nat.cast_succ] using block_unit hp a (k+1) (by omega) hk
    have hS : (z*y+s)^3*V' = (z*(x-y)-s)^2*(z*(x+y)+s)*V := by
      have hh := H_step (R:=R4 p) (j:=p*j) (Nat.mul_pos hp.pos (by omega)) (p*a+k)
      rw [show p*a+k+1=p*a+(k+1) by omega] at hh
      push_cast at hh
      dsimp [s,z,x,y,V,V']
      linear_combination hh
    have hV : z^2*V=z^2*A*(1-z*x*L) := ih (by omega)
    have hL : pref p (k+1+1)=L+s⁻¹ := by
      simp only [pref,L,s,sum_Ico_succ_top (by omega : 1≤k+1),Nat.cast_succ]
    rw [hL]
    change z^2*V'=z^2*A*(1-z*x*(L+s⁻¹))
    apply (hu.pow 3).mul_left_cancel
    have h4 : z^4=0 := nil4 p
    have h5 : z^5=0 := nil_ge p 5 (by decide)
    have h6 : z^6=0 := nil_ge p 6 (by decide)
    linear_combination (norm := (ring_nf; simp [h4,h5,h6]))
      z^2*hS + (z*(x-y)-s)^2*(z*(x+y)+s)*hV + z^3*A*x*s^2*hs

theorem unit_weight {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a r : ℕ} (ha : a<j) (hr : 0 < r) (hrp : r<p) :
    (W (p*j) (p*a+r):R4 p) = (p:R4 p)^2*(j:R4 p)^2*(H j a:R4 p)*(r:R4 p)⁻¹^2*
      (1-(p:R4 p)*((j:R4 p)*pref p r + 2*(a:R4 p)*(r:R4 p)⁻¹)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let s : R4 p := (k:R4 p)+1
  let z : R4 p := p
  let x : R4 p := j
  let y : R4 p := a
  let A : R4 p := H j a
  let V : R4 p := H (p*j) (p*a+k)
  let L : R4 p := pref p (k+1)
  have hu : IsUnit (z*y+s) := by
    simpa only [s,z,y,Nat.cast_succ] using block_unit hp a (k+1) (by omega) hrp
  have hs : s*s⁻¹=1 := by
    apply ZMod.mul_inv_of_unit
    simpa only [s,Nat.cast_succ] using small_unit hp (by omega : 0<k+1) hrp
  have hv : z^2*V=z^2*A*(1-z*x*L) := prefix_hat hp d h ha k (by omega)
  have hW : (z*y+s)^2*(W (p*j) (p*a+k.succ):R4 p)=(z*x)^2*V := by
    have hw := W_next (R:=R4 p) (j:=p*j) (Nat.mul_pos hp.pos (by omega)) (p*a+k)
    rw [show p*a+k+1=p*a+k.succ by omega] at hw
    push_cast at hw
    dsimp [s,z,x,y,V]
    linear_combination hw
  simp only [Nat.cast_succ]
  change _ = z^2*x^2*A*s⁻¹^2*(1-z*(x*L+2*y*s⁻¹))
  apply (hu.pow 2).mul_left_cancel
  have hinv : (z*y+s)*s⁻¹ = 1+z*y*s⁻¹ := by rw [add_mul,hs,add_comm]
  have h4 : z^4=0 := nil4 p
  have h5 : z^5=0 := nil_ge p 5 (by decide)
  calc
    _ = (z*x)^2*V := hW
    _ = z^2*x^2*A*(1-z*x*L) := by linear_combination x^2*hv
    _ = (1+z*y*s⁻¹)^2*z^2*x^2*A*(1-z*(x*L+2*y*s⁻¹)) := by ring_nf; simp [h4,h5]
    _ = _ := by rw [←hinv]; ring

theorem unit_block {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (ha : a<j) :
    (∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R4 p)) =
      (p:R4 p)^3*d*(j:R4 p)^2*(2-3*(j:R4 p))*(H j a:R4 p) := by
  let z : R4 p := p
  let x : R4 p := j
  let y : R4 p := a
  let A : R4 p := H j a
  calc
    _ = ∑ r ∈ Ico 1 p, (z^2*x^2*A*(r:R4 p)⁻¹^2 -
      z^3*x^3*A*(pref p r*(r:R4 p)⁻¹^2) - 2*z^3*x^2*y*A*(r:R4 p)⁻¹^3) := by
        refine sum_congr rfl fun r hr => ?_
        rw [unit_weight hp d h ha (mem_Ico.mp hr).1 (mem_Ico.mp hr).2]
        dsimp [z,x,y,A]
        ring
    _ = _ := by
      simp only [sum_sub_distrib,←mul_sum]
      change z^2*x^2*A*harmonic p 2 - z^3*x^3*A*(∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2) -
        2*z^3*x^2*y*A*harmonic p 3 = z^3*d*x^2*(2-3*x)*A
      linear_combination x^2*A*h.squares - x^3*A*h.doubles - 2*x^2*y*A*h.cubes

theorem multiple_weight {p : ℕ} (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (hj : 0 < j) (ha : a≤j) :
    (W (p*j) (p*a):R4 p) = (W j a:R4 p) *
      (1-(p:R4 p)^3*d*j*a*(3*(j:R4 p)-a)) := by
  have hf := h.ordinary (j-a) a
  rw [Nat.sub_add_cancel ha] at hf
  have ht := h.shifted a j (by omega)
  rw [Nat.add_comm a j] at ht
  unfold W
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hf,ht]
  unfold scale
  rw [Nat.cast_sub ha]
  ring_nf
  simp [nil_ge p 6 (by decide),nil_ge p 9 (by decide)]

end A362728.HeightTwo.RawBlocks

end

/- heighttwo.lifting.RawAssembly -/
section


open Finset OMA.S_oeis_a362728
open A362728.HeightTwo.Binomial A362728.HeightTwo.Weights
namespace A362728.HeightTwo.RawBlocks

theorem split_indices {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (j : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (p*j+1), f i) = (∑ a ∈ range (j+1), f (p*a)) +
      ∑ a ∈ range j, ∑ r ∈ Ico 1 p, f (p*a+r) := by
  have step (n : ℕ) : (∑ i ∈ range (p*n), f i) =
      (∑ a ∈ range n, f (p*a)) + ∑ a ∈ range n, ∑ r ∈ Ico 1 p, f (p*a+r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : (∑ r ∈ range p, f (p*n+r)) = f (p*n) + ∑ r ∈ Ico 1 p, f (p*n+r) := by
        rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot hp]
        simp
      rw [Nat.mul_succ,sum_range_add,ih,hb,sum_range_succ,sum_range_succ]
      abel
  rw [sum_range_succ,step j,sum_range_succ]
  abel

theorem raw_of_data {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):R4 p) - (A108628 (j-1):R4 p) =
      -(p:R4 p)^3*d*(j:R4 p)^3*(aperyZetaTwo j:R4 p) := by
  rw [W_sum (Nat.mul_pos hp.pos hj),W_sum hj]
  simp only [Nat.cast_sum]
  rw [split_indices hp.pos j (fun i => (W (p*j) i:R4 p))]
  let z : R4 p := p
  let x : R4 p := j
  let M (a : ℕ) := x*(a:R4 p)*(3*x-a)*(W j a:R4 p)
  let U (a : ℕ) := (3*x-2)*x^2*(H j a:R4 p)
  have hm : (∑ a ∈ range (j+1), (W (p*j) (p*a):R4 p)) =
      (∑ a ∈ range (j+1), (W j a:R4 p)) - z^3*d*∑ a ∈ range (j+1), M a := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [multiple_weight d h hj (Nat.le_of_lt_succ (mem_range.mp ha))]
    dsimp [M,x,z]
    ring
  have hU : (∑ a ∈ range j, ∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R4 p)) =
      -(z^3*d*∑ a ∈ range (j+1), U a) := by
    have hz : U j=0 := by
      simp [U,H,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
    rw [sum_range_succ U j,hz,add_zero,mul_sum,←sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [unit_block hp d h (mem_range.mp ha)]
    dsimp [U,x,z]
    ring
  have hC : (∑ a ∈ range (j+1), M a)+(∑ a ∈ range (j+1), U a) =
      x^3*(aperyZetaTwo j:R4 p) := by
    rw [←sum_add_distrib]
    exact Weights.correction_sum hj
  rw [hm,hU]
  change _ = -z^3*d*x^3*(aperyZetaTwo j:R4 p)
  linear_combination -z^3*d*hC

theorem raw_digit_mod_four {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (hb : b=∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0)
    {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):R4 p) - (A108628 (j-1):R4 p) =
      -(p:R4 p)^3*((3:R4 p)⁻¹*b)*(j:R4 p)^3*(aperyZetaTwo j:R4 p) := by
  let d := (3:R4 p)⁻¹*b
  have hi : (3:R4 p)*(3:R4 p)⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (small_unit hp (by decide) (by omega : 3 < p))
  apply raw_of_data hp d _ hj
  constructor
  · intro a c
    have hx := (refined_chooses hp h7 b h1 h2 h3 a c).1
    dsimp [scale,d] at *
    linear_combination hx
  · intro a c hac
    have hx := (refined_chooses hp h7 b h1 h2 h3 a c).2 hac
    dsimp [scale,d] at *
    linear_combination hx
  · dsimp [d]
    linear_combination (3:R4 p)⁻¹*h2 - (p:R4 p)^2*harmonic p 2*hi
  · exact h3
  · rw [←hb]
    dsimp [d]
    linear_combination -(p:R4 p)^3*b*hi

end A362728.HeightTwo.RawBlocks

end

/- heighttwo.lifting.RawFinal -/
section


open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.RawBlocks

theorem raw_digit_mod_four_all {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):ZMod (p^4)) - (A108628 (j-1):ZMod (p^4)) =
      -(p:ZMod (p^4))^3*((3:ZMod (p^4))⁻¹ * HarmonicLift.b (HarmonicLift.U p) (p-1))*
        (j:ZMod (p^4))^3*(aperyZetaTwo j:ZMod (p^4)) := by
  have hS (s : ℕ) : Binomial.harmonic p s = HarmonicLift.S (HarmonicLift.U p) s (p-1) := by
    simp only [Binomial.harmonic,HarmonicLift.S,HarmonicLift.U,sum_Ico_eq_sum_range,
      Nat.cast_add,Nat.cast_one,add_comm (1:ZMod (p^4))]
  have hP (r : ℕ) : pref p (1+r) = HarmonicLift.h (HarmonicLift.U p) r := by
    simp only [pref,HarmonicLift.h,HarmonicLift.U,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
      Nat.cast_add,Nat.cast_one,add_comm (1:ZMod (p^4))]
  obtain ⟨h3,h2,h1,_,_⟩ := HarmonicLift.harmonic_data (p:=p) hp7
  apply raw_digit_mod_four Fact.out hp7 _ _ _ _ _ hj
  · rw [sum_Ico_eq_sum_range]
    simp only [hP,HarmonicLift.b,HarmonicLift.U,Nat.cast_add,Nat.cast_one,
      add_comm (1:ZMod (p^4))]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · rw [hS]
    simpa only [HarmonicLift.S,HarmonicLift.h,pow_one] using h1
  · rwa [hS]
  · rwa [hS]

end A362728.HeightTwo.RawBlocks

end

/- heighttwo.lifting.Digits -/
section


open OMA.S_oeis_a362728
namespace A362728.HeightTwo.Digits
namespace FilePrivate_heighttwo_lifting_Digits
end FilePrivate_heighttwo_lifting_Digits
open FilePrivate_heighttwo_lifting_Digits

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem rec_zero {R : Type*} [CommRing R] (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
      (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,Finset.sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

theorem jet_equation {R : Type*} [CommRing R] (x e a b c a' b' c' : R) (he : e^2=0)
    (h0 : (x+1)^2*a=(11*x*(x+1)+3)*b+x^2*c)
    (hd : (x+1)^2*a'=(11*x*(x+1)+3)*b' + x^2*c' +
      11*(2*x+1)*b + 2*x*c - 2*(x+1)*a) :
    (x+e+1)^2*(a+e*a') = (11*(x+e)*(x+e+1)+3)*(b+e*b') +
      (x+e)^2*(c+e*c') := by
  have he3 : e^3=0 := by rw [pow_succ,he,zero_mul]
  linear_combination (norm := (ring_nf; simp [he,he3])) h0 + e*hd

private lemma FilePrivate_heighttwo_lifting_Digits.digit_unit {p i : ℕ} (hp : p.Prime) (hi : i+1<p) :
    IsUnit ((i:ZMod (p^2))+1) := by
  rw [← Nat.cast_succ,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi

/-- First formal derivative of the Apéry recurrence with respect to an additive
shift of the index, normalized to have derivative zero in the initial row. -/
def derivative (p : ℕ) : ℕ → ZMod (p^2)
  | 0 => 0
  | k+1 => (((k:ZMod (p^2))+1)⁻¹)^2 *
      ((11*(k:ZMod (p^2))*((k:ZMod (p^2))+1)+3)*derivative p k +
       (k:ZMod (p^2))^2*derivative p (k-1) +
       11*(2*(k:ZMod (p^2))+1)*B (ZMod (p^2)) k +
       2*(k:ZMod (p^2))*B (ZMod (p^2)) (k-1) -
       2*((k:ZMod (p^2))+1)*B (ZMod (p^2)) (k+1))
termination_by k => k

theorem derivative_rec {p k : ℕ} (hp : p.Prime) (hk : k+1<p) :
    ((k:ZMod (p^2))+1)^2 * derivative p (k+1) =
      (11*(k:ZMod (p^2))*((k:ZMod (p^2))+1)+3)*derivative p k +
       (k:ZMod (p^2))^2*derivative p (k-1) +
       11*(2*(k:ZMod (p^2))+1)*B (ZMod (p^2)) k +
       2*(k:ZMod (p^2))*B (ZMod (p^2)) (k-1) -
       2*((k:ZMod (p^2))+1)*B (ZMod (p^2)) (k+1) := by
  obtain ⟨u,hu⟩ := digit_unit hp hk
  rw [derivative,←mul_assoc,←mul_pow,←hu,ZMod.inv_coe_unit]
  simp

private theorem FilePrivate_heighttwo_lifting_Digits.p_nil {p : ℕ} (t : ℕ) : ((p*t:ℕ):ZMod (p^2))^2=0 := by
  rw [Nat.cast_mul,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]

theorem apery_digit {p : ℕ} (hp : p.Prime) (t i : ℕ) (hi : i<p) :
    B (ZMod (p^2)) (p*t+i) = B (ZMod (p^2)) (p*t) *
      (B (ZMod (p^2)) i + ((p*t:ℕ):ZMod (p^2))*derivative p i) := by
  let R := ZMod (p^2)
  let e : R := (p*t:ℕ)
  have he : e^2=0 := p_nil t
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [B,aperyZetaTwo,derivative]
    | succ k =>
      have hk := ih k (by omega) (by omega)
      have hbase := rec_zero (R:=R) (p*t+k)
      have hjet := jet_equation (k:R) e (B R (k+1)) (B R k) (B R (k-1))
        (derivative p (k+1)) (derivative p k) (derivative p (k-1))
        he (rec_zero k) (derivative_rec hp hi)
      have u : IsUnit (((k:R)+e+1)^2) := by
        apply IsUnit.pow
        change IsUnit ((k:ZMod (p^2))+((p*t:ℕ):ZMod (p^2))+1)
        rw [←Nat.cast_add,←Nat.cast_succ,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
        rw [show (k+p*t).succ=p*t+(k+1) by omega,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hi
      change B R (p*t+(k+1)) = B R (p*t)*(B R (k+1)+e*derivative p (k+1))
      apply u.mul_left_cancel
      rw [show p*t+k+1=p*t+(k+1) by omega,Nat.cast_add,add_comm ((p*t:ℕ):R),
        hk] at hbase
      change ((k:R)+e+1)^2 * B R (p*t+(k+1)) =
        (11*((k:R)+e)*((k:R)+e+1)+3)*
          (B R (p*t)*(B R k+e*derivative p k)) +
        ((k:R)+e)^2*B R (p*t+k-1) at hbase
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_add,he,zero_mul,add_zero] at hbase hjet
        linear_combination hbase - B R (p*t)*hjet
      | succ j =>
        have prev := ih j (by omega) (by omega)
        rw [show p*t+(j+1)-1=p*t+j by omega,prev] at hbase
        simp only [Nat.succ_sub_one] at hjet
        linear_combination hbase - B R (p*t)*hjet

theorem raw_digit {p : ℕ} (hp : p.Prime) (t i : ℕ) (hi : 0 < i) (hip : i<p) :
    5*(A108628 (p*t+i-1) : ZMod (p^2)) = B (ZMod (p^2)) (p*t) *
      (5*(A108628 (i-1) : ZMod (p^2)) + ((p*t:ℕ):ZMod (p^2))*
        (2*derivative p i-derivative p (i-1))) := by
  have big := congrArg (fun m : ℕ => (m:ZMod (p^2))) (five_mul_a108628 (p*t+i-1))
  have small := congrArg (fun m : ℕ => (m:ZMod (p^2))) (five_mul_a108628 (i-1))
  rw [show p*t+i-1+1=p*t+i by omega,show p*t+i-1=p*t+(i-1) by omega] at big
  rw [show i-1+1=i by omega] at small
  push_cast at big small
  change 5*(A108628 (p*t+(i-1)):ZMod (p^2))+ B (ZMod (p^2)) (p*t+(i-1))=
    2*B (ZMod (p^2)) (p*t+i) at big
  rw [apery_digit hp t i hip,apery_digit hp t (i-1) (by omega)] at big
  rw [show p*t+i-1=p*t+(i-1) by omega]
  linear_combination big - B (ZMod (p^2)) (p*t)*small

end A362728.HeightTwo.Digits

end

/- heighttwo.lifting.CenteredPair -/
section


open Finset
namespace A362728.HeightTwo.Center

theorem translated_inverse {m : ℕ} (u e : ZMod m) (hu : IsUnit u) (he : e^2=0) :
    (u+e)⁻¹ = u⁻¹-e*u⁻¹^2 := by
  apply ZMod.inv_eq_of_mul_eq_one
  have huv := ZMod.mul_inv_of_unit u hu
  linear_combination (1-e*u⁻¹)*huv - u⁻¹^2*he

theorem neg_inverse {m : ℕ} (u : ZMod m) (hu : IsUnit u) :
    (-u)⁻¹ = -u⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  simpa using ZMod.mul_inv_of_unit u hu

def term {m : ℕ} (u e a b da db : ZMod m) : ZMod m :=
  (a+e*da)*(b-e*db)*((u+e)⁻¹)^2

theorem opposite_pair {m : ℕ} (u e a b da db : ZMod m) (hu : IsUnit u) (he : e^2=0) :
    term u e a b da db + term (-u) e b a db da = 2*(a*b*u⁻¹^2) := by
  unfold term
  rw [translated_inverse u e hu he,translated_inverse (-u) e hu.neg he,neg_inverse u hu]
  have h3 : e^3=0 := by rw [pow_succ,he,zero_mul]
  have h4 : e^4=0 := by rw [pow_succ,h3,zero_mul]
  ring_nf
  simp [he,h4]

theorem reflected_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ → R) :
    (∑ i ∈ Ico 1 p, f (p-i)) = ∑ i ∈ Ico 1 p, f i := by
  simpa using sum_Ico_reflect f 1 (Nat.le_succ p : p≤p+1)

/-- The linear term in a translated block vanishes under i ↔ p-i. -/
theorem translated_block {m p : ℕ} (x q d : ℕ → ZMod m) (e : ZMod m)
    (h2 : IsUnit (2:ZMod m)) (he : e^2=0)
    (hx : ∀ i ∈ Ico 1 p, IsUnit (x i))
    (hopp : ∀ i ∈ Ico 1 p, x (p-i) = -x i) :
    (∑ i ∈ Ico 1 p, term (x i) e (q i) (q (p-i)) (d i) (d (p-i))) =
      ∑ i ∈ Ico 1 p, q i * q (p-i) * (x i)⁻¹^2 := by
  let f (i : ℕ) := term (x i) e (q i) (q (p-i)) (d i) (d (p-i))
  change (∑ i ∈ Ico 1 p, f i) = _
  apply h2.mul_left_cancel
  rw [show 2 * (∑ i ∈ Ico 1 p, f i) = (∑ i ∈ Ico 1 p, f i) +
    ∑ i ∈ Ico 1 p, f (p-i) by rw [reflected_sum,two_mul]]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  simp only [f,show p-(p-i)=i by omega,hopp i hi]
  exact opposite_pair _ e _ _ _ _ (hx i hi) he

end A362728.HeightTwo.Center

end

/- heighttwo.structural.Terminating -/
section


open Finset OMA.S_oeis_a362728

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

def primeWeight (e p i : ℕ) : ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i

theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1), primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) := by
  let R := ZMod (p^6)
  have pn : (p:R)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni : IsNilpotent ((p:R)^2) := ⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k : ℕ) : R := (k:R)*((k:R)^2+(p:R)^2)
  let u (k : ℕ) : R := ∏ j ∈ range k, (v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := ZMod.inv_mul_of_unit _ vunit
    have hv' : u (k+1)*v (k+1)=u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

def reduceSix (p : ℕ) : ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) _

private theorem FilePrivate_heighttwo_structural_Terminating.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^4*z=0) : reduceSix p z=0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^6 ∣ p^4*z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb : p^4*p^2 ∣ p^4*z.val := by calc
    p^4*p^2 = p^6 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh

theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = reduceSix p z := by
  let f := reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have ku : IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv : (((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = (z:ZMod (p^2)) := by
  obtain ⟨w,hw⟩ := hz
  let S := ZMod (p^6)
  have hw' := congrArg (fun i : ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil : (p:S)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz' : (p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S) := by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'

end A362728.HeightTwo.Terminating

end

/- heighttwo.structural.Centered -/
section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Centered
end FilePrivate_heighttwo_structural_Centered
open FilePrivate_heighttwo_structural_Centered

private abbrev FilePrivate_heighttwo_structural_Centered.R (p : ℕ) := ZMod (p^2)

def shifted (p : ℕ) (s : R p) (i : ℕ) : R p :=
  B (R p) i+s*Digits.derivative p i

def rawJet (p : ℕ) (s : R p) (i : ℕ) : R p :=
  2*shifted p s i-shifted p s (i-1)

private theorem FilePrivate_heighttwo_structural_Centered.shift_rec {p i : ℕ} (hp : p.Prime) (hi : i+1 < p) (s : R p) (hs : s^2=0) :
    ((i:R p)+s+1)^2*shifted p s (i+1) =
      (11*((i:R p)+s)*((i:R p)+s+1)+3)*shifted p s i+
        ((i:R p)+s)^2*shifted p s (i-1) :=
  Digits.jet_equation _ s _ _ _ _ _ _ hs (Digits.rec_zero i) (Digits.derivative_rec hp hi)

private theorem FilePrivate_heighttwo_structural_Centered.sign_double {S : Type*} [CommRing S] (i : ℕ) : (-1:S)^i*(-1:S)^i=1 := by
  rw [←mul_pow]; norm_num

/-- The signed reversal of the ordinary Apéry rows is their first-order
translation by minus p. The zero row fixes the normalization. -/
theorem negative_shift {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hB : B (R p) (p-1)=1)
    (i : ℕ) (hi : i < p) :
    shifted p (-(p:R p)) i = (-1:R p)^i * B (R p) (p-1-i) := by
  have pn : (-(p:R p))^2=0 := by rw [neg_sq,←Nat.cast_pow,ZMod.natCast_self]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      simp only [shifted,Digits.derivative,mul_zero,add_zero,pow_zero,one_mul,Nat.sub_zero,hB]
      norm_num [B,aperyZetaTwo]
    | succ k =>
      have hs := shift_rec hp hi (-(p:R p)) pn
      have a := ih k (by omega) (by omega)
      rw [a] at hs
      have hb := apery_rec (R:=R p) (p-1-k)
      have hx : ((p-1-k:ℕ):R p)=(p:R p)-1-(k:R p) := by
        rw [Nat.cast_sub (by omega : k ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      rw [hx,show p-1-k-1=p-1-(k+1) by omega] at hb
      have unit : IsUnit (((k:R p)-(p:R p)+1)^2) := by
        have hs' : IsNilpotent (-(p:R p)) := ⟨2,pn⟩
        have hu : IsUnit (((k+1:ℕ):R p)) :=
          (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
            (Nat.not_dvd_of_pos_of_lt (by omega) hi)
        convert (hs'.isUnit_add_left_of_commute hu (Commute.all _ _)).pow 2 using 1
        push_cast
        ring
      apply unit.mul_left_cancel
      rw [pow_succ (-1:R p)]
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_add,pn,zero_mul,add_zero,pow_zero,one_mul,
          Nat.sub_zero] at hs hb ⊢
        have hbp : (p:R p)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
        linear_combination hs-hb+(B (R p) (p-1+1))*hbp
      | succ j =>
        have prev := ih j (by omega) (by omega)
        rw [Nat.succ_sub_one,prev] at hs
        rw [show p-1-(j+1)+1=p-1-j by omega] at hb
        simp only [Nat.cast_add,Nat.cast_one,pow_succ (-1:R p)] at hs hb ⊢
        linear_combination hs+((-1:R p)^j)*hb

theorem reverse_raw {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hB : B (R p) (p-1)=1)
    {i : ℕ} (hi : 0 < i) (ht : i < p) :
    rawJet p (-(p:R p)) (p-i) = (-1:R p)^(i-1)*(B (R p) i+2*B (R p) (i-1)) := by
  have hs : (-1:R p)^(p-1)=1 :=
    (show Even (p-1) by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); exact ⟨k,by omega⟩).neg_one_pow
  have hsg : (-1:R p)^(p-i)=(-1:R p)^(i-1) := by
    have hprod : (-1:R p)^(p-i)*(-1:R p)^(i-1)=1 := by rw [←pow_add,show p-i+(i-1)=p-1 by omega,hs]
    linear_combination ((-1:R p)^(i-1))*hprod-((-1:R p)^(p-i))*sign_double (S:=R p) (i-1)
  have hsg' : (-1:R p)^(p-i-1) = -((-1:R p)^(i-1)) := by
    have h := pow_succ (-1:R p) (p-i-1)
    rw [show p-i-1+1=p-i by omega,hsg] at h
    linear_combination h
  unfold rawJet
  rw [negative_shift hp h7 hB _ (by omega),negative_shift hp h7 hB _ (by omega),
    show p-1-(p-i)=i-1 by omega,show p-1-(p-i-1)=i by omega,hsg,hsg']
  ring

def halfPrime (p : ℕ) : R p := (p:R p)*(2:R p)⁻¹

def centeredSum (p : ℕ) : R p :=
  ∑ i ∈ Ico 1 p, rawJet p (-halfPrime p) i*rawJet p (-halfPrime p) (p-i)*
    (((i:R p)-halfPrime p)⁻¹)^2

theorem center_eq_signed {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hB : B (R p) (p-1)=1) :
    centeredSum p = ∑ i ∈ Ico 1 p, primeWeight 2 p i := by
  let e := halfPrime p
  let x (i : ℕ) : R p := (i:R p)-e
  let q (i : ℕ) : R p := rawJet p (-e) i
  let d (i : ℕ) : R p := 2*Digits.derivative p i-Digits.derivative p (i-1)
  have h2 : IsUnit (2:R p) := by
    change IsUnit ((2:ℕ):ZMod (p^2))
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he : e^2=0 := by
    dsimp [e,halfPrime]
    rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have twice : 2*e=(p:R p) := by
    dsimp [e,halfPrime]
    linear_combination (p:R p)*ZMod.mul_inv_of_unit _ h2
  have hx (i : ℕ) (hi : i ∈ Ico 1 p) : IsUnit (x i) := by
    have hii := mem_Ico.mp hi
    have hni : IsNilpotent (-e) := ⟨2,by simpa only [neg_sq] using he⟩
    simpa only [x,sub_eq_add_neg] using hni.isUnit_add_left_of_commute
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hii.2)) (Commute.all _ _)
  have ho (i : ℕ) (hi : i ∈ Ico 1 p) : x (p-i) = -x i := by
    have hii := mem_Ico.mp hi
    dsimp [x]
    rw [Nat.cast_sub (by omega : i ≤ p)]
    linear_combination -twice
  have hsum := Center.translated_block x q d e h2 he hx ho
  change (∑ i ∈ Ico 1 p, q i*q (p-i)*(x i)⁻¹^2)=_
  rw [←hsum]
  apply sum_congr rfl
  intro i hi
  have hii := mem_Ico.mp hi
  have hpos : 0 < i := by omega
  have hleft : q i+e*d i=2*B (R p) i-B (R p) (i-1) := by
    dsimp [q,d,rawJet,shifted]; ring
  have hright : q (p-i)-e*d (p-i)=rawJet p (-(p:R p)) (p-i) := by
    dsimp [q,d,rawJet,shifted]
    linear_combination -(2*Digits.derivative p (p-i)-Digits.derivative p (p-i-1))*twice
  have hxi : x i+e=(i:R p) := by dsimp [x]; ring
  unfold Center.term
  rw [hleft,hright,reverse_raw hp h7 hB hpos hii.2,hxi]
  unfold primeWeight weighted
  ring

end A362728.HeightTwo.Terminating

end

/- heighttwo.defect.FinalBridge -/
section


open Finset PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex

namespace A362728.HeightTwo

/-- The cubic congruence at the second height, for every positive multiplier. -/
theorem height_two {p n : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hn : 0 < n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source) :
    ∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p^2)
  let K := HarmonicLift.kappa p
  let J (i : ℕ) : R := 2*Digits.derivative p i-Digits.derivative p (i-1)
  let D := Bridge.d p (fun i => (5:R)⁻¹*J i)
  have h1 := RawBlocks.raw_digit_mod_four_all (p:=p) hp7 (j:=1) (by decide)
  have hc1 : A108628 0=1 := by decide +kernel
  have hb1 : aperyZetaTwo 1=3 := by decide +kernel
  simp only [mul_one,Nat.sub_self,hc1,Nat.cast_one,hb1,Nat.cast_ofNat,one_pow] at h1
  have hpB := HarmonicLift.prev_two hp7 h1
  have hadj := HarmonicLift.adjacent_residue hp7 h1
  have hs := Bridge.square_signed_rows (p:=p) hp7 (Digits.derivative p)
    (fun _ hi hip => Terminating.reverse_raw hp hp7 hpB hi hip)
  have hw := Terminating.signed_residue_integer hp hp7 (5*p*(K:ℤ)) hadj
  change (∑ j ∈ range (p-1), Bridge.signedWeight p (j+1)) =
    ((5*(p:ℤ)*(K:ℤ):ℤ):ZMod (p^2)) at hw
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hw
  change 25*(Blocks.unitPair p (Bridge.a p) (Bridge.a p)-(p:R)*Blocks.unitPair p (Bridge.a p) D)=
    -(∑ j ∈ range (p-1), Bridge.signedWeight p (j+1)) at hs
  have h5 : IsUnit (5:R) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5<p))
  have hm : 5*(Blocks.unitPair p (Bridge.a p) (Bridge.a p)-(p:R)*Blocks.unitPair p (Bridge.a p) D)
      = -(p:R)*(K:R) := by
    apply h5.mul_left_cancel
    linear_combination hs-hw
  obtain ⟨q,hq⟩ := Bridge.q_exists hp7
  have hcan := Scalar.cancel hp7 (K:R) q D hq hm
  change (p:R)*(2*Blocks.unitPair p (Bridge.a p) (Bridge.raw p K)+
    Blocks.pair p (Bridge.B p) (Bridge.B p)*(q-Blocks.unitPair p (Bridge.a p) D))=0 at hcan
  apply Bridge.from_scalar hp7 hn E e0 hE K J
  · exact Digits.raw_digit hp
  · intro j hj _
    have hk : (K:ZMod (p^4))=(3:ZMod (p^4))⁻¹*HarmonicLift.b (HarmonicLift.U p) (p-1) :=
      ZMod.natCast_zmod_val _
    rw [hk]
    exact RawBlocks.raw_digit_mod_four_all hp7 hj
  · change 2*(p:R)*Blocks.unitPair p (Bridge.a p) (Bridge.raw p K)+
      Blocks.pair p (Bridge.B p) (Bridge.B p)*
        (Blocks.unitPair p (Bridge.a p) (Bridge.a p)-(p:R)*Blocks.unitPair p (Bridge.a p) D)=0
    rw [hq]
    linear_combination hcan

end A362728.HeightTwo

end

/- heighttwo.Main -/
section

end

theorem OMA.solution : OMA.R_oeis_a362728_R3.H1 := by
  intro E e0 he p hp hp7 n hn
  exact A362728.HeightTwo.height_two hp hp7 hn E e0 he
