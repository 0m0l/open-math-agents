import OMAStatements.S_mo_206491
import Mathlib

open scoped TensorProduct

private lemma poly_eq_of_eval_eq {K : Type} [Field K] [CharZero K] (p q : Polynomial K)
    (h : ∀ x : K, p.eval x = q.eval x) : p = q := by
  exact Polynomial.funext h

private lemma deriv_eval_zero_pow {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (intTop : R →ₗ[K] K) (a v : R) (d : ℕ) (hd : 1 ≤ d) :
    let P : Polynomial K := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d k : K) * intTop (v ^ k * a ^ (d - k))) * Polynomial.X ^ k
    (∀ x : K, P.eval x = intTop ((x • v + a) ^ d)) ∧
    P.derivative.eval 0 = (d : K) * intTop (v * a ^ (d - 1)) := by
  intro P
  constructor
  · intro x
    rw [Polynomial.eval_finset_sum]
    rw [add_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_pow, smul_mul_assoc, mul_assoc, nsmul_eq_mul]
    rw [show (v ^ k * (a ^ (d - k) * (d.choose k : R))) = ((d.choose k : K) • (v ^ k * a ^ (d - k))) by
      rw [Algebra.smul_def, map_natCast]; ring]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (Polynomial.C ((Nat.choose d k : K) * intTop (v ^ k * a ^ (d - k))) *
          Polynomial.X ^ k).derivative.eval 0 =
        if k = 1 then (d : K) * intTop (v * a ^ (d - 1)) else 0 := by
      intro k _
      cases k with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp [Polynomial.derivative_C_mul_X]
        | succ m =>
          simp [Polynomial.derivative_C_mul_X_pow, zero_pow (Nat.succ_ne_zero m)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

private lemma deriv_eval_zero_mul_pow {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (intTop : R →ₗ[K] K) (a u v : R) (d : ℕ) (hd : 1 ≤ d) :
    let P : Polynomial K := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d k : K) * intTop (v * u ^ k * a ^ (d - k))) * Polynomial.X ^ k
    (∀ x : K, P.eval x = intTop (v * (x • u + a) ^ d)) ∧
    P.derivative.eval 0 = (d : K) * intTop (v * u * a ^ (d - 1)) := by
  intro P
  constructor
  · intro x
    rw [Polynomial.eval_finset_sum, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_pow, smul_mul_assoc, mul_smul_comm, nsmul_eq_mul]
    rw [show v * (u ^ k * a ^ (d - k) * (d.choose k : R)) = ((d.choose k : K) • (v * u ^ k * a ^ (d - k))) by
      rw [Algebra.smul_def, map_natCast]; ring]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (Polynomial.C ((Nat.choose d k : K) * intTop (v * u ^ k * a ^ (d - k))) *
          Polynomial.X ^ k).derivative.eval 0 =
        if k = 1 then (d : K) * intTop (v * u * a ^ (d - 1)) else 0 := by
      intro k _
      cases k with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp [Polynomial.derivative_C_mul_X]
        | succ m =>
          simp [Polynomial.derivative_C_mul_X_pow, zero_pow (Nat.succ_ne_zero m)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

private lemma fujiki_pol1 {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (H2 : Submodule K R) (q : H2 →ₗ[K] H2 →ₗ[K] K) (intTop : R →ₗ[K] K) (c : K) (n : ℕ)
    (hn : 1 ≤ n) (hqsym : ∀ u v : H2, q u v = q v u)
    (hfuj : ∀ a : H2, intTop (a.val ^ (2 * n)) = c * (q a a) ^ n)
    (v a : H2) :
    intTop (v.val * a.val ^ (2 * n - 1)) = c * (q a a) ^ (n - 1) * q v a := by
  have hd : 1 ≤ 2 * n := by omega
  obtain ⟨hPe, hPd⟩ := deriv_eval_zero_pow intTop a.val v.val (2 * n) hd
  let g : Polynomial K := Polynomial.C (q v v) * Polynomial.X ^ 2 +
    Polynomial.C (2 * q v a) * Polynomial.X + Polynomial.C (q a a)
  let Q : Polynomial K := Polynomial.C c * g ^ n
  have hPQ : (∑ k ∈ Finset.range (2 * n + 1),
      Polynomial.C ((Nat.choose (2 * n) k : K) * intTop (v.val ^ k * a.val ^ (2 * n - k))) *
        Polynomial.X ^ k) = Q := by
    apply poly_eq_of_eval_eq; intro x
    rw [hPe x]
    have h := hfuj (x • v + a)
    change intTop ((x • v.val + a.val) ^ (2 * n)) = _ at h
    rw [h]
    simp only [Q, g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hqsym a v]
    ring
  have hQd : Q.derivative.eval 0 = c * (n : K) * (q a a) ^ (n - 1) * (2 * q v a) := by
    have hg0 : g.eval 0 = q a a := by simp [g]
    have hgd0 : g.derivative.eval 0 = 2 * q v a := by
      simp [g, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X]
    simp only [Q, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hg0, hgd0,
      Polynomial.eval_natCast]
    ring
  have heq : (2 * n : K) * intTop (v.val * a.val ^ (2 * n - 1)) =
      (2 * n : K) * (c * (q a a) ^ (n - 1) * q v a) := by
    have h := congrArg (fun p : Polynomial K => p.derivative.eval 0) hPQ
    rw [hPd, hQd] at h
    push_cast at h ⊢
    linear_combination h
  have hne : (2 * n : K) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  exact mul_left_cancel₀ hne heq

private lemma fujiki_pol2 {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (H2 : Submodule K R) (q : H2 →ₗ[K] H2 →ₗ[K] K) (intTop : R →ₗ[K] K) (c : K) (n : ℕ)
    (hn : 2 ≤ n) (hqsym : ∀ u v : H2, q u v = q v u)
    (hfuj : ∀ a : H2, intTop (a.val ^ (2 * n)) = c * (q a a) ^ n)
    (u v a : H2) :
    ((2 * n - 1 : ℕ) : K) * intTop (u.val * v.val * a.val ^ (2 * n - 2)) =
      c * ((q a a) ^ (n - 1) * q u v +
        2 * ((n - 1 : ℕ) : K) * (q a a) ^ (n - 2) * q u a * q v a) := by
  have hd : 1 ≤ 2 * n - 1 := by omega
  obtain ⟨hPe, hPd⟩ := deriv_eval_zero_mul_pow intTop a.val u.val v.val (2 * n - 1) hd
  let g : Polynomial K := Polynomial.C (q u u) * Polynomial.X ^ 2 +
    Polynomial.C (2 * q u a) * Polynomial.X + Polynomial.C (q a a)
  let l : Polynomial K := Polynomial.C (q v u) * Polynomial.X + Polynomial.C (q v a)
  let Q : Polynomial K := Polynomial.C c * (g ^ (n - 1) * l)
  have hPQ : (∑ k ∈ Finset.range (2 * n - 1 + 1),
      Polynomial.C ((Nat.choose (2 * n - 1) k : K) * intTop (v.val * u.val ^ k * a.val ^ (2 * n - 1 - k))) *
        Polynomial.X ^ k) = Q := by
    apply poly_eq_of_eval_eq; intro x
    rw [hPe x]
    have h := fujiki_pol1 H2 q intTop c n (by omega) hqsym hfuj v (x • u + a)
    change intTop (v.val * (x • u.val + a.val) ^ (2 * n - 1)) = _ at h
    rw [h]
    simp only [Q, g, l, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hqsym a u, hqsym v u]
    ring
  have hQd : Q.derivative.eval 0 =
      c * ((q a a) ^ (n - 1) * q u v +
        2 * ((n - 1 : ℕ) : K) * (q a a) ^ (n - 2) * q u a * q v a) := by
    have hg0 : g.eval 0 = q a a := by simp [g]
    have hgd0 : g.derivative.eval 0 = 2 * q u a := by
      simp [g, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X]
    have hl0 : l.eval 0 = q v a := by simp [l]
    have hld0 : l.derivative.eval 0 = q u v := by simp [l, Polynomial.derivative_C_mul_X, hqsym v u]
    have hn1 : n - 1 - 1 = n - 2 := by omega
    have hpow : (q a a) ^ (n - 1) = (q a a) ^ (n - 2) * q a a := by
      rw [show (n - 1 : ℕ) = (n - 2) + 1 by omega, pow_succ]
    rw [show Q.derivative = Polynomial.C c *
        (Polynomial.C ((n - 1 : ℕ) : K) * g ^ (n - 2) * g.derivative * l +
          g ^ (n - 1) * l.derivative) by
      simp [Q, Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_pow, hn1]]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
      hg0, hgd0, hl0, hld0, hpow]
    ring
  have h := congrArg (fun p : Polynomial K => p.derivative.eval 0) hPQ
  rw [hPd, hQd] at h
  have hexp : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  rw [hexp, mul_comm v.val u.val] at h
  exact h

private lemma dual_basis_of_nondeg {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (q : V →ₗ[K] V →ₗ[K] K)
    (hqsym : ∀ u v : V, q u v = q v u)
    (hnd : ∀ u : V, (∀ v : V, q u v = 0) → u = 0)
    (b : Module.Basis (Fin (Module.finrank K V)) K V) :
    ∃ f : Fin (Module.finrank K V) → V,
      (∀ i j, q (b i) (f j) = if i = j then 1 else 0) ∧
      (∀ i, ∑ j, q (b i) (b j) • f j = b i) := by
  have hinj : Function.Injective q := by
    intro u1 u2 h
    have h0 : ∀ v, q (u1 - u2) v = 0 := fun v => by
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    exact sub_eq_zero.mp (hnd _ h0)
  have hbij : Function.Bijective q := by
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]
  let e : V ≃ₗ[K] Module.Dual K V := LinearEquiv.ofBijective q hbij
  let f : Fin (Module.finrank K V) → V := fun j => e.symm (b.dualBasis j)
  have hqf : ∀ i j, q (b i) (f j) = if i = j then 1 else 0 := by
    intro i j
    rw [hqsym]
    change e (f j) (b i) = _
    simp [f, e, Module.Basis.dualBasis_apply, Finsupp.single_apply, eq_comm]
  refine ⟨f, hqf, ?_⟩
  intro i
  apply hinj
  apply b.ext; intro k
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hqsym _ (b k)]
  have hsum : ∑ j, q (b i) (b j) * q (b k) (f j) = q (b i) (b k) := by
    simp [hqf, eq_comm, Finset.sum_ite_eq']
  rw [hsum, hqsym]

private lemma bogomolov_sym2_inj {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]
    (H2 : Submodule K R) [Module.Finite K H2] (q : H2 →ₗ[K] H2 →ₗ[K] K)
    (intTop : R →ₗ[K] K) (c : K) (n : ℕ)
    (hb : 1 ≤ Module.finrank K H2) (hn : 2 ≤ n) (hc : c ≠ 0)
    (hqsym : ∀ u v : H2, q u v = q v u)
    (hnd : ∀ u : H2, (∀ v : H2, q u v = 0) → u = 0)
    (hfuj : ∀ a : H2, intTop (a.val ^ (2 * n)) = c * (q a a) ^ n) :
    let symRel : Submodule K (H2 ⊗[K] H2) :=
      Submodule.span K {x | ∃ u v : H2, x = u ⊗ₜ[K] v - v ⊗ₜ[K] u}
    ∃ mul : (H2 ⊗[K] H2) →ₗ[K] R,
      (∀ u v : H2, mul (u ⊗ₜ[K] v) = u.val * v.val) ∧ LinearMap.ker mul = symRel := by
  intro symRel
  let mulLin : (H2 ⊗[K] H2) →ₗ[K] R :=
    TensorProduct.lift (LinearMap.mk₂ K (fun u v : H2 => u.val * v.val)
      (fun u1 u2 v => add_mul u1.val u2.val v.val) (fun r u v => by simp [smul_mul_assoc])
      (fun u v1 v2 => mul_add u.val v1.val v2.val) (fun r u v => by simp [mul_smul_comm]))
  have hle : symRel ≤ LinearMap.ker mulLin := Submodule.span_le.mpr (by
    rintro _ ⟨u, v, rfl⟩; change mulLin (u ⊗ₜ[K] v - v ⊗ₜ[K] u) = 0; simp [mulLin, mul_comm])
  refine ⟨mulLin, fun u v => rfl, le_antisymm ?_ hle⟩
  let d := Module.finrank K H2
  let basis : Module.Basis (Fin d) K H2 := Module.finBasis K H2
  obtain ⟨f, hqf, hsumf⟩ := dual_basis_of_nondeg q hqsym hnd basis
  intro t hz
  rw [LinearMap.mem_ker] at hz
  let b2 := basis.tensorProduct basis
  let S : Fin d → Fin d → K := fun i j => (b2.repr t (i, j) + b2.repr t (j, i)) / 2
  have hSsym : ∀ i j, S i j = S j i := fun i j => by dsimp [S]; ring
  let tSym : H2 ⊗[K] H2 := ∑ i : Fin d, ∑ j : Fin d, S i j • (basis i ⊗ₜ[K] basis j)
  have hdiff : t - tSym ∈ symRel := by
    have htr : t = ∑ i : Fin d, ∑ j : Fin d, b2.repr t (i, j) • (basis i ⊗ₜ[K] basis j) := by
      have h0 := (b2.sum_repr t).symm
      rw [Fintype.sum_prod_type] at h0
      simpa [b2, Module.Basis.tensorProduct_apply] using h0
    let c : Fin d → Fin d → K := fun i j => (b2.repr t (i, j) - b2.repr t (j, i)) / 2
    have hcanti : ∀ i j, c j i = -c i j := fun i j => by dsimp [c]; ring
    let u : H2 ⊗[K] H2 := ∑ i : Fin d, ∑ j : Fin d, c i j • (basis i ⊗ₜ[K] basis j)
    let v : H2 ⊗[K] H2 := ∑ i : Fin d, ∑ j : Fin d, c i j • (basis i ⊗ₜ[K] basis j - basis j ⊗ₜ[K] basis i)
    have hsum_add : ∀ (f g : Fin d → Fin d → H2 ⊗[K] H2),
        (∑ i : Fin d, ∑ j : Fin d, f i j) + (∑ i : Fin d, ∑ j : Fin d, g i j) =
        ∑ i : Fin d, ∑ j : Fin d, (f i j + g i j) := by
      intro f g
      have h1 : (∑ i : Fin d, ∑ j : Fin d, (f i j + g i j)) =
          ∑ i : Fin d, ((∑ j : Fin d, f i j) + (∑ j : Fin d, g i j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      rw [h1, Finset.sum_add_distrib]
    have htu : tSym + u = t := by
      rw [htr]; dsimp [tSym, u]; rw [hsum_add]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul]; congr 1; dsimp [S, c]; ring
    have hswap_zero : (∑ i : Fin d, ∑ j : Fin d, c i j • (basis j ⊗ₜ[K] basis i)) + u = 0 := by
      dsimp [u]
      rw [Finset.sum_comm, hsum_add]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← add_smul, hcanti j i, add_neg_cancel, zero_smul]
    have hv_plus : v + (∑ i : Fin d, ∑ j : Fin d, c i j • (basis j ⊗ₜ[K] basis i)) = u := by
      dsimp [v, u]; rw [hsum_add]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_add, sub_add_cancel]
    have hv_eq : v = (2 : K) • u := by
      have h1 : v + (∑ i : Fin d, ∑ j : Fin d, c i j • (basis j ⊗ₜ[K] basis i)) + u = u + u :=
        congrArg (· + u) hv_plus
      rw [add_assoc, hswap_zero, add_zero] at h1
      rwa [← two_smul K u] at h1
    have hmem_v : v ∈ symRel :=
      Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨basis i, basis j, rfl⟩)
    have h2u : (2 : K) • u ∈ symRel := hv_eq ▸ hmem_v
    have hu_mem : u ∈ symRel := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      have := Submodule.smul_mem symRel (2 : K)⁻¹ h2u
      rwa [inv_smul_smul₀ h2ne] at this
    have heq : t - tSym = u := by
      rw [← htu]; abel
    rwa [heq]
  have hμ0 : ∑ i : Fin d, ∑ j : Fin d, S i j • ((basis i).val * (basis j).val) = 0 := by
    have h0 : mulLin (t - tSym) = 0 := hle hdiff
    have htSym0 : mulLin tSym = 0 := by
      rw [map_sub, hz, zero_sub, neg_eq_zero] at h0; exact h0
    simpa [tSym, mulLin, map_sum, map_smul] using htSym0
  let trS : K := ∑ i : Fin d, ∑ j : Fin d, S i j * q (basis i) (basis j)
  let BS : H2 →ₗ[K] H2 →ₗ[K] K :=
    ∑ i : Fin d, ∑ j : Fin d, S i j • (LinearMap.mk₂ K (fun u v => q (basis i) u * q (basis j) v)
      (fun u1 u2 v => by rw [map_add, add_mul])
      (fun r u v => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun u v1 v2 => by rw [map_add, mul_add])
      (fun r u v => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))
  let Qval : H2 → K := fun a => q a a * trS + 2 * ((n - 1 : ℕ) : K) * BS a a
  have hqQ : ∀ a : H2, (q a a) ^ (n - 2) * Qval a = 0 := by
    intro a
    have h0 : ((2 * n - 1 : ℕ) : K) *
        intTop ((∑ i : Fin d, ∑ j : Fin d, S i j • ((basis i).val * (basis j).val)) *
          a.val ^ (2 * n - 2)) = 0 := by
      rw [hμ0, zero_mul, map_zero, mul_zero]
    rw [Finset.sum_mul, map_sum, Finset.mul_sum] at h0
    have hsum : ∑ i : Fin d, ((2 * n - 1 : ℕ) : K) *
        intTop ((∑ j : Fin d, S i j • ((basis i).val * (basis j).val)) * a.val ^ (2 * n - 2)) =
        c * ((q a a) ^ (n - 2) * Qval a) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hLHS : ∀ i : Fin d,
          ((2 * n - 1 : ℕ) : K) *
            intTop ((∑ j : Fin d, S i j • ((basis i).val * (basis j).val)) * a.val ^ (2 * n - 2)) =
          ∑ j : Fin d, S i j * (c * ((q a a) ^ (n - 1) * q (basis i) (basis j) +
            2 * ((n - 1 : ℕ) : K) * (q a a) ^ (n - 2) * q (basis i) a * q (basis j) a)) := by
        intro i
        rw [Finset.sum_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_left_comm]
        rw [fujiki_pol2 H2 q intTop c n hn hqsym hfuj (basis i) (basis j) a]
      rw [Finset.sum_congr rfl fun i _ => hLHS i]
      have hpow : (q a a) ^ (n - 1) = (q a a) ^ (n - 2) * q a a := by rw [hn1, pow_succ]
      simp only [Qval, trS, BS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mk₂_apply,
        smul_eq_mul, hpow]
      have hspl :
          (∑ i : Fin d, ∑ j : Fin d, S i j * (c *
            ((q a a) ^ (n - 2) * q a a * q (basis i) (basis j) +
              2 * ((n - 1 : ℕ) : K) * (q a a) ^ (n - 2) * q (basis i) a * q (basis j) a))) =
          c * (q a a) ^ (n - 2) *
            (q a a * (∑ i : Fin d, ∑ j : Fin d, S i j * q (basis i) (basis j)) +
              2 * ((n - 1 : ℕ) : K) * (∑ i : Fin d, ∑ j : Fin d, S i j * (q (basis i) a * q (basis j) a))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hspl]; ring
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  have ha0_ex : ∃ a0 : H2, q a0 a0 ≠ 0 := by
    by_contra hall; push_neg at hall
    have hq0 : ∀ u v : H2, q u v = 0 := fun u v => by
      have h := hall (u + v)
      simp only [map_add, LinearMap.add_apply, hall u, hall v, hqsym v u, zero_add, add_zero] at h
      exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * q u v = 0)).resolve_left (by norm_num)
    exact basis.ne_zero ⟨0, hb⟩ (hnd _ (hq0 _))
  obtain ⟨a0, ha0⟩ := ha0_ex
  have hQ0 : ∀ a : H2, Qval a = 0 := by
    intro a
    let pq : Polynomial K := Polynomial.C (q a0 a0) * Polynomial.X ^ 2 +
      Polynomial.C (2 * q a0 a) * Polynomial.X + Polynomial.C (q a a)
    let pQ : Polynomial K :=
      pq * Polynomial.C trS + Polynomial.C (2 * ((n - 1 : ℕ) : K)) *
        (Polynomial.C (BS a0 a0) * Polynomial.X ^ 2 +
          Polynomial.C (2 * BS a0 a) * Polynomial.X + Polynomial.C (BS a a))
    have hBSsym : ∀ u v : H2, BS u v = BS v u := fun u v => by
      simp only [BS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSsym j i]; ring
    have hmul0 : pq ^ (n - 2) * pQ = 0 := by
      apply poly_eq_of_eval_eq; intro x
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_zero]
      have h1 : pq.eval x = q (x • a0 + a) (x • a0 + a) := by
        simp only [pq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hqsym a a0]; ring
      have h2 : pQ.eval x = Qval (x • a0 + a) := by
        simp only [pQ, Qval, h1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hBSsym a a0]; ring
      rw [h1, h2]; exact hqQ (x • a0 + a)
    have hpq_ne : pq ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : Polynomial K => p.coeff 2) h0
      simp [pq, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X] at hc2
      exact ha0 hc2
    have hpQ0 : pQ = 0 := (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ hpq_ne)
    simpa [pQ, pq, Qval] using congrArg (fun p : Polynomial K => p.eval 0) hpQ0
  have hQpol : ∀ u v : H2, q u v * trS + 2 * ((n - 1 : ℕ) : K) * BS u v = 0 := by
    intro u v
    have hBSsym : BS v u = BS u v := by
      simp only [BS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSsym j i]; ring
    have h1 := hQ0 (u + v); have h2 := hQ0 u; have h3 := hQ0 v
    simp only [Qval, map_add, LinearMap.add_apply, hqsym v u, hBSsym] at h1 h2 h3
    exact (mul_eq_zero.mp (by linear_combination h1 - h2 - h3 : (2 : K) * (q u v * trS + 2 * ((n - 1 : ℕ) : K) * BS u v) = 0)).resolve_left (by norm_num)
  have hkl : ∀ k l : Fin d, q (f k) (f l) * trS + 2 * ((n - 1 : ℕ) : K) * S k l = 0 := by
    intro k l
    have h := hQpol (f k) (f l)
    have hBSf : BS (f k) (f l) = S k l := by simp [BS, hqf]
    rwa [hBSf] at h
  have htr0 : trS = 0 := by
    have hsum : ∑ k : Fin d, ∑ l : Fin d,
        q (basis k) (basis l) * (q (f k) (f l) * trS + 2 * ((n - 1 : ℕ) : K) * S k l) = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [hkl k l, mul_zero]
    have hLHS : ∑ k : Fin d, ∑ l : Fin d,
        q (basis k) (basis l) * (q (f k) (f l) * trS + 2 * ((n - 1 : ℕ) : K) * S k l) =
        ((d : K) + 2 * ((n - 1 : ℕ) : K)) * trS := by
      have h1 : ∀ k : Fin d, ∑ l : Fin d, q (basis k) (basis l) * q (f k) (f l) = 1 := by
        intro k
        have he := congrArg (fun x => q (f k) x) (hsumf k)
        rw [map_sum] at he; simp only [map_smul, smul_eq_mul] at he
        rw [hqsym (f k) (basis k), hqf k k, if_pos rfl] at he
        exact he
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, h1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2 : ∑ k : Fin d, ∑ l : Fin d, q (basis k) (basis l) * 2 * ((n - 1 : ℕ) : K) * S k l =
          2 * ((n - 1 : ℕ) : K) * trS := by
        simp only [trS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h2]; ring
    rw [hLHS] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (by omega : d + 2 * (n - 1) ≠ 0))
  have hS0 : ∀ k l : Fin d, S k l = 0 := by
    intro k l
    have h := hkl k l
    rw [htr0, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by omega : 2 * (n - 1) ≠ 0))
  have htSym_zero : tSym = 0 := by simp [tSym, hS0]
  have : t - tSym = t := by rw [htSym_zero]; abel
  rwa [this] at hdiff

theorem OMA.solution : type_of% @OMA.S_mo_206491.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Bogomolov-Verbitsky Sym^2(H^2) -> H^4 injective from Fujiki
    intro K R _ _ _ _ H2 _ q intTop c n hb hn hc hqsym hnd hfuj
    exact bogomolov_sym2_inj H2 q intTop c n hb hn hc hqsym hnd hfuj
  · -- Part 2a: Exterior algebra Λ^*(Q^{2m}) (torus T^{2m}, m >= 2)
    intro m hm E H2E symRelE
    let mulE : (H2E ⊗[ℚ] H2E) →ₗ[ℚ] E :=
      TensorProduct.lift (LinearMap.mk₂ ℚ (fun u v : H2E => u.val * v.val)
        (fun u1 u2 v => add_mul u1.val u2.val v.val) (fun r u v => by simp [smul_mul_assoc])
        (fun u v1 v2 => mul_add u.val v1.val v2.val) (fun r u v => by simp [mul_smul_comm]))
    have hswap0 : ∀ p q : Fin (2 * m),
        ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin (2 * m) → ℚ) * ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin (2 * m) → ℚ) =
        -(ExteriorAlgebra.ι ℚ (Pi.single q (1 : ℚ) : Fin (2 * m) → ℚ) * ExteriorAlgebra.ι ℚ (Pi.single p (1 : ℚ) : Fin (2 * m) → ℚ)) :=
      fun p q => by
        have h := ExteriorAlgebra.ι_sq_zero (R := ℚ) ((Pi.single p (1 : ℚ) : Fin (2 * m) → ℚ) + (Pi.single q (1 : ℚ) : Fin (2 * m) → ℚ))
        rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
          ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
        exact eq_neg_of_add_eq_zero_right h
    have hcommE : ∀ u v : H2E, u.val * v.val = v.val * u.val := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩; dsimp
      refine Submodule.span_induction (fun _ hx => ?_) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [add_mul, mul_add, h1, h2])
        (fun r _ _ h1 => by rw [smul_mul_assoc, mul_smul_comm, h1]) hu
      rcases hx with ⟨i, j, rfl⟩
      refine Submodule.span_induction (fun _ hy => ?_) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [mul_add, add_mul, h1, h2])
        (fun r _ _ h1 => by rw [mul_smul_comm, smul_mul_assoc, h1]) hv
      rcases hy with ⟨k, l, rfl⟩
      set a := ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin (2 * m) → ℚ)
      set b := ExteriorAlgebra.ι ℚ (Pi.single j (1 : ℚ) : Fin (2 * m) → ℚ)
      set c := ExteriorAlgebra.ι ℚ (Pi.single k (1 : ℚ) : Fin (2 * m) → ℚ)
      set d := ExteriorAlgebra.ι ℚ (Pi.single l (1 : ℚ) : Fin (2 * m) → ℚ)
      calc a * b * (c * d)
          = a * (b * c) * d := by simp [mul_assoc]
        _ = a * (-(c * b)) * d := by rw [hswap0 j k]
        _ = -(a * c * (b * d)) := by simp [mul_assoc]
        _ = -(-(c * a) * -(d * b)) := by rw [hswap0 i k, hswap0 j l]
        _ = -(c * a * (d * b)) := by simp
        _ = -(c * (a * d) * b) := by simp [mul_assoc]
        _ = -(c * (-(d * a)) * b) := by rw [hswap0 i l]
        _ = c * d * (a * b) := by simp [mul_assoc]
    have hkerE : symRelE ≤ LinearMap.ker mulE := Submodule.span_le.mpr (by
      rintro _ ⟨u, v, rfl⟩
      change mulE (u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u) = 0
      simp only [map_sub, mulE, TensorProduct.lift.tmul, LinearMap.mk₂_apply, sub_eq_zero]
      exact hcommE u v)
    refine ⟨mulE, fun u v => rfl, hkerE, ?_⟩
    let e : Fin (2 * m) → E := fun i => ExteriorAlgebra.ι ℚ (Pi.single i (1 : ℚ) : Fin (2 * m) → ℚ)
    let w : Fin (2 * m) → Fin (2 * m) → H2E := fun i j =>
      ⟨e i * e j, Submodule.subset_span ⟨i, j, rfl⟩⟩
    let i0 : Fin (2 * m) := ⟨0, by omega⟩
    let i1 : Fin (2 * m) := ⟨1, by omega⟩
    let i2 : Fin (2 * m) := ⟨2, by omega⟩
    let i3 : Fin (2 * m) := ⟨3, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    have h03 : i0 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    have h13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1, i2, i3] at this; omega
    let x : H2E ⊗[ℚ] H2E :=
      w i0 i1 ⊗ₜ[ℚ] w i2 i3 + w i0 i2 ⊗ₜ[ℚ] w i1 i3
    have hswap : ∀ p q : Fin (2 * m), e p * e q = -(e q * e p) := fun p q => by
      have h := ExteriorAlgebra.ι_sq_zero (R := ℚ) ((Pi.single p (1 : ℚ) : Fin (2 * m) → ℚ) + (Pi.single q (1 : ℚ) : Fin (2 * m) → ℚ))
      rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
        ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hmulx : mulE x = 0 := by
      simp only [x, map_add, mulE, TensorProduct.lift.tmul, LinearMap.mk₂_apply, w]
      have h1 : e i0 * e i2 * (e i1 * e i3) = -(e i0 * e i1 * (e i2 * e i3)) := by
        rw [mul_assoc (e i0), ← mul_assoc (e i2), hswap i2 i1, neg_mul, mul_neg, mul_assoc (e i1),
          ← mul_assoc (e i0)]
      rw [h1, add_neg_cancel]
    refine ⟨x, hmulx, ?_⟩
    intro hx_mem
    -- Detect x ∉ symRelE using 4x4 nilpotent anticommuting matrices!
    let Ma : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let Mb : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0]
    have hMa2 : Ma * Ma = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Ma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have hMb2 : Mb * Mb = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Mb, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have hMab : Ma * Mb + Mb * Ma = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Ma, Mb, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have hMaMb03 : (Ma * Mb) 0 3 = -1 := by
      simp [Ma, Mb, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have hMbMa03 : (Mb * Ma) 0 3 = 1 := by
      simp [Ma, Mb, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    let lin : Fin (2 * m) → Fin (2 * m) → (Fin (2 * m) → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
      fun a b =>
        { toFun := fun v => v a • Ma + v b • Mb
          map_add' := fun v1 v2 => by simp only [Pi.add_apply, add_smul]; abel
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
    let alg : Fin (2 * m) → Fin (2 * m) → E →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
      fun a b =>
        ExteriorAlgebra.lift ℚ ⟨lin a b, fun v => by
          dsimp [lin]
          have hcalc : (v a • Ma + v b • Mb) * (v a • Ma + v b • Mb) =
              (v a * v a) • (Ma * Ma) + (v a * v b) • (Ma * Mb + Mb * Ma) +
                (v b * v b) • (Mb * Mb) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
            rw [mul_comm (v b) (v a)]; abel
          rw [hcalc, hMa2, hMab, hMb2]; simp⟩
    let φ : Fin (2 * m) → Fin (2 * m) → E →ₗ[ℚ] ℚ := fun a b =>
      { toFun := fun y => alg a b y 0 3
        map_add' := fun y1 y2 => by simp [map_add]
        map_smul' := fun r y => by simp [map_smul] }
    have hφ_e : ∀ (a b i j : Fin (2 * m)), a ≠ b →
        φ a b (e i * e j) =
          if i = a ∧ j = b then -1 else if i = b ∧ j = a then 1 else 0 := by
      intro a b i j hab
      change alg a b (e i * e j) 0 3 = _
      have hmul : alg a b (e i * e j) =
          ((Pi.single i (1 : ℚ) : Fin (2 * m) → ℚ) a • Ma +
            (Pi.single i (1 : ℚ) : Fin (2 * m) → ℚ) b • Mb) *
          ((Pi.single j (1 : ℚ) : Fin (2 * m) → ℚ) a • Ma +
            (Pi.single j (1 : ℚ) : Fin (2 * m) → ℚ) b • Mb) := by
        dsimp only [alg, e]
        rw [map_mul, ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply]
        rfl
      rw [hmul]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hMa2, hMb2,
        smul_zero, zero_add, add_zero, Matrix.add_apply, Matrix.smul_apply, hMaMb03, hMbMa03,
        smul_eq_mul, Pi.single_apply]
      by_cases hia : i = a
      · subst i
        by_cases hjb : j = b
        · subst j; simp [hab, hab.symm]
        · by_cases hja : j = a
          · subst j; simp [hab, hab.symm]
          · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
      · by_cases hib : i = b
        · subst i
          by_cases hja : j = a
          · subst j; simp [hab, hab.symm]
          · by_cases hjb : j = b
            · subst j; simp [hab, hab.symm]
            · simp [hab, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
        · simp [hia, hib, Ne.symm hia, Ne.symm hib]
    let B : H2E →ₗ[ℚ] H2E →ₗ[ℚ] ℚ :=
      LinearMap.mk₂ ℚ
        (fun u v => φ i0 i1 u.val * φ i2 i3 v.val + φ i2 i3 u.val * φ i0 i1 v.val)
        (fun u1 u2 v => by simp [map_add]; ring)
        (fun r u v => by simp [map_smul]; ring)
        (fun u v1 v2 => by simp [map_add]; ring)
        (fun r u v => by simp [map_smul]; ring)
    let ψ : (H2E ⊗[ℚ] H2E) →ₗ[ℚ] ℚ := TensorProduct.lift B
    have hψ_sym : ∀ z ∈ symRelE, ψ z = 0 := fun z hz =>
      LinearMap.mem_ker.mp ((Submodule.span_le.mpr (by
        rintro _ ⟨u, v, rfl⟩
        change ψ (u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u) = 0
        simp only [map_sub, ψ, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply]
        ring)) hz)
    have h0 := hψ_sym x hx_mem
    have h1 : ψ x = 1 := by
      simp only [x, map_add, map_sub, ψ, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, w]
      simp [hφ_e i0 i1 _ _ h01, hφ_e i2 i3 _ _ h23, h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    linarith
  · -- Part 2b: Q[h_0, ..., h_4] / (h_0^2, ..., h_4^2) ((P^1)^5 / CY 4-fold)
    intro J A H2A symRelA
    let mulA : (H2A ⊗[ℚ] H2A) →ₗ[ℚ] A :=
      TensorProduct.lift (LinearMap.mk₂ ℚ (fun u v : H2A => u.val * v.val)
        (fun u1 u2 v => add_mul u1.val u2.val v.val) (fun r u v => by simp [smul_mul_assoc])
        (fun u v1 v2 => mul_add u.val v1.val v2.val) (fun r u v => by simp [mul_smul_comm]))
    have hkerA : symRelA ≤ LinearMap.ker mulA := Submodule.span_le.mpr (by
      rintro _ ⟨u, v, rfl⟩
      change mulA (u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u) = 0
      simp [mulA, mul_comm])
    refine ⟨mulA, fun u v => rfl, hkerA, ?_⟩
    let h0 : H2A := ⟨Ideal.Quotient.mk J (MvPolynomial.X 0), Submodule.subset_span ⟨0, rfl⟩⟩
    have hmul0 : mulA (h0 ⊗ₜ[ℚ] h0) = 0 := by
      simp only [mulA, TensorProduct.lift.tmul, LinearMap.mk₂_apply, h0]
      rw [← map_mul, ← pow_two]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
    refine ⟨h0 ⊗ₜ[ℚ] h0, hmul0, ?_⟩
    intro hmem
    -- Detect h0 ⊗ h0 ∉ symRelA via DualNumber ℚ evaluation sending X 0 ↦ ε and X i ↦ 0 (i ≠ 0)!
    let evA : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] DualNumber ℚ :=
      MvPolynomial.aeval fun i : Fin 5 => if i = 0 then DualNumber.eps else 0
    have hev_ker : ∀ p ∈ J, evA p = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ (map_zero evA)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
      rintro _ ⟨i, rfl⟩
      simp only [evA, map_pow, MvPolynomial.aeval_X]
      split_ifs
      · rw [pow_two, DualNumber.eps_mul_eps]
      · simp
    let evQ : A →+* DualNumber ℚ := Ideal.Quotient.lift J evA.toRingHom hev_ker
    let c0 : A →ₗ[ℚ] ℚ :=
      { toFun := fun a => (evQ a).snd
        map_add' := fun a1 a2 => by rw [map_add]; rfl
        map_smul' := fun r a => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
          change (evA (r • p)).snd = r * (evA p).snd
          rw [map_smul]; rfl }
    have hc0_h0 : c0 h0.val = 1 := by
      change (evA (MvPolynomial.X 0)).snd = 1
      rw [MvPolynomial.aeval_X, if_pos rfl]
      exact DualNumber.snd_eps
    let B : H2A →ₗ[ℚ] H2A →ₗ[ℚ] ℚ :=
      LinearMap.mk₂ ℚ (fun u v => c0 u.val * c0 v.val)
        (fun u1 u2 v => by simp [map_add]; ring)
        (fun r u v => by simp [map_smul]; ring)
        (fun u v1 v2 => by simp [map_add]; ring)
        (fun r u v => by simp [map_smul]; ring)
    let ψ : (H2A ⊗[ℚ] H2A) →ₗ[ℚ] ℚ := TensorProduct.lift B
    have hψ_sym : ∀ z ∈ symRelA, ψ z = 0 := fun z hz =>
      LinearMap.mem_ker.mp ((Submodule.span_le.mpr (by
        rintro _ ⟨u, v, rfl⟩
        change ψ (u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u) = 0
        simp only [map_sub, ψ, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply]
        ring)) hz)
    have h0' := hψ_sym (h0 ⊗ₜ[ℚ] h0) hmem
    simp only [ψ, TensorProduct.lift.tmul, B, LinearMap.mk₂_apply, hc0_h0, mul_one] at h0'
    exact one_ne_zero h0'
