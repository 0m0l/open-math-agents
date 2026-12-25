import OMAStatements.S_mo_433409
import Mathlib

open OMA.S_mo_433409 MvPolynomial

namespace OMA433409

universe u

lemma part1 (k : Type u) [Field k] (n : ℕ) [NeZero n] (_hn : 2 ≤ n) :
    ((n : k) ≠ 0 → IsCompl (diagLine k n) (traceZero k n) ∧
      ∀ v ∈ traceZero k n, cycLinOp k n v ∈ traceZero k n) ∧
    ((n : k) = 0 → diagLine k n ≤ traceZero k n ∧
      ¬ ∃ W : Submodule k (Fin n → k), IsCompl (diagLine k n) W ∧
        ∀ v ∈ W, cycLinOp k n v ∈ W) := by
  have hinv_trace : ∀ v ∈ traceZero k n, cycLinOp k n v ∈ traceZero k n := by
    intro v hv
    change Finset.univ.sum (fun i : Fin n => v (cycShift n i)) = 0
    rw [Equiv.sum_comp (cycShift n) v]
    exact hv
  constructor
  · intro hne
    refine ⟨?_, hinv_trace⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]; intro v ⟨hd, ht⟩
      have hsum : Finset.univ.sum v = (n : k) * v 0 := by
        calc Finset.univ.sum v = Finset.univ.sum (fun _ : Fin n => v 0) :=
              Finset.sum_congr rfl fun i _ => hd i
          _ = (n : k) * v 0 := by simp
      have h0 : v 0 = 0 := by
        change Finset.univ.sum v = 0 at ht
        rw [hsum] at ht
        exact (mul_eq_zero.mp ht).resolve_left hne
      ext i; rw [hd i, h0]; rfl
    · rw [eq_top_iff]; intro v _
      let c : k := (n : k)⁻¹ * Finset.univ.sum v
      let d : Fin n → k := fun _ => c
      let h : Fin n → k := v - d
      have hd : d ∈ diagLine k n := fun _ => rfl
      have hh : h ∈ traceZero k n := by
        change Finset.univ.sum (fun i : Fin n => v i - c) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [c, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
      have heq : v = d + h := by ext i; simp [h]
      rw [heq]
      exact Submodule.add_mem_sup hd hh
  · intro hzero
    refine ⟨?_, ?_⟩
    · intro v hd
      change Finset.univ.sum v = 0
      calc Finset.univ.sum v = Finset.univ.sum (fun _ : Fin n => v 0) :=
            Finset.sum_congr rfl fun i _ => hd i
        _ = (n : k) * v 0 := by simp
        _ = 0 := by rw [hzero, zero_mul]
    · rintro ⟨W, hcomp, hW_inv⟩
      have hiter : ∀ m : ℕ, ∀ w ∈ W, (cycLinOp k n)^[m] w ∈ W := by
        intro m; induction m with
        | zero => intro w hw; exact hw
        | succ m ih =>
          intro w hw; rw [Function.iterate_succ_apply']
          exact hW_inv _ (ih w hw)
      let e0 : Fin n → k := Pi.single 0 1
      have hsup : e0 ∈ diagLine k n ⊔ W := by rw [hcomp.sup_eq_top]; trivial
      obtain ⟨d, hd, w, hw, hdw⟩ := Submodule.mem_sup.mp hsup
      have hone_mem_D : (fun _ : Fin n => (1 : k)) ∈ diagLine k n := fun _ => rfl
      have hsum_e0 : (Finset.univ.sum fun m : Fin n => (cycLinOp k n)^[m.1] e0) = fun _ => 1 := by
        ext i
        rw [Finset.sum_apply]
        have hstep : ∀ s : ℕ, ∀ j : Fin n, (cycLinOp k n)^[s] e0 j = e0 (j + Fin.ofNat n s) := by
          intro s; induction s with
          | zero => intro j; simp [Fin.ofNat]
          | succ s ihs =>
            intro j; rw [Function.iterate_succ_apply']
            change (cycLinOp k n)^[s] e0 (j + 1) = e0 (j + Fin.ofNat n (s + 1))
            rw [ihs]; congr 1
            have h1 : Fin.ofNat n (s + 1) = 1 + Fin.ofNat n s := by
              apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod, Nat.add_comm]
            rw [h1, add_assoc]
        have hval : ∀ m : Fin n, (cycLinOp k n)^[m.1] e0 i = e0 (i + m) := by
          intro m
          rw [hstep m.1 i]
          congr 2
          apply Fin.ext
          simp [Fin.ofNat, Nat.mod_eq_of_lt m.2]
        simp_rw [hval]
        rw [Finset.sum_eq_single (-i)]
        · simp [e0]
        · intro m _ hm
          have hne : i + m ≠ 0 := by intro h; apply hm; exact eq_neg_of_add_eq_zero_right h
          simp [e0, hne]
        · intro h; exact absurd (Finset.mem_univ (-i)) h
      have hsum_d : (Finset.univ.sum fun m : Fin n => (cycLinOp k n)^[m.1] d) = 0 := by
        have hfix : ∀ s : ℕ, (cycLinOp k n)^[s] d = d := by
          intro s; induction s with
          | zero => rfl
          | succ s ihs =>
            rw [Function.iterate_succ_apply', ihs]
            ext i; exact (hd (cycShift n i)).trans (hd i).symm
        ext i
        rw [Finset.sum_apply]
        simp_rw [hfix]
        simp [hzero]
      have hsum_w : (Finset.univ.sum fun m : Fin n => (cycLinOp k n)^[m.1] w) ∈ W :=
        W.sum_mem fun m _ => hiter m.1 w hw
      have hlin : ∀ s : ℕ, (cycLinOp k n)^[s] (d + w) =
          (cycLinOp k n)^[s] d + (cycLinOp k n)^[s] w := by
        intro s; induction s with
        | zero => rfl
        | succ s ihs =>
          rw [Function.iterate_succ_apply', ihs, map_add,
            ← Function.iterate_succ_apply' (cycLinOp k n) s d,
            ← Function.iterate_succ_apply' (cycLinOp k n) s w]
      have hone_mem_W : (fun _ : Fin n => (1 : k)) ∈ W := by
        rw [← hsum_e0, ← hdw]
        simp_rw [hlin, Finset.sum_add_distrib, hsum_d, zero_add]
        exact hsum_w
      have hbot : (fun _ : Fin n => (1 : k)) ∈ (⊥ : Submodule k (Fin n → k)) :=
        hcomp.inf_eq_bot ▸ ⟨hone_mem_D, hone_mem_W⟩
      have hbot0 : (fun _ : Fin n => (1 : k)) = 0 := by simpa using hbot
      exact one_ne_zero (congrFun hbot0 0)

/-- Non-zero-divisor lemma: multiplying by a monomial `monomial d 1` is injective over any `CommRing R`. -/
lemma mul_monomial_one_injective {R : Type*} {σ : Type*} [CommRing R] (d : σ →₀ ℕ)
    {f g : MvPolynomial σ R} (h : monomial d 1 * f = monomial d 1 * g) : f = g := by
  ext s
  have hc := congrArg (coeff (d + s)) h
  simpa [coeff_monomial_mul] using hc

lemma eval_X0_X1_injective (R : Type u) [CommRing R]
    (e : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R)
    (he0 : e (X 0) = X 0 + X 1) (he1 : e (X 1) = X 0 * X 1) :
    Function.Injective e := by
  have hker : ∀ p : MvPolynomial (Fin 2) R, e p = 0 → p = 0 := by
    intro p
    induction hdeg : p.degreeOf 1 using Nat.strong_induction_on generalizing p with
    | h d ih =>
      intro hep
      -- Evaluate `e p` at `X 1 ↦ 0`: gives `p(X 0, 0) = 0`.
      let ev0 : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
        aeval ![Polynomial.X, 0]
      have hcomp : ev0.comp e = aeval ![Polynomial.X, 0] := by
        apply algHom_ext; intro i; fin_cases i
        · simp [ev0, he0]
        · simp [ev0, he1]
      have hp0 : aeval ![Polynomial.X, (0 : Polynomial R)] p = 0 := by
        rw [← hcomp]; simp [hep]
      -- Extract constant term in `X 1`: write `p = p0(X 0) + X 1 * q`.
      let q : MvPolynomial (Fin 2) R :=
        ∑ s ∈ p.support with 1 ≤ s 1, monomial (s - Finsupp.single (1 : Fin 2) 1) (coeff s p)
      let p0 : MvPolynomial (Fin 2) R :=
        ∑ s ∈ p.support with s 1 = 0, monomial s (coeff s p)
      have hp_split : p = p0 + X 1 * q := by
        ext s
        rw [coeff_add]
        change coeff s p = coeff s p0 + coeff s (monomial (Finsupp.single (1 : Fin 2) 1) 1 * q)
        rw [coeff_monomial_mul']
        simp only [p0, q, coeff_sum, coeff_monomial]
        by_cases hs1 : s 1 = 0
        · have hnot : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ s) := by
            intro hle; have := hle 1; simp [hs1] at this
          rw [if_neg hnot, add_zero]
          by_cases hmem : s ∈ p.support
          · rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; exact if_neg hts
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs1⟩) h
          · rw [Finset.sum_eq_zero]
            · exact notMem_support_iff.mp hmem
            · intro t ht; exact if_neg (fun h => hmem (by subst h; exact (Finset.mem_filter.mp ht).1))
        · have hs_pos : 1 ≤ s 1 := by omega
          have hle : Finsupp.single (1 : Fin 2) 1 ≤ s := by
            intro i; fin_cases i <;> simp [hs_pos]
          rw [if_pos hle, one_mul]
          have hp0_z : (∑ t ∈ p.support with t 1 = 0, if t = s then coeff t p else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => if_neg (fun h => hs1 (by subst h; exact (Finset.mem_filter.mp ht).2))
          rw [hp0_z, zero_add]
          by_cases hmem : s ∈ p.support
          · rw [Finset.sum_eq_single s]
            · simp
            · intro t ht hts
              have ht1 : 1 ≤ t 1 := (Finset.mem_filter.mp ht).2
              apply if_neg; intro heq
              apply hts; ext i
              have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) heq
              have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) heq
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0 h1
              fin_cases i <;> simp <;> omega
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs_pos⟩) h
          · rw [Finset.sum_eq_zero]
            · exact notMem_support_iff.mp hmem
            · intro t ht
              have ht1 : 1 ≤ t 1 := (Finset.mem_filter.mp ht).2
              apply if_neg; intro heq
              apply hmem
              have hts : t = s := by
                ext i
                have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) heq
                have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) heq
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0 h1
                fin_cases i <;> simp <;> omega
              exact hts ▸ (Finset.mem_filter.mp ht).1
      have hp0_zero : p0 = 0 := by
        have hev : aeval ![Polynomial.X, (0 : Polynomial R)] p0 = 0 := by
          have := congrArg (aeval ![Polynomial.X, (0 : Polynomial R)]) hp_split
          simp [hp0] at this
          exact this.symm
        ext s
        by_cases hs1 : s 1 = 0
        · have hcoeff := congrArg (fun f : Polynomial R => f.coeff (s 0)) hev
          have hval : (aeval ![Polynomial.X, (0 : Polynomial R)] p0).coeff (s 0) = coeff s p0 := by
            show (aeval ![Polynomial.X, (0 : Polynomial R)]
              (∑ t ∈ p.support with t 1 = 0, monomial t (coeff t p))).coeff (s 0) =
              coeff s (∑ t ∈ p.support with t 1 = 0, monomial t (coeff t p))
            simp only [map_sum, aeval_monomial, Polynomial.finsetSum_coeff, coeff_sum, coeff_monomial]
            by_cases hmem : s ∈ p.support
            · rw [Finset.sum_eq_single s, Finset.sum_eq_single s]
              · simp [Fin.prod_univ_two, hs1]
              · intro t _ hts; exact if_neg hts
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs1⟩) h
              · intro t ht hts
                have ht1 : t 1 = 0 := (Finset.mem_filter.mp ht).2
                have ht0 : t 0 ≠ s 0 := fun h => hts (by ext i; fin_cases i <;> simp [h, ht1, hs1])
                simp [Fin.prod_univ_two, ht1, ht0.symm]
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs1⟩) h
            · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
              · intro t ht; exact if_neg (fun h => hmem (by subst h; exact (Finset.mem_filter.mp ht).1))
              · intro t ht
                have ht1 : t 1 = 0 := (Finset.mem_filter.mp ht).2
                have ht0 : t 0 ≠ s 0 := fun h => hmem (by
                  have hts : t = s := by ext i; fin_cases i <;> simp [h, ht1, hs1]
                  subst hts; exact (Finset.mem_filter.mp ht).1)
                simp [Fin.prod_univ_two, ht1, ht0.symm]
          rw [hval] at hcoeff
          simpa using hcoeff
        · simp only [p0, coeff_sum, coeff_monomial, coeff_zero]
          exact Finset.sum_eq_zero fun t ht => if_neg (fun h => hs1 (by subst h; exact (Finset.mem_filter.mp ht).2))
      rw [hp0_zero, zero_add] at hp_split
      by_cases hq : q = 0
      · rw [hp_split, hq, mul_zero]
      · have hd_pos : 0 < d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          have hq_mem : ∃ s ∈ p.support, 1 ≤ s 1 := by
            by_contra hall; push Not at hall
            apply hq
            simp only [q]
            apply Finset.sum_eq_zero; intro s hs
            have := Finset.mem_filter.mp hs
            exact absurd (hall s this.1) (by omega)
          obtain ⟨s, hs, hs1⟩ := hq_mem
          have hle : s 1 ≤ p.degreeOf 1 := le_degreeOf_of_mem_support 1 hs
          omega
        have hq_deg : q.degreeOf 1 < d := by
          rw [degreeOf_eq_sup]
          apply (Finset.sup_lt_iff (by omega)).mpr
          intro u hu
          have hne : coeff u q ≠ 0 := mem_support_iff.mp hu
          simp only [q, coeff_sum, coeff_monomial] at hne
          obtain ⟨s, hs, hsu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          split_ifs at hsu with heq
          · have hs_mem := (Finset.mem_filter.mp hs).1
            have hs1 := (Finset.mem_filter.mp hs).2
            have hle : s 1 ≤ d := hdeg ▸ le_degreeOf_of_mem_support 1 hs_mem
            rw [← heq, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · exact absurd rfl hsu
        have heq0 : e q = 0 := by
          rw [hp_split, map_mul, he1] at hep
          have hmul : monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : R) * e q =
              monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : R) * 0 := by
            rw [mul_zero, ← hep]; congr 1
            change monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : R) =
              monomial (Finsupp.single (0 : Fin 2) 1) 1 * monomial (Finsupp.single (1 : Fin 2) 1) 1
            rw [monomial_mul, one_mul]
          exact mul_monomial_one_injective (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) hmul
        rw [hp_split, ih _ hq_deg q rfl heq0, mul_zero]
  intro a b hab
  exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))

lemma part2 (R : Type u) [CommRing R] :
    Nonempty (MvPolynomial (Fin 2) R ≃ₐ[R] cycInvSubalg R 2) ∧
    ∀ e : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R,
      e (X 0) = X 0 + X 1 → e (X 1) = X 0 * X 1 →
      Function.Injective e ∧ ∀ f : MvPolynomial (Fin 2) R, f ∈ cycInvSubalg R 2 ↔ f ∈ e.range := by
  have hmem_range_iff : ∀ e : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R,
      e (X 0) = X 0 + X 1 → e (X 1) = X 0 * X 1 →
      ∀ f : MvPolynomial (Fin 2) R, f ∈ cycInvSubalg R 2 ↔ f ∈ e.range := by
    intro e he0 he1 f
    constructor
    · intro hf
      -- Power sums `p_k = X 0 ^ k + X 1 ^ k` lie in `e.range`.
      have hpow : ∀ k : ℕ, X (0 : Fin 2) ^ k + X 1 ^ k ∈ e.range := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          match k with
          | 0 => exact ⟨2, by rw [map_ofNat]; simp; norm_num⟩
          | 1 => exact ⟨X 0, by simp [he0]⟩
          | k + 2 =>
            have hrec : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ (k + 2) + X 1 ^ (k + 2) =
                (X 0 + X 1) * (X 0 ^ (k + 1) + X 1 ^ (k + 1)) -
                (X 0 * X 1) * (X 0 ^ k + X 1 ^ k) := by ring
            rw [hrec]
            exact e.range.sub_mem
              (e.range.mul_mem ⟨X 0, he0⟩ (ih (k + 1) (by omega)))
              (e.range.mul_mem ⟨X 1, he1⟩ (ih k (by omega)))
      have horbit : ∀ a b : ℕ, b < a →
          X (0 : Fin 2) ^ a * X 1 ^ b + X 0 ^ b * X 1 ^ a ∈ e.range := by
        intro a b hba
        have heq : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b + X 0 ^ b * X 1 ^ a =
            (X 0 * X 1) ^ b * (X 0 ^ (a - b) + X 1 ^ (a - b)) := by
          rw [mul_pow, mul_add]
          congr 1
          · rw [show X (0 : Fin 2) ^ b * X 1 ^ b * X 0 ^ (a - b) =
                X 0 ^ (b + (a - b)) * X 1 ^ b by ring, Nat.add_sub_of_le hba.le]
          · rw [show X (0 : Fin 2) ^ b * X 1 ^ b * X 1 ^ (a - b) =
                X 0 ^ b * X 1 ^ (b + (a - b)) by ring, Nat.add_sub_of_le hba.le]
        rw [heq]
        exact e.range.mul_mem (e.range.pow_mem ⟨X 1, he1⟩ b) (hpow (a - b))
      -- Decompose `f` by `s 0 = s 1`, `s 1 < s 0`, `s 0 < s 1`.
      have hsym : ∀ s : Fin 2 →₀ ℕ, coeff (s.mapDomain (cycShift 2)) f = coeff s f := by
        intro s
        have h := coeff_rename_mapDomain (cycShift 2) (cycShift 2).injective f s
        rwa [show rename (cycShift 2) f = f from hf] at h
      have hswap_eq : ∀ s : Fin 2 →₀ ℕ, (s.mapDomain (cycShift 2)) 0 = s 1 ∧
          (s.mapDomain (cycShift 2)) 1 = s 0 := by
        intro s
        constructor
        · rw [show (0 : Fin 2) = cycShift 2 1 by decide,
            Finsupp.mapDomain_apply (cycShift 2).injective]
        · rw [show (1 : Fin 2) = cycShift 2 0 by decide,
            Finsupp.mapDomain_apply (cycShift 2).injective]
      have hdecomp : f =
          (∑ s ∈ f.support with s 0 = s 1, C (coeff s f) * (X 0 * X 1) ^ s 0) +
          (∑ s ∈ f.support with s 1 < s 0,
            C (coeff s f) * (X 0 ^ s 0 * X 1 ^ s 1 + X 0 ^ s 1 * X 1 ^ s 0)) := by
        ext t
        have hmon : ∀ a b : ℕ, (X (0 : Fin 2) ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
            monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := fun a b => by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        have hpair : ∀ s : Fin 2 →₀ ℕ,
            Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 1) = s := fun s => by
          ext i; fin_cases i <;> simp
        simp only [coeff_add, coeff_sum, coeff_C_mul, mul_pow, hmon, coeff_monomial]
        have h1 : (∑ s ∈ f.support with s 0 = s 1,
            coeff s f * if Finsupp.single 0 (s 0) + Finsupp.single 1 (s 0) = t then (1 : R) else 0) =
            if t 0 = t 1 then coeff t f else 0 := by
          by_cases ht : t 0 = t 1
          · rw [if_pos ht]
            by_cases hmem : t ∈ f.support
            · rw [Finset.sum_eq_single t]
              · have ht' : Finsupp.single (0 : Fin 2) (t 0) + Finsupp.single 1 (t 0) = t := by
                  ext i; fin_cases i <;> simp [ht]
                simp [ht']
              · intro s hs hst
                have hs01 : s 0 = s 1 := (Finset.mem_filter.mp hs).2
                have hs' : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 0) = s := by
                  ext i; fin_cases i <;> simp [hs01]
                rw [hs', if_neg hst, mul_zero]
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, ht⟩) h
            · rw [Finset.sum_eq_zero]
              · exact (notMem_support_iff.mp hmem).symm
              · intro s hs
                have hs01 : s 0 = s 1 := (Finset.mem_filter.mp hs).2
                have hs' : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 0) = s := by
                  ext i; fin_cases i <;> simp [hs01]
                rw [hs', if_neg (fun h => by subst h; exact hmem (Finset.mem_filter.mp hs).1), mul_zero]
          · rw [if_neg ht]
            exact Finset.sum_eq_zero fun s hs => by
              have hs01 : s 0 = s 1 := (Finset.mem_filter.mp hs).2
              have hs' : Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 0) = s := by
                ext i; fin_cases i <;> simp [hs01]
              rw [hs', if_neg (fun h => by subst h; exact ht hs01), mul_zero]
        have h2 : (∑ s ∈ f.support with s 1 < s 0,
            coeff s f * ((if Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) = t then (1 : R) else 0) +
              (if Finsupp.single 0 (s 1) + Finsupp.single 1 (s 0) = t then (1 : R) else 0))) =
            if t 0 = t 1 then 0 else coeff t f := by
          by_cases ht : t 0 = t 1
          · rw [if_pos ht]
            exact Finset.sum_eq_zero fun s hs => by
              have hlt : s 1 < s 0 := (Finset.mem_filter.mp hs).2
              rw [hpair s, if_neg (fun h => by subst h; omega),
                if_neg (fun h => by
                  have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                  have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                  simp at h0 h1; omega), add_zero, mul_zero]
          · rw [if_neg ht]
            rcases lt_or_gt_of_ne ht with hlt | hgt
            · let t' := t.mapDomain (cycShift 2)
              have ht'_0 : t' 0 = t 1 := (hswap_eq t).1
              have ht'_1 : t' 1 = t 0 := (hswap_eq t).2
              have hct' : coeff t' f = coeff t f := hsym t
              by_cases hmem : t' ∈ f.support
              · rw [Finset.sum_eq_single t']
                · have hne1 : t' ≠ t := fun h => by
                    have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; omega
                  have heq2 : Finsupp.single (0 : Fin 2) (t' 1) + Finsupp.single 1 (t' 0) = t := by
                    ext i; fin_cases i <;> simp [ht'_0, ht'_1]
                  simp [hpair t', hne1, heq2, hct']
                · intro s hs hst'
                  have hslt : s 1 < s 0 := (Finset.mem_filter.mp hs).2
                  rw [hpair s, if_neg (fun h => by subst h; omega),
                    if_neg (fun h => hst' (by
                      ext i; have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                      have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                      simp at h0 h1; fin_cases i <;> simp [ht'_0, ht'_1, h0, h1])), add_zero, mul_zero]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, by omega⟩) h
              · rw [Finset.sum_eq_zero]
                · rw [← hct']; exact (notMem_support_iff.mp hmem).symm
                · intro s hs
                  have hslt : s 1 < s 0 := (Finset.mem_filter.mp hs).2
                  rw [hpair s, if_neg (fun h => by subst h; omega),
                    if_neg (fun h => hmem (by
                      have hs_eq : s = t' := by
                        ext i; have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                        have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                        simp at h0 h1; fin_cases i <;> simp [ht'_0, ht'_1, h0, h1]
                      exact hs_eq ▸ (Finset.mem_filter.mp hs).1)), add_zero, mul_zero]
            · by_cases hmem : t ∈ f.support
              · rw [Finset.sum_eq_single t]
                · have hne2 : Finsupp.single (0 : Fin 2) (t 1) + Finsupp.single 1 (t 0) ≠ t := by
                    intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this; omega
                  simp [hpair t, hne2]
                · intro s hs hst
                  have hslt : s 1 < s 0 := (Finset.mem_filter.mp hs).2
                  rw [hpair s, if_neg hst,
                    if_neg (fun h => by
                      have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                      have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                      simp at h0 h1; omega), add_zero, mul_zero]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hgt⟩) h
              · rw [Finset.sum_eq_zero]
                · exact (notMem_support_iff.mp hmem).symm
                · intro s hs
                  have hslt : s 1 < s 0 := (Finset.mem_filter.mp hs).2
                  rw [hpair s, if_neg (fun h => by subst h; exact hmem (Finset.mem_filter.mp hs).1),
                    if_neg (fun h => by
                      have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                      have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                      simp at h0 h1; omega), add_zero, mul_zero]
        by_cases ht : t 0 = t 1
        · simp only [ht, ↓reduceIte] at h1 h2
          simpa [show ∀ a b : ℕ, (X (0 : Fin 2) ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
            monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 from hmon, mul_add] using (congrArg₂ (· + ·) h1 h2).symm
        · simp only [ht, ↓reduceIte] at h1 h2
          simpa [show ∀ a b : ℕ, (X (0 : Fin 2) ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
            monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 from hmon, mul_add] using (congrArg₂ (· + ·) h1 h2).symm
      rw [hdecomp]
      exact e.range.add_mem
        (e.range.sum_mem fun s _ => e.range.mul_mem ⟨C (coeff s f), by simp⟩
          (e.range.pow_mem ⟨X 1, he1⟩ (s 0)))
        (e.range.sum_mem fun s hs => e.range.mul_mem ⟨C (coeff s f), by simp⟩
          (horbit (s 0) (s 1) (Finset.mem_filter.mp hs).2))
    · rintro ⟨p, rfl⟩
      change rename (cycShift 2) (e p) = e p
      have hcomp : (rename (cycShift 2)).comp e = e := by
        have s0 : cycShift 2 0 = 1 := by decide
        have s1 : cycShift 2 1 = 0 := by decide
        apply algHom_ext; intro i; fin_cases i
        · change rename (cycShift 2) (e (X 0)) = e (X 0)
          simp only [he0, map_add, rename_X, s0, s1]; ring
        · change rename (cycShift 2) (e (X 1)) = e (X 1)
          simp only [he1, map_mul, rename_X, s0, s1]; ring
      exact congrArg (fun φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R => φ p) hcomp
  let e0 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R := aeval ![X 0 + X 1, X 0 * X 1]
  have he0_0 : e0 (X 0) = X 0 + X 1 := by simp [e0]
  have he0_1 : e0 (X 1) = X 0 * X 1 := by simp [e0]
  let eSub : MvPolynomial (Fin 2) R →ₐ[R] cycInvSubalg R 2 :=
    e0.codRestrict (cycInvSubalg R 2) fun p => (hmem_range_iff e0 he0_0 he0_1 (e0 p)).mpr ⟨p, rfl⟩
  have hbij : Function.Bijective eSub := by
    refine ⟨fun a b h => eval_X0_X1_injective R e0 he0_0 he0_1 (congrArg Subtype.val h), ?_⟩
    rintro ⟨f, hf⟩
    obtain ⟨p, hp⟩ := (hmem_range_iff e0 he0_0 he0_1 f).mp hf
    exact ⟨p, Subtype.ext hp⟩
  exact ⟨⟨AlgEquiv.ofBijective eSub hbij⟩, fun e h0 h1 =>
    ⟨eval_X0_X1_injective R e h0 h1, hmem_range_iff e h0 h1⟩⟩

lemma c3Eval_rel (R : Type u) [CommRing R] : c3Eval R (c3Rel R) = 0 := by
  simp only [c3Rel, c3Eval, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
  ring

lemma c3Eval_mem_inv (R : Type u) [CommRing R] (f : MvPolynomial (Fin 4) R) :
    c3Eval R f ∈ cycInvSubalg R 3 := by
  change rename (cycShift 3) (c3Eval R f) = c3Eval R f
  have hcomp : (rename (cycShift 3)).comp (c3Eval R) = c3Eval R := by
    apply algHom_ext; intro i; fin_cases i <;>
    · simp only [AlgHom.comp_apply, c3Eval, aeval_X, map_add, map_mul, map_pow, rename_X]
      have s0 : cycShift 3 0 = 1 := by decide
      have s1 : cycShift 3 1 = 2 := by decide
      have s2 : cycShift 3 2 = 0 := by decide
      simp only [s0, s1, s2]; ring
  exact congrArg (fun φ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R => φ f) hcomp

lemma esymm3_injective (R : Type u) [CommRing R] :
    Function.Injective (aeval (R := R)
      ![(X 0 + X 1 + X 2 : MvPolynomial (Fin 3) R),
        X 0 * X 1 + X 1 * X 2 + X 2 * X 0,
        X 0 * X 1 * X 2]) := by
  let e3 : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
    aeval ![X 0 + X 1 + X 2, X 0 * X 1 + X 1 * X 2 + X 2 * X 0, X 0 * X 1 * X 2]
  have hker : ∀ p : MvPolynomial (Fin 3) R, e3 p = 0 → p = 0 := by
    intro p
    induction hdeg : p.degreeOf 2 using Nat.strong_induction_on generalizing p with
    | h d ih =>
      intro hep
      let ev2 : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
        aeval ![X 0, X 1, 0]
      let e2 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
        aeval ![X 0 + X 1, X 0 * X 1]
      let p0 : MvPolynomial (Fin 2) R := aeval ![X 0, X 1, 0] p
      have hp0_e2 : e2 p0 = 0 := by
        have hcomp : e2.comp (aeval ![X 0, X 1, (0 : MvPolynomial (Fin 2) R)]) = ev2.comp e3 := by
          apply algHom_ext; intro i; fin_cases i <;> simp [e2, e3, ev2]
        have := congrArg (fun φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R => φ p) hcomp
        change e2 p0 = ev2 (e3 p) at this
        rw [this, hep, map_zero]
      have hp0_zero : p0 = 0 :=
        eval_X0_X1_injective R e2 (by simp [e2]) (by simp [e2]) (by simpa using hp0_e2)
      -- Every coefficient with `s 2 = 0` vanishes!
      have hcoeff0 : ∀ s : Fin 3 →₀ ℕ, s 2 = 0 → coeff s p = 0 := by
        intro s hs2
        let t : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
        have hc := congrArg (coeff t) hp0_zero
        have hval : coeff t p0 = coeff s p := by
          have : p0 = ∑ u ∈ p.support with u 2 = 0,
              monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)) (coeff u p) := by
            show aeval ![X 0, X 1, (0 : MvPolynomial (Fin 2) R)] p = _
            conv_lhs => arg 2; rw [p.as_sum]
            simp only [map_sum, aeval_monomial]
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            by_cases hu2 : u 2 = 0
            · rw [if_pos hu2, hu2, pow_zero, mul_one, algebraMap_eq,
                X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul,
                C_mul_monomial, mul_one]
            · rw [if_neg hu2, zero_pow hu2, mul_zero, mul_zero]
          rw [this, coeff_sum]
          by_cases hmem : s ∈ p.support
          · rw [Finset.sum_eq_single s]
            · simp [t, coeff_monomial]
            · intro u hu hus
              have hu2 : u 2 = 0 := (Finset.mem_filter.mp hu).2
              rw [coeff_monomial, if_neg]
              intro heq; apply hus; ext i
              have h0 := congrArg (fun v : Fin 2 →₀ ℕ => v 0) heq
              have h1 := congrArg (fun v : Fin 2 →₀ ℕ => v 1) heq
              simp [t] at h0 h1
              fin_cases i <;> simp [h0, h1, hu2, hs2]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs2⟩) h
          · rw [Finset.sum_eq_zero]
            · exact (notMem_support_iff.mp hmem).symm
            · intro u hu
              have hu2 : u 2 = 0 := (Finset.mem_filter.mp hu).2
              rw [coeff_monomial, if_neg]
              intro heq; apply hmem
              have hus : u = s := by
                ext i
                have h0 := congrArg (fun v : Fin 2 →₀ ℕ => v 0) heq
                have h1 := congrArg (fun v : Fin 2 →₀ ℕ => v 1) heq
                simp [t] at h0 h1
                fin_cases i <;> simp [h0, h1, hu2, hs2]
              exact hus ▸ (Finset.mem_filter.mp hu).1
        rw [hval, coeff_zero] at hc
        exact hc
      -- Factor out `X 2`: `p = X 2 * q`.
      let q : MvPolynomial (Fin 3) R :=
        ∑ s ∈ p.support, monomial (s - Finsupp.single (2 : Fin 3) 1) (coeff s p)
      have hp_eq : p = X 2 * q := by
        ext s
        change coeff s p = coeff s (monomial (Finsupp.single (2 : Fin 3) 1) 1 * q)
        rw [coeff_monomial_mul']
        by_cases hs2 : s 2 = 0
        · have hnot : ¬ (Finsupp.single (2 : Fin 3) 1 ≤ s) := fun h => by
            have := h 2; simp [hs2] at this
          rw [if_neg hnot, hcoeff0 s hs2]
        · have hs_pos : 1 ≤ s 2 := by omega
          have hle : Finsupp.single (2 : Fin 3) 1 ≤ s := fun i => by fin_cases i <;> simp [hs_pos]
          rw [if_pos hle, one_mul, show coeff (s - Finsupp.single 2 1) q = coeff s p from by
            simp only [q, coeff_sum, coeff_monomial]
            by_cases hmem : s ∈ p.support
            · rw [Finset.sum_eq_single s]
              · simp
              · intro u hu hus
                have hu2 : 1 ≤ u 2 := by
                  have h := mem_support_iff.mp hu
                  by_contra hc; exact h (hcoeff0 u (by omega))
                apply if_neg; intro heq; apply hus; ext i
                have h0 := congrArg (fun v : Fin 3 →₀ ℕ => v 0) heq
                have h1 := congrArg (fun v : Fin 3 →₀ ℕ => v 1) heq
                have h2 := congrArg (fun v : Fin 3 →₀ ℕ => v 2) heq
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
                  Finsupp.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide)] at h0 h1 h2
                fin_cases i <;> simp <;> omega
              · intro h; exact absurd hmem h
            · rw [Finset.sum_eq_zero]
              · exact (notMem_support_iff.mp hmem).symm
              · intro u hu
                have hu2 : 1 ≤ u 2 := by
                  have h := mem_support_iff.mp hu
                  by_contra hc; exact h (hcoeff0 u (by omega))
                apply if_neg; intro heq; apply hmem
                have hus : u = s := by
                  ext i
                  have h0 := congrArg (fun v : Fin 3 →₀ ℕ => v 0) heq
                  have h1 := congrArg (fun v : Fin 3 →₀ ℕ => v 1) heq
                  have h2 := congrArg (fun v : Fin 3 →₀ ℕ => v 2) heq
                  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
                    Finsupp.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide)] at h0 h1 h2
                  fin_cases i <;> simp <;> omega
                exact hus ▸ hu]
      by_cases hq : q = 0
      · rw [hp_eq, hq, mul_zero]
      · have hd_pos : 0 < d := by
          have hne : p.support.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he; exact hq (by change ∑ s ∈ p.support, _ = 0; rw [he]; simp)
          obtain ⟨s, hs⟩ := hne
          have hs2 : 1 ≤ s 2 := by
            have h := mem_support_iff.mp hs
            by_contra hc; exact h (hcoeff0 s (by omega))
          have := hdeg ▸ le_degreeOf_of_mem_support 2 hs
          omega
        have hq_deg : q.degreeOf 2 < d := by
          rw [degreeOf_eq_sup]
          apply (Finset.sup_lt_iff (by omega)).mpr
          intro u hu
          have hne : coeff u q ≠ 0 := mem_support_iff.mp hu
          simp only [q, coeff_sum, coeff_monomial] at hne
          obtain ⟨s, hs, hsu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          split_ifs at hsu with heq
          · have hs2 : 1 ≤ s 2 := by
              have h := mem_support_iff.mp hs
              by_contra hc; exact h (hcoeff0 s (by omega))
            have hle : s 2 ≤ d := hdeg ▸ le_degreeOf_of_mem_support 2 hs
            rw [← heq, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · exact absurd rfl hsu
        have heq0 : e3 q = 0 := by
          rw [hp_eq, map_mul] at hep
          have heX2 : e3 (X 2) = monomial (Finsupp.single (0 : Fin 3) 1 +
              Finsupp.single 1 1 + Finsupp.single 2 1) (1 : R) := by
            simp only [e3, aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            change monomial (Finsupp.single (0 : Fin 3) 1) 1 *
                monomial (Finsupp.single (1 : Fin 3) 1) 1 *
                monomial (Finsupp.single (2 : Fin 3) 1) 1 = _
            rw [monomial_mul, monomial_mul, one_mul, one_mul]
          rw [heX2] at hep
          exact mul_monomial_one_injective
            (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
            (hep.trans (mul_zero _).symm)
        rw [hp_eq, ih _ hq_deg q rfl heq0, mul_zero]
  intro a b hab
  exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))

lemma part3 (R : Type u) [CommRing R] [IsDomain R] :
    (∀ f ∈ (c3Eval R).range, f ∈ cycInvSubalg R 3) ∧
    (∀ f : MvPolynomial (Fin 3) R, f ∈ cycInvSubalg R 3 ↔ f ∈ (c3Eval R).range) ∧
    RingHom.ker (c3Eval R).toRingHom = Ideal.span {c3Rel R} := by
  let e1 : MvPolynomial (Fin 3) R := X 0 + X 1 + X 2
  let e2 : MvPolynomial (Fin 3) R := X 0 * X 1 + X 1 * X 2 + X 2 * X 0
  let e3 : MvPolynomial (Fin 3) R := X 0 * X 1 * X 2
  let c3 : MvPolynomial (Fin 3) R := X 0 ^ 2 * X 1 + X 1 ^ 2 * X 2 + X 2 ^ 2 * X 0
  have he1_m : e1 ∈ (c3Eval R).range := ⟨X 0, by simp [c3Eval, e1]⟩
  have he2_m : e2 ∈ (c3Eval R).range := ⟨X 1, by simp [c3Eval, e2]⟩
  have he3_m : e3 ∈ (c3Eval R).range := ⟨X 2, by simp [c3Eval, e3]⟩
  have hc3_m : c3 ∈ (c3Eval R).range := ⟨X 3, by simp [c3Eval, c3]⟩
  let cycOrb (a b c : ℕ) : MvPolynomial (Fin 3) R :=
    X 0 ^ a * X 1 ^ b * X 2 ^ c + X 1 ^ a * X 2 ^ b * X 0 ^ c + X 2 ^ a * X 0 ^ b * X 1 ^ c
  -- Base cases `(a, b) ∈ {0,1,2}^2` with `c = 0`, then 3-term recurrence `X_i^3 = e1 X_i^2 - e2 X_i + e3`.
  have hcubic : ∀ i : Fin 3, X i ^ 3 = e1 * X i ^ 2 - e2 * X i + e3 := by
    intro i; fin_cases i
    · change X (0 : Fin 3) ^ 3 = e1 * X 0 ^ 2 - e2 * X 0 + e3; simp only [e1, e2, e3]; ring
    · change X (1 : Fin 3) ^ 3 = e1 * X 1 ^ 2 - e2 * X 1 + e3; simp only [e1, e2, e3]; ring
    · change X (2 : Fin 3) ^ 3 = e1 * X 2 ^ 2 - e2 * X 2 + e3; simp only [e1, e2, e3]; ring
  have horb_zero : ∀ a b : ℕ, cycOrb a b 0 ∈ (c3Eval R).range := by
    intro a b
    induction a using Nat.strong_induction_on generalizing b with
    | h a iha =>
      induction b using Nat.strong_induction_on with
      | h b ihb =>
        by_cases ha3 : 3 ≤ a
        · have hrec : cycOrb a b 0 =
              e1 * cycOrb (a - 1) b 0 - e2 * cycOrb (a - 2) b 0 + e3 * cycOrb (a - 3) b 0 := by
            have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ a = X 0 ^ (a - 3) * X 0 ^ 3 := by
              rw [← pow_add, show a - 3 + 3 = a by omega]
            have hx1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) R) ^ a = X 1 ^ (a - 3) * X 1 ^ 3 := by
              rw [← pow_add, show a - 3 + 3 = a by omega]
            have hx2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) R) ^ a = X 2 ^ (a - 3) * X 2 ^ 3 := by
              rw [← pow_add, show a - 3 + 3 = a by omega]
            simp only [cycOrb, pow_zero, mul_one, hx0, hx1, hx2, hcubic 0, hcubic 1, hcubic 2]
            have ha1 : a - 1 = a - 3 + 2 := by omega
            have ha2 : a - 2 = a - 3 + 1 := by omega
            rw [ha1, ha2, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
            ring
          rw [hrec]
          exact (c3Eval R).range.add_mem
            ((c3Eval R).range.sub_mem
              ((c3Eval R).range.mul_mem he1_m (iha (a - 1) (by omega) b))
              ((c3Eval R).range.mul_mem he2_m (iha (a - 2) (by omega) b)))
            ((c3Eval R).range.mul_mem he3_m (iha (a - 3) (by omega) b))
        · by_cases hb3 : 3 ≤ b
          · have hrec : cycOrb a b 0 =
                e1 * cycOrb a (b - 1) 0 - e2 * cycOrb a (b - 2) 0 + e3 * cycOrb a (b - 3) 0 := by
              have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ b = X 0 ^ (b - 3) * X 0 ^ 3 := by
                rw [← pow_add, show b - 3 + 3 = b by omega]
              have hx1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) R) ^ b = X 1 ^ (b - 3) * X 1 ^ 3 := by
                rw [← pow_add, show b - 3 + 3 = b by omega]
              have hx2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) R) ^ b = X 2 ^ (b - 3) * X 2 ^ 3 := by
                rw [← pow_add, show b - 3 + 3 = b by omega]
              simp only [cycOrb, pow_zero, mul_one, hx0, hx1, hx2, hcubic 0, hcubic 1, hcubic 2]
              have hb1 : b - 1 = b - 3 + 2 := by omega
              have hb2 : b - 2 = b - 3 + 1 := by omega
              rw [hb1, hb2, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
              ring
            rw [hrec]
            exact (c3Eval R).range.add_mem
              ((c3Eval R).range.sub_mem
                ((c3Eval R).range.mul_mem he1_m (ihb (b - 1) (by omega)))
                ((c3Eval R).range.mul_mem he2_m (ihb (b - 2) (by omega))))
              ((c3Eval R).range.mul_mem he3_m (ihb (b - 3) (by omega)))
          · have hE0 : (c3Eval R).toRingHom (X 0) = e1 := by simp [c3Eval, e1]
            have hE1 : (c3Eval R).toRingHom (X 1) = e2 := by simp [c3Eval, e2]
            have hE2 : (c3Eval R).toRingHom (X 2) = e3 := by simp [c3Eval, e3]
            have hE3 : (c3Eval R).toRingHom (X 3) = c3 := by simp [c3Eval, c3]
            interval_cases a <;> interval_cases b
            · exact ⟨3, by rw [map_ofNat]; simp [cycOrb]; ring⟩
            · exact ⟨X 0, by simp only [hE0, cycOrb, e1]; ring⟩
            · exact ⟨X 0 ^ 2 - 2 * X 1, by simp only [map_sub, map_pow, map_mul, map_ofNat, hE0, hE1, cycOrb, e1, e2]; ring⟩
            · exact ⟨X 0, by simp only [hE0, cycOrb, e1]; ring⟩
            · exact ⟨X 1, by simp only [hE1, cycOrb, e2]; ring⟩
            · exact ⟨X 0 * X 1 - 3 * X 2 - X 3, by simp only [map_sub, map_mul, map_ofNat, hE0, hE1, hE2, hE3, cycOrb, e1, e2, e3, c3]; ring⟩
            · exact ⟨X 0 ^ 2 - 2 * X 1, by simp only [map_sub, map_pow, map_mul, map_ofNat, hE0, hE1, cycOrb, e1, e2]; ring⟩
            · exact ⟨X 3, by simp only [hE3, cycOrb, c3]; ring⟩
            · exact ⟨X 1 ^ 2 - 2 * X 0 * X 2, by simp only [map_sub, map_pow, map_mul, map_ofNat, hE0, hE1, hE2, cycOrb, e1, e2, e3]; ring⟩
  have horb_all : ∀ a b c : ℕ, cycOrb a b c ∈ (c3Eval R).range := by
    intro a b c
    let m := min a (min b c)
    have hfact : cycOrb a b c = e3 ^ m * cycOrb (a - m) (b - m) (c - m) := by
      have ha : a = m + (a - m) := by omega
      have hb : b = m + (b - m) := by omega
      have hc : c = m + (c - m) := by omega
      simp only [cycOrb, e3]
      conv_lhs => rw [ha, hb, hc]
      simp only [pow_add, mul_pow]
      ring
    rw [hfact]
    refine (c3Eval R).range.mul_mem ((c3Eval R).range.pow_mem he3_m m) ?_
    have hrot : ∀ x y z : ℕ, cycOrb x y z = cycOrb y z x := fun x y z => by simp [cycOrb]; ring
    by_cases hc : c - m = 0
    · rw [hc]; exact horb_zero _ _
    · by_cases ha : a - m = 0
      · rw [hrot (a - m) (b - m) (c - m), ha]; exact horb_zero _ _
      · have hb : b - m = 0 := by omega
        rw [hrot (a - m) (b - m) (c - m), hrot (b - m) (c - m) (a - m), hb]; exact horb_zero _ _
  have hsurj : ∀ f : MvPolynomial (Fin 3) R, f ∈ cycInvSubalg R 3 → f ∈ (c3Eval R).range := by
    intro f hf
    let σ : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := Finsupp.mapDomain (cycShift 3)
    have hσ_apply : ∀ s : Fin 3 →₀ ℕ, σ s 0 = s 2 ∧ σ s 1 = s 0 ∧ σ s 2 = s 1 := fun s => by
      refine ⟨?_, ?_, ?_⟩
      · rw [show (0 : Fin 3) = cycShift 3 2 by decide]; exact Finsupp.mapDomain_apply (cycShift 3).injective s 2
      · rw [show (1 : Fin 3) = cycShift 3 0 by decide]; exact Finsupp.mapDomain_apply (cycShift 3).injective s 0
      · rw [show (2 : Fin 3) = cycShift 3 1 by decide]; exact Finsupp.mapDomain_apply (cycShift 3).injective s 1
    have hσ_cubed : ∀ s : Fin 3 →₀ ℕ, σ (σ (σ s)) = s := fun s => by
      ext i; obtain ⟨h0, h1, h2⟩ := hσ_apply s
      obtain ⟨g0, g1, g2⟩ := hσ_apply (σ s)
      obtain ⟨k0, k1, k2⟩ := hσ_apply (σ (σ s))
      fin_cases i <;> simp [k0, k1, k2, g0, g1, g2, h0, h1, h2]
    have hcoeff_σ : ∀ s : Fin 3 →₀ ℕ, coeff (σ s) f = coeff s f := fun s => by
      have h := coeff_rename_mapDomain (cycShift 3) (cycShift 3).injective f s
      rwa [show rename (cycShift 3) f = f from hf] at h
    let isDiag (s : Fin 3 →₀ ℕ) : Prop := s 0 = s 1 ∧ s 1 = s 2
    -- Canonical orbit representative: lex-least of `{s, σ s, σ (σ s)}`.
    let keyLt (a b : Fin 3 →₀ ℕ) : Prop :=
      a 0 < b 0 ∨ (a 0 = b 0 ∧ (a 1 < b 1 ∨ (a 1 = b 1 ∧ a 2 < b 2)))
    have hkeyLt_asym : ∀ a b, keyLt a b → keyLt b a → False := fun a b h1 h2 => by
      dsimp only [keyLt] at h1 h2; omega
    have hkeyLt_trans : ∀ a b c, keyLt a b → keyLt b c → keyLt a c := fun a b c h1 h2 => by
      dsimp only [keyLt] at h1 h2 ⊢; omega
    have hkeyLt_tot : ∀ a b : Fin 3 →₀ ℕ, a ≠ b → keyLt a b ∨ keyLt b a := fun a b hne => by
      by_contra h; apply hne; ext i
      dsimp only [keyLt] at h
      have e0 : a 0 = b 0 := by omega
      have e1 : a 1 = b 1 := by omega
      have e2 : a 2 = b 2 := by omega
      fin_cases i <;> simp [e0, e1, e2]
    let isRep (s : Fin 3 →₀ ℕ) : Prop := ¬ isDiag s ∧ keyLt s (σ s) ∧ keyLt s (σ (σ s))
    classical
    have hσ_inj : Function.Injective σ := Finsupp.mapDomain_injective (cycShift 3).injective
    have hdecomp : f =
        (∑ s ∈ f.support with isDiag s, C (coeff s f) * e3 ^ s 0) +
        (∑ s ∈ f.support with isRep s, C (coeff s f) * cycOrb (s 0) (s 1) (s 2)) := by
      have hmon : ∀ a b c : ℕ, (X (0 : Fin 3) ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) R) =
          monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := fun a b c => by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
          one_mul, one_mul]
      have hmk : ∀ s : Fin 3 →₀ ℕ,
          Finsupp.single (0 : Fin 3) (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2) = s :=
        fun s => by ext i; fin_cases i <;> simp
      have hmk1 : ∀ s : Fin 3 →₀ ℕ,
          Finsupp.single (1 : Fin 3) (s 0) + Finsupp.single 2 (s 1) + Finsupp.single 0 (s 2) = σ s :=
        fun s => by obtain ⟨h0, h1, h2⟩ := hσ_apply s; ext i; fin_cases i <;> simp [h0, h1, h2]
      have hmk2 : ∀ s : Fin 3 →₀ ℕ,
          Finsupp.single (2 : Fin 3) (s 0) + Finsupp.single 0 (s 1) + Finsupp.single 1 (s 2) = σ (σ s) :=
        fun s => by
          obtain ⟨h0, h1, h2⟩ := hσ_apply s
          obtain ⟨g0, g1, g2⟩ := hσ_apply (σ s)
          ext i; fin_cases i <;> simp [g0, g1, g2, h0, h1, h2]
      have hnd_distinct : ∀ s : Fin 3 →₀ ℕ, ¬ isDiag s →
          s ≠ σ s ∧ s ≠ σ (σ s) ∧ σ s ≠ σ (σ s) := by
        intro s hd
        obtain ⟨h0, h1, h2⟩ := hσ_apply s
        obtain ⟨g0, g1, g2⟩ := hσ_apply (σ s)
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply hd
          have a0 := congrArg (· 0) h; have a1 := congrArg (· 1) h
          rw [h0] at a0; rw [h1] at a1; exact ⟨a1.symm, a1.trans a0⟩
        · intro h; apply hd
          have a0 := congrArg (· 0) h; have a1 := congrArg (· 1) h
          rw [g0, h2] at a0; rw [g1, h0] at a1; exact ⟨a0, a1⟩
        · intro h; apply hd
          have a0 := congrArg (· 0) h; have a1 := congrArg (· 1) h
          rw [h0, g0, h2] at a0; rw [h1, g1, h0] at a1; exact ⟨a1.trans a0, a0.symm⟩
      have horb_val : ∀ s t : Fin 3 →₀ ℕ,
          coeff t (cycOrb (s 0) (s 1) (s 2)) =
            (if s = t then 1 else 0) + (if σ s = t then 1 else 0) + (if σ (σ s) = t then 1 else 0) := by
        intro s t
        have h1 : X (1 : Fin 3) ^ s 0 * X 2 ^ s 1 * X 0 ^ s 2 =
            monomial (σ s) (1 : R) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, hmk1 s]
        have h2 : X (2 : Fin 3) ^ s 0 * X 0 ^ s 1 * X 1 ^ s 2 =
            monomial (σ (σ s)) (1 : R) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
            one_mul, one_mul, hmk2 s]
        simp only [cycOrb, hmon, hmk s, h1, h2, coeff_add, coeff_monomial]
      ext t
      simp only [coeff_add, coeff_sum, coeff_C_mul]
      by_cases hdt : isDiag t
      · have hdiag_s : (∑ s ∈ f.support with isDiag s, coeff s f * coeff t (e3 ^ s 0)) = coeff t f := by
          have he3p : ∀ m : ℕ, (e3 ^ m : MvPolynomial (Fin 3) R) =
              monomial (Finsupp.single 0 m + Finsupp.single 1 m + Finsupp.single 2 m) 1 := by
            intro m; simp only [e3, mul_pow, hmon]
          simp_rw [he3p, coeff_monomial]
          by_cases hmem : t ∈ f.support
          · rw [Finset.sum_eq_single t]
            · have ht_eq : Finsupp.single (0 : Fin 3) (t 0) + Finsupp.single 1 (t 0) +
                  Finsupp.single 2 (t 0) = t := by
                ext i; fin_cases i <;> simp [hdt.1, hdt.2]
              simp [ht_eq]
            · intro s hs hst
              have hds := (Finset.mem_filter.mp hs).2
              rw [if_neg (fun h => hst (by
                have h' : s = t := by
                  rw [← h]; ext i; fin_cases i <;> simp [hds.1, hds.2]
                exact h')), mul_zero]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hdt⟩) h
          · rw [Finset.sum_eq_zero]
            · exact (notMem_support_iff.mp hmem).symm
            · intro s hs
              have hds := (Finset.mem_filter.mp hs).2
              rw [if_neg (fun h => hmem (by
                have hst : s = t := by rw [← h]; ext i; fin_cases i <;> simp [hds.1, hds.2]
                exact hst ▸ (Finset.mem_filter.mp hs).1)), mul_zero]
        have hrep_z : (∑ s ∈ f.support with isRep s, coeff s f * coeff t (cycOrb (s 0) (s 1) (s 2))) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hnd : ¬ isDiag s := (Finset.mem_filter.mp hs).2.1
          have hfix_d : ∀ u : Fin 3 →₀ ℕ, isDiag u → σ u = u := fun u hu => by
            obtain ⟨h0, h1, h2⟩ := hσ_apply u
            ext i; fin_cases i <;> simp [h0, h1, h2, hu.1, hu.2]
          rw [horb_val s t]
          have n0 : s ≠ t := fun h => hnd (h ▸ hdt)
          have n1 : σ s ≠ t := fun h => hnd (by
            have h1 := hσ_inj (h.trans (hfix_d t hdt).symm); exact h1 ▸ hdt)
          have n2 : σ (σ s) ≠ t := fun h => hnd (by
            have h1 := hσ_inj (hσ_inj (h.trans ((congrArg σ (hfix_d t hdt)).trans (hfix_d t hdt)).symm))
            exact h1 ▸ hdt)
          simp [n0, n1, n2]
        rw [hdiag_s, hrep_z, add_zero]
      · have hdiag_z : (∑ s ∈ f.support with isDiag s, coeff s f * coeff t (e3 ^ s 0)) = 0 := by
          have he3p : ∀ m : ℕ, (e3 ^ m : MvPolynomial (Fin 3) R) =
              monomial (Finsupp.single 0 m + Finsupp.single 1 m + Finsupp.single 2 m) 1 := by
            intro m; simp only [e3, mul_pow, hmon]
          simp_rw [he3p, coeff_monomial]
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [if_neg (fun h => hdt (by
            rw [← h]; refine ⟨by simp, by simp⟩)), mul_zero]
        -- Find the unique rep `r ∈ {t, σ t, σ (σ t)}`!
        have hex_rep : ∃ r : Fin 3 →₀ ℕ, isRep r ∧ (r = t ∨ σ r = t ∨ σ (σ r) = t) := by
          obtain ⟨d1, d2, d3⟩ := hnd_distinct t hdt
          have hnd1 : ¬ isDiag (σ t) := fun h => hdt (by
            have : σ (σ (σ t)) = t := hσ_cubed t
            obtain ⟨a0, a1, a2⟩ := hσ_apply (σ t)
            obtain ⟨b0, b1, b2⟩ := hσ_apply (σ (σ t))
            rw [← this]; exact ⟨by rw [b0, a2, b1, a0, h.2], by rw [b1, a0, b2, a1, ← h.2, ← h.1]⟩)
          have hnd2 : ¬ isDiag (σ (σ t)) := fun h => hnd1 (by
            have : σ (σ (σ t)) = t := hσ_cubed t
            obtain ⟨b0, b1, b2⟩ := hσ_apply (σ (σ t))
            have hdt' : isDiag t := by
              rw [← this]; exact ⟨by rw [b0, b1, h.1, h.2], by rw [b1, b2, h.1, h.2]⟩
            exact (hdt hdt').elim)
          rcases hkeyLt_tot t (σ t) d1 with h12 | h21
          · rcases hkeyLt_tot t (σ (σ t)) d2 with h13 | h31
            · exact ⟨t, ⟨hdt, h12, h13⟩, Or.inl rfl⟩
            · refine ⟨σ (σ t), ⟨hnd2, ?_, ?_⟩, Or.inr (Or.inl (hσ_cubed t))⟩
              · rw [hσ_cubed t]; exact h31
              · rw [hσ_cubed t]; exact hkeyLt_trans _ _ _ h31 h12
          · rcases hkeyLt_tot (σ t) (σ (σ t)) d3 with h23 | h32
            · refine ⟨σ t, ⟨hnd1, h23, ?_⟩, Or.inr (Or.inr (hσ_cubed t))⟩
              rw [hσ_cubed t]; exact h21
            · refine ⟨σ (σ t), ⟨hnd2, ?_, ?_⟩, Or.inr (Or.inl (hσ_cubed t))⟩
              · rw [hσ_cubed t]; exact hkeyLt_trans _ _ _ h32 h21
              · rw [hσ_cubed t]; exact h32
        obtain ⟨r, hr, hrt⟩ := hex_rep
        have hcr : coeff r f = coeff t f := by
          rcases hrt with rfl | rfl | rfl
          · rfl
          · exact (hcoeff_σ r).symm
          · exact ((hcoeff_σ (σ r)).trans (hcoeff_σ r)).symm
        have horb_rt : coeff t (cycOrb (r 0) (r 1) (r 2)) = 1 := by
          rw [horb_val r t]
          obtain ⟨d1, d2, d3⟩ := hnd_distinct r hr.1
          rcases hrt with rfl | rfl | rfl <;> simp [d1, d2, d3, d1.symm, d2.symm, d3.symm]
        have hrep_val : (∑ s ∈ f.support with isRep s, coeff s f * coeff t (cycOrb (s 0) (s 1) (s 2))) = coeff t f := by
          by_cases hmem : r ∈ f.support
          · rw [Finset.sum_eq_single r]
            · rw [horb_rt, mul_one, hcr]
            · intro s hs hsr
              have hs_rep := (Finset.mem_filter.mp hs).2
              rw [horb_val s t]
              have hne : s ≠ t ∧ σ s ≠ t ∧ σ (σ s) ≠ t := by
                have huniq : ∀ x y : Fin 3 →₀ ℕ, isRep x → isRep y →
                    (x = t ∨ σ x = t ∨ σ (σ x) = t) →
                    (y = t ∨ σ y = t ∨ σ (σ y) = t) → x = y := by
                  intro x y hx hy hxt hyt
                  have hsame : x = y ∨ x = σ y ∨ x = σ (σ y) := by
                    rcases hxt with rfl | rfl | rfl <;> rcases hyt with h | h | h
                    · exact Or.inl h.symm
                    · exact Or.inr (Or.inl h.symm)
                    · exact Or.inr (Or.inr h.symm)
                    · have := congrArg (fun u => σ (σ u)) h; simp [hσ_cubed] at this; exact Or.inr (Or.inr this.symm)
                    · exact Or.inl (hσ_inj h).symm
                    · have := congrArg (fun u => σ (σ u)) h; simp [hσ_cubed] at this; exact Or.inr (Or.inl this.symm)
                    · have := congrArg σ h; simp [hσ_cubed] at this; exact Or.inr (Or.inl this.symm)
                    · have := congrArg σ h; simp [hσ_cubed] at this; exact Or.inr (Or.inr this.symm)
                    · exact Or.inl (hσ_inj (hσ_inj h)).symm
                  rcases hsame with rfl | rfl | rfl
                  · rfl
                  · exfalso; exact hkeyLt_asym _ _ hx.2.2 (by rw [hσ_cubed y]; exact hy.2.1)
                  · exfalso; exact hkeyLt_asym _ _ hx.2.1 (by rw [hσ_cubed y]; exact hy.2.2)
                refine ⟨fun h => hsr (huniq s r hs_rep hr (Or.inl h) hrt),
                  fun h => hsr (huniq s r hs_rep hr (Or.inr (Or.inl h)) hrt),
                  fun h => hsr (huniq s r hs_rep hr (Or.inr (Or.inr h)) hrt)⟩
              simp [hne.1, hne.2.1, hne.2.2]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hr⟩) h
          · rw [Finset.sum_eq_zero]
            · rw [← hcr]; exact (notMem_support_iff.mp hmem).symm
            · intro s hs
              have hs_rep := (Finset.mem_filter.mp hs).2
              rw [horb_val s t]
              have hne : s ≠ t ∧ σ s ≠ t ∧ σ (σ s) ≠ t := by
                have huniq : ∀ x y : Fin 3 →₀ ℕ, isRep x → isRep y →
                    (x = t ∨ σ x = t ∨ σ (σ x) = t) →
                    (y = t ∨ σ y = t ∨ σ (σ y) = t) → x = y := by
                  intro x y hx hy hxt hyt
                  have hsame : x = y ∨ x = σ y ∨ x = σ (σ y) := by
                    rcases hxt with rfl | rfl | rfl <;> rcases hyt with h | h | h
                    · exact Or.inl h.symm
                    · exact Or.inr (Or.inl h.symm)
                    · exact Or.inr (Or.inr h.symm)
                    · have := congrArg (fun u => σ (σ u)) h; simp [hσ_cubed] at this; exact Or.inr (Or.inr this.symm)
                    · exact Or.inl (hσ_inj h).symm
                    · have := congrArg (fun u => σ (σ u)) h; simp [hσ_cubed] at this; exact Or.inr (Or.inl this.symm)
                    · have := congrArg σ h; simp [hσ_cubed] at this; exact Or.inr (Or.inl this.symm)
                    · have := congrArg σ h; simp [hσ_cubed] at this; exact Or.inr (Or.inr this.symm)
                    · exact Or.inl (hσ_inj (hσ_inj h)).symm
                  rcases hsame with rfl | rfl | rfl
                  · rfl
                  · exfalso; exact hkeyLt_asym _ _ hx.2.2 (by rw [hσ_cubed y]; exact hy.2.1)
                  · exfalso; exact hkeyLt_asym _ _ hx.2.1 (by rw [hσ_cubed y]; exact hy.2.2)
                refine ⟨fun h => hmem ((huniq s r hs_rep hr (Or.inl h) hrt) ▸ (Finset.mem_filter.mp hs).1),
                  fun h => hmem ((huniq s r hs_rep hr (Or.inr (Or.inl h)) hrt) ▸ (Finset.mem_filter.mp hs).1),
                  fun h => hmem ((huniq s r hs_rep hr (Or.inr (Or.inr h)) hrt) ▸ (Finset.mem_filter.mp hs).1)⟩
              simp [hne.1, hne.2.1, hne.2.2]
        rw [hdiag_z, hrep_val, zero_add]
    rw [hdecomp]
    exact (c3Eval R).range.add_mem
      ((c3Eval R).range.sum_mem fun s _ => (c3Eval R).range.mul_mem ⟨C (coeff s f), by simp⟩
        ((c3Eval R).range.pow_mem he3_m (s 0)))
      ((c3Eval R).range.sum_mem fun s _ => (c3Eval R).range.mul_mem ⟨C (coeff s f), by simp⟩
        (horb_all (s 0) (s 1) (s 2)))
  -- Kernel equals `Ideal.span {c3Rel R}`.
  have hker : RingHom.ker (c3Eval R).toRingHom = Ideal.span {c3Rel R} := by
    apply le_antisymm
    · -- First reduce any `g : MvPolynomial (Fin 4) R` modulo `(c3Rel R)` to `p + q * X 3` with `p, q` free of `X 3`.
      let inc : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R :=
        rename Fin.castSucc
      have hred : ∀ g : MvPolynomial (Fin 4) R, ∃ p q : MvPolynomial (Fin 3) R,
          g - (inc p + inc q * X 3) ∈ Ideal.span {c3Rel R} := by
        intro g
        induction hdeg : g.degreeOf 3 using Nat.strong_induction_on generalizing g with
        | h d ih =>
          by_cases hle1 : d ≤ 1
          · -- Extract `p` (deg 0 in `X 3`) and `q` (deg 1 in `X 3`).
            let p : MvPolynomial (Fin 3) R :=
              ∑ s ∈ g.support with s 3 = 0,
                monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)) (coeff s g)
            let q : MvPolynomial (Fin 3) R :=
              ∑ s ∈ g.support with s 3 = 1,
                monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2)) (coeff s g)
            refine ⟨p, q, ?_⟩
            have heq : g = inc p + inc q * X 3 := by
              rw [g.as_sum]
              have hsplit : (∑ s ∈ g.support, monomial s (coeff s g)) =
                  (∑ s ∈ g.support with s 3 = 0, monomial s (coeff s g)) +
                  (∑ s ∈ g.support with s 3 = 1, monomial s (coeff s g)) := by
                rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega)]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext s; simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · intro hs
                  have : s 3 ≤ 1 := le_trans (hdeg ▸ le_degreeOf_of_mem_support 3 hs) hle1
                  by_cases h0 : s 3 = 0
                  · exact Or.inl ⟨hs, h0⟩
                  · exact Or.inr ⟨hs, by omega⟩
                · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
              rw [hsplit]
              congr 1
              · simp only [p, inc, map_sum, rename_monomial]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hs3 : s 3 = 0 := (Finset.mem_filter.mp hs).2
                refine congrArg (fun d => monomial d (coeff s g)) ?_
                ext i
                rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
                  Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
                fin_cases i <;> simp [Fin.castSucc, hs3]
              · simp only [q, inc, map_sum, rename_monomial, Finset.sum_mul]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hs3 : s 3 = 1 := (Finset.mem_filter.mp hs).2
                change monomial s (coeff s g) =
                  monomial _ (coeff s g) * monomial (Finsupp.single (3 : Fin 4) 1) 1
                rw [monomial_mul, mul_one]
                refine congrArg (fun d => monomial d (coeff s g)) ?_
                ext i
                rw [Finsupp.add_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
                  Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
                fin_cases i <;> simp [Fin.castSucc, hs3]
            rw [heq, sub_self]; exact Ideal.zero_mem _
          · -- `d ≥ 2`: peel off terms with `s 3 = d` using `X 3 ^ 2 ≡ A * X 3 - B`.
            let A : MvPolynomial (Fin 4) R := X 0 * X 1 - 3 * X 2
            let B : MvPolynomial (Fin 4) R := X 0 ^ 3 * X 2 + X 1 ^ 3 - 6 * X 0 * X 1 * X 2 + 9 * X 2 ^ 2
            have hrel_eq : X (3 : Fin 4) ^ 2 - (A * X 3 - B) = c3Rel R := by simp [c3Rel, A, B]; ring
            let low : MvPolynomial (Fin 4) R := ∑ s ∈ g.support with s 3 < d, monomial s (coeff s g)
            let top : MvPolynomial (Fin 4) R :=
              ∑ s ∈ g.support with s 3 = d,
                monomial (s - Finsupp.single 3 2) (coeff s g)
            let g' : MvPolynomial (Fin 4) R := low + top * (A * X 3 - B)
            have hdiff : g - g' = top * c3Rel R := by
              have hsplit : g = low + top * X 3 ^ 2 := by
                conv_lhs => rw [g.as_sum]
                have hu : (∑ s ∈ g.support, monomial s (coeff s g)) =
                    low + ∑ s ∈ g.support with s 3 = d, monomial s (coeff s g) := by
                  simp only [low]
                  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
                  refine Finset.sum_congr ?_ (fun _ _ => rfl)
                  ext s; simp only [Finset.mem_union, Finset.mem_filter]
                  constructor
                  · intro hs
                    have : s 3 ≤ d := hdeg ▸ le_degreeOf_of_mem_support 3 hs
                    by_cases hlt : s 3 < d
                    · exact Or.inl ⟨hs, hlt⟩
                    · exact Or.inr ⟨hs, by omega⟩
                  · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
                rw [hu]; congr 1
                simp only [top, Finset.sum_mul, X_pow_eq_monomial, monomial_mul, mul_one]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsd : s 3 = d := (Finset.mem_filter.mp hs).2
                refine congrArg (fun u => monomial u (coeff s g)) ?_
                ext i
                rw [Finsupp.add_apply, Finsupp.tsub_apply]
                fin_cases i
                · simp
                · simp
                · simp
                · change s 3 = s 3 - (Finsupp.single (3 : Fin 4) 2) 3 + (Finsupp.single (3 : Fin 4) 2) 3
                  rw [Finsupp.single_eq_same]; omega
              rw [hsplit, show g' = low + top * (A * X 3 - B) from rfl, ← hrel_eq]
              ring
            have hdeg_g' : g'.degreeOf 3 < d := by
              have hlow_lt : low.degreeOf 3 < d := by
                rw [degreeOf_eq_sup]; apply (Finset.sup_lt_iff (show 0 < d by omega)).mpr
                intro u hu
                have hne := mem_support_iff.mp hu
                simp only [low, coeff_sum, coeff_monomial] at hne
                obtain ⟨s, hs, hsu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                split_ifs at hsu with heq
                · rw [← heq]; exact (Finset.mem_filter.mp hs).2
                · exact absurd rfl hsu
              have htop_le : top.degreeOf 3 ≤ d - 2 := by
                rw [degreeOf_eq_sup]; apply Finset.sup_le
                intro u hu
                have hne := mem_support_iff.mp hu
                simp only [top, coeff_sum, coeff_monomial] at hne
                obtain ⟨s, hs, hsu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                split_ifs at hsu with heq
                · have hsd : s 3 = d := (Finset.mem_filter.mp hs).2
                  rw [← heq, Finsupp.tsub_apply, Finsupp.single_eq_same, hsd]
                · exact absurd rfl hsu
              have hAB_le : (A * X 3 - B).degreeOf 3 ≤ 1 := by
                have hA0 : A.degreeOf 3 = 0 := by
                  simp only [A]
                  apply le_antisymm _ (Nat.zero_le _)
                  refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
                  · exact le_trans (degreeOf_mul_le _ _ _) (by simp [degreeOf_X])
                  · exact le_trans (degreeOf_mul_le _ _ _) (by
                      rw [show (3 : MvPolynomial (Fin 4) R) = C 3 from rfl, degreeOf_C, degreeOf_X]; simp)
                have hB0 : B.degreeOf 3 = 0 := by
                  simp only [B]
                  apply le_antisymm _ (Nat.zero_le _)
                  refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
                  · refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
                    · refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
                      · exact le_trans (degreeOf_mul_le _ _ _) (by
                          have h1 := degreeOf_pow_le 3 (X (0 : Fin 4) : MvPolynomial (Fin 4) R) 3
                          rw [degreeOf_X] at h1 ⊢; simp at h1 ⊢; omega)
                      · exact le_trans (degreeOf_pow_le _ _ _) (by simp [degreeOf_X])
                    · exact le_trans (degreeOf_mul_le _ _ _) (by
                        have : (6 * X (0 : Fin 4) * X 1 : MvPolynomial (Fin 4) R).degreeOf 3 = 0 := by
                          apply le_antisymm _ (Nat.zero_le _)
                          exact le_trans (degreeOf_mul_le _ _ _) (by
                            rw [show (6 : MvPolynomial (Fin 4) R) = C 6 from rfl]
                            have := degreeOf_mul_le (3 : Fin 4) (C 6 : MvPolynomial (Fin 4) R) (X 0)
                            simp [degreeOf_X] at this; simp [degreeOf_X]; omega)
                        rw [this]; simp [degreeOf_X])
                  · exact le_trans (degreeOf_mul_le _ _ _) (by
                      have h1 := degreeOf_pow_le 3 (X (2 : Fin 4) : MvPolynomial (Fin 4) R) 2
                      rw [degreeOf_X] at h1
                      rw [show (9 : MvPolynomial (Fin 4) R) = C 9 from rfl, degreeOf_C]; simp at h1; omega)
                refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ (by omega))
                refine le_trans (degreeOf_mul_le _ _ _) ?_
                rw [hA0, degreeOf_X]; simp
              have hmul_lt : (top * (A * X 3 - B)).degreeOf 3 < d :=
                lt_of_le_of_lt (le_trans (degreeOf_mul_le _ _ _) (Nat.add_le_add htop_le hAB_le)) (by omega)
              exact lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt hlow_lt hmul_lt)
            obtain ⟨p, q, hpq⟩ := ih _ hdeg_g' g' rfl
            refine ⟨p, q, ?_⟩
            have : g - (inc p + inc q * X 3) = (g - g') + (g' - (inc p + inc q * X 3)) := by ring
            rw [this]
            exact Ideal.add_mem _ (by rw [hdiff]; exact Ideal.mul_mem_left _ top (Ideal.subset_span rfl)) hpq
      intro g hg
      change c3Eval R g = 0 at hg
      obtain ⟨p, q, hpq⟩ := hred g
      let e3map : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
        aeval ![e1, e2, e3]
      have hinc_eval : ∀ r : MvPolynomial (Fin 3) R, c3Eval R (inc r) = e3map r := by
        intro r
        have hcomp : (c3Eval R).comp inc = e3map := by
          apply algHom_ext; intro i; fin_cases i <;> simp [c3Eval, inc, e3map, e1, e2, e3]
        exact congrArg (fun φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R => φ r) hcomp
      have hrel_zero : c3Eval R (g - (inc p + inc q * X 3)) = 0 := by
        have hle : Ideal.span {c3Rel R} ≤ RingHom.ker (c3Eval R).toRingHom :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (c3Eval_rel R))
        exact hle hpq
      have hpq_zero : e3map p + e3map q * c3 = 0 := by
        rw [map_sub, hg, zero_sub, neg_eq_zero, map_add, map_mul, hinc_eval p, hinc_eval q] at hrel_zero
        simpa [c3Eval, c3] using hrel_zero
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have ht0 : τ 0 = 1 := by decide
      have ht1 : τ 1 = 0 := by decide
      have ht2 : τ 2 = 2 := by decide
      have hτ_e1 : rename τ e1 = e1 := by simp only [e1, map_add, rename_X, ht0, ht1, ht2]; ring
      have hτ_e2 : rename τ e2 = e2 := by simp only [e2, map_add, map_mul, rename_X, ht0, ht1, ht2]; ring
      have hτ_e3 : rename τ e3 = e3 := by simp only [e3, map_mul, rename_X, ht0, ht1, ht2]; ring
      have hτ_map : ∀ r : MvPolynomial (Fin 3) R, rename τ (e3map r) = e3map r := by
        intro r
        have hcomp : (rename τ).comp e3map = e3map := by
          apply algHom_ext; intro i; fin_cases i <;> simp [e3map, hτ_e1, hτ_e2, hτ_e3]
        exact congrArg (fun φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R => φ r) hcomp
      have hpq_τ : e3map p + e3map q * rename τ c3 = 0 := by
        have := congrArg (rename τ) hpq_zero
        rw [map_add, map_mul, hτ_map p, hτ_map q, map_zero] at this
        exact this
      have hprod_zero : e3map q * (c3 - rename τ c3) = 0 := by
        calc e3map q * (c3 - rename τ c3)
            = (e3map p + e3map q * c3) - (e3map p + e3map q * rename τ c3) := by ring
          _ = 0 - 0 := by rw [hpq_zero, hpq_τ]
          _ = 0 := sub_zero 0
      have hdisc_ne : c3 - rename τ c3 ≠ 0 := by
        intro hz
        have hc := congrArg (coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) hz
        simp only [c3, map_add, map_mul, map_pow, rename_X, coeff_sub, coeff_zero] at hc
        have ht : τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 := by decide
        rw [ht.1, ht.2.1, ht.2.2] at hc
        have hmon : ∀ (i j : Fin 3),
            coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1)
              ((X i ^ 2 * X j : MvPolynomial (Fin 3) R)) =
            if Finsupp.single i 2 + Finsupp.single j 1 = Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1
            then 1 else 0 := fun i j => by
          rw [X_pow_eq_monomial, show X j = monomial (Finsupp.single j 1) (1 : R) from rfl,
            monomial_mul, one_mul, coeff_monomial]
        simp only [coeff_add, hmon] at hc
        have hne : ∀ (a b : Fin 3), (a, b) ≠ (0, 1) →
            Finsupp.single a 2 + Finsupp.single b 1 ≠
              Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1 := by
          intro a b hab heq
          have h0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
          have h1 := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
          fin_cases a <;> fin_cases b <;> simp at h0 h1
          exact hab rfl
        simp [hne 1 2 (by decide), hne 2 0 (by decide), hne 1 0 (by decide),
          hne 0 2 (by decide), hne 2 1 (by decide)] at hc
      have hq_e3 : e3map q = 0 := (mul_eq_zero.mp hprod_zero).resolve_right hdisc_ne
      have hp_e3 : e3map p = 0 := by rwa [hq_e3, zero_mul, add_zero] at hpq_zero
      have hq0 : q = 0 := esymm3_injective R (hq_e3.trans (map_zero _).symm)
      have hp0 : p = 0 := esymm3_injective R (hp_e3.trans (map_zero _).symm)
      simpa [hp0, hq0] using hpq
    · rw [Ideal.span_singleton_le_iff_mem]
      exact c3Eval_rel R
  exact ⟨fun _ ⟨g, hg⟩ => hg ▸ c3Eval_mem_inv R g,
    fun f => ⟨hsurj f, fun ⟨g, hg⟩ => hg ▸ c3Eval_mem_inv R g⟩, hker⟩

lemma part4 (k : Type u) [Field k] [CharP k 3] :
    c3Rel k = X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3 ∧
    ∀ pt : Fin 4 → k,
      (eval pt (c3Rel k) = 0 ∧ ∀ i : Fin 4, eval pt (pderiv i (c3Rel k)) = 0) ↔
        pt 0 = 0 ∧ pt 1 = 0 ∧ pt 3 = 0 := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have h6 : (6 : k) = 0 := by rw [show (6 : k) = 2 * 3 by norm_num, h3, mul_zero]
  have h9 : (9 : k) = 0 := by rw [show (9 : k) = 3 * 3 by norm_num, h3, mul_zero]
  have hrel : c3Rel k = X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3 := by
    simp only [c3Rel]
    rw [show (3 : MvPolynomial (Fin 4) k) = C 3 from rfl,
      show (6 : MvPolynomial (Fin 4) k) = C 6 from rfl,
      show (9 : MvPolynomial (Fin 4) k) = C 9 from rfl,
      h3, h6, h9]
    simp; ring
  refine ⟨hrel, fun pt => ?_⟩
  rw [hrel]
  have hF : eval pt (X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3) =
      pt 3 ^ 2 - pt 0 * pt 1 * pt 3 + pt 0 ^ 3 * pt 2 + pt 1 ^ 3 := by simp
  have hd0 : eval pt (pderiv 0 (X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3)) =
      -(pt 1 * pt 3) := by
    simp [map_add, map_sub, map_mul, pderiv_X, h3]; ring
  have hd1 : eval pt (pderiv 1 (X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3)) =
      -(pt 0 * pt 3) + 3 * pt 1 ^ 2 := by
    simp [map_add, map_sub, map_mul, pderiv_X]; ring
  have hd2 : eval pt (pderiv 2 (X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3)) =
      pt 0 ^ 3 := by
    simp [map_add, map_sub, pderiv_X]
  have hd3 : eval pt (pderiv 3 (X 3 ^ 2 - X 0 * X 1 * X 3 + X 0 ^ 3 * X 2 + X 1 ^ 3)) =
      2 * pt 3 - pt 0 * pt 1 := by
    simp [map_add, map_sub, map_mul, pderiv_X]
  constructor
  · rintro ⟨h0, hpd⟩
    rw [hF] at h0
    have p2 : pt 0 ^ 3 = 0 := by have := hpd 2; rwa [hd2] at this
    have hp0 : pt 0 = 0 := eq_zero_of_pow_eq_zero p2
    have p3 : 2 * pt 3 - pt 0 * pt 1 = 0 := by have := hpd 3; rwa [hd3] at this
    have h2ne : (2 : k) ≠ 0 := by
      intro h2; have h1 : (1 : k) = 0 := by rw [show (1 : k) = 3 - 2 by norm_num, h3, h2, sub_self]
      exact one_ne_zero h1
    rw [hp0, zero_mul, sub_zero] at p3
    have hp3 : pt 3 = 0 := (mul_eq_zero.mp p3).resolve_left h2ne
    rw [hp0, hp3] at h0
    simp at h0
    exact ⟨hp0, h0, hp3⟩
  · rintro ⟨hp0, hp1, hp3⟩
    refine ⟨by rw [hF, hp0, hp1, hp3]; ring, fun i => ?_⟩
    fin_cases i
    · change eval pt (pderiv 0 _) = 0; rw [hd0, hp1, hp3]; ring
    · change eval pt (pderiv 1 _) = 0; rw [hd1, hp0, hp1, hp3]; ring
    · change eval pt (pderiv 2 _) = 0; rw [hd2, hp0]; ring
    · change eval pt (pderiv 3 _) = 0; rw [hd3, hp0, hp1, hp3]; ring

end OMA433409

theorem OMA.solution : type_of% @OMA.S_mo_433409.main :=
  ⟨OMA433409.part1, OMA433409.part2, OMA433409.part3, OMA433409.part4⟩
