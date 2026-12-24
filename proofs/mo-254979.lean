import OMAStatements.S_mo_254979
import Mathlib

open OMA.S_mo_254979

namespace OMAMo254979Proof

/-! ### Part 1: Coinvariant algebra `S_n`-invariants -/

private lemma coinvAct_mk (n : ℕ) (k : Type) [CommRing k]
    (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    coinvAct n k σ (Ideal.Quotient.mk (coinvIdeal n k) p) =
      Ideal.Quotient.mk (coinvIdeal n k) (MvPolynomial.rename σ p) := rfl

private lemma coinvAct_mul (n : ℕ) (k : Type) [CommRing k]
    (σ τ : Equiv.Perm (Fin n)) :
    coinvAct n k (σ * τ) = (coinvAct n k σ).comp (coinvAct n k τ) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change coinvAct n k (σ * τ) (Ideal.Quotient.mk (coinvIdeal n k) p) =
    coinvAct n k σ (coinvAct n k τ (Ideal.Quotient.mk (coinvIdeal n k) p))
  rw [coinvAct_mk, coinvAct_mk, coinvAct_mk]
  congr 1
  change MvPolynomial.rename (σ.trans τ |> fun _ => σ * τ) p = _
  rw [show (σ * τ : Equiv.Perm (Fin n)) = τ.trans σ from rfl, MvPolynomial.rename_rename]
  rfl

private lemma coinvAct_one (n : ℕ) (k : Type) [CommRing k] :
    coinvAct n k 1 = AlgHom.id k (Coinv n k) := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change coinvAct n k 1 (Ideal.Quotient.mk (coinvIdeal n k) p) =
    Ideal.Quotient.mk (coinvIdeal n k) p
  rw [coinvAct_mk]
  simp [MvPolynomial.rename_id]

private lemma coinv_algebraMap_injective (n : ℕ) (k : Type) [Field k] :
    Function.Injective (algebraMap k (Coinv n k)) := by
  let ev : MvPolynomial (Fin n) k →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin n => (0 : k))
  have hker : coinvIdeal n k ≤ RingHom.ker ev.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change ev (MvPolynomial.esymm (Fin n) k (i.val + 1)) = 0
    simp only [ev, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hcard : t.card = i.val + 1 := (Finset.mem_powersetCard.mp ht).2
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    exact Finset.prod_eq_zero hj rfl
  let evQ : Coinv n k →ₐ[k] k :=
    { toRingHom := Ideal.Quotient.lift (coinvIdeal n k) ev.toRingHom (fun _ hp => hker hp)
      commutes' := fun c => ev.commutes c }
  have hcomp : ∀ c : k, evQ (algebraMap k (Coinv n k) c) = c := fun c => evQ.commutes c
  intro a b hab
  have := congrArg evQ hab
  simpa [hcomp] using this

private lemma part1 (n : ℕ) (k : Type) [Field k] [CharZero k] :
    (∀ (σ τ : Equiv.Perm (Fin n)),
      coinvAct n k (σ * τ) = (coinvAct n k σ).comp (coinvAct n k τ)) ∧
    coinvAct n k 1 = AlgHom.id k (Coinv n k) ∧
    Function.Injective (algebraMap k (Coinv n k)) ∧
    (∀ q : Coinv n k,
      (∀ σ : Equiv.Perm (Fin n), coinvAct n k σ q = q) ↔
      ∃ c : k, q = algebraMap k (Coinv n k) c) ∧
    ∃ e : k ≃ₐ[k] coinvInvariants n k,
      ∀ c : k, (e c).val = algebraMap k (Coinv n k) c := by
  have hiff : ∀ q : Coinv n k,
      (∀ σ : Equiv.Perm (Fin n), coinvAct n k σ q = q) ↔
      ∃ c : k, q = algebraMap k (Coinv n k) c := by
    intro q
    constructor
    · intro hinv
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      let pBar : MvPolynomial (Fin n) k :=
        ((Fintype.card (Equiv.Perm (Fin n)) : k)⁻¹) •
          ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p
      have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : k) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin n))
      have hmk : Ideal.Quotient.mk (coinvIdeal n k) pBar =
          Ideal.Quotient.mk (coinvIdeal n k) p := by
        change Ideal.Quotient.mkₐ k (coinvIdeal n k) pBar =
          Ideal.Quotient.mkₐ k (coinvIdeal n k) p
        simp only [pBar, map_smul, map_sum]
        have hsum : ∑ σ : Equiv.Perm (Fin n),
            Ideal.Quotient.mkₐ k (coinvIdeal n k) (MvPolynomial.rename σ p) =
            ∑ _σ : Equiv.Perm (Fin n), Ideal.Quotient.mk (coinvIdeal n k) p := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          change coinvAct n k σ (Ideal.Quotient.mk (coinvIdeal n k) p) = _
          exact hinv σ
        rw [hsum, Finset.sum_const, Finset.card_univ,
          show Fintype.card (Equiv.Perm (Fin n)) • Ideal.Quotient.mk (coinvIdeal n k) p =
            (Fintype.card (Equiv.Perm (Fin n)) : k) • Ideal.Quotient.mk (coinvIdeal n k) p by
            rw [Nat.cast_smul_eq_nsmul k],
          smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
        rfl
      have hsymm : pBar.IsSymmetric := by
        intro τ
        simp only [pBar, map_smul, map_sum]
        congr 1
        have hrew : ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename τ (MvPolynomial.rename σ p) =
            ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename (τ * σ) p := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [MvPolynomial.rename_rename]
          rfl
        rw [hrew]
        exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => MvPolynomial.rename σ p)
      obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) k (le_of_eq (Fintype.card_fin n)) ⟨pBar, hsymm⟩
      have hgp : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) k (i.val + 1)) g = pBar := by
        have hv : ((MvPolynomial.aeval (fun i : Fin n =>
              (⟨MvPolynomial.esymm (Fin n) k (i.val + 1),
                MvPolynomial.esymm_isSymmetric (Fin n) k (i.val + 1)⟩ :
                MvPolynomial.symmetricSubalgebra (Fin n) k))) g).val = pBar := congrArg Subtype.val hg
        rw [← hv]
        clear hv hg
        induction g using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Subalgebra.coe_mul, ha]
      refine ⟨MvPolynomial.constantCoeff g, ?_⟩
      rw [← hmk, ← hgp]
      clear hg hgp
      let mkQ : MvPolynomial (Fin n) k →ₐ[k] Coinv n k := Ideal.Quotient.mkₐ k (coinvIdeal n k)
      change mkQ (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) k (i.val + 1)) g) =
        algebraMap k (Coinv n k) (MvPolynomial.constantCoeff g)
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp [MvPolynomial.constantCoeff_C]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X,
          show mkQ (MvPolynomial.esymm (Fin n) k (i.val + 1)) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩),
          mul_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero]
    · rintro ⟨c, rfl⟩ σ
      exact (coinvAct n k σ).commutes c
  have hinj := coinv_algebraMap_injective n k
  refine ⟨coinvAct_mul n k, coinvAct_one n k, hinj, hiff, ?_⟩
  let φ : k →ₐ[k] coinvInvariants n k :=
    { toFun := fun c => ⟨algebraMap k (Coinv n k) c, (coinvInvariants n k).algebraMap_mem c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun _ => rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun q => ?_⟩
    obtain ⟨c, hc⟩ := (hiff q.val).mp q.property
    exact ⟨c, Subtype.ext hc.symm⟩
  exact ⟨AlgEquiv.ofBijective φ hbij, fun _ => rfl⟩

/-! ### Part 2: `n = 2` coinvariant algebra isomorphism & char-`2` sharpness -/

private lemma dual_linearEquiv (k : Type) [CommRing k] :
    ∃ e : (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}) ≃ₗ[k] (Fin 2 → k),
      ∀ f : Polynomial k, e (Ideal.Quotient.mk _ f) = ![f.coeff 0, f.coeff 1] := by
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
  let φ : Polynomial k →ₗ[k] (Fin 2 → k) :=
    { toFun := fun f => ![f.coeff 0, f.coeff 1]
      map_add' := fun f g => by ext i; fin_cases i <;> simp
      map_smul' := fun c f => by ext i; fin_cases i <;> simp }
  have hker : ∀ f ∈ I, φ f = 0 := by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨q, rfl⟩ := hf
    ext i; fin_cases i <;> simp [φ, Polynomial.coeff_X_pow_mul']
  let qφ : (Polynomial k ⧸ I) →ₗ[k] (Fin 2 → k) :=
    Submodule.liftQ (I.restrictScalars k) φ (fun f hf => LinearMap.mem_ker.mpr (hker f hf))
  let ψ : (Fin 2 → k) →ₗ[k] (Polynomial k ⧸ I) :=
    { toFun := fun v => Ideal.Quotient.mk I (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X)
      map_add' := fun u v => by
        change Ideal.Quotient.mk I (Polynomial.C (u 0 + v 0) + Polynomial.C (u 1 + v 1) * Polynomial.X) =
          Ideal.Quotient.mk I (Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X) +
          Ideal.Quotient.mk I (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X)
        rw [← map_add]; congr 1; simp only [map_add]; ring
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        change Ideal.Quotient.mk I (Polynomial.C c * Polynomial.C (v 0) + Polynomial.C c * Polynomial.C (v 1) * Polynomial.X) =
          c • Ideal.Quotient.mk I (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X)
        change Ideal.Quotient.mk I (Polynomial.C c * Polynomial.C (v 0) + Polynomial.C c * Polynomial.C (v 1) * Polynomial.X) =
          Ideal.Quotient.mk I (c • (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X))
        rw [Polynomial.smul_eq_C_mul]; congr 1; ring }
  have hleft : ∀ x : Polynomial k ⧸ I, ψ (qφ x) = x := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) =
      Ideal.Quotient.mk I f
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    have hdiv : ∀ n : ℕ, ∃ q : Polynomial k,
        (Polynomial.C (f.coeff n) * Polynomial.X ^ n) =
          (if n = 0 then Polynomial.C (f.coeff 0)
           else if n = 1 then Polynomial.C (f.coeff 1) * Polynomial.X
           else 0) + Polynomial.X ^ 2 * q := by
      intro n
      match n with
      | 0 => exact ⟨0, by simp⟩
      | 1 => exact ⟨0, by simp⟩
      | m + 2 => exact ⟨Polynomial.C (f.coeff (m + 2)) * Polynomial.X ^ m, by simp [pow_add]; ring⟩
    choose q hq using hdiv
    refine ⟨-∑ n ∈ f.support, q n, ?_⟩
    have hsum : f = ∑ n ∈ f.support, Polynomial.C (f.coeff n) * Polynomial.X ^ n := by
      conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
    have h01 : Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X =
        ∑ n ∈ f.support, (if n = 0 then Polynomial.C (f.coeff 0)
          else if n = 1 then Polynomial.C (f.coeff 1) * Polynomial.X else 0) := by
      have : ∀ (s : Finset ℕ),
          (∑ n ∈ s, (if n = 0 then Polynomial.C (f.coeff 0)
            else if n = 1 then Polynomial.C (f.coeff 1) * Polynomial.X else 0)) =
          (if 0 ∈ s then Polynomial.C (f.coeff 0) else 0) +
          (if 1 ∈ s then Polynomial.C (f.coeff 1) * Polynomial.X else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          by_cases h0 : a = 0
          · subst h0; simp [ha]
          · by_cases h1 : a = 1
            · subst h1; simp [ha, add_comm]
            · simp [h0, h1, Ne.symm h0, Ne.symm h1]
      rw [this f.support]
      have h0eq : (if 0 ∈ f.support then Polynomial.C (f.coeff 0) else 0) = Polynomial.C (f.coeff 0) := by
        by_cases h : 0 ∈ f.support
        · simp [h]
        · simp [h, Polynomial.notMem_support_iff.mp h]
      have h1eq : (if 1 ∈ f.support then Polynomial.C (f.coeff 1) * Polynomial.X else 0) =
          Polynomial.C (f.coeff 1) * Polynomial.X := by
        by_cases h : 1 ∈ f.support
        · simp [h]
        · simp [h, Polynomial.notMem_support_iff.mp h]
      rw [h0eq, h1eq]
    rw [h01]
    conv_lhs => arg 2; rw [hsum]
    rw [← Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := hq n
    linear_combination -this
  have hright : ∀ v : Fin 2 → k, qφ (ψ v) = v := by
    intro v
    change φ (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X) = v
    ext i; fin_cases i <;> simp [φ]
  refine ⟨LinearEquiv.ofLinearMap qφ ψ (LinearMap.ext hright) (LinearMap.ext hleft), fun _ => rfl⟩

private lemma coinv2_algEquiv (k : Type) [CommRing k] :
    ∃ e : Coinv 2 k ≃ₐ[k] (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}),
      e (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 2}) Polynomial.X ∧
      e (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 1)) =
        -Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 2}) Polynomial.X := by
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
  let f₀ : MvPolynomial (Fin 2) k →ₐ[k] (Polynomial k ⧸ I) :=
    MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then Ideal.Quotient.mk I Polynomial.X
      else -Ideal.Quotient.mk I Polynomial.X
  have hkerI : coinvIdeal 2 k ≤ RingHom.ker f₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change f₀ (MvPolynomial.esymm (Fin 2) k (i.val + 1)) = 0
    fin_cases i
    · have he1 : MvPolynomial.esymm (Fin 2) k 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
        rw [MvPolynomial.esymm]
        have : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
        simp [this]
      rw [show (⟨0, _⟩ : Fin 2).val + 1 = 1 from rfl, he1, map_add]
      simp [f₀]
    · have he2 : MvPolynomial.esymm (Fin 2) k 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
        rw [MvPolynomial.esymm]
        have : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} := by decide
        simp [this, Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)]
      rw [show (⟨1, _⟩ : Fin 2).val + 1 = 2 from rfl, he2, map_mul]
      simp only [f₀, MvPolynomial.aeval_X, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [show Ideal.Quotient.mk I Polynomial.X * -Ideal.Quotient.mk I Polynomial.X =
          -(Ideal.Quotient.mk I Polynomial.X ^ 2) by ring, neg_eq_zero, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let toDual : Coinv 2 k →ₐ[k] (Polynomial k ⧸ I) :=
    { toRingHom := Ideal.Quotient.lift (coinvIdeal 2 k) f₀.toRingHom (fun _ hp => hkerI hp)
      commutes' := fun c => f₀.commutes c }
  let g₀ : Polynomial k →ₐ[k] Coinv 2 k :=
    Polynomial.aeval (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0))
  have he1_zero : Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0 + MvPolynomial.X 1) = 0 := by
    have he1 : MvPolynomial.esymm (Fin 2) k 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      rw [MvPolynomial.esymm]
      have : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
      simp [this]
    rw [← he1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
  have he2_zero : Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 := by
    have he2 : MvPolynomial.esymm (Fin 2) k 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      rw [MvPolynomial.esymm]
      have : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} := by decide
      simp [this, Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)]
    rw [← he2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  have hx1_eq : Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 1) =
      -Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0) := by
    rw [map_add] at he1_zero
    exact eq_neg_of_add_eq_zero_right he1_zero
  have hx0_sq : (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) ^ 2 = 0 := by
    rw [map_mul, hx1_eq] at he2_zero
    rw [show (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) *
        -(Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) =
        -((Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) ^ 2) by ring, neg_eq_zero] at he2_zero
    exact he2_zero
  have hkerJ : I ≤ RingHom.ker g₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ rfl
    change g₀ (Polynomial.X ^ 2) = 0
    simp [g₀, hx0_sq]
  let fromDual : (Polynomial k ⧸ I) →ₐ[k] Coinv 2 k :=
    { toRingHom := Ideal.Quotient.lift I g₀.toRingHom (fun _ hp => hkerJ hp)
      commutes' := fun c => g₀.commutes c }
  have hcomp1 : ∀ x : Coinv 2 k, fromDual (toDual x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (fromDual.comp (toDual.comp (Ideal.Quotient.mkₐ k (coinvIdeal 2 k)))) p =
      (Ideal.Quotient.mkₐ k (coinvIdeal 2 k)) p
    have : fromDual.comp (toDual.comp (Ideal.Quotient.mkₐ k (coinvIdeal 2 k))) =
        Ideal.Quotient.mkₐ k (coinvIdeal 2 k) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [fromDual, toDual, f₀, g₀]
      · simp [fromDual, toDual, f₀, g₀, hx1_eq]
    exact congrArg (fun h => h p) this
  have hcomp2 : ∀ y : Polynomial k ⧸ I, toDual (fromDual y) = y := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : toDual.comp (fromDual.comp (Ideal.Quotient.mkₐ k I)) =
        Ideal.Quotient.mkₐ k I := by
      apply Polynomial.algHom_ext
      simp [fromDual, toDual, f₀, g₀]
    exact congrArg (fun h => h f) this
  refine ⟨AlgEquiv.ofAlgHom toDual fromDual (AlgHom.ext hcomp2) (AlgHom.ext hcomp1), ?_, ?_⟩
  · simp [toDual, f₀, I]
  · simp [toDual, f₀, I]

private lemma part2 (k : Type) [Field k] [CharZero k] :
    (∃ e : Coinv 2 k ≃ₐ[k] (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}),
      e (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 2}) Polynomial.X ∧
      e (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 1)) =
        -Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 2}) Polynomial.X) ∧
    Module.finrank k (Coinv 2 k) = 2 ∧
    Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0) ≠ 0 ∧
    coinvAct 2 k (Equiv.swap 0 1)
        (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) =
      -Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0) := by
  obtain ⟨e, he0, he1⟩ := coinv2_algEquiv k
  obtain ⟨ed, hed⟩ := dual_linearEquiv k
  have hdim : Module.finrank k (Coinv 2 k) = 2 := by
    rw [e.toLinearEquiv.finrank_eq, ed.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hne : Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0) ≠ 0 := by
    intro h0
    have := congrArg (fun x => ed (e x) 1) h0
    rw [he0, hed, map_zero, map_zero] at this
    simp at this
  have hact : coinvAct 2 k (Equiv.swap 0 1)
      (Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0)) =
      -Ideal.Quotient.mk (coinvIdeal 2 k) (MvPolynomial.X 0) := by
    rw [coinvAct_mk, MvPolynomial.rename_X, Equiv.swap_apply_left]
    apply e.injective
    rw [he1, map_neg, he0]
  exact ⟨⟨e, he0, he1⟩, hdim, hne, hact⟩

private lemma part2_char2 :
    (∀ σ : Equiv.Perm (Fin 2),
      coinvAct 2 (ZMod 2) σ (Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0)) ∧
    ¬ ∃ c : ZMod 2,
        Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0) =
          algebraMap (ZMod 2) (Coinv 2 (ZMod 2)) c := by
  obtain ⟨e, he0, he1⟩ := coinv2_algEquiv (ZMod 2)
  obtain ⟨ed, hed⟩ := dual_linearEquiv (ZMod 2)
  have hfix : ∀ σ : Equiv.Perm (Fin 2),
      coinvAct 2 (ZMod 2) σ (Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0) := by
    intro σ
    rw [coinvAct_mk, MvPolynomial.rename_X]
    apply e.injective
    generalize σ 0 = j
    fin_cases j
    · simp [he0]
    · simp only [Fin.mk_one, he1, he0]
      have h2 : (2 : Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) = 0 := by
        rw [← map_ofNat (Ideal.Quotient.mk _)]
        have : (2 : Polynomial (ZMod 2)) = 0 := by
          change (Polynomial.C (2 : ZMod 2)) = 0
          have : (2 : ZMod 2) = 0 := by decide
          simp [this]
        rw [this, map_zero]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, neg_neg, ← two_mul, h2, zero_mul]) |> Eq.symm
  have hnot : ¬ ∃ c : ZMod 2,
      Ideal.Quotient.mk (coinvIdeal 2 (ZMod 2)) (MvPolynomial.X 0) =
        algebraMap (ZMod 2) (Coinv 2 (ZMod 2)) c := by
    rintro ⟨c, hc⟩
    have := congrArg (fun x => ed (e x) 1) hc
    rw [he0, AlgEquiv.commutes, show algebraMap (ZMod 2) _ c =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) (Polynomial.C c) from rfl,
      hed, hed] at this
    simp at this
  exact ⟨hfix, hnot⟩

/-! ### Part 3: Regular semisimple `gl_n` Grothendieck-Springer fibers -/

private lemma finrank_coord_subspace (n : ℕ) (k : Type) [Field k] (S : Finset (Fin n)) :
    Module.finrank k
      ({ carrier := {v : Fin n → k | ∀ j : Fin n, j ∉ S → v j = 0}
         add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
         zero_mem' := fun _ _ => rfl
         smul_mem' := fun c _ ha j hj => by simp [ha j hj] } : Submodule k (Fin n → k)) =
      S.card := by
  let W : Submodule k (Fin n → k) :=
    { carrier := {v : Fin n → k | ∀ j : Fin n, j ∉ S → v j = 0}
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha j hj => by simp [ha j hj] }
  let e : W ≃ₗ[k] (S → k) :=
    { toFun := fun v j => v.val j.val
      invFun := fun w => ⟨fun j => if h : j ∈ S then w ⟨j, h⟩ else 0, fun j hj => dif_neg hj⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (funext fun j => by
        by_cases h : j ∈ S
        · simp [h]
        · simp [h, v.property j h])
      right_inv := fun w => funext fun j => by simp [j.property] }
  change Module.finrank k W = S.card
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma single_mem_of_diag_stable {n : ℕ} {k : Type} [Field k]
    {d : Fin n → k} (hd : Function.Injective d)
    {W : Submodule k (Fin n → k)}
    (hW : ∀ v ∈ W, (Matrix.diagonal d).mulVec v ∈ W)
    {v : Fin n → k} (hv : v ∈ W) {a : Fin n} (ha : v a ≠ 0) :
    Pi.single a (1 : k) ∈ W := by
  classical
  have haux : ∀ (m : ℕ) (w : Fin n → k), w ∈ W →
      (Finset.univ.filter fun j : Fin n => w j ≠ 0).card ≤ m →
      w a ≠ 0 → Pi.single a (1 : k) ∈ W := by
    intro m
    induction m with
    | zero =>
      intro w _ hcard hwa
      have : a ∈ Finset.univ.filter fun j : Fin n => w j ≠ 0 := by simp [hwa]
      have := Finset.card_pos.mpr ⟨a, this⟩
      omega
    | succ m ih =>
      intro w hw hcard hwa
      by_cases hex : ∃ b : Fin n, b ≠ a ∧ w b ≠ 0
      · obtain ⟨b, hba, hwb⟩ := hex
        let w' : Fin n → k := (Matrix.diagonal d).mulVec w - d b • w
        have hw' : w' ∈ W := W.sub_mem (hW w hw) (W.smul_mem _ hw)
        have hw'_apply : ∀ j : Fin n, w' j = (d j - d b) * w j := by
          intro j; simp [w', Matrix.mulVec_diagonal]; ring
        have hw'a : w' a ≠ 0 := by
          rw [hw'_apply]
          exact mul_ne_zero (sub_ne_zero.mpr (fun h => hba (hd h).symm)) hwa
        have hsub : (Finset.univ.filter fun j : Fin n => w' j ≠ 0) ⊂
            (Finset.univ.filter fun j : Fin n => w j ≠ 0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw'_apply] at hj ⊢
            exact right_ne_zero_of_mul hj
          · intro heq
            have hb_mem : b ∈ Finset.univ.filter fun j : Fin n => w j ≠ 0 := by simp [hwb]
            rw [← heq] at hb_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw'_apply, sub_self, zero_mul,
              ne_eq, not_true_eq_false] at hb_mem
        have hlt := Finset.card_lt_card hsub
        exact ih w' hw' (by omega) hw'a
      · push Not at hex
        have hweq : w = w a • Pi.single a (1 : k) := by
          ext j
          by_cases hja : j = a
          · subst hja; simp
          · simp [hja, hex j hja]
        have hmem : (w a)⁻¹ • w ∈ W := W.smul_mem (w a)⁻¹ hw
        have hsing : Pi.single a (1 : k) = (w a)⁻¹ • w := by
          rw [show (w a)⁻¹ • w = (w a)⁻¹ • (w a • Pi.single a (1 : k)) from congrArg ((w a)⁻¹ • ·) hweq,
            smul_smul, inv_mul_cancel₀ hwa, one_smul]
        exact hsing ▸ hmem
  exact haux _ v hv (le_refl _) ha

private lemma part3 (n : ℕ) (k : Type) [Field k] (d : Fin n → k) (hd : Function.Injective d) :
    ∃ e : Equiv.Perm (Fin n) ≃ gsFiber n k (Matrix.diagonal d),
      (∀ σ : Equiv.Perm (Fin n), (e σ).val = permFlag n k σ) ∧
      (∀ f : gsFiber n k (Matrix.diagonal d) → k,
        (∀ (τ σ : Equiv.Perm (Fin n)), f (e (τ * σ)) = f (e σ)) ↔
        ∃ c : k, ∀ F : gsFiber n k (Matrix.diagonal d), f F = c) := by
  let toFib : Equiv.Perm (Fin n) → gsFiber n k (Matrix.diagonal d) := fun σ =>
    ⟨permFlag n k σ, fun i v hv j hj => by
      change ((Matrix.diagonal d).mulVec v) j = 0
      simp [Matrix.mulVec_diagonal, hv j hj]⟩
  have hbij : Function.Bijective toFib := by
    constructor
    · intro σ₁ σ₂ heq
      ext i
      by_contra hne
      have hflag : ∀ j : Fin (n + 1), (permFlag n k σ₁).subspace j = (permFlag n k σ₂).subspace j :=
        fun j => congrArg (fun F => F.val.subspace j) heq
      have h1 : Pi.single (σ₁ i) (1 : k) ∈ (permFlag n k σ₁).subspace ⟨i.val + 1, by omega⟩ := by
        intro j hj
        have hji : j ≠ σ₁ i := by
          intro h; subst h; simp at hj
        simp [hji]
      rw [hflag] at h1
      have hle : (σ₂.symm (σ₁ i)).val ≤ i.val := by
        by_contra hgt
        have := h1 (σ₁ i) (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≤ (σ₂.symm (σ₁ i)).val by dsimp; omega)
        simp at this
      have h2 : Pi.single (σ₂ i) (1 : k) ∈ (permFlag n k σ₂).subspace ⟨i.val + 1, by omega⟩ := by
        intro j hj
        have hji : j ≠ σ₂ i := by
          intro h; subst h; simp at hj
        simp [hji]
      rw [← hflag] at h2
      have hle' : (σ₁.symm (σ₂ i)).val ≤ i.val := by
        by_contra hgt
        have := h2 (σ₂ i) (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≤ (σ₁.symm (σ₂ i)).val by dsimp; omega)
        simp at this
      have hall : ∀ (m : ℕ) (hm : m < n), σ₁ ⟨m, hm⟩ = σ₂ ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          have hs : Pi.single (σ₁ ⟨m, hm⟩) (1 : k) ∈
              (permFlag n k σ₂).subspace ⟨m + 1, by omega⟩ := by
            rw [← hflag]
            intro j hj
            have hji : j ≠ σ₁ ⟨m, hm⟩ := by
              intro h; subst h; simp at hj
            simp [hji]
          have hle_m : (σ₂.symm (σ₁ ⟨m, hm⟩)).val ≤ m := by
            by_contra hgt
            have := hs (σ₁ ⟨m, hm⟩) (show (⟨m + 1, by omega⟩ : Fin (n + 1)).val ≤ (σ₂.symm (σ₁ ⟨m, hm⟩)).val by dsimp; omega)
            simp at this
          by_cases heqm : (σ₂.symm (σ₁ ⟨m, hm⟩)).val = m
          · have : σ₂.symm (σ₁ ⟨m, hm⟩) = ⟨m, hm⟩ := Fin.ext heqm
            simpa using congrArg σ₂ this
          · have hlt : (σ₂.symm (σ₁ ⟨m, hm⟩)).val < m := by omega
            let t := σ₂.symm (σ₁ ⟨m, hm⟩)
            have ht : σ₁ t = σ₂ t := ih t.val hlt t.isLt
            have hst : σ₁ t = σ₁ ⟨m, hm⟩ := by simpa [t] using ht
            have : t = ⟨m, hm⟩ := σ₁.injective hst
            exact (heqm (congrArg Fin.val this)).elim
      exact hne (congrArg Fin.val (hall i.val i.isLt))
    · intro F
      classical
      let S : Fin (n + 1) → Finset (Fin n) := fun i =>
        Finset.univ.filter fun a : Fin n => Pi.single a (1 : k) ∈ F.val.subspace i
      have hW_eq : ∀ i : Fin (n + 1), F.val.subspace i =
          { carrier := {v : Fin n → k | ∀ j : Fin n, j ∉ S i → v j = 0}
            add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun c _ ha j hj => by simp [ha j hj] } := by
        intro i
        apply Submodule.ext
        intro v
        constructor
        · intro hv j hj
          by_contra hvj
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, single_mem_of_diag_stable hd (F.property i) hv hvj⟩)
        · intro hv
          have hvsum : v = ∑ a ∈ S i, v a • Pi.single a (1 : k) := by
            ext j
            rw [Finset.sum_apply]
            by_cases hj : j ∈ S i
            · rw [Finset.sum_eq_single j]
              · simp
              · intro a _ haj; simp [haj.symm]
              · intro h; exact (h hj).elim
            · rw [hv j hj]
              symm
              exact Finset.sum_eq_zero fun a ha => by
                have haj : j ≠ a := fun h => hj (h ▸ ha)
                simp [haj]
          rw [hvsum]
          exact Submodule.sum_mem _ fun a ha =>
            Submodule.smul_mem _ _ (Finset.mem_filter.mp ha).2
      have hcard : ∀ i : Fin (n + 1), (S i).card = i.val := by
        intro i
        have := F.val.rank_eq i
        rw [hW_eq i, finrank_coord_subspace] at this
        exact this
      have hmono : ∀ i j : Fin (n + 1), i ≤ j → S i ⊆ S j := by
        intro i j hij a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact F.val.mono i j hij ha
      have hdiff_ex : ∀ i : Fin n, ∃ a : Fin n, a ∈ S ⟨i.val + 1, by omega⟩ \ S ⟨i.val, by omega⟩ := by
        intro i
        have hss : S ⟨i.val, by omega⟩ ⊂ S ⟨i.val + 1, by omega⟩ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hmono _ _ (Fin.le_def.mpr (by dsimp only; omega)), ?_⟩
          intro heq
          have := congrArg Finset.card heq
          rw [hcard, hcard] at this
          dsimp only at this
          omega
        obtain ⟨x, hx1, hx2⟩ := Finset.exists_of_ssubset hss
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩⟩
      choose f hf using hdiff_ex
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        wlog hlt : i.val < j.val generalizing i j
        · exact this hij.symm (Ne.symm hne) (by omega)
        have h1 : f i ∈ S ⟨i.val + 1, by omega⟩ := (Finset.mem_sdiff.mp (hf i)).1
        have h2 : f j ∉ S ⟨j.val, by omega⟩ := (Finset.mem_sdiff.mp (hf j)).2
        rw [hij] at h1
        exact h2 (hmono _ _ (Fin.le_def.mpr (by dsimp only; omega)) h1)
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hS_eq : ∀ i : Fin (n + 1),
          S i = (Finset.univ.filter fun t : Fin n => t.val < i.val).image f := by
        intro i
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
          have htlt : t.val < i.val := (Finset.mem_filter.mp ht).2
          exact hmono ⟨t.val + 1, by omega⟩ i (Fin.le_def.mpr (show t.val + 1 ≤ i.val by omega))
            (Finset.mem_sdiff.mp (hf t)).1
        · rw [Finset.card_image_of_injective _ hf_inj, hcard]
          have : (Finset.univ.filter fun t : Fin n => t.val < i.val).card = i.val := by
            let emb : Fin i.val → Fin n := fun s => ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
            have heq : (Finset.univ.filter fun t : Fin n => t.val < i.val) = Finset.univ.image emb := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro ht; exact ⟨⟨t.val, ht⟩, rfl⟩
              · rintro ⟨s, rfl⟩; exact s.isLt
            rw [heq, Finset.card_image_of_injective Finset.univ (f := emb)
                (fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)),
              Finset.card_univ, Fintype.card_fin]
          rw [this]
      refine ⟨σ, Subtype.ext ?_⟩
      cases F with | mk F hF =>
      dsimp only [toFib]
      have hsub : ∀ i : Fin (n + 1), (permFlag n k σ).subspace i = F.subspace i := by
        intro i
        rw [hW_eq i]
        apply Submodule.ext
        intro v
        change (∀ j, i.val ≤ (σ.symm j).val → v j = 0) ↔ (∀ j, j ∉ S i → v j = 0)
        refine forall_congr' fun j => imp_congr_left ?_
        rw [hS_eq i]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        constructor
        · intro h t ht hft
          have : σ.symm j = t := by
            apply σ.injective; simpa [σ] using hft.symm
          omega
        · intro h
          by_contra hlt
          exact h (σ.symm j) (by omega) (by exact congrArg (fun x => x) (σ.apply_symm_apply j))
      cases F with | mk sub mono rank =>
      have : (permFlag n k σ).subspace = sub := funext hsub
      cases hpf : permFlag n k σ with | mk sub' mono' rank' =>
      simp only [hpf] at this
      subst this; rfl
  let e := Equiv.ofBijective toFib hbij
  refine ⟨e, fun _ => rfl, fun f => ?_⟩
  constructor
  · intro hinv
    refine ⟨f (e 1), fun F => ?_⟩
    obtain ⟨σ, rfl⟩ := e.surjective F
    simpa using hinv σ 1
  · rintro ⟨c, hc⟩ τ σ
    rw [hc, hc]

/-! ### Part 4: Regular nilpotent `gl_n` Grothendieck-Springer fiber -/

private lemma jordan_pow_mulVec (n : ℕ) (k : Type) [Field k] (t : ℕ) (v : Fin n → k) (j : Fin n) :
    ((jordanBlock n k ^ t).mulVec v) j =
      if h : j.val + t < n then v ⟨j.val + t, h⟩ else 0 := by
  induction t generalizing j with
  | zero => simp [Matrix.one_mulVec]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ m : Fin n, jordanBlock n k j m * ((jordanBlock n k ^ t).mulVec v) m = _
    by_cases h1 : j.val + 1 < n
    · rw [Finset.sum_eq_single ⟨j.val + 1, h1⟩]
      · simp only [jordanBlock, ↓reduceIte, one_mul, ih]
        by_cases h2 : j.val + (t + 1) < n
        · have h2' : j.val + 1 + t < n := by omega
          simp only [h2, h2', ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have h2' : ¬ j.val + 1 + t < n := by omega
          simp [h2, h2']
      · intro m _ hm
        simp only [jordanBlock]
        have : j.val + 1 ≠ m.val := fun h => hm (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · have h2 : ¬ j.val + (t + 1) < n := by omega
        simp [h2]
      · intro m _
        simp only [jordanBlock]
        have : j.val + 1 ≠ m.val := by omega
        simp [this]

private lemma part4 (n : ℕ) (k : Type) [Field k] :
    (∀ F : gsFiber n k (jordanBlock n k), F.val = stdFlag n k) ∧
    Nonempty (gsFiber n k (jordanBlock n k) ≃ Unit) := by
  have hstd_mem : ∀ i : Fin (n + 1), ∀ v ∈ (stdFlag n k).subspace i,
      (jordanBlock n k).mulVec v ∈ (stdFlag n k).subspace i := by
    intro i v hv j hj
    have hpow := jordan_pow_mulVec n k 1 v j
    rw [pow_one] at hpow
    rw [hpow]
    split_ifs with h
    · exact hv ⟨j.val + 1, h⟩ (by change i.val ≤ j.val + 1; change i.val ≤ j.val at hj; omega)
    · rfl
  have huniq : ∀ F : gsFiber n k (jordanBlock n k), F.val = stdFlag n k := by
    intro F
    classical
    have hpow_mem : ∀ (i : Fin (n + 1)) (t : ℕ) (v : Fin n → k),
        v ∈ F.val.subspace i → ((jordanBlock n k ^ t).mulVec v) ∈ F.val.subspace i := by
      intro i t v hv
      induction t with
      | zero => simpa [Matrix.one_mulVec] using hv
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact F.property i _ ih
    have hdown : ∀ (i : Fin (n + 1)) (v : Fin n → k), v ∈ F.val.subspace i →
        ∀ (m : Fin n), v m ≠ 0 → ∀ (a : Fin n), a.val ≤ m.val →
          Pi.single a (1 : k) ∈ F.val.subspace i := by
      intro i v hv m hvm
      let S := Finset.univ.filter fun j : Fin n => v j ≠ 0
      have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩⟩
      let m₀ := S.max' hSne
      have hm₀_ne : v m₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hm₀_ge : m.val ≤ m₀.val := Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩)
      have hm₀_max : ∀ j : Fin n, m₀.val < j.val → v j = 0 := by
        intro j hj
        by_contra hvj
        have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
        omega
      have hall : ∀ (r : ℕ) (hr : r ≤ m₀.val),
          Pi.single ⟨r, lt_of_le_of_lt hr m₀.isLt⟩ (1 : k) ∈ F.val.subspace i := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ih =>
          intro hr
          let w : Fin n → k := (jordanBlock n k ^ (m₀.val - r)).mulVec v
          have hw : w ∈ F.val.subspace i := hpow_mem i (m₀.val - r) v hv
          let pref : Fin n → k :=
            ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < r), w b • Pi.single b (1 : k)
          have hpref : pref ∈ F.val.subspace i :=
            Submodule.sum_mem _ fun b hb =>
              Submodule.smul_mem _ _ (ih b.val (Finset.mem_filter.mp hb).2 (by have := (Finset.mem_filter.mp hb).2; omega))
          have hdiff : w - pref = v m₀ • Pi.single ⟨r, lt_of_le_of_lt hr m₀.isLt⟩ (1 : k) := by
            ext j
            simp only [Pi.sub_apply, pref, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hlt : j.val < r
            · rw [Finset.sum_eq_single j]
              · simp only [Pi.single_eq_same, mul_one, sub_self]
                rw [Pi.single_eq_of_ne (show j ≠ ⟨r, lt_of_le_of_lt hr m₀.isLt⟩ from
                  fun h => by have := congrArg Fin.val h; dsimp only at this; omega), mul_zero]
              · intro b _ hbj; simp [hbj.symm]
              · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
            · have hsum0 : (∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < r),
                  w b * (Pi.single b (1 : k) : Fin n → k) j) = 0 :=
                Finset.sum_eq_zero fun b hb => by
                  have hbj : j ≠ b := fun h => hlt (h ▸ (Finset.mem_filter.mp hb).2)
                  rw [Pi.single_eq_of_ne hbj, mul_zero]
              rw [hsum0, sub_zero]
              by_cases heq : j.val = r
              · have hjr : j = ⟨r, lt_of_le_of_lt hr m₀.isLt⟩ := Fin.ext heq
                rw [hjr]
                simp only [w, jordan_pow_mulVec, Pi.single_eq_same, mul_one]
                have hadd : r + (m₀.val - r) = m₀.val := by omega
                have hlt_n : r + (m₀.val - r) < n := by omega
                simp only [hlt_n, ↓reduceDIte]
                congr 1; exact Fin.ext hadd
              · have hjne : j ≠ ⟨r, lt_of_le_of_lt hr m₀.isLt⟩ := fun h => heq (congrArg Fin.val h)
                simp only [w, jordan_pow_mulVec, Pi.single_eq_of_ne hjne, mul_zero]
                split_ifs with hlt_n
                · exact hm₀_max ⟨j.val + (m₀.val - r), hlt_n⟩ (by dsimp only; omega)
                · rfl
          have hmem := F.val.subspace i |>.smul_mem (v m₀)⁻¹ (F.val.subspace i |>.sub_mem hw hpref)
          rw [hdiff, smul_smul, inv_mul_cancel₀ hm₀_ne, one_smul] at hmem
          exact hmem
      intro a ha
      exact hall a.val (ha.trans hm₀_ge)
    have hle : ∀ i : Fin (n + 1), F.val.subspace i ≤ (stdFlag n k).subspace i := by
      intro i v hv j hj
      by_contra hvj
      have hcard : i.val + 1 ≤ Module.finrank k (F.val.subspace i) := by
        let T : Finset (Fin n) := Finset.univ.filter fun a : Fin n => a.val ≤ i.val
        have hTsub : T.card = i.val + 1 := by
          have hi_lt : i.val < n := lt_of_le_of_lt (show i.val ≤ j.val from hj) j.isLt
          let emb : Fin (i.val + 1) → Fin n := fun s => ⟨s.val, by omega⟩
          have heq : T = Finset.univ.image emb := by
            ext a
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ha; exact ⟨⟨a.val, by omega⟩, rfl⟩
            · rintro ⟨s, rfl⟩; show s.val ≤ i.val; omega
          rw [heq, Finset.card_image_of_injective Finset.univ (f := emb)
              (fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)),
            Finset.card_univ, Fintype.card_fin]
        let U : Submodule k (Fin n → k) :=
          { carrier := {w : Fin n → k | ∀ a : Fin n, a ∉ T → w a = 0}
            add_mem' := fun ha hb a hat => by simp [ha a hat, hb a hat]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun c _ ha a hat => by simp [ha a hat] }
        have hUle : U ≤ F.val.subspace i := by
          intro w hw
          have hwsum : w = ∑ a ∈ T, w a • Pi.single a (1 : k) := by
            ext b
            rw [Finset.sum_apply]
            by_cases hb : b ∈ T
            · rw [Finset.sum_eq_single b]
              · simp
              · intro a _ hab; simp [hab.symm]
              · intro h; exact (h hb).elim
            · rw [hw b hb]
              symm
              exact Finset.sum_eq_zero fun a ha => by
                have hab : b ≠ a := fun h => hb (h ▸ ha)
                simp [hab]
          rw [hwsum]
          exact Submodule.sum_mem _ fun a ha =>
            Submodule.smul_mem _ _ (hdown i v hv j hvj a ((Finset.mem_filter.mp ha).2.trans (show i.val ≤ j.val from hj)))
        have hUrank : Module.finrank k U = T.card := finrank_coord_subspace n k T
        rw [← hTsub, ← hUrank]
        exact Submodule.finrank_mono hUle
      rw [F.val.rank_eq i] at hcard
      omega
    have heq_sub : ∀ i : Fin (n + 1), F.val.subspace i = (stdFlag n k).subspace i := fun i =>
      Submodule.eq_of_le_of_finrank_eq (hle i) (by rw [F.val.rank_eq i, (stdFlag n k).rank_eq i])
    cases F with | mk F hF =>
    cases F with | mk sub mono rank =>
    dsimp only at heq_sub
    have : sub = (stdFlag n k).subspace := funext heq_sub
    cases hst : stdFlag n k with | mk sub' mono' rank' =>
    simp only [hst] at this
    subst this; rfl
  refine ⟨huniq, ⟨{
    toFun := fun _ => ()
    invFun := fun _ => ⟨stdFlag n k, hstd_mem⟩
    left_inv := fun F => Subtype.ext (huniq F).symm
    right_inv := fun _ => rfl }⟩⟩

/-! ### Part 5: General transitive `W`-set `H^0` principle -/

private lemma part5 (W X k : Type) [Group W] [MulAction W X] [Nonempty X] [Field k]
    (htr : MulAction.IsPretransitive W X) (f : X → k) :
    (∀ (w : W) (x : X), f (w • x) = f x) ↔ ∃ c : k, ∀ x : X, f x = c := by
  constructor
  · intro hinv
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨f x₀, fun x => ?_⟩
    obtain ⟨w, rfl⟩ := htr.exists_smul_eq x₀ x
    exact hinv w x₀
  · rintro ⟨c, hc⟩ w x
    rw [hc, hc]

end OMAMo254979Proof

theorem OMA.solution : type_of% @OMA.S_mo_254979.main :=
  ⟨OMAMo254979Proof.part1,
   OMAMo254979Proof.part2,
   OMAMo254979Proof.part2_char2,
   OMAMo254979Proof.part3,
   OMAMo254979Proof.part4,
   OMAMo254979Proof.part5⟩
