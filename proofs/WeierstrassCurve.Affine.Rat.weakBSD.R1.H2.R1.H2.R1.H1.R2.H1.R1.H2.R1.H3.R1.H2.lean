import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Dedekind Different Local Exponent Bound via Idempotent Trace mod `q^k`

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H2`:
for every number field `K`, rational prime `q`, and prime ideal `P` of `𝓞 K` lying over `(q)`,
`multiplicity P (differentIdeal ℤ (𝓞 K)) ≤ (1 + Module.finrank ℚ K) * (Ideal.span {(q : ℤ)}).ramificationIdx' P`.

Architecture:
1. `IdempotentTrace`: local-ring freeness of direct summands over `ZMod (q^k)`, idempotent
   trace identity `trace(φ) = r mod q^k` from `Nat.card (range φ) = (q^k)^r`, and reduction
   of `Algebra.trace ℤ (𝓞 K) a` modulo `q^k`.
2. `DifferentBound`: CRT idempotent `a : 𝓞 K` supported on `P^(k*e)` mod `q^k`, cardinality
   computation `Nat.card (range (mul a)) = (q^k)^(e*f)` with `1 ≤ e*f < q^k`, non-integrality
   of `trace (a / q^k)`, and `differentialIdeal_le_iff`.
-/

/-
# Idempotent Trace Modulo Prime Powers and Base-Change Trace Compatibility

Provides the algebraic core for Dedekind's local different exponent bound:
1. `isLocalRing_zmod_prime_pow`: `ZMod (q ^ k)` is a local ring for every prime `q` and `k ≥ 1`.
2. `trace_idempotent_zmod_pow`: every idempotent `ZMod (q ^ k)`-linear endomorphism `φ` of a
   finite free `ZMod (q ^ k)`-module has trace `(r : ZMod (q ^ k))` where
   `Nat.card (LinearMap.range φ) = (q ^ k) ^ r`.
3. `intCast_trace_eq_zmod_trace`: for any finite free `ℤ`-algebra `B` and `m ≥ 1`, the reduction
   of `Algebra.trace ℤ B a` modulo `m` equals the `ZMod m`-linear trace of multiplication by `a`
   on `B ⧸ Ideal.span {(m : B)}`.
-/

namespace IdempotentTrace

/- ## Section 1: `ZMod (q ^ k)` is a Local Ring -/

/-- For any prime `q` and `k ≥ 1`, `ZMod (q ^ k)` is a local ring. -/
theorem isLocalRing_zmod_prime_pow (q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k) :
    IsLocalRing (ZMod (q ^ k)) := by
  have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega)
  have : NeZero (q ^ k) := ⟨by omega⟩
  have : Nontrivial (ZMod (q ^ k)) := ZMod.nontrivial_iff.mpr (by omega)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro a
  by_contra hneither
  push Not at hneither
  obtain ⟨ha, hb⟩ := hneither
  have hdvd : ∀ x : ZMod (q ^ k), ¬ IsUnit x → q ∣ x.val := by
    intro x hx
    have hncop : ¬ Nat.Coprime x.val (q ^ k) := by
      intro hcop
      exact hx ((ZMod.isUnit_iff_coprime x.val (q ^ k)).mpr hcop |> fun h => by simpa using h)
    have hncop_q : ¬ Nat.Coprime x.val q := fun h => hncop (h.pow_right k)
    exact (hq.coprime_iff_not_dvd.not_left.mp fun h => hncop_q h.symm)
  have hqa : q ∣ a.val := hdvd a ha
  have hqb : q ∣ (1 - a).val := hdvd (1 - a) hb
  have hqab : q ∣ (a + (1 - a)).val := by
    rw [ZMod.val_add]
    have hq_dvd_qk : q ∣ q ^ k := dvd_pow_self q (by omega)
    exact (Nat.dvd_mod_iff hq_dvd_qk).mpr (dvd_add hqa hqb)
  have : Fact (1 < q ^ k) := ⟨hqk_gt1⟩
  rw [add_sub_cancel, ZMod.val_one] at hqab
  exact hq.not_dvd_one hqab

/- ## Section 2: Trace of an Idempotent Endomorphism over `ZMod (q ^ k)` -/

/-- For any prime `q`, `k ≥ 1`, finite free `ZMod (q ^ k)`-module `V`, and idempotent
`φ : V →ₗ[ZMod (q ^ k)] V`, if `Nat.card (LinearMap.range φ) = (q ^ k) ^ r`, then
`LinearMap.trace (ZMod (q ^ k)) V φ = (r : ZMod (q ^ k))`. -/
theorem trace_idempotent_zmod_pow {q k r : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    {V : Type*} [AddCommGroup V] [Module (ZMod (q ^ k)) V]
    [Module.Finite (ZMod (q ^ k)) V] [Module.Free (ZMod (q ^ k)) V]
    (φ : V →ₗ[ZMod (q ^ k)] V) (hidem : φ.comp φ = φ)
    (hcard : Nat.card (LinearMap.range φ) = (q ^ k) ^ r) :
    LinearMap.trace (ZMod (q ^ k)) V φ = (r : ZMod (q ^ k)) := by
  classical
  let R := ZMod (q ^ k)
  have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt (by omega)
  have : NeZero (q ^ k) := ⟨by omega⟩
  have : IsLocalRing R := isLocalRing_zmod_prime_pow q k hq hk
  have hidem_apply : ∀ v : V, φ (φ v) = φ v := fun v => congrArg (fun f => f v) hidem
  let toRange : V →ₗ[R] LinearMap.range φ :=
    { toFun := fun v => ⟨φ v, v, rfl⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun c v => by ext; simp }
  let toKer : V →ₗ[R] LinearMap.ker φ :=
    { toFun := fun v => ⟨v - φ v, by simp [LinearMap.mem_ker, hidem_apply]⟩
      map_add' := fun u v => by ext; simp [sub_add_sub_comm]
      map_smul' := fun c v => by ext; simp [smul_sub] }
  let e : V ≃ₗ[R] LinearMap.range φ × LinearMap.ker φ :=
    LinearEquiv.ofLinearMap (toRange.prod toKer)
      ((LinearMap.range φ).subtype.coprod (LinearMap.ker φ).subtype)
      (LinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        obtain ⟨v, rfl⟩ := hx
        have hy0 : φ y = 0 := LinearMap.mem_ker.mp hy
        ext <;> simp [toRange, toKer, hidem_apply, hy0])
      (LinearMap.ext fun v => by
        simp [toRange, toKer])
  have hfin_range : Module.Finite R (LinearMap.range φ) :=
    Module.Finite.of_surjective toRange (fun ⟨x, v, hv⟩ => ⟨v, by ext; exact hv⟩)
  have hfin_ker : Module.Finite R (LinearMap.ker φ) :=
    Module.Finite.of_surjective toKer (fun ⟨y, hy⟩ => ⟨y, by ext; simp [toKer, LinearMap.mem_ker.mp hy]⟩)
  have hproj_range : Module.Projective R (LinearMap.range φ) :=
    Module.Projective.of_split (LinearMap.range φ).subtype toRange
      (LinearMap.ext fun ⟨x, v, hv⟩ => by ext; subst hv; simp [toRange, hidem_apply])
  have hproj_ker : Module.Projective R (LinearMap.ker φ) :=
    Module.Projective.of_split (LinearMap.ker φ).subtype toKer
      (LinearMap.ext fun ⟨y, hy⟩ => by ext; simp [toKer, LinearMap.mem_ker.mp hy])
  have hflat_range : Module.Flat R (LinearMap.range φ) := Module.Flat.of_projective
  have hflat_ker : Module.Flat R (LinearMap.ker φ) := Module.Flat.of_projective
  have hfree_range : Module.Free R (LinearMap.range φ) := Module.free_of_flat_of_isLocalRing
  have hfree_ker : Module.Free R (LinearMap.ker φ) := Module.free_of_flat_of_isLocalRing
  let ι₁ := Module.Free.ChooseBasisIndex R (LinearMap.range φ)
  let ι₂ := Module.Free.ChooseBasisIndex R (LinearMap.ker φ)
  let b₁ : Module.Basis ι₁ R (LinearMap.range φ) := Module.Free.chooseBasis R (LinearMap.range φ)
  let b₂ : Module.Basis ι₂ R (LinearMap.ker φ) := Module.Free.chooseBasis R (LinearMap.ker φ)
  have hcard_b₁ : Nat.card (LinearMap.range φ) = (q ^ k) ^ Fintype.card ι₁ := by
    rw [Nat.card_congr b₁.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card (q ^ k)]
  have hcard_eq : Fintype.card ι₁ = r :=
    Nat.pow_right_injective hqk_gt1 (hcard_b₁.symm.trans hcard)
  let ψ : (LinearMap.range φ × LinearMap.ker φ) →ₗ[R] (LinearMap.range φ × LinearMap.ker φ) :=
    LinearMap.prodMap LinearMap.id 0
  have hconj : e.conj φ = ψ := by
    refine LinearMap.ext fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ?_
    obtain ⟨v, rfl⟩ := hx
    have hy0 : φ y = 0 := LinearMap.mem_ker.mp hy
    ext <;> simp [LinearEquiv.conj_apply, e, ψ, toRange, toKer, hidem_apply, hy0]
  have htr : LinearMap.trace R V φ = LinearMap.trace R (LinearMap.range φ × LinearMap.ker φ) ψ := by
    rw [← hconj, LinearMap.trace_conj']
  rw [htr, LinearMap.trace_eq_matrix_trace R (b₁.prod b₂) ψ, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hleft : ∑ i : ι₁, (b₁.prod b₂).repr (ψ ((b₁.prod b₂) (Sum.inl i))) (Sum.inl i) =
      (Fintype.card ι₁ : R) := by
    have hterm : ∀ i : ι₁,
        (b₁.prod b₂).repr (ψ ((b₁.prod b₂) (Sum.inl i))) (Sum.inl i) = 1 := by
      intro i
      simp [ψ, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    simp_rw [hterm]
    simp
  have hright : ∑ j : ι₂, (b₁.prod b₂).repr (ψ ((b₁.prod b₂) (Sum.inr j))) (Sum.inr j) = 0 := by
    have hterm : ∀ j : ι₂,
        (b₁.prod b₂).repr (ψ ((b₁.prod b₂) (Sum.inr j))) (Sum.inr j) = 0 := by
      intro j
      simp [ψ, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    simp_rw [hterm]
    simp
  rw [hleft, hright, add_zero, hcard_eq]

/- ## Section 3: Reduction of `Algebra.trace ℤ B a` Modulo `m` -/

/-- Helper ring homomorphism `ZMod m →+* B ⧸ Ideal.span {(m : B)}`. -/
noncomputable def zmodToQuotRingHom (B : Type*) [CommRing B] (m : ℕ) [NeZero m] :
    ZMod m →+* B ⧸ Ideal.span {(m : B)} :=
  { toFun := fun z => Ideal.Quotient.mk (Ideal.span {(m : B)}) (z.val : B)
    map_one' := by
      have h1 : (((1 : ZMod m).val : ℕ) : B) - 1 ∈ Ideal.span {(m : B)} := by
        by_cases hm : m = 1
        · subst hm; simp
        · have hm0 : m ≠ 0 := NeZero.ne m
          have hgt : 1 < m := by omega
          have : Fact (1 < m) := ⟨hgt⟩
          rw [ZMod.val_one]
          simp
      exact (Ideal.Quotient.eq).mpr h1
    map_mul' := fun x y => by
      rw [← map_mul, Ideal.Quotient.eq]
      have hmod : ((x * y).val : ℤ) ≡ (x.val : ℤ) * (y.val : ℤ) [ZMOD (m : ℤ)] := by
        rw [ZMod.val_mul]
        exact_mod_cast Nat.mod_modEq (x.val * y.val) m
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      have hcast := congrArg (Int.cast : ℤ → B) hk
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hcast
      rw [hcast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    map_zero' := by simp
    map_add' := fun x y => by
      rw [← map_add, Ideal.Quotient.eq]
      have hmod : ((x + y).val : ℤ) ≡ (x.val : ℤ) + (y.val : ℤ) [ZMOD (m : ℤ)] := by
        rw [ZMod.val_add]
        exact_mod_cast Nat.mod_modEq (x.val + y.val) m
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      have hcast := congrArg (Int.cast : ℤ → B) hk
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
      rw [hcast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl) }

/-- For any finite free `ℤ`-algebra `B`, `m > 0`, and `a : B`, equipping `B ⧸ Ideal.span {(m : B)}`
with the canonical `ZMod m`-algebra structure `zmodToQuotRingHom B m` makes it finite and free over
`ZMod m`, and the reduction of `Algebra.trace ℤ B a` modulo `m` equals
`LinearMap.trace (ZMod m) (B ⧸ Ideal.span {(m : B)}) (Algebra.lmul (ZMod m) _ (mk a))`. -/
theorem intCast_trace_eq_zmod_trace {B : Type*} [CommRing B]
    [Module.Finite ℤ B] [Module.Free ℤ B] (m : ℕ) [NeZero m] (a : B) :
    let : Algebra (ZMod m) (B ⧸ Ideal.span {(m : B)}) := (zmodToQuotRingHom B m).toAlgebra
    Module.Finite (ZMod m) (B ⧸ Ideal.span {(m : B)}) ∧
    Module.Free (ZMod m) (B ⧸ Ideal.span {(m : B)}) ∧
    ((Algebra.trace ℤ B a : ℤ) : ZMod m) =
      LinearMap.trace (ZMod m) (B ⧸ Ideal.span {(m : B)})
        (Algebra.lmul (ZMod m) (B ⧸ Ideal.span {(m : B)})
          (Ideal.Quotient.mk (Ideal.span {(m : B)}) a)) := by
  classical
  let : Algebra (ZMod m) (B ⧸ Ideal.span {(m : B)}) := (zmodToQuotRingHom B m).toAlgebra
  let Q := B ⧸ Ideal.span {(m : B)}
  let mk : B →+* Q := Ideal.Quotient.mk (Ideal.span {(m : B)})
  let ι := Module.Free.ChooseBasisIndex ℤ B
  let b : Module.Basis ι ℤ B := Module.Free.chooseBasis ℤ B
  have hmk_int : ∀ z : ℤ, mk (z : B) = ((z : ZMod m) • (1 : Q)) := by
    intro z
    rw [Algebra.smul_def, mul_one]
    change mk (z : B) = mk (((z : ZMod m).val : ℕ) : B)
    rw [Ideal.Quotient.eq]
    have hmod : (((z : ZMod m).val : ℕ) : ℤ) ≡ z [ZMOD (m : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨k, hk⟩ := hmod.dvd
    have hcast := congrArg (Int.cast : ℤ → B) hk
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hcast
    rw [hcast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let fwd_add : B →+ (ι → ZMod m) :=
    { toFun := fun x i => (b.repr x i : ZMod m)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hfwd_ker : ∀ x ∈ Ideal.span {(m : B)}, fwd_add x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    ext i
    simp only [fwd_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    have hmul : (m : B) * y = (m : ℤ) • y := by simp
    rw [hmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul]
  let fwd : Q →ₗ[ZMod m] (ι → ZMod m) :=
    { toFun := QuotientAddGroup.lift (Ideal.span {(m : B)}).toAddSubgroup fwd_add hfwd_ker
      map_add' := map_add _
      map_smul' := fun c q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change QuotientAddGroup.lift _ fwd_add hfwd_ker (zmodToQuotRingHom B m c * mk x) =
          c • QuotientAddGroup.lift _ fwd_add hfwd_ker (mk x)
        have hmul : zmodToQuotRingHom B m c * mk x = mk ((c.val : B) * x) := by
          simp [zmodToQuotRingHom, mk]
        rw [hmul]
        ext i
        change (b.repr ((c.val : B) * x) i : ZMod m) = c * (b.repr x i : ZMod m)
        have hsm : (c.val : B) * x = (c.val : ℤ) • x := by simp
        rw [hsm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val] }
  let bwd : (ι → ZMod m) →ₗ[ZMod m] Q :=
    { toFun := fun f => ∑ i : ι, f i • mk (b i)
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul] }
  let e : Q ≃ₗ[ZMod m] (ι → ZMod m) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun f => funext fun i => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
          map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · change f i * (b.repr (b i) i : ZMod m) = f i
          simp
        · intro j _ hji
          change f j * (b.repr (b j) i : ZMod m) = 0
          simp [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ i) h)
      (LinearMap.ext fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk]
        change ∑ i : ι, (b.repr x i : ZMod m) • mk (b i) = mk x
        have h1 : ∀ i : ι, (b.repr x i : ZMod m) • mk (b i) = mk ((b.repr x i : ℤ) • b i) := by
          intro i
          rw [zsmul_eq_mul, map_mul, hmk_int, smul_mul_assoc, one_mul]
        simp_rw [h1, ← map_sum]
        congr 1
        exact b.sum_repr x)
  let bQ : Module.Basis ι (ZMod m) Q := (Pi.basisFun (ZMod m) ι).map e.symm
  have hfin : Module.Finite (ZMod m) Q := Module.Finite.of_basis bQ
  have hfree : Module.Free (ZMod m) Q := Module.Free.of_basis bQ
  refine ⟨hfin, hfree, ?_⟩
  rw [Algebra.trace_eq_matrix_trace b,
    LinearMap.trace_eq_matrix_trace (ZMod m) bQ (Algebra.lmul (ZMod m) Q (mk a)),
    Matrix.trace, Matrix.trace, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.leftMulMatrix_apply, bQ,
    Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Pi.basisFun_apply, Pi.basisFun_repr]
  have hbQ_i : e.symm (Pi.single i (1 : ZMod m)) = mk (b i) := by
    change ∑ j : ι, (Pi.single (M := fun _ => ZMod m) i (1 : ZMod m) j) • mk (b j) = mk (b i)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hbQ_i]
  change (b.repr (a * b i) i : ZMod m) = e (mk a * mk (b i)) i
  rw [← map_mul]
  rfl

end IdempotentTrace

namespace DifferentBound

open NumberField IsDedekindDomain Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors

/-- **Dedekind Different Local Exponent Bound** from the idempotent trace lemma mod `q^k`:
    for any number field `K`, prime `q`, and prime ideal `P` of `𝓞 K` lying over `(q)`,
    `multiplicity P (differentIdeal ℤ (𝓞 K)) ≤ (1 + [K : ℚ]) * ramificationIdx' (q) P`. -/
theorem multiplicity_differentIdeal_le
    (K : Type) [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (P : Ideal (𝓞 K)) (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(q : ℤ)}) (𝓞 K))
    (htrace : ∀ (k : ℕ) (_ : 1 ≤ k) (a : 𝓞 K) (r : ℕ),
      (∀ x : 𝓞 K ⧸ Ideal.span {((q ^ k : ℕ) : 𝓞 K)},
        Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : 𝓞 K)}) a *
          (Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : 𝓞 K)}) a * x) =
        Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : 𝓞 K)}) a * x) →
      Nat.card (Set.range fun x : 𝓞 K ⧸ Ideal.span {((q ^ k : ℕ) : 𝓞 K)} =>
        Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : 𝓞 K)}) a * x) = (q ^ k) ^ r →
      ((Algebra.trace ℤ (𝓞 K) a : ℤ) : ZMod (q ^ k)) = (r : ZMod (q ^ k))) :
    multiplicity P (differentIdeal ℤ (𝓞 K)) ≤
      (1 + Module.finrank ℚ K) * (Ideal.span {(q : ℤ)}).ramificationIdx' P := by
  classical
  set I : Ideal ℤ := Ideal.span {(q : ℤ)}
  set k : ℕ := 1 + Module.finrank ℚ K
  set e : ℕ := I.ramificationIdx' P
  set f : ℕ := I.inertiaDeg' P
  have hk_pos : 1 ≤ k := by omega
  have hI_ne : I ≠ ⊥ := by
    simp [I, hq.ne_zero]
  have hq_int_prime : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_int_prime.irreducible
  have hP_over : P ∈ I.primesOver (𝓞 K) :=
    (IsDedekindDomain.mem_primesOverFinset_iff hI_ne (𝓞 K)).mp hP
  have hP_prime : P.IsPrime := hP_over.1
  have hP_lies : P.LiesOver I := hP_over.2
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hI_ne hP_over
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  -- Map of `I` into `𝓞 K` is `Ideal.span {(q : 𝓞 K)}`, nonzero.
  have hmapI : Ideal.map (algebraMap ℤ (𝓞 K)) I = Ideal.span {(q : 𝓞 K)} := by
    simp [I, Ideal.map_span]
  have hmapI_ne : Ideal.map (algebraMap ℤ (𝓞 K)) I ≠ ⊥ := by
    rw [hmapI]
    simp [hq.ne_zero]
  -- Define `J = Ideal.span {((q ^ k : ℕ) : 𝓞 K)} = (map I) ^ k`.
  set J : Ideal (𝓞 K) := Ideal.span {((q ^ k : ℕ) : 𝓞 K)}
  have hJ_eq_pow : J = (Ideal.map (algebraMap ℤ (𝓞 K)) I) ^ k := by
    rw [hmapI, Ideal.span_singleton_pow]
    simp [J]
  have hJ_ne : J ≠ ⊥ := by
    rw [hJ_eq_pow]
    exact pow_ne_zero k hmapI_ne
  -- Relation between `factors J` and `factors (map I)`.
  have hfac_J : normalizedFactors J = k • normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K)) I) := by
    rw [hJ_eq_pow, normalizedFactors_pow]
  have hP_mem_facI : P ∈ normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K)) I) := by
    rw [Ideal.mem_normalizedFactors_iff hmapI_ne]
    exact ⟨hP_prime, Ideal.le_of_dvd ((Ideal.liesOver_iff_dvd_map hP_prime.ne_top).mp hP_lies)⟩
  have hP_mem_facJ : P ∈ (normalizedFactors J).toFinset := by
    rw [Multiset.mem_toFinset, hfac_J, Multiset.mem_nsmul]
    exact ⟨by omega, hP_mem_facI⟩
  have hcount_I : (normalizedFactors (Ideal.map (algebraMap ℤ (𝓞 K)) I)).count P = e := by
    have h1 := IsDedekindDomain.ramificationIdx'_eq_factors_count hmapI_ne hP_prime hP_ne_bot
    simpa [e, UniqueFactorizationMonoid.factors_eq_normalizedFactors] using h1.symm
  have hcount_J : (normalizedFactors J).count P = k * e := by
    rw [hfac_J, Multiset.count_nsmul, hcount_I]
  -- Positivity & upper bound `1 ≤ e * f ≤ [K : ℚ] < q^k`.
  have he_pos : 1 ≤ e := by
    rw [← hcount_I]
    exact Multiset.count_pos.mpr hP_mem_facI
  have habsNorm_P : Ideal.absNorm P = q ^ f := by
    have h1 : (q : ℤ).natAbs ^ P.inertiaDeg ℤ = Ideal.absNorm P :=
      Ideal.natAbs_pow_inertiaDeg (q : ℤ) P
    have h2 : P.inertiaDeg ℤ = f := (Ideal.inertiaDeg'_eq_inertiaDeg I P).symm
    simpa [h2] using h1.symm
  have hf_pos : 1 ≤ f := by
    have hgt1 : 1 < Ideal.absNorm P := by
      have hne1 : Ideal.absNorm P ≠ 1 := by
        rw [ne_eq, Ideal.absNorm_eq_one_iff]
        exact hP_prime.ne_top
      have hne0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP_ne_bot
      omega
    rw [habsNorm_P] at hgt1
    by_contra hf0
    have : f = 0 := by omega
    rw [this, pow_zero] at hgt1
    omega
  have hef_le : e * f ≤ Module.finrank ℚ K := by
    have hPe_le : Ideal.span {(q : 𝓞 K)} ≤ P ^ e := by
      rw [← hmapI]
      exact Ideal.le_pow_ramificationIdx'
    have hnorm_dvd : Ideal.absNorm (P ^ e) ∣ Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) :=
      Ideal.absNorm_dvd_absNorm_of_le hPe_le
    rw [map_pow, habsNorm_P, ← pow_mul, Ideal.absNorm_span_natCast] at hnorm_dvd
    have hfinrank : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K :=
      NumberField.RingOfIntegers.rank K
    rw [hfinrank] at hnorm_dvd
    have hle : q ^ (f * e) ≤ q ^ Module.finrank ℚ K :=
      Nat.le_of_dvd (pow_pos hq.pos _) hnorm_dvd
    have hle' := (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
    exact mul_comm f e ▸ hle'
  have hef_lt_qk : e * f < q ^ k := by
    have h1 : e * f < k := by omega
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
    omega
  -- CRT isomorphism `eCRT : 𝓞 K ⧸ J ≃+* Π Q : (normalizedFactors J).toFinset, 𝓞 K ⧸ Q ^ count Q`.
  let eCRT := IsDedekindDomain.quotientEquivPiFactors hJ_ne
  let P_idx : (factors J).toFinset := ⟨P, by
    simpa [UniqueFactorizationMonoid.factors_eq_normalizedFactors] using hP_mem_facJ⟩
  let target : ∀ Q : (factors J).toFinset, 𝓞 K ⧸ (Q.1 ^ (factors J).count Q.1) :=
    fun Q => if Q = P_idx then 1 else 0
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eCRT.symm target)
  have ha_CRT : eCRT (Ideal.Quotient.mk J a) = target := by
    rw [ha, RingEquiv.apply_symm_apply]
  -- Idempotence of multiplication by `a` mod `J`.
  have ha_idem : ∀ x : 𝓞 K ⧸ J,
      Ideal.Quotient.mk J a * (Ideal.Quotient.mk J a * x) = Ideal.Quotient.mk J a * x := by
    intro x
    apply eCRT.injective
    simp only [map_mul, ha_CRT]
    ext Q
    simp only [Pi.mul_apply, target]
    split_ifs <;> simp
  -- Cardinality of range of multiplication by `a` on `𝓞 K ⧸ J` equals `(q ^ k) ^ (e * f)`.
  have hrange_card :
      Nat.card (Set.range fun x : 𝓞 K ⧸ J => Ideal.Quotient.mk J a * x) = (q ^ k) ^ (e * f) := by
    have hcount_eq : (factors J).count P_idx.1 = k * e := by
      simpa [P_idx, UniqueFactorizationMonoid.factors_eq_normalizedFactors] using hcount_J
    -- Bijection between `Set.range (mul (mk J a))` and `𝓞 K ⧸ (P_idx.1 ^ (factors J).count P_idx.1)`.
    let toQ : Set.range (fun x : 𝓞 K ⧸ J => Ideal.Quotient.mk J a * x) →
        𝓞 K ⧸ (P_idx.1 ^ (factors J).count P_idx.1) :=
      fun y => eCRT y.1 P_idx
    have hbij : Function.Bijective toQ := by
      constructor
      · intro ⟨y₁, x₁, hx₁⟩ ⟨y₂, x₂, hx₂⟩ heq
        ext
        dsimp only
        apply eCRT.injective
        ext Q
        rw [← hx₁, ← hx₂, map_mul, map_mul, ha_CRT]
        by_cases hQ : Q = P_idx
        · subst hQ
          have h1 : eCRT y₁ P_idx = eCRT y₂ P_idx := heq
          rw [← hx₁, ← hx₂, map_mul, map_mul, ha_CRT] at h1
          exact h1
        · simp [target, hQ]
      · intro z
        let z_vec : ∀ Q : (factors J).toFinset, 𝓞 K ⧸ (Q.1 ^ (factors J).count Q.1) :=
          fun Q => if hQ : Q = P_idx then hQ ▸ z else 0
        refine ⟨⟨Ideal.Quotient.mk J a * eCRT.symm z_vec, ⟨eCRT.symm z_vec, rfl⟩⟩, ?_⟩
        dsimp only [toQ]
        rw [map_mul, ha_CRT, RingEquiv.apply_symm_apply]
        simp [target, z_vec]
    rw [Nat.card_congr (Equiv.ofBijective toQ hbij), hcount_eq]
    change Nat.card (𝓞 K ⧸ (P ^ (k * e))) = (q ^ k) ^ (e * f)
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, habsNorm_P,
      ← pow_mul, ← pow_mul]
    congr 1
    ring
  -- By `htrace`, `((Algebra.trace ℤ (𝓞 K) a : ℤ) : ZMod (q ^ k)) = ((e * f : ℕ) : ZMod (q ^ k)) ≠ 0`.
  have htr_eq := htrace k hk_pos a (e * f) ha_idem hrange_card
  have htr_ndvd : ¬ ((q : ℤ) ^ k ∣ Algebra.trace ℤ (𝓞 K) a) := by
    intro hdvd
    have h0 : ((Algebra.trace ℤ (𝓞 K) a : ℤ) : ZMod (q ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdvd
    rw [htr_eq] at h0
    have hdvd_nat : q ^ k ∣ e * f := (ZMod.natCast_eq_zero_iff (e * f) (q ^ k)).mp h0
    have hpos_ef : 0 < e * f := Nat.mul_pos he_pos hf_pos
    have hle_ef : q ^ k ≤ e * f := Nat.le_of_dvd hpos_ef hdvd_nat
    omega
  -- Show `Ideal.span {a} * P ^ (k * e) ≤ J`, so `x = a / q^k ∈ (P ^ (k * e))⁻¹`.
  have hprod_le_J : Ideal.span {a} * P ^ (k * e) ≤ J := by
    rw [← Ideal.dvd_iff_le]
    -- Show `J ∣ Ideal.span {a} * P ^ (k * e)` by checking prime-power divisibility for each `Q ∈ factors J`.
    have hdiv_all : ∀ Q ∈ (factors J).toFinset,
        Q ^ (factors J).count Q ∣ Ideal.span {a} * P ^ (k * e) := by
      intro Q hQ
      rw [Ideal.dvd_iff_le]
      by_cases hQP : Q = P
      · subst hQP
        have hcnt : (factors J).count Q = k * e := by
          simpa [UniqueFactorizationMonoid.factors_eq_normalizedFactors] using hcount_J
        rw [hcnt]
        exact Ideal.mul_le_right
      · have hQ_ne : (⟨Q, hQ⟩ : (factors J).toFinset) ≠ P_idx := by
          intro h
          exact hQP (congrArg Subtype.val h)
        have ha_mem_Q : a ∈ Q ^ (factors J).count Q := by
          have h1 := congrFun ha_CRT ⟨Q, hQ⟩
          simp only [target, hQ_ne, ↓reduceIte] at h1
          have h2 : eCRT (Ideal.Quotient.mk J a) ⟨Q, hQ⟩ = Ideal.Quotient.mk _ a := rfl
          rw [h2] at h1
          exact Ideal.Quotient.eq_zero_iff_mem.mp h1
        have hspan_le : Ideal.span {a} ≤ Q ^ (factors J).count Q :=
          (Ideal.span_singleton_le_iff_mem _).mpr ha_mem_Q
        exact le_trans Ideal.mul_le_left hspan_le
    have hcop : ∀ Q₁ ∈ (factors J).toFinset, ∀ Q₂ ∈ (factors J).toFinset, Q₁ ≠ Q₂ →
        IsCoprime (Q₁ ^ (factors J).count Q₁) (Q₂ ^ (factors J).count Q₂) := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      have h1 : Prime Q₁ := UniqueFactorizationMonoid.prime_of_factor Q₁ (Multiset.mem_toFinset.mp hQ₁)
      have h2 : Prime Q₂ := UniqueFactorizationMonoid.prime_of_factor Q₂ (Multiset.mem_toFinset.mp hQ₂)
      have hm1 : Q₁.IsMaximal := (Ideal.isPrime_of_prime h1).isMaximal h1.ne_zero
      have hm2 : Q₂.IsMaximal := (Ideal.isPrime_of_prime h2).isMaximal h2.ne_zero
      exact ((Ideal.isCoprime_iff_sup_eq.mpr (hm1.coprime_of_ne hm2 hne)).pow_left).pow_right
    have hprod_dvd : ∏ Q ∈ (factors J).toFinset, Q ^ (factors J).count Q ∣
        Ideal.span {a} * P ^ (k * e) := by
      have hgen : ∀ (T : Finset (Ideal (𝓞 K))),
          (∀ Q ∈ T, Q ^ (factors J).count Q ∣ Ideal.span {a} * P ^ (k * e)) →
          (∀ Q₁ ∈ T, ∀ Q₂ ∈ T, Q₁ ≠ Q₂ →
            IsCoprime (Q₁ ^ (factors J).count Q₁) (Q₂ ^ (factors J).count Q₂)) →
          ∏ Q ∈ T, Q ^ (factors J).count Q ∣ Ideal.span {a} * P ^ (k * e) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ _; simp
        | insert Q T hQT ih =>
          intro hd hc
          rw [Finset.prod_insert hQT, Ideal.dvd_iff_le]
          have hcop_Q : IsCoprime (Q ^ (factors J).count Q) (∏ R ∈ T, R ^ (factors J).count R) :=
            IsCoprime.prod_right fun R hR =>
              hc Q (Finset.mem_insert_self _ _) R (Finset.mem_insert_of_mem hR)
                (fun h => hQT (h ▸ hR))
          rw [Ideal.mul_eq_inf_of_isCoprime hcop_Q]
          exact le_inf (Ideal.dvd_iff_le.mp (hd Q (Finset.mem_insert_self _ _)))
            (Ideal.dvd_iff_le.mp (ih (fun R hR => hd R (Finset.mem_insert_of_mem hR))
              (fun R₁ hR₁ R₂ hR₂ => hc R₁ (Finset.mem_insert_of_mem hR₁) R₂ (Finset.mem_insert_of_mem hR₂))))
      exact hgen (factors J).toFinset hdiv_all hcop
    have hprod_eq_J : ∏ Q ∈ (factors J).toFinset, Q ^ (factors J).count Q = J := by
      rw [← Finset.prod_multiset_count]
      exact associated_iff_eq.mp (UniqueFactorizationMonoid.factors_prod hJ_ne)
    rwa [hprod_eq_J] at hprod_dvd
  -- Now prove `¬ (differentIdeal ℤ (𝓞 K) ≤ P ^ (k * e))` via `differentialIdeal_le_iff`.
  have hnot_le : ¬ (differentIdeal ℤ (𝓞 K) ≤ P ^ (k * e)) := by
    intro hle
    have hPke_ne : P ^ (k * e) ≠ ⊥ := pow_ne_zero (k * e) hP_ne_bot
    have hiff := (differentialIdeal_le_iff (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K) hPke_ne).mp hle
    let x : K := algebraMap (𝓞 K) K a / ((q : K) ^ k)
    have hx_mem : x ∈ ((P ^ (k * e) : Ideal (𝓞 K))⁻¹ : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_inv_iff (by simp [hPke_ne])]
      intro y hy
      rw [FractionalIdeal.mem_coeIdeal] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      have hab_mem : a * b ∈ J := hprod_le_J (Ideal.mul_mem_mul (Ideal.subset_span rfl) hb)
      rw [Ideal.mem_span_singleton] at hab_mem
      obtain ⟨c, hc⟩ := hab_mem
      rw [FractionalIdeal.mem_one_iff]
      refine ⟨c, ?_⟩
      have hq_ne_K : (q : K) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hq.ne_zero)
      dsimp only [x]
      rw [div_mul_eq_mul_div, eq_div_iff hq_ne_K]
      have hcK := congrArg (algebraMap (𝓞 K) K) hc
      simp only [map_mul, Nat.cast_pow] at hcK
      rw [mul_comm _ ((q : K) ^ k)]
      exact hcK.symm
    have htr_mem : Algebra.trace ℚ K x ∈ (1 : Submodule ℤ ℚ) := by
      apply hiff
      exact Submodule.mem_map_of_mem hx_mem
    rw [Submodule.mem_one] at htr_mem
    obtain ⟨z, hz⟩ := htr_mem
    have htr_x : Algebra.trace ℚ K x = (Algebra.trace ℤ (𝓞 K) a : ℚ) / (q : ℚ) ^ k := by
      dsimp only [x]
      rw [div_eq_mul_inv, show ((q : K) ^ k)⁻¹ = algebraMap ℚ K (((q : ℚ) ^ k)⁻¹) by simp,
        mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
        ← div_eq_mul_inv]
      congr 1
      let b := Module.Free.chooseBasis ℤ (𝓞 K)
      let bK := b.localizationLocalization ℚ (nonZeroDivisors ℤ) K
      rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace bK,
        Matrix.trace, Matrix.trace, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bK,
        Module.Basis.localizationLocalization_apply, ← map_mul,
        Module.Basis.localizationLocalization_repr_algebraMap]
      rfl
    rw [htr_x] at hz
    have hq_ne_Q : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hq.ne_zero)
    have hz_mul : (z : ℚ) * (q : ℚ) ^ k = (Algebra.trace ℤ (𝓞 K) a : ℚ) := by
      change (z : ℚ) = _ at hz
      rw [hz, div_mul_cancel₀ _ hq_ne_Q]
    have hz_int : z * (q : ℤ) ^ k = Algebra.trace ℤ (𝓞 K) a := by
      exact_mod_cast hz_mul
    exact htr_ndvd ⟨z, by linarith⟩
  -- Conclude `multiplicity P (differentIdeal ℤ (𝓞 K)) ≤ k * e`.
  by_contra hgt
  push Not at hgt
  have hfin : FiniteMultiplicity P (differentIdeal ℤ (𝓞 K)) :=
    FiniteMultiplicity.of_prime_left
      (Ideal.prime_of_isPrime hP_ne_bot hP_prime)
      (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  have hdvd : P ^ (k * e) ∣ differentIdeal ℤ (𝓞 K) :=
    (hfin.pow_dvd_iff_le_multiplicity).mpr hgt.le
  exact hnot_le (Ideal.le_of_dvd hdvd)

end DifferentBound

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H2 := by
  intro K _ _ q hq
  dsimp only
  intro P hP
  refine DifferentBound.multiplicity_differentIdeal_le K q hq P hP ?_
  intro k hk a r hidem hcard
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  let _ : Algebra (ZMod (q ^ k)) (NumberField.RingOfIntegers K ⧸
      Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)}) :=
    (IdempotentTrace.zmodToQuotRingHom (NumberField.RingOfIntegers K) (q ^ k)).toAlgebra
  have htr := IdempotentTrace.intCast_trace_eq_zmod_trace
    (B := NumberField.RingOfIntegers K) (q ^ k) a
  have : Module.Finite (ZMod (q ^ k)) (NumberField.RingOfIntegers K ⧸
      Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)}) := htr.1
  have : Module.Free (ZMod (q ^ k)) (NumberField.RingOfIntegers K ⧸
      Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)}) := htr.2.1
  let φ := Algebra.lmul (ZMod (q ^ k))
    (NumberField.RingOfIntegers K ⧸ Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)})
    (Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)}) a)
  have hφ_idem : φ.comp φ = φ := by
    apply LinearMap.ext
    intro x
    exact hidem x
  have hφ_card : Nat.card (LinearMap.range φ) = (q ^ k) ^ r := by
    have hset : (LinearMap.range φ : Set _) = Set.range
        (fun x : NumberField.RingOfIntegers K ⧸
            Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)} =>
          Ideal.Quotient.mk (Ideal.span {((q ^ k : ℕ) : NumberField.RingOfIntegers K)}) a * x) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_range, φ]
      rfl
    rw [← hcard]
    exact Nat.card_congr (Equiv.setCongr hset)
  rw [htr.2.2]
  exact IdempotentTrace.trace_idempotent_zmod_pow hq hk φ hφ_idem hφ_card
