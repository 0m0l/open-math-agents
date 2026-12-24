import OMAStatements.S_mo_108434
import Mathlib

open OMA.S_mo_108434 Polynomial LaurentPolynomial

universe u

namespace MO108434

/-! ### Part 1: Affine dehomogenizations `R_t / (x_i - 1) ≃ₐ[K] Chart_i` -/

private noncomputable def dehom0Equiv (K : Type u) [Field K] (t : K) :
    (ConicRing K t ⧸
      Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) : ConicRing K t) - 1}) ≃ₐ[K]
      Chart0 K := by
  let gen : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) - 1
  let I₀ : Ideal (ConicRing K t) := Ideal.span {gen}
  let φ0 : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (![1, Polynomial.C t * Polynomial.X ^ 2, Polynomial.X] : Fin 3 → Polynomial K)
  let fwd0 : ConicRing K t →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ (conicIdeal K t) φ0 (by
      intro p hp
      change p ∈ conicIdeal K t at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : φ0 (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) = 0 := by
        simp only [φ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Polynomial.algebraMap_eq]
        ring
      rw [h0, zero_mul])
  let fwd : (ConicRing K t ⧸ I₀) →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ I₀ fwd0 (by
      intro p hp
      change p ∈ Ideal.span {gen} at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : fwd0 gen = 0 := by
        rw [show gen = Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) - 1 from rfl, map_sub, map_one]
        change φ0 (MvPolynomial.X 0) - 1 = 0
        simp [φ0]
      rw [h0, zero_mul])
  let inv : Polynomial K →ₐ[K] (ConicRing K t ⧸ I₀) :=
    Polynomial.aeval (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)))
  have hx1 : Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I₀), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton gen))
  have hrel : (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) : ConicRing K t) *
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) =
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t) *
      (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)) ^ 2 := by
    rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hfwd : ∀ q : MvPolynomial (Fin 3) K,
      fwd (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) q)) = φ0 q := fun q => rfl
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, inv, Polynomial.aeval_X]
    rw [hfwd]; simp [φ0]
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change inv (fwd (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)))) =
        Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0))
      rw [hfwd]; simp [φ0, hx1]
    · change inv (fwd (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1)))) =
        Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1))
      rw [hfwd]
      simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_mul, map_pow, inv, Polynomial.aeval_C, Polynomial.aeval_X]
      have hrel' := congrArg (Ideal.Quotient.mk I₀) hrel
      simp only [map_mul, map_pow, hx1] at hrel'
      have hct : algebraMap K (ConicRing K t ⧸ I₀) t =
          Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t)) :=
        ((Ideal.Quotient.mkₐ K I₀).commutes t).symm.trans
          (congrArg (Ideal.Quotient.mk I₀) ((Ideal.Quotient.mkₐ K (conicIdeal K t)).commutes t).symm)
      rw [hct]
      exact hrel'.symm.trans (by ring)
    · change inv (fwd (Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)))) =
        Ideal.Quotient.mk I₀ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2))
      rw [hfwd]; simp [φ0, inv]

private noncomputable def dehom1Equiv (K : Type u) [Field K] (t : K) :
    (ConicRing K t ⧸
      Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) : ConicRing K t) - 1}) ≃ₐ[K]
      Chart1 K := by
  let gen : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) - 1
  let I₁ : Ideal (ConicRing K t) := Ideal.span {gen}
  let φ0 : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (![Polynomial.C t * Polynomial.X ^ 2, 1, Polynomial.X] : Fin 3 → Polynomial K)
  let fwd0 : ConicRing K t →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ (conicIdeal K t) φ0 (by
      intro p hp
      change p ∈ conicIdeal K t at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : φ0 (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) = 0 := by
        simp only [φ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Polynomial.algebraMap_eq]
        ring
      rw [h0, zero_mul])
  let fwd : (ConicRing K t ⧸ I₁) →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ I₁ fwd0 (by
      intro p hp
      change p ∈ Ideal.span {gen} at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : fwd0 gen = 0 := by
        rw [show gen = Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) - 1 from rfl, map_sub, map_one]
        change φ0 (MvPolynomial.X 1) - 1 = 0
        simp [φ0]
      rw [h0, zero_mul])
  let inv : Polynomial K →ₐ[K] (ConicRing K t ⧸ I₁) :=
    Polynomial.aeval (Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)))
  have hy1 : Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1)) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I₁), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton gen))
  have hrel : (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) : ConicRing K t) *
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) =
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t) *
      (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)) ^ 2 := by
    rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hfwd : ∀ q : MvPolynomial (Fin 3) K,
      fwd (Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) q)) = φ0 q := fun q => rfl
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, inv, Polynomial.aeval_X]
    rw [hfwd]; simp [φ0]
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change inv (fwd (Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)))) =
        Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0))
      rw [hfwd]
      simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul, map_pow, inv,
        Polynomial.aeval_C, Polynomial.aeval_X]
      have hrel' := congrArg (Ideal.Quotient.mk I₁) hrel
      simp only [map_mul, map_pow, hy1] at hrel'
      have hct : algebraMap K (ConicRing K t ⧸ I₁) t =
          Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t)) :=
        ((Ideal.Quotient.mkₐ K I₁).commutes t).symm.trans
          (congrArg (Ideal.Quotient.mk I₁) ((Ideal.Quotient.mkₐ K (conicIdeal K t)).commutes t).symm)
      rw [hct]
      exact hrel'.symm.trans (by ring)
    · change inv (fwd (Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1)))) =
        Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1))
      rw [hfwd]; simp [φ0, hy1]
    · change inv (fwd (Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)))) =
        Ideal.Quotient.mk I₁ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2))
      rw [hfwd]; simp [φ0, inv]

private noncomputable def dehom2Equiv (K : Type u) [Field K] (t : K) :
    (ConicRing K t ⧸
      Ideal.span {(Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2) : ConicRing K t) - 1}) ≃ₐ[K]
      Chart2 K t := by
  let gen : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2) - 1
  let I₂ : Ideal (ConicRing K t) := Ideal.span {gen}
  let J₂ : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t}
  let φ0 : MvPolynomial (Fin 3) K →ₐ[K] Chart2 K t :=
    MvPolynomial.aeval
      (![Ideal.Quotient.mk J₂ (MvPolynomial.X 0),
         Ideal.Quotient.mk J₂ (MvPolynomial.X 1), 1] : Fin 3 → Chart2 K t)
  let fwd0 : ConicRing K t →ₐ[K] Chart2 K t :=
    Ideal.Quotient.liftₐ (conicIdeal K t) φ0 (by
      intro p hp
      change p ∈ conicIdeal K t at hp
      rw [conicIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : φ0 (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) = 0 := by
        simp only [φ0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_pow, mul_one]
        have : algebraMap K (Chart2 K t) t = Ideal.Quotient.mk J₂ (MvPolynomial.C t) := rfl
        rw [this, ← map_mul, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, zero_mul])
  let fwd : (ConicRing K t ⧸ I₂) →ₐ[K] Chart2 K t :=
    Ideal.Quotient.liftₐ I₂ fwd0 (by
      intro p hp
      change p ∈ Ideal.span {gen} at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have h0 : fwd0 gen = 0 := by
        rw [show gen = Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2) - 1 from rfl, map_sub, map_one]
        change φ0 (MvPolynomial.X 2) - 1 = 0
        simp [φ0]
      rw [h0, zero_mul])
  have hz1 : Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I₂), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton gen))
  have hrel : (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0) : ConicRing K t) *
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1) =
      Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t) *
      (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)) ^ 2 := by
    rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let ψ0 : MvPolynomial (Fin 2) K →ₐ[K] (ConicRing K t ⧸ I₂) :=
    MvPolynomial.aeval
      (![Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)),
         Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1))] :
        Fin 2 → ConicRing K t ⧸ I₂)
  let inv : Chart2 K t →ₐ[K] (ConicRing K t ⧸ I₂) :=
    Ideal.Quotient.liftₐ J₂ ψ0 (by
      intro p hp
      change p ∈ J₂ at hp
      rw [show J₂ = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t} from rfl,
        Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      have hrel' := congrArg (Ideal.Quotient.mk I₂) hrel
      simp only [map_mul, map_pow, hz1, one_pow, mul_one] at hrel'
      have h0 : ψ0 (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t : MvPolynomial (Fin 2) K) = 0 := by
        simp only [ψ0, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, hrel']
        have hct : algebraMap K (ConicRing K t ⧸ I₂) t =
            Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.C t)) :=
          ((Ideal.Quotient.mkₐ K I₂).commutes t).symm.trans
            (congrArg (Ideal.Quotient.mk I₂) ((Ideal.Quotient.mkₐ K (conicIdeal K t)).commutes t).symm)
        rw [hct]; ring
      rw [h0]; exact zero_mul (ψ0 q))
  have hfwd : ∀ q : MvPolynomial (Fin 3) K,
      fwd (Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) q)) = φ0 q := fun q => rfl
  have hinv : ∀ q : MvPolynomial (Fin 2) K,
      inv (Ideal.Quotient.mk J₂ q) = ψ0 q := fun q => rfl
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change fwd (inv (Ideal.Quotient.mk J₂ (MvPolynomial.X 0))) =
        Ideal.Quotient.mk J₂ (MvPolynomial.X 0)
      rw [hinv]; simp only [ψ0, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [hfwd]; simp [φ0]
    · change fwd (inv (Ideal.Quotient.mk J₂ (MvPolynomial.X 1))) =
        Ideal.Quotient.mk J₂ (MvPolynomial.X 1)
      rw [hinv]; simp only [ψ0, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [hfwd]; simp [φ0]
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change inv (fwd (Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)))) =
        Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0))
      rw [hfwd]; simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      rw [hinv]; simp [ψ0]
    · change inv (fwd (Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1)))) =
        Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1))
      rw [hfwd]; simp only [φ0, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero]
      rw [hinv]; simp [ψ0]
    · change inv (fwd (Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)))) =
        Ideal.Quotient.mk I₂ (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2))
      rw [hfwd]; simp [φ0, hz1]

/-! ### Part 2: Nodal affine ring `K[u, v]/(u v)` and `Subsingleton (CommRing.Pic _)` -/

private def NodalSubring (K : Type u) [Field K] : Subalgebra K (Polynomial K × Polynomial K) where
  carrier := {p | p.1.eval 0 = p.2.eval 0}
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1).eval 0 = (a.2 * b.2).eval 0
    change a.1.eval 0 = a.2.eval 0 at ha
    change b.1.eval 0 = b.2.eval 0 at hb
    simp [Polynomial.eval_mul, ha, hb]
  one_mem' := by change (1 : Polynomial K).eval 0 = (1 : Polynomial K).eval 0; rfl
  add_mem' {a b} ha hb := by
    change (a.1 + b.1).eval 0 = (a.2 + b.2).eval 0
    change a.1.eval 0 = a.2.eval 0 at ha
    change b.1.eval 0 = b.2.eval 0 at hb
    simp [Polynomial.eval_add, ha, hb]
  zero_mem' := by change (0 : Polynomial K).eval 0 = (0 : Polynomial K).eval 0; rfl
  algebraMap_mem' _ := rfl

private noncomputable def chart2ZeroEquivNodal (K : Type u) [Field K] :
    Chart2 K 0 ≃ₐ[K] NodalSubring K := by
  let J : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 0}
  let eX : NodalSubring K := ⟨(Polynomial.X, 0), by change Polynomial.X.eval 0 = (0 : Polynomial K).eval 0; simp⟩
  let eY : NodalSubring K := ⟨(0, Polynomial.X), by change (0 : Polynomial K).eval 0 = Polynomial.X.eval 0; simp⟩
  let fwd : Chart2 K 0 →ₐ[K] NodalSubring K :=
    Ideal.Quotient.liftₐ J
      (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K))
      (by
        intro p hp
        change p ∈ J at hp
        rw [show J = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 0} from rfl,
          Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul]
        have h0 : (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K))
            (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 0 : MvPolynomial (Fin 2) K) = 0 := by
          apply Subtype.ext; apply Prod.ext <;> simp [eX, eY]
        rw [h0, zero_mul])
  let uJ : Chart2 K 0 := Ideal.Quotient.mk J (MvPolynomial.X 0)
  let vJ : Chart2 K 0 := Ideal.Quotient.mk J (MvPolynomial.X 1)
  have huv : uJ * vJ = 0 := by
    change Ideal.Quotient.mk J (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 0 := by simp
    rw [this]
    exact Ideal.subset_span (Set.mem_singleton _)
  let evU : Polynomial K →ₐ[K] Chart2 K 0 := Polynomial.aeval uJ
  let evV : Polynomial K →ₐ[K] Chart2 K 0 := Polynomial.aeval vJ
  have hkill_uv : ∀ p q : Polynomial K, evU (Polynomial.X * p) * evV (Polynomial.X * q) = 0 := by
    intro p q; simp only [evU, evV, map_mul, Polynomial.aeval_X]
    calc uJ * Polynomial.aeval uJ p * (vJ * Polynomial.aeval vJ q)
        = (uJ * vJ) * (Polynomial.aeval uJ p * Polynomial.aeval vJ q) := by ring
      _ = 0 := by rw [huv, zero_mul]
  let invFun : NodalSubring K → Chart2 K 0 := fun x =>
    algebraMap K (Chart2 K 0) (x.1.1.eval 0) +
      evU (Polynomial.X * x.1.1.divX) + evV (Polynomial.X * x.1.2.divX)
  have hdecomp : ∀ p : Polynomial K, Polynomial.C (p.eval 0) + Polynomial.X * p.divX = p := by
    intro p
    have := Polynomial.X_mul_divX_add p
    rwa [add_comm, ← Polynomial.coeff_zero_eq_eval_zero]
  have hinv_eq1 : ∀ x : NodalSubring K,
      invFun x = evU x.1.1 + evV (Polynomial.X * x.1.2.divX) := by
    intro x
    show algebraMap K (Chart2 K 0) (x.1.1.eval 0) +
      evU (Polynomial.X * x.1.1.divX) + evV (Polynomial.X * x.1.2.divX) = _
    congr 1
    conv_rhs => rw [← hdecomp x.1.1]
    rw [map_add, Polynomial.aeval_C]
  have hinv_eq2 : ∀ x : NodalSubring K,
      invFun x = evU (Polynomial.X * x.1.1.divX) + evV x.1.2 := by
    intro x
    have hx : x.1.1.eval 0 = x.1.2.eval 0 := x.2
    calc algebraMap K (Chart2 K 0) (x.1.1.eval 0) +
          evU (Polynomial.X * x.1.1.divX) + evV (Polynomial.X * x.1.2.divX)
        = evU (Polynomial.X * x.1.1.divX) +
          (algebraMap K (Chart2 K 0) (x.1.2.eval 0) + evV (Polynomial.X * x.1.2.divX)) := by
          rw [hx]; ring
      _ = evU (Polynomial.X * x.1.1.divX) + evV x.1.2 := by
          congr 1
          conv_rhs => rw [← hdecomp x.1.2]
          rw [map_add, Polynomial.aeval_C]
  have hdivX_mul : ∀ (p q : Polynomial K),
      Polynomial.X * (p * q).divX =
        Polynomial.C (p.eval 0) * (Polynomial.X * q.divX) +
        Polynomial.C (q.eval 0) * (Polynomial.X * p.divX) +
        (Polynomial.X * p.divX) * (Polynomial.X * q.divX) := by
    intro p q
    have hmul := hdecomp (p * q)
    rw [Polynomial.eval_mul] at hmul
    have hcalc : p * q =
        Polynomial.C (p.eval 0 * q.eval 0) +
        (Polynomial.C (p.eval 0) * (Polynomial.X * q.divX) +
         Polynomial.C (q.eval 0) * (Polynomial.X * p.divX) +
         (Polynomial.X * p.divX) * (Polynomial.X * q.divX)) := by
      conv_lhs => rw [← hdecomp p, ← hdecomp q]
      simp only [map_mul]; ring
    exact add_left_cancel (hmul.trans hcalc)
  let inv : NodalSubring K →ₐ[K] Chart2 K 0 :=
    { toFun := invFun
      map_one' := by simp [invFun]
      map_mul' := fun x y => by
        have hc : (x.1.1 * y.1.1).eval 0 = x.1.1.eval 0 * y.1.1.eval 0 := Polynomial.eval_mul
        have hd1 := hdivX_mul x.1.1 y.1.1
        have hd2 := hdivX_mul x.1.2 y.1.2
        rw [← x.2, ← y.2] at hd2
        show algebraMap K (Chart2 K 0) ((x.1.1 * y.1.1).eval 0) +
          evU (Polynomial.X * (x.1.1 * y.1.1).divX) +
          evV (Polynomial.X * (x.1.2 * y.1.2).divX) =
          (algebraMap K (Chart2 K 0) (x.1.1.eval 0) + evU (Polynomial.X * x.1.1.divX) +
            evV (Polynomial.X * x.1.2.divX)) *
          (algebraMap K (Chart2 K 0) (y.1.1.eval 0) + evU (Polynomial.X * y.1.1.divX) +
            evV (Polynomial.X * y.1.2.divX))
        rw [hc, hd1, hd2]
        simp only [map_add, map_mul]
        rw [show evU (Polynomial.C (x.1.1.eval 0)) = algebraMap K (Chart2 K 0) (x.1.1.eval 0) from Polynomial.aeval_C _ _,
          show evU (Polynomial.C (y.1.1.eval 0)) = algebraMap K (Chart2 K 0) (y.1.1.eval 0) from Polynomial.aeval_C _ _,
          show evV (Polynomial.C (x.1.1.eval 0)) = algebraMap K (Chart2 K 0) (x.1.1.eval 0) from Polynomial.aeval_C _ _,
          show evV (Polynomial.C (y.1.1.eval 0)) = algebraMap K (Chart2 K 0) (y.1.1.eval 0) from Polynomial.aeval_C _ _]
        have hk1 := hkill_uv x.1.1.divX y.1.2.divX
        have hk2 := hkill_uv y.1.1.divX x.1.2.divX
        simp only [map_mul] at hk1 hk2
        linear_combination -(hk1 + hk2)
      map_zero' := by simp [invFun]
      map_add' := fun x y => by
        show algebraMap K (Chart2 K 0) ((x.1.1 + y.1.1).eval 0) +
          evU (Polynomial.X * (x.1.1 + y.1.1).divX) +
          evV (Polynomial.X * (x.1.2 + y.1.2).divX) =
          (algebraMap K (Chart2 K 0) (x.1.1.eval 0) + evU (Polynomial.X * x.1.1.divX) +
            evV (Polynomial.X * x.1.2.divX)) +
          (algebraMap K (Chart2 K 0) (y.1.1.eval 0) + evU (Polynomial.X * y.1.1.divX) +
            evV (Polynomial.X * y.1.2.divX))
        have h1 : (x.1.1 + y.1.1).divX = x.1.1.divX + y.1.1.divX := Polynomial.divX_add
        have h2 : (x.1.2 + y.1.2).divX = x.1.2.divX + y.1.2.divX := Polynomial.divX_add
        rw [h1, h2, Polynomial.eval_add]
        simp only [map_add, mul_add]
        ring
      commutes' := fun r => by simp [invFun] }
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply AlgHom.ext; intro x
    apply Subtype.ext; apply Prod.ext
    · change (fwd (invFun x)).1.1 = x.1.1
      rw [hinv_eq1 x, map_add]
      have hfu : ∀ p : Polynomial K, (fwd (evU p)).1.1 = p := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          have : (fwd (evU p + evU q)).1.1 = (fwd (evU p)).1.1 + (fwd (evU q)).1.1 := by
            rw [map_add]; rfl
          rw [map_add, this, hp, hq]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
          have hC : (fwd (evU (Polynomial.C a))).1.1 = Polynomial.C a := by
            rw [show evU (Polynomial.C a) = algebraMap K (Chart2 K 0) a from Polynomial.aeval_C _ _,
              AlgHom.commutes]; rfl
          have hX : (fwd (evU Polynomial.X)).1.1 = Polynomial.X := by
            rw [show evU Polynomial.X = uJ from Polynomial.aeval_X _]
            change (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K) (MvPolynomial.X 0)).1.1 = Polynomial.X
            simp [eX]
          change (fwd (evU (Polynomial.C a))).1.1 * ((fwd (evU Polynomial.X)).1.1) ^ n = _
          rw [hC, hX]
      have hfv : (fwd (evV (Polynomial.X * x.1.2.divX))).1.1 = 0 := by
        rw [map_mul, map_mul]
        have : (fwd (evV Polynomial.X)).1.1 = 0 := by
          rw [show evV Polynomial.X = vJ from Polynomial.aeval_X _]
          change (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K) (MvPolynomial.X 1)).1.1 = 0
          simp [eY]
        change (fwd (evV Polynomial.X)).1.1 * (fwd (evV x.1.2.divX)).1.1 = 0
        rw [this, zero_mul]
      change (fwd (evU x.1.1)).1.1 + (fwd (evV (Polynomial.X * x.1.2.divX))).1.1 = x.1.1
      rw [hfu, hfv, add_zero]
    · change (fwd (invFun x)).1.2 = x.1.2
      rw [hinv_eq2 x, map_add]
      have hfv : ∀ p : Polynomial K, (fwd (evV p)).1.2 = p := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          have : (fwd (evV p + evV q)).1.2 = (fwd (evV p)).1.2 + (fwd (evV q)).1.2 := by
            rw [map_add]; rfl
          rw [map_add, this, hp, hq]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
          have hC : (fwd (evV (Polynomial.C a))).1.2 = Polynomial.C a := by
            rw [show evV (Polynomial.C a) = algebraMap K (Chart2 K 0) a from Polynomial.aeval_C _ _,
              AlgHom.commutes]; rfl
          have hX : (fwd (evV Polynomial.X)).1.2 = Polynomial.X := by
            rw [show evV Polynomial.X = vJ from Polynomial.aeval_X _]
            change (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K) (MvPolynomial.X 1)).1.2 = Polynomial.X
            simp [eY]
          change (fwd (evV (Polynomial.C a))).1.2 * ((fwd (evV Polynomial.X)).1.2) ^ n = _
          rw [hC, hX]
      have hfu : (fwd (evU (Polynomial.X * x.1.1.divX))).1.2 = 0 := by
        rw [map_mul, map_mul]
        have : (fwd (evU Polynomial.X)).1.2 = 0 := by
          rw [show evU Polynomial.X = uJ from Polynomial.aeval_X _]
          change (MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K) (MvPolynomial.X 0)).1.2 = 0
          simp [eX]
        change (fwd (evU Polynomial.X)).1.2 * (fwd (evU x.1.1.divX)).1.2 = 0
        rw [this, zero_mul]
      change (fwd (evU (Polynomial.X * x.1.1.divX))).1.2 + (fwd (evV x.1.2)).1.2 = x.1.2
      rw [hfu, hfv, zero_add]
  · have hfwd_mk : ∀ q : MvPolynomial (Fin 2) K,
        fwd (Ideal.Quotient.mk J q) = MvPolynomial.aeval (![eX, eY] : Fin 2 → NodalSubring K) q :=
      fun _ => rfl
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change inv (fwd (Ideal.Quotient.mk J (MvPolynomial.X 0))) = Ideal.Quotient.mk J (MvPolynomial.X 0)
      rw [hfwd_mk]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
      change invFun eX = uJ
      have hdx : (Polynomial.X : Polynomial K).divX = 1 := by ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_X, Polynomial.coeff_one, eq_comm]
      simp [invFun, eX, evU, evV, hdx, uJ]
    · change inv (fwd (Ideal.Quotient.mk J (MvPolynomial.X 1))) = Ideal.Quotient.mk J (MvPolynomial.X 1)
      rw [hfwd_mk]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons]
      change invFun eY = vJ
      have hdx : (Polynomial.X : Polynomial K).divX = 1 := by ext n; simp [Polynomial.coeff_divX, Polynomial.coeff_X, Polynomial.coeff_one, eq_comm]
      simp [invFun, eY, evU, evV, hdx, vJ]

private lemma branch_triv {K : Type u} [Field K] {A : Type u} [CommRing A]
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Invertible A M]
    (π : A →+* Polynomial K) (hπ : Function.Surjective π) :
    ∃ f : M → Polynomial K,
      (∀ m n, f (m + n) = f m + f n) ∧
      (∀ a m, f (a • m) = π a * f m) ∧
      Function.Surjective f ∧
      (∀ m, f m = 0 → ∀ (g : M → K),
        (∀ x y, g (x + y) = g x + g y) →
        (∀ a x, g (a • x) = (π a).eval 0 * g x) → g m = 0) := by
  letI : Algebra A (Polynomial K) := π.toAlgebra
  let M₁ := TensorProduct A (Polynomial K) M
  haveI : Module.Invertible (Polynomial K) M₁ := inferInstance
  haveI : Subsingleton (CommRing.Pic (Polynomial K)) := inferInstance
  haveI : Module.Free (Polynomial K) M₁ := inferInstance
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := Polynomial K) (M := M₁)).mp inferInstance
  let f : M → Polynomial K := fun m => e ((1 : Polynomial K) ⊗ₜ[A] m)
  have hf_add : ∀ m n, f (m + n) = f m + f n := fun m n => by
    simp [f, TensorProduct.tmul_add, map_add]
  have hf_smul : ∀ a m, f (a • m) = π a * f m := fun a m => by
    have htm : (1 : Polynomial K) ⊗ₜ[A] (a • m) = π a • ((1 : Polynomial K) ⊗ₜ[A] m) := by
      rw [TensorProduct.tmul_smul]
      change (π a) • ((1 : Polynomial K) ⊗ₜ[A] m) = (π a) • ((1 : Polynomial K) ⊗ₜ[A] m)
      rfl
    change e ((1 : Polynomial K) ⊗ₜ[A] (a • m)) = π a * e ((1 : Polynomial K) ⊗ₜ[A] m)
    rw [htm, e.map_smul, smul_eq_mul]
  have hf_surj : Function.Surjective f := fun p => by
    obtain ⟨z, hz⟩ := e.surjective p
    have hmem : ∀ z : M₁, ∃ m : M, (1 : Polynomial K) ⊗ₜ[A] m = z := fun z => by
      refine TensorProduct.induction_on z ⟨0, by simp⟩ ?_ ?_
      · intro q m
        obtain ⟨a, ha⟩ := hπ q
        refine ⟨a • m, ?_⟩
        rw [TensorProduct.tmul_smul]
        change (π a * 1) ⊗ₜ[A] m = q ⊗ₜ[A] m
        rw [mul_one, ha]
      · rintro x y ⟨mx, rfl⟩ ⟨my, rfl⟩
        exact ⟨mx + my, TensorProduct.tmul_add _ _ _⟩
    obtain ⟨m, hm⟩ := hmem z
    exact ⟨m, by change e ((1 : Polynomial K) ⊗ₜ[A] m) = p; rw [hm, hz]⟩
  have hf_ker : ∀ m, f m = 0 → ∀ (g : M → K),
      (∀ x y, g (x + y) = g x + g y) →
      (∀ a x, g (a • x) = (π a).eval 0 * g x) → g m = 0 := by
    intro m hm g hg_add hg_smul
    have hz : (1 : Polynomial K) ⊗ₜ[A] m = 0 := e.injective (by simpa [f] using hm)
    let ψ : M₁ →+ K :=
      TensorProduct.liftAddHom
        { toFun := fun p =>
            { toFun := fun x => p.eval 0 * g x
              map_zero' := by
                have hg0 : g 0 = 0 := by
                  have h := hg_add 0 0
                  rw [add_zero] at h
                  exact add_left_cancel (h.symm.trans (add_zero (g 0)).symm)
                simp [hg0]
              map_add' := fun x y => by simp [hg_add, mul_add] }
          map_zero' := by ext x; simp
          map_add' := fun p q => by ext x; simp [add_mul] }
        (fun a p x => by
          change ((π a * p).eval 0) * g x = p.eval 0 * g (a • x)
          rw [Polynomial.eval_mul, hg_smul]; ring)
    have := congrArg ψ hz
    change ((1 : Polynomial K).eval 0) * g m = 0 at this
    simpa using this
  exact ⟨f, hf_add, hf_smul, hf_surj, hf_ker⟩

private lemma subsingleton_pic_nodal (K : Type u) [Field K] :
    Subsingleton (CommRing.Pic (NodalSubring K)) := by
  let A := NodalSubring K
  let π₁ : A →+* Polynomial K :=
    { toFun := fun x => x.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let π₂ : A →+* Polynomial K :=
    { toFun := fun x => x.1.2, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hπ1 : Function.Surjective π₁ := fun p => ⟨⟨(p, Polynomial.C (p.eval 0)), by change p.eval 0 = (Polynomial.C (p.eval 0)).eval 0; simp⟩, rfl⟩
  have hπ2 : Function.Surjective π₂ := fun p => ⟨⟨(Polynomial.C (p.eval 0), p), by change (Polynomial.C (p.eval 0)).eval 0 = p.eval 0; simp⟩, rfl⟩
  rw [CommRing.Pic.subsingleton_iff]
  intro M _ _ _
  obtain ⟨f₁, hf1_add, hf1_smul, hf1_surj, _⟩ := branch_triv (M := M) π₁ hπ1
  obtain ⟨f₂, hf2_add, hf2_smul, hf2_surj, hf2_ker⟩ := branch_triv (M := M) π₂ hπ2
  obtain ⟨a₁, ha₁⟩ := hf1_surj 1
  obtain ⟨a₂, ha₂⟩ := hf2_surj 1
  have hcompat : ∀ m : M, (f₁ m).eval 0 = (f₁ a₂).eval 0 * (f₂ m).eval 0 := by
    intro m
    let q : Polynomial K := f₂ m
    let a : A := ⟨(Polynomial.C (q.eval 0), q), by change (Polynomial.C (q.eval 0)).eval 0 = q.eval 0; simp⟩
    have hdiff : f₂ (m - a • a₂) = 0 := by
      have : f₂ (m + (-a) • a₂) = f₂ m + (-a).1.2 * f₂ a₂ := by rw [hf2_add, hf2_smul]; rfl
      rw [sub_eq_add_neg, ← neg_smul, this, ha₂]
      change q + (-q) * 1 = 0; ring
    have h0 : (f₁ (m - a • a₂)).eval 0 = 0 :=
      hf2_ker (m - a • a₂) hdiff (fun x => (f₁ x).eval 0)
        (fun x y => by rw [hf1_add, Polynomial.eval_add])
        (fun r x => by rw [hf1_smul, Polynomial.eval_mul]; change (r.1.1.eval 0) * _ = (r.1.2.eval 0) * _; rw [r.2])
    have hf1sub : f₁ (m - a • a₂) = f₁ m - Polynomial.C (q.eval 0) * f₁ a₂ := by
      have : f₁ (m + (-a) • a₂) = f₁ m + (-a).1.1 * f₁ a₂ := by rw [hf1_add, hf1_smul]; rfl
      rw [sub_eq_add_neg, ← neg_smul, this]
      change f₁ m + (-Polynomial.C (q.eval 0)) * f₁ a₂ = _; ring
    rw [hf1sub, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at h0
    rw [h0, mul_comm]
  have hc_ne : (f₁ a₂).eval 0 ≠ 0 := by
    intro hc0; have := hcompat a₁
    rw [ha₁, Polynomial.eval_one, hc0, zero_mul] at this
    exact one_ne_zero this
  let c : K := (f₁ a₂).eval 0
  let ψ : M →ₗ[A] A :=
    { toFun := fun m => ⟨(f₁ m, Polynomial.C c * f₂ m), by
        change (f₁ m).eval 0 = (Polynomial.C c * f₂ m).eval 0
        simp [hcompat m, c]⟩
      map_add' := fun m n => by
        apply Subtype.ext; apply Prod.ext
        · exact hf1_add m n
        · change Polynomial.C c * f₂ (m + n) = Polynomial.C c * f₂ m + Polynomial.C c * f₂ n
          rw [hf2_add, mul_add]
      map_smul' := fun a m => by
        apply Subtype.ext; apply Prod.ext
        · exact hf1_smul a m
        · change Polynomial.C c * f₂ (a • m) = a.1.2 * (Polynomial.C c * f₂ m)
          rw [hf2_smul]; change Polynomial.C c * (a.1.2 * f₂ m) = a.1.2 * (Polynomial.C c * f₂ m); ring }
  have hψ_surj : Function.Surjective ψ := by
    let r : Polynomial K := Polynomial.C c * f₂ a₁ - 1
    have hr0 : r.eval 0 = 0 := by
      simp only [r, c, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      rw [← hcompat a₁, ha₁, Polynomial.eval_one, sub_self]
    let g : A := ⟨(0, -Polynomial.C c⁻¹ * r), by change (0 : Polynomial K).eval 0 = (-Polynomial.C c⁻¹ * r).eval 0; simp [hr0]⟩
    have h1 : ψ (a₁ + g • a₂) = 1 := by
      apply Subtype.ext; apply Prod.ext
      · change f₁ (a₁ + g • a₂) = 1
        rw [hf1_add, hf1_smul, ha₁]
        change 1 + (0 : Polynomial K) * f₁ a₂ = 1; simp
      · change Polynomial.C c * f₂ (a₁ + g • a₂) = 1
        rw [hf2_add, hf2_smul, ha₂]
        change Polynomial.C c * (f₂ a₁ + (-Polynomial.C c⁻¹ * r) * 1) = 1
        have hcc : Polynomial.C c * Polynomial.C c⁻¹ = (1 : Polynomial K) := by
          rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one]
        calc Polynomial.C c * (f₂ a₁ + -Polynomial.C c⁻¹ * r * 1)
            = Polynomial.C c * f₂ a₁ - (Polynomial.C c * Polynomial.C c⁻¹) * r := by ring
          _ = Polynomial.C c * f₂ a₁ - 1 * r := by rw [hcc]
          _ = 1 := by simp [r]
    intro a; exact ⟨a • (a₁ + g • a₂), by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
  exact (Module.Invertible.free_iff_linearEquiv (R := A) (M := M)).mpr ⟨LinearEquiv.ofBijective ψ (Module.Invertible.bijective_of_surjective hψ_surj)⟩

/-! ### Part 3: Units of `K[X]`, `K[s, s⁻¹]`, `Chart2 K t`, and `P1Pic K ≃* Multiplicative ℤ` -/

private lemma poly_dvd_X_pow {K : Type u} [Field K] :
    ∀ (k : ℕ) (p q : Polynomial K), p * q = Polynomial.X ^ k →
      ∃ (c : Kˣ) (j : ℕ), p = Polynomial.C (c : K) * Polynomial.X ^ j := by
  intro k
  induction k with
  | zero =>
    intro p q h
    rw [pow_zero] at h
    obtain ⟨r, hr, hrp⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨q, h⟩)
    exact ⟨hr.unit, 0, by simp [← hrp]⟩
  | succ k ih =>
    intro p q h
    have hdvd : Polynomial.X ∣ p * q := by rw [h, pow_succ']; exact dvd_mul_right _ _
    rcases Polynomial.prime_X.dvd_or_dvd hdvd with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · have h' : p' * q = Polynomial.X ^ k := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
        calc Polynomial.X * (p' * q) = Polynomial.X * p' * q := by ring
          _ = Polynomial.X ^ (k + 1) := h
          _ = Polynomial.X * Polynomial.X ^ k := pow_succ' _ _
      obtain ⟨c, j, rfl⟩ := ih p' q h'
      exact ⟨c, j + 1, by rw [pow_succ']; ring⟩
    · have h' : p * q' = Polynomial.X ^ k := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
        calc Polynomial.X * (p * q') = p * (Polynomial.X * q') := by ring
          _ = Polynomial.X ^ (k + 1) := h
          _ = Polynomial.X * Polynomial.X ^ k := pow_succ' _ _
      exact ih p q' h'

private lemma T_nat_eq_pow {K : Type u} [Field K] (n : ℕ) :
    (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K) = LaurentPolynomial.T 1 ^ n := by
  simpa using (LaurentPolynomial.T_pow (R := K) n 1)

private lemma laurent_shift_poly {K : Type u} [Field K] (x : LaurentPolynomial K) :
    ∃ (n : ℕ) (p : Polynomial K), LaurentPolynomial.T (n : ℤ) * x = p.toLaurent := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨n1, p1, h1⟩ := hf
    obtain ⟨n2, p2, h2⟩ := hg
    refine ⟨n1 + n2, Polynomial.X ^ n2 * p1 + Polynomial.X ^ n1 * p2, ?_⟩
    push_cast
    rw [LaurentPolynomial.T_add, mul_add]
    have ha : LaurentPolynomial.T (n1 : ℤ) * LaurentPolynomial.T (n2 : ℤ) * f =
        (Polynomial.X ^ n2 * p1).toLaurent := by
      have hcomm : LaurentPolynomial.T (n1 : ℤ) * LaurentPolynomial.T (n2 : ℤ) * f =
          LaurentPolynomial.T (n2 : ℤ) * (LaurentPolynomial.T (n1 : ℤ) * f) := by ring
      rw [hcomm, h1, map_mul, map_pow, Polynomial.toLaurent_X, T_nat_eq_pow]
    have hb : LaurentPolynomial.T (n1 : ℤ) * LaurentPolynomial.T (n2 : ℤ) * g =
        (Polynomial.X ^ n1 * p2).toLaurent := by
      have hcomm : LaurentPolynomial.T (n1 : ℤ) * LaurentPolynomial.T (n2 : ℤ) * g =
          LaurentPolynomial.T (n1 : ℤ) * (LaurentPolynomial.T (n2 : ℤ) * g) := by ring
      rw [hcomm, h2, map_mul, map_pow, Polynomial.toLaurent_X, T_nat_eq_pow]
    rw [ha, hb, map_add]
  | single k a =>
    refine ⟨(-k).toNat, Polynomial.C a * Polynomial.X ^ ((k + (-k).toNat).toNat), ?_⟩
    have heq : LaurentPolynomial.T (↑(-k).toNat : ℤ) * AddMonoidAlgebra.single k a =
        LaurentPolynomial.C a * LaurentPolynomial.T (↑(-k).toNat + k) := by
      rw [show AddMonoidAlgebra.single k a = LaurentPolynomial.C a * LaurentPolynomial.T k by
        rw [LaurentPolynomial.single_eq_C_mul_T]]
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T _), mul_assoc, ← LaurentPolynomial.T_add]
    rw [heq, map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X, ← T_nat_eq_pow]
    congr 2; omega

private lemma laurent_unit_form {K : Type u} [Field K] (u : (LaurentPolynomial K)ˣ) :
    ∃ (c : Kˣ) (d : ℤ), (u : LaurentPolynomial K) = LaurentPolynomial.C (c : K) * LaurentPolynomial.T d := by
  obtain ⟨n, p, hp⟩ := laurent_shift_poly u.1
  obtain ⟨m, q, hq⟩ := laurent_shift_poly u.inv
  have hmul : (p * q).toLaurent = (Polynomial.X ^ (n + m)).toLaurent := by
    rw [map_mul, ← hp, ← hq]
    calc LaurentPolynomial.T (n : ℤ) * u.1 * (LaurentPolynomial.T (m : ℤ) * u.inv)
        = (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (m : ℤ)) * (u.1 * u.inv) := by ring
      _ = LaurentPolynomial.T ((n + m : ℕ) : ℤ) := by
          rw [u.val_inv, mul_one, ← LaurentPolynomial.T_add]; push_cast; rfl
      _ = (Polynomial.X ^ (n + m)).toLaurent := by
          rw [map_pow, Polynomial.toLaurent_X, ← T_nat_eq_pow]
  have hpq : p * q = Polynomial.X ^ (n + m) := Polynomial.toLaurent_injective hmul
  obtain ⟨c, j, rfl⟩ := poly_dvd_X_pow (n + m) p q hpq
  refine ⟨c, (j : ℤ) - (n : ℤ), ?_⟩
  calc u.1 = LaurentPolynomial.T (-(n : ℤ)) * (LaurentPolynomial.T (n : ℤ) * u.1) := by
        rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    _ = LaurentPolynomial.T (-(n : ℤ)) * (Polynomial.C (c : K) * Polynomial.X ^ j).toLaurent := by
        rw [hp]
    _ = LaurentPolynomial.C (c : K) * LaurentPolynomial.T ((j : ℤ) - (n : ℤ)) := by
        rw [map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X,
          ← T_nat_eq_pow, mul_left_comm, ← LaurentPolynomial.T_add]
        congr 2; omega

private lemma laurent_C_mul_T_eq {K : Type u} [Field K] {c₁ c₂ : Kˣ} {d₁ d₂ : ℤ}
    (h : LaurentPolynomial.C (c₁ : K) * LaurentPolynomial.T d₁ =
         LaurentPolynomial.C (c₂ : K) * LaurentPolynomial.T d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have h1 : (AddMonoidAlgebra.single d₁ (c₁ : K) : LaurentPolynomial K) =
      AddMonoidAlgebra.single d₂ (c₂ : K) := by
    simpa [LaurentPolynomial.single_eq_C_mul_T] using h
  have hd : d₁ = d₂ := by
    by_contra hne
    have := congrArg (fun f : LaurentPolynomial K => f.coeff d₁) h1
    rw [AddMonoidAlgebra.coeff_single_apply, if_pos rfl,
      AddMonoidAlgebra.coeff_single_apply, if_neg (Ne.symm hne)] at this
    exact c₁.ne_zero this
  subst hd
  have hc : (c₁ : K) = (c₂ : K) := by
    have := congrArg (fun f : LaurentPolynomial K => f.coeff d₁) h1
    rw [AddMonoidAlgebra.coeff_single_apply, if_pos rfl,
      AddMonoidAlgebra.coeff_single_apply, if_pos rfl] at this
    exact this
  exact ⟨Units.ext hc, rfl⟩

private noncomputable def laurentUnitsEquiv (K : Type u) [Field K] :
    (LaurentPolynomial K)ˣ ≃* Kˣ × Multiplicative ℤ :=
  let inv : Kˣ × Multiplicative ℤ →* (LaurentPolynomial K)ˣ :=
    { toFun := fun ⟨c, d⟩ =>
        { val := LaurentPolynomial.C (c : K) * LaurentPolynomial.T d.toAdd
          inv := LaurentPolynomial.C (c⁻¹ : K) * LaurentPolynomial.T (-d.toAdd)
          val_inv := by
            calc LaurentPolynomial.C (c : K) * LaurentPolynomial.T d.toAdd *
                  (LaurentPolynomial.C (c⁻¹ : K) * LaurentPolynomial.T (-d.toAdd))
                = LaurentPolynomial.C ((c : K) * (c⁻¹ : K)) *
                  (LaurentPolynomial.T d.toAdd * LaurentPolynomial.T (-d.toAdd)) := by
                  rw [map_mul]; ring
              _ = 1 := by
                  rw [mul_inv_cancel₀ c.ne_zero, map_one,
                    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          inv_val := by
            calc LaurentPolynomial.C (c⁻¹ : K) * LaurentPolynomial.T (-d.toAdd) *
                  (LaurentPolynomial.C (c : K) * LaurentPolynomial.T d.toAdd)
                = LaurentPolynomial.C ((c⁻¹ : K) * (c : K)) *
                  (LaurentPolynomial.T (-d.toAdd) * LaurentPolynomial.T d.toAdd) := by
                  rw [map_mul]; ring
              _ = 1 := by
                  rw [inv_mul_cancel₀ c.ne_zero, map_one,
                    ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one] }
      map_one' := by apply Units.ext; simp
      map_mul' := fun ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ => by
        apply Units.ext
        change LaurentPolynomial.C ((c₁ * c₂ : Kˣ) : K) * LaurentPolynomial.T (Multiplicative.toAdd (d₁ * d₂)) =
          (LaurentPolynomial.C (c₁ : K) * LaurentPolynomial.T d₁.toAdd) *
          (LaurentPolynomial.C (c₂ : K) * LaurentPolynomial.T d₂.toAdd)
        rw [Units.val_mul, map_mul, toAdd_mul, LaurentPolynomial.T_add]; ring }
  (MulEquiv.ofBijective inv ⟨
    fun ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ h => by
      obtain ⟨hc, hd⟩ := laurent_C_mul_T_eq (congrArg Units.val h)
      exact Prod.ext hc (Multiplicative.toAdd.injective hd),
    fun u => by
      obtain ⟨c, d, hd⟩ := laurent_unit_form u
      exact ⟨(c, Multiplicative.ofAdd d), Units.ext hd.symm⟩⟩).symm

private noncomputable def laurentDeg (K : Type u) [Field K] :
    (LaurentPolynomial K)ˣ →* Multiplicative ℤ :=
  (MonoidHom.snd Kˣ (Multiplicative ℤ)).comp (laurentUnitsEquiv K).toMonoidHom

private lemma laurentDeg_C_mul_T {K : Type u} [Field K] (c : Kˣ) (d : ℤ) (u : (LaurentPolynomial K)ˣ)
    (hu : u.1 = LaurentPolynomial.C (c : K) * LaurentPolynomial.T d) :
    laurentDeg K u = Multiplicative.ofAdd d := by
  have h1 : (laurentUnitsEquiv K).symm (c, Multiplicative.ofAdd d) = u := Units.ext hu.symm
  rw [laurentDeg, MonoidHom.comp_apply, ← h1]
  simp

private lemma laurentUnitsEquiv_eq {K : Type u} [Field K] (u : (LaurentPolynomial K)ˣ) :
    u.1 = LaurentPolynomial.C ((laurentUnitsEquiv K u).1 : K) *
      LaurentPolynomial.T (laurentUnitsEquiv K u).2.toAdd :=
  (congrArg Units.val ((laurentUnitsEquiv K).symm_apply_apply u)).symm

private lemma res0_02_units_deg {K : Type u} [Field K] (u : (Chart0 K)ˣ) :
    laurentDeg K (Units.map (res0_02 K).toMonoidHom u) = 1 := by
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hu : (Units.map (res0_02 K).toMonoidHom u).1 =
      LaurentPolynomial.C (hr.unit : K) * LaurentPolynomial.T 0 := by
    change res0_02 K u.1 = _; rw [← hru]; simp [res0_02]
  simpa using laurentDeg_C_mul_T hr.unit 0 _ hu

private lemma res1_12_units_deg {K : Type u} [Field K] (u : (Chart1 K)ˣ) :
    laurentDeg K (Units.map (res1_12 K).toMonoidHom u) = 1 :=
  res0_02_units_deg u

private lemma rev_units_deg {K : Type u} [Field K] (u : (Polynomial K)ˣ) :
    laurentDeg K
      (Units.map (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))).toMonoidHom u) = 1 := by
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hu : (Units.map (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))).toMonoidHom u).1 =
      LaurentPolynomial.C (hr.unit : K) * LaurentPolynomial.T 0 := by
    change Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) u.1 = _
    rw [← hru]; simp
  simpa using laurentDeg_C_mul_T hr.unit 0 _ hu

private lemma P1Coboundary_eq_ker {K : Type u} [Field K] :
    P1Coboundary K = (laurentDeg K).ker := by
  apply le_antisymm
  · rw [P1Coboundary, sup_le_iff]
    constructor
    · rintro _ ⟨u, rfl⟩; exact res0_02_units_deg u
    · rintro _ ⟨u, rfl⟩; exact rev_units_deg u
  · intro u hu
    have hdeg : (laurentUnitsEquiv K u).2 = 1 := hu
    have heq := laurentUnitsEquiv_eq u
    rw [hdeg, toAdd_one, LaurentPolynomial.T_zero, mul_one] at heq
    let c := (laurentUnitsEquiv K u).1
    refine Subgroup.mem_sup_left ⟨Units.map Polynomial.C.toMonoidHom c, ?_⟩
    apply Units.ext
    change res0_02 K (Polynomial.C (c : K)) = u.1
    rw [heq]; simp [res0_02]; rfl

private noncomputable def p1PicEquivZ (K : Type u) [Field K] : P1Pic K ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq (P1Coboundary_eq_ker (K := K))).trans
    (QuotientGroup.quotientKerEquivOfSurjective (laurentDeg K) fun d =>
      ⟨(laurentUnitsEquiv K).symm (1, d), by simp [laurentDeg]⟩)

private lemma laurent_isPID (K : Type u) [Field K] :
    IsPrincipalIdealRing (LaurentPolynomial K) := by
  refine ⟨fun I => ?_⟩
  let J : Ideal (Polynomial K) := I.comap Polynomial.toLaurent
  obtain ⟨p, hp⟩ := (inferInstance : IsPrincipalIdealRing (Polynomial K)).principal J
  refine ⟨p.toLaurent, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨n, q, hq⟩ := laurent_shift_poly x
    have hqJ : q ∈ J := by
      change q.toLaurent ∈ I
      rw [← hq]; exact I.mul_mem_left _ hx
    rw [hp, Ideal.mem_span_singleton] at hqJ
    obtain ⟨r, rfl⟩ := hqJ
    rw [Ideal.mem_span_singleton]
    refine ⟨LaurentPolynomial.T (-(n : ℤ)) * r.toLaurent, ?_⟩
    calc x = LaurentPolynomial.T (-(n : ℤ)) * (LaurentPolynomial.T (n : ℤ) * x) := by
          rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
      _ = LaurentPolynomial.T (-(n : ℤ)) * (p * r).toLaurent := by rw [hq]
      _ = p.toLaurent * (LaurentPolynomial.T (-(n : ℤ)) * r.toLaurent) := by rw [map_mul]; ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have hpJ : p ∈ J := by rw [hp]; exact Ideal.subset_span (Set.mem_singleton p)
    exact hpJ

private noncomputable def chart2NonzeroEquivLaurent (K : Type u) [Field K] {t : K} (ht : t ≠ 0) :
    Chart2 K t ≃ₐ[K] LaurentPolynomial K := by
  let J : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t}
  let fwd : Chart2 K t →ₐ[K] LaurentPolynomial K :=
    Ideal.Quotient.liftₐ J
      (MvPolynomial.aeval
        (![LaurentPolynomial.T 1, LaurentPolynomial.C t * LaurentPolynomial.T (-1)] :
          Fin 2 → LaurentPolynomial K))
      (by
        intro p hp; change p ∈ J at hp
        rw [show J = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t} from rfl,
          Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul]
        have h0 : (MvPolynomial.aeval
            (![LaurentPolynomial.T 1, LaurentPolynomial.C t * LaurentPolynomial.T (-1)] :
              Fin 2 → LaurentPolynomial K))
            (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t) = 0 := by
          simp only [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [mul_left_comm, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, mul_one]
          exact sub_self _
        rw [h0, zero_mul])
  let uJ : Chart2 K t := Ideal.Quotient.mk J (MvPolynomial.X 0)
  let vJ : Chart2 K t := Ideal.Quotient.mk J (MvPolynomial.X 1)
  have huv : uJ * vJ = algebraMap K (Chart2 K t) t := by
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk J (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let uu : (Chart2 K t)ˣ :=
    { val := uJ
      inv := algebraMap K (Chart2 K t) t⁻¹ * vJ
      val_inv := by
        calc uJ * (algebraMap K (Chart2 K t) t⁻¹ * vJ)
            = algebraMap K (Chart2 K t) t⁻¹ * (uJ * vJ) := by ring
          _ = algebraMap K (Chart2 K t) (t⁻¹ * t) := by rw [huv, map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ ht, map_one]
      inv_val := by
        calc algebraMap K (Chart2 K t) t⁻¹ * vJ * uJ
            = algebraMap K (Chart2 K t) t⁻¹ * (uJ * vJ) := by ring
          _ = algebraMap K (Chart2 K t) (t⁻¹ * t) := by rw [huv, map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ ht, map_one] }
  let invR : LaurentPolynomial K →+* Chart2 K t :=
    AddMonoidAlgebra.liftNCRingHom (algebraMap K (Chart2 K t)) (zpowHom uu)
      (fun _ _ => Commute.all _ _)
  let inv : LaurentPolynomial K →ₐ[K] Chart2 K t :=
    { toRingHom := invR
      commutes' := fun c => by
        change invR (AddMonoidAlgebra.single 0 c) = algebraMap K (Chart2 K t) c
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        change algebraMap K (Chart2 K t) c * ((uu ^ (0 : ℤ) : (Chart2 K t)ˣ) : Chart2 K t) = _
        simp }
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply AlgHom.ext; intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single n a =>
      have hC_a : fwd (inv (LaurentPolynomial.C a)) = LaurentPolynomial.C a := by
        have : LaurentPolynomial.C a = algebraMap K (LaurentPolynomial K) a := rfl
        rw [this, AlgHom.commutes, AlgHom.commutes]
      have hT_n : fwd (inv (LaurentPolynomial.T n)) = LaurentPolynomial.T n := by
        change fwd (invR (AddMonoidAlgebra.single n 1)) = LaurentPolynomial.T n
        rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
        change fwd ((uu ^ n : (Chart2 K t)ˣ) : Chart2 K t) = LaurentPolynomial.T n
        have hfwd_mk : ∀ q : MvPolynomial (Fin 2) K,
            fwd (Ideal.Quotient.mk J q) =
              MvPolynomial.aeval (![LaurentPolynomial.T 1, LaurentPolynomial.C t * LaurentPolynomial.T (-1)] :
                Fin 2 → LaurentPolynomial K) q := fun q => rfl
        have hfu : Units.map fwd.toRingHom.toMonoidHom uu =
            (laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1) := by
          apply Units.ext
          change fwd (Ideal.Quotient.mk J (MvPolynomial.X 0)) = LaurentPolynomial.C 1 * LaurentPolynomial.T 1
          rw [hfwd_mk]; simp
        have hz := congrArg (fun w : (LaurentPolynomial K)ˣ => w.1)
          ((map_zpow (Units.map fwd.toRingHom.toMonoidHom) uu n).trans (by rw [hfu]))
        exact hz.trans (by
          rw [← map_zpow, Prod.pow_def, one_zpow]
          change LaurentPolynomial.C (1 : K) *
            LaurentPolynomial.T (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n)) = LaurentPolynomial.T n
          simp [toAdd_zpow])
      change fwd (inv (AddMonoidAlgebra.single n a)) = AddMonoidAlgebra.single n a
      rw [LaurentPolynomial.single_eq_C_mul_T a n, map_mul, map_mul, hC_a, hT_n]
  · have hfwd_mk : ∀ q : MvPolynomial (Fin 2) K,
        fwd (Ideal.Quotient.mk J q) =
          MvPolynomial.aeval (![LaurentPolynomial.T 1, LaurentPolynomial.C t * LaurentPolynomial.T (-1)] :
            Fin 2 → LaurentPolynomial K) q := fun q => rfl
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change inv (fwd (Ideal.Quotient.mk J (MvPolynomial.X 0))) =
        Ideal.Quotient.mk J (MvPolynomial.X 0)
      rw [hfwd_mk]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
      change invR (LaurentPolynomial.T 1) = uJ
      rw [show LaurentPolynomial.T 1 = (AddMonoidAlgebra.single (1 : ℤ) (1 : K) : LaurentPolynomial K) from rfl,
        AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
      simp [zpowHom, uu]
    · change inv (fwd (Ideal.Quotient.mk J (MvPolynomial.X 1))) =
        Ideal.Quotient.mk J (MvPolynomial.X 1)
      rw [hfwd_mk]; simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons]
      change invR (LaurentPolynomial.C t * LaurentPolynomial.T (-1)) = vJ
      rw [map_mul]
      have hC : invR (LaurentPolynomial.C t) = algebraMap K (Chart2 K t) t := by
        rw [show LaurentPolynomial.C t = (AddMonoidAlgebra.single (0 : ℤ) t : LaurentPolynomial K) from rfl,
          AddMonoidAlgebra.liftNCRingHom_single]
        simp [zpowHom]
      have hTm1 : invR (LaurentPolynomial.T (-1)) = algebraMap K (Chart2 K t) t⁻¹ * vJ := by
        rw [show LaurentPolynomial.T (-1) = (AddMonoidAlgebra.single (-1 : ℤ) (1 : K) : LaurentPolynomial K) from rfl,
          AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
        simp [zpowHom, uu]
      rw [hC, hTm1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]

private lemma subsingleton_pic_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) [Subsingleton (CommRing.Pic S)] : Subsingleton (CommRing.Pic R) := by
  have hinj : Function.Injective (CommRing.Pic.mapRingHom e.toRingHom) := fun a b h => by
    have := congrArg (CommRing.Pic.mapRingHom e.symm.toRingHom) h
    rw [CommRing.Pic.mapRingHom_mapRingHom, CommRing.Pic.mapRingHom_mapRingHom] at this
    have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
    simpa [hc, CommRing.Pic.mapRingHom_id_apply] using this
  exact hinj.subsingleton

private lemma subsingleton_pic_chart2 (K : Type u) [Field K] (t : K) :
    Subsingleton (CommRing.Pic (Chart2 K t)) := by
  by_cases ht : t = 0
  · subst ht
    haveI : Subsingleton (CommRing.Pic (NodalSubring K)) := subsingleton_pic_nodal K
    exact subsingleton_pic_of_ringEquiv (chart2ZeroEquivNodal K).toRingEquiv
  · haveI : IsPrincipalIdealRing (LaurentPolynomial K) := laurent_isPID K
    haveI : Subsingleton (CommRing.Pic (LaurentPolynomial K)) := inferInstance
    exact subsingleton_pic_of_ringEquiv (chart2NonzeroEquivLaurent K ht).toRingEquiv

/-! ### Part 4: Normal form in `ConicRing K t`, `veroneseHom` injectivity, and `branch` maps -/

private lemma conic_normal_form (K : Type u) [Field K] (t : K) (r : ConicRing K t) :
    ∃ (p0 : Polynomial K) (px py : ℕ →₀ Polynomial K),
      r = Ideal.Quotient.mk (conicIdeal K t)
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p0 +
         px.sum (fun i p => MvPolynomial.X 0 ^ (i + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p) +
         py.sum (fun j q => MvPolynomial.X 1 ^ (j + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) q)) := by
  let xR : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 0)
  let yR : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 1)
  let zR : ConicRing K t := Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)
  have hxy : xR * yR = algebraMap K (ConicRing K t) t * zR ^ 2 := by
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk (conicIdeal K t)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 2 ^ 2) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let S : Submodule K (ConicRing K t) :=
    Submodule.span K (Set.range (fun k : ℕ => zR ^ k) ∪
      Set.range (fun p : ℕ × ℕ => xR ^ (p.1 + 1) * zR ^ p.2) ∪
      Set.range (fun p : ℕ × ℕ => yR ^ (p.1 + 1) * zR ^ p.2))
  have hmem_z : ∀ k, zR ^ k ∈ S := fun k => Submodule.subset_span (Or.inl (Or.inl ⟨k, rfl⟩))
  have hmem_x : ∀ i k, xR ^ (i + 1) * zR ^ k ∈ S :=
    fun i k => Submodule.subset_span (Or.inl (Or.inr ⟨(i, k), rfl⟩))
  have hmem_y : ∀ j k, yR ^ (j + 1) * zR ^ k ∈ S :=
    fun j k => Submodule.subset_span (Or.inr ⟨(j, k), rfl⟩)
  have hmon : ∀ a b c : ℕ, xR ^ a * yR ^ b * zR ^ c ∈ S := by
    intro a b c
    induction a generalizing b c with
    | zero =>
      cases b with
      | zero => simpa using hmem_z c
      | succ b => simpa using hmem_y b c
    | succ a ih =>
      cases b with
      | zero => simpa using hmem_x a c
      | succ b =>
        have : xR ^ (a + 1) * yR ^ (b + 1) * zR ^ c =
            t • (xR ^ a * yR ^ b * zR ^ (c + 2)) := by
          calc xR ^ (a + 1) * yR ^ (b + 1) * zR ^ c
              = (xR * yR) * (xR ^ a * yR ^ b * zR ^ c) := by ring
            _ = (algebraMap K (ConicRing K t) t * zR ^ 2) * (xR ^ a * yR ^ b * zR ^ c) := by
                rw [hxy]
            _ = algebraMap K (ConicRing K t) t * (xR ^ a * yR ^ b * zR ^ (c + 2)) := by ring
            _ = t • (xR ^ a * yR ^ b * zR ^ (c + 2)) := (Algebra.smul_def t _).symm
        rw [this]
        exact S.smul_mem t (ih b (c + 2))
  have hmem_all : r ∈ S := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial d a =>
      have : Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.monomial d a) =
          a • (xR ^ d 0 * yR ^ d 1 * zR ^ d 2) := by
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
          ← MvPolynomial.smul_eq_C_mul]
        rw [← Ideal.Quotient.mkₐ_eq_mk K (conicIdeal K t), map_smul, Ideal.Quotient.mkₐ_eq_mk]
        simp [xR, yR, zR, map_mul, map_pow]
      rw [this]
      exact S.smul_mem a (hmon (d 0) (d 1) (d 2))
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_all
  · rintro _ ((⟨k, rfl⟩ | ⟨⟨i, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact ⟨Polynomial.X ^ k, 0, 0, by simp [zR]⟩
    · exact ⟨0, Finsupp.single i (Polynomial.X ^ k), 0, by simp [xR, zR]⟩
    · exact ⟨0, 0, Finsupp.single j (Polynomial.X ^ k), by simp [yR, zR]⟩
  · exact ⟨0, 0, 0, by simp⟩
  · rintro _ _ _ _ ⟨p1, px1, py1, rfl⟩ ⟨p2, px2, py2, rfl⟩
    refine ⟨p1 + p2, px1 + px2, py1 + py2, ?_⟩
    rw [← map_add]; congr 1; rw [map_add]
    rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, mul_add])]
    rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, mul_add])]
    ring
  · rintro a _ _ ⟨p0, px, py, rfl⟩
    refine ⟨a • p0, px.mapRange (a • ·) (by simp), py.mapRange (a • ·) (by simp), ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]; congr 1
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    rw [map_smul, smul_add, smul_add, Finsupp.smul_sum, Finsupp.smul_sum]
    congr 1
    · congr 1; apply Finsupp.sum_congr; intro i _; rw [map_smul, mul_smul_comm]
    · apply Finsupp.sum_congr; intro j _; rw [map_smul, mul_smul_comm]

private lemma veronese_injective (K : Type u) [Field K] {t : K} (ht : t ≠ 0) :
    Function.Injective (veroneseHom K t) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p0, px, py, rfl⟩ := conic_normal_form K t r
  let evUV (p : Polynomial K) : MvPolynomial (Fin 2) K :=
    Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p
  have hterm0 : ∀ (p : Polynomial K) (d : Fin 2 →₀ ℕ),
      (evUV p).coeff d = if d 0 = d 1 then p.coeff (d 0) else 0 := by
    intro p d
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [evUV, map_add, MvPolynomial.coeff_add, hp, hq]
      split_ifs <;> simp
    | monomial n a =>
      have h1 : evUV (Polynomial.monomial n a) =
          MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 1 n) a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [evUV, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow]
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (by intro _; simp) (by intro _ _ _; rw [pow_add]),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
        rfl
      rw [h1, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases he : d 0 = d 1
      · rw [if_pos he]
        by_cases hn : n = d 0
        · subst hn
          have hd : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 0) = d := by
            ext i; fin_cases i <;> simp [he]
          simp [hd]
        · have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 n ≠ d := by
            intro hd; apply hn; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd; simpa using this
          simp [hne, hn]
      · rw [if_neg he]
        have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 n ≠ d := by
          intro hd; apply he
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hd
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hd
          simp at h0 h1; omega
        simp [hne]
  have hshift_x : ∀ (i : ℕ) (p : Polynomial K) (d : Fin 2 →₀ ℕ),
      ((MvPolynomial.C t * MvPolynomial.X 0 ^ 2) ^ (i + 1) * evUV p).coeff d =
        if d 0 = d 1 + 2 * (i + 1) then t ^ (i + 1) * p.coeff (d 1) else 0 := by
    intro i p d
    rw [mul_pow, ← map_pow, mul_assoc, MvPolynomial.coeff_C_mul]
    rw [show (MvPolynomial.X 0 ^ 2) ^ (i + 1) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (2 * (i + 1))) (1 : K) by
      rw [← pow_mul, MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp]
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : Finsupp.single (0 : Fin 2) (2 * (i + 1)) ≤ d
    · rw [if_pos hle, one_mul, hterm0]
      have h0 : (d - Finsupp.single (0 : Fin 2) (2 * (i + 1))) 0 = d 0 - 2 * (i + 1) := by simp
      have h1 : (d - Finsupp.single (0 : Fin 2) (2 * (i + 1))) 1 = d 1 := by simp
      have hd0 : 2 * (i + 1) ≤ d 0 := by simpa using hle 0
      rw [h0, h1]
      by_cases he : d 0 = d 1 + 2 * (i + 1)
      · rw [if_pos (by omega), if_pos he, show d 0 - 2 * (i + 1) = d 1 by omega]
      · rw [if_neg (by omega), if_neg he, mul_zero]
    · rw [if_neg hle, mul_zero]
      have hnot : d 0 ≠ d 1 + 2 * (i + 1) := by
        intro he; apply hle; intro j; fin_cases j <;> simp [he]
      rw [if_neg hnot]
  have hshift_y : ∀ (j : ℕ) (q : Polynomial K) (d : Fin 2 →₀ ℕ),
      ((MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ^ (j + 1) * evUV q).coeff d =
        if d 1 = d 0 + 2 * (j + 1) then q.coeff (d 0) else 0 := by
    intro j q d
    rw [show (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ^ (j + 1) =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (2 * (j + 1))) (1 : K) by
      rw [← pow_mul, MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp]
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : Finsupp.single (1 : Fin 2) (2 * (j + 1)) ≤ d
    · rw [if_pos hle, one_mul, hterm0]
      have h0 : (d - Finsupp.single (1 : Fin 2) (2 * (j + 1))) 0 = d 0 := by simp
      have h1 : (d - Finsupp.single (1 : Fin 2) (2 * (j + 1))) 1 = d 1 - 2 * (j + 1) := by simp
      have hd1 : 2 * (j + 1) ≤ d 1 := by simpa using hle 1
      rw [h0, h1]
      by_cases he : d 1 = d 0 + 2 * (j + 1)
      · rw [if_pos (by omega), if_pos he]
      · rw [if_neg (by omega), if_neg he]
    · rw [if_neg hle]
      have hnot : d 1 ≠ d 0 + 2 * (j + 1) := by
        intro he; apply hle; intro k; fin_cases k <;> simp [he]
      rw [if_neg hnot]
  have heval_eq : ∀ d : Fin 2 →₀ ℕ,
      (if d 0 = d 1 then p0.coeff (d 0) else 0) +
      px.sum (fun i p => if d 0 = d 1 + 2 * (i + 1) then t ^ (i + 1) * p.coeff (d 1) else 0) +
      py.sum (fun j q => if d 1 = d 0 + 2 * (j + 1) then q.coeff (d 0) else 0) = 0 := by
    intro d
    have h := congrArg (MvPolynomial.coeff d) hr
    have hv_mk : ∀ q : MvPolynomial (Fin 3) K,
        veroneseHom K t (Ideal.Quotient.mk (conicIdeal K t) q) =
          MvPolynomial.aeval (![MvPolynomial.C t * MvPolynomial.X 0 ^ 2,
            MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1] :
            Fin 3 → MvPolynomial (Fin 2) K) q := fun q => rfl
    have hver_p : ∀ p : Polynomial K,
        veroneseHom K t (Ideal.Quotient.mk (conicIdeal K t)
          (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p)) = evUV p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, evUV]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [evUV, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hL1 : veroneseHom K t (Ideal.Quotient.mk (conicIdeal K t) (algebraMap K (MvPolynomial (Fin 3) K) a)) =
            algebraMap K (MvPolynomial (Fin 2) K) a := by
          rw [← Ideal.Quotient.mkₐ_eq_mk K (conicIdeal K t), AlgHom.commutes, AlgHom.commutes]
        have hL2 : veroneseHom K t (Ideal.Quotient.mk (conicIdeal K t) (MvPolynomial.X 2)) =
            MvPolynomial.X 0 * MvPolynomial.X 1 := by
          rw [hv_mk]; simp
        rw [hL1, hL2]
    have hsimp : veroneseHom K t (Ideal.Quotient.mk (conicIdeal K t)
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p0 +
         px.sum (fun i p => MvPolynomial.X 0 ^ (i + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p) +
         py.sum (fun j q => MvPolynomial.X 1 ^ (j + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) q))) =
        evUV p0 +
        px.sum (fun i p => (MvPolynomial.C t * MvPolynomial.X 0 ^ 2) ^ (i + 1) * evUV p) +
        py.sum (fun j q => (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) K) ^ (j + 1) * evUV q) := by
      simp only [map_add, Finsupp.sum, map_sum, map_mul, map_pow, hver_p]
      congr 1
      · congr 1; apply Finset.sum_congr rfl; intro i _; congr 1; congr 1; rw [hv_mk]; simp
      · apply Finset.sum_congr rfl; intro j _; congr 1; congr 1; rw [hv_mk]; simp
    rw [hsimp] at h
    simp only [MvPolynomial.coeff_add, Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
      hterm0, hshift_x, hshift_y] at h
    exact h
  have hp0 : p0 = 0 := by
    ext k
    have h := heval_eq (Finsupp.single 0 k + Finsupp.single 1 k)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
      ↓reduceIte] at h
    have hx0 : px.sum (fun i p => if k = k + 2 * (i + 1) then t ^ (i + 1) * p.coeff k else 0) = 0 :=
      by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    have hy0 : py.sum (fun j q => if k = k + 2 * (j + 1) then q.coeff k else 0) = 0 :=
      by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    rw [hx0, hy0, add_zero, add_zero] at h
    exact h
  have hpx : px = 0 := by
    ext i k
    have h := heval_eq (Finsupp.single 0 (k + 2 * (i + 1)) + Finsupp.single 1 k)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h
    rw [if_neg (by omega), zero_add] at h
    have hy0 : py.sum (fun j q => if k = k + 2 * (i + 1) + 2 * (j + 1) then q.coeff (k + 2 * (i + 1)) else 0) = 0 :=
      by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    rw [hy0, add_zero] at h
    have hsum_single : px.sum (fun i' p =>
        if k + 2 * (i + 1) = k + 2 * (i' + 1) then t ^ (i' + 1) * p.coeff k else 0) =
        t ^ (i + 1) * (px i).coeff k := by
      rw [Finsupp.sum]
      by_cases hi : i ∈ px.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd hi hnot
      · rw [Finsupp.notMem_support_iff.mp hi]; simp only [Polynomial.coeff_zero, mul_zero]
        apply Finset.sum_eq_zero; intro i' hi'
        exact if_neg (by intro he; exact hi (by convert hi'; omega))
    rw [hsum_single] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  have hpy : py = 0 := by
    ext j k
    have h := heval_eq (Finsupp.single 0 k + Finsupp.single 1 (k + 2 * (j + 1)))
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h
    rw [if_neg (by omega), zero_add] at h
    have hx0 : px.sum (fun i p => if k = k + 2 * (j + 1) + 2 * (i + 1) then t ^ (i + 1) * p.coeff (k + 2 * (j + 1)) else 0) = 0 :=
      by rw [Finsupp.sum]; exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    rw [hx0, zero_add] at h
    have hsum_single : py.sum (fun j' q =>
        if k + 2 * (j + 1) = k + 2 * (j' + 1) then q.coeff k else 0) =
        (py j).coeff k := by
      rw [Finsupp.sum]
      by_cases hj : j ∈ py.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd hj hnot
      · rw [Finsupp.notMem_support_iff.mp hj]; simp only [Polynomial.coeff_zero]
        apply Finset.sum_eq_zero; intro j' hj'
        exact if_neg (by intro he; exact hj (by convert hj'; omega))
    rw [hsum_single] at h
    exact h
  simp [hp0, hpx, hpy]

private lemma branches_spec (K : Type u) [Field K] :
    Function.Surjective (branch0Hom K) ∧
    Function.Surjective (branch1Hom K) ∧
    RingHom.ker (branch0Hom K).toRingHom ⊓ RingHom.ker (branch1Hom K).toRingHom = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨Ideal.Quotient.mk (conicIdeal K 0)
      (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) K) p), ?_⟩
    change (MvPolynomial.aeval (![MvPolynomial.X 0, 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K))
      ((MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) K)) p) = p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1; fin_cases i <;> simp
  · intro p
    refine ⟨Ideal.Quotient.mk (conicIdeal K 0)
      (MvPolynomial.aeval (![MvPolynomial.X 1, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) K) p), ?_⟩
    change (MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 2) K))
      ((MvPolynomial.aeval (![MvPolynomial.X 1, MvPolynomial.X 2] : Fin 2 → MvPolynomial (Fin 3) K)) p) = p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1; fin_cases i <;> simp
  · rw [eq_bot_iff]
    intro r ⟨hr0, hr1⟩
    change branch0Hom K r = 0 at hr0
    change branch1Hom K r = 0 at hr1
    obtain ⟨p0, px, py, rfl⟩ := conic_normal_form K 0 r
    have hbr0 : branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0)
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p0 +
         px.sum (fun i p => MvPolynomial.X 0 ^ (i + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p) +
         py.sum (fun j q => MvPolynomial.X 1 ^ (j + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) q))) =
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p0 +
        px.sum (fun i p => MvPolynomial.X 0 ^ (i + 1) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p) := by
      have hb0_mk : ∀ q : MvPolynomial (Fin 3) K,
          branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0) q) =
            MvPolynomial.aeval (![MvPolynomial.X 0, 0, MvPolynomial.X 1] :
              Fin 3 → MvPolynomial (Fin 2) K) q := fun q => rfl
      have hp_br : ∀ p : Polynomial K,
          branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0)
            (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p)) =
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          have hL1 : branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0) (algebraMap K (MvPolynomial (Fin 3) K) a)) =
              algebraMap K (MvPolynomial (Fin 2) K) a := by
            rw [← Ideal.Quotient.mkₐ_eq_mk K (conicIdeal K 0), AlgHom.commutes, AlgHom.commutes]
          have hL2 : branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0) (MvPolynomial.X 2)) =
              MvPolynomial.X 1 := by
            rw [hb0_mk]; simp
          rw [hL1, hL2]
      simp only [map_add, Finsupp.sum, map_sum, map_mul, map_pow, hp_br]
      have hy0 : ∀ (j : ℕ) (q : Polynomial K), branch0Hom K (Ideal.Quotient.mk (conicIdeal K 0) (MvPolynomial.X 1)) ^ (j + 1) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) q = 0 := fun j q => by
        rw [hb0_mk]; simp [zero_pow (Nat.succ_ne_zero j)]
      rw [Finset.sum_eq_zero (fun j _ => hy0 j _), add_zero]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [hb0_mk]; simp
    have hbr1 : branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0)
        (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p0 +
         px.sum (fun i p => MvPolynomial.X 0 ^ (i + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p) +
         py.sum (fun j q => MvPolynomial.X 1 ^ (j + 1) *
           Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) q))) =
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p0 +
        py.sum (fun j q => MvPolynomial.X 0 ^ (j + 1) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) q) := by
      have hb1_mk : ∀ q : MvPolynomial (Fin 3) K,
          branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0) q) =
            MvPolynomial.aeval (![0, MvPolynomial.X 0, MvPolynomial.X 1] :
              Fin 3 → MvPolynomial (Fin 2) K) q := fun q => rfl
      have hp_br : ∀ p : Polynomial K,
          branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0)
            (Polynomial.aeval (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) p)) =
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p := fun p => by
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          have hL1 : branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0) (algebraMap K (MvPolynomial (Fin 3) K) a)) =
              algebraMap K (MvPolynomial (Fin 2) K) a := by
            rw [← Ideal.Quotient.mkₐ_eq_mk K (conicIdeal K 0), AlgHom.commutes, AlgHom.commutes]
          have hL2 : branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0) (MvPolynomial.X 2)) =
              MvPolynomial.X 1 := by
            rw [hb1_mk]; simp
          rw [hL1, hL2]
      simp only [map_add, Finsupp.sum, map_sum, map_mul, map_pow, hp_br]
      have hx0 : ∀ (i : ℕ) (p : Polynomial K), branch1Hom K (Ideal.Quotient.mk (conicIdeal K 0) (MvPolynomial.X 0)) ^ (i + 1) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p = 0 := fun i p => by
        rw [hb1_mk]; simp [zero_pow (Nat.succ_ne_zero i)]
      rw [Finset.sum_eq_zero (fun i _ => hx0 i _), add_zero]
      congr 1; apply Finset.sum_congr rfl; intro j _; rw [hb1_mk]; simp
    rw [hbr0] at hr0; rw [hbr1] at hr1
    have hcoeff0 : ∀ (p : Polynomial K) (d : Fin 2 →₀ ℕ),
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p).coeff d =
          if d 0 = 0 then p.coeff (d 1) else 0 := by
      intro p d
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add, hp, hq]; split_ifs <;> simp
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, show algebraMap K (MvPolynomial (Fin 2) K) a * MvPolynomial.X 1 ^ n =
            MvPolynomial.monomial (Finsupp.single 1 n) a by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; rfl,
          MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hd0 : d 0 = 0
        · rw [if_pos hd0]
          by_cases hn : n = d 1
          · subst hn
            have he : Finsupp.single (1 : Fin 2) (d 1) = d := by ext j; fin_cases j <;> simp [hd0]
            simp [he]
          · have hne : Finsupp.single (1 : Fin 2) n ≠ d := by
              intro he; apply hn; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) he; simpa using this
            have hne' : (0 : Fin 2 →₀ ℕ) + Finsupp.single (1 : Fin 2) n ≠ d := by simpa using hne
            simp [hne, Ne.symm hn]
        · rw [if_neg hd0]
          have hne : Finsupp.single (1 : Fin 2) n ≠ d := by
            intro he; apply hd0; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he; simpa using this.symm
          simp [hne]
    have hshift : ∀ (m : ℕ) (p : Polynomial K) (d : Fin 2 →₀ ℕ),
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m + 1) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) p).coeff d =
          if d 0 = m + 1 then p.coeff (d 1) else 0 := by
      intro m p d
      rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (m + 1) =
          MvPolynomial.monomial (Finsupp.single 0 (m + 1)) (1 : K) by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp]
      rw [MvPolynomial.coeff_monomial_mul']
      by_cases hle : Finsupp.single (0 : Fin 2) (m + 1) ≤ d
      · rw [if_pos hle, one_mul, hcoeff0]
        have h0 : (d - Finsupp.single (0 : Fin 2) (m + 1)) 0 = d 0 - (m + 1) := by simp
        have h1 : (d - Finsupp.single (0 : Fin 2) (m + 1)) 1 = d 1 := by simp
        have hle0 : m + 1 ≤ d 0 := by simpa using hle 0
        rw [h0, h1]
        by_cases hd0 : d 0 = m + 1
        · rw [if_pos (by omega), if_pos hd0]
        · rw [if_neg (by omega), if_neg hd0]
      · rw [if_neg hle]
        have hne : d 0 ≠ m + 1 := by intro hd0; apply hle; intro j; fin_cases j <;> simp [hd0]
        rw [if_neg hne]
    have hp0 : p0 = 0 := by
      ext k
      have h := congrArg (MvPolynomial.coeff (Finsupp.single 1 k)) hr0
      simp only [MvPolynomial.coeff_add, Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
        hcoeff0, hshift, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte] at h
      rw [Finset.sum_eq_zero (fun i _ => if_neg (by omega)), add_zero] at h
      exact h
    have hpx : px = 0 := by
      ext i k
      have h := congrArg (MvPolynomial.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 k)) hr0
      simp only [MvPolynomial.coeff_add, Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
        hcoeff0, hshift, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h
      rw [if_neg (by omega), zero_add] at h
      by_cases hi : i ∈ px.support
      · rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro i' _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd hi hnot
      · rw [Finsupp.notMem_support_iff.mp hi]; simp
    have hpy : py = 0 := by
      ext j k
      have h := congrArg (MvPolynomial.coeff (Finsupp.single 0 (j + 1) + Finsupp.single 1 k)) hr1
      simp only [MvPolynomial.coeff_add, Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
        hcoeff0, hshift, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h
      rw [if_neg (by omega), zero_add] at h
      by_cases hj : j ∈ py.support
      · rw [Finset.sum_eq_single j] at h
        · simpa using h
        · intro j' _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd hj hnot
      · rw [Finsupp.notMem_support_iff.mp hj]; simp
    simp [hp0, hpx, hpy]

/-! ### Part 5: `ConicPic K t ≃* ℤ` (`t ≠ 0`), `ConicPic K 0 ≃* ℤ × ℤ`, and non-injectivity -/

private lemma conicPic_nonzero_equiv_Z (K : Type u) [Field K] {t : K} (ht : t ≠ 0) :
    Nonempty (ConicPic K t ≃* Multiplicative ℤ) := by
  let degSum : ConicCocycle K t →* Multiplicative ℤ :=
    { toFun := fun g => laurentDeg K g.1.2.1 * laurentDeg K g.1.2.2
      map_one' := by simp
      map_mul' := fun a b => by
        change laurentDeg K (a.1.2.1 * b.1.2.1) * laurentDeg K (a.1.2.2 * b.1.2.2) = _
        rw [map_mul, map_mul, mul_mul_mul_comm] }
  let e2 := chart2NonzeroEquivLaurent K ht
  have hres02_012_C : ∀ c : K, res02_012 K t (LaurentPolynomial.C c) =
      algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C c) := fun c => by
    rw [res02_012, show LaurentPolynomial.C c = (AddMonoidAlgebra.single (0 : ℤ) c : LaurentPolynomial K) from rfl,
      AddMonoidAlgebra.liftNCRingHom_single]; simp [zpowHom]
  have hres12_012_C : ∀ c : K, res12_012 K t (LaurentPolynomial.C c) =
      algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C c) := fun c => by
    rw [res12_012, show LaurentPolynomial.C c = (AddMonoidAlgebra.single (0 : ℤ) c : LaurentPolynomial K) from rfl,
      AddMonoidAlgebra.liftNCRingHom_single]; simp [zpowHom]
  have hres02_012_T : ∀ n : ℤ, res02_012 K t (LaurentPolynomial.T n) =
      ((unitX012 K t ^ n : (Chart012 K t)ˣ) : Chart012 K t) := fun n => by
    rw [res02_012, show LaurentPolynomial.T n = (AddMonoidAlgebra.single n (1 : K) : LaurentPolynomial K) from rfl,
      AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]; simp [zpowHom]
  have hres12_012_T : ∀ n : ℤ, res12_012 K t (LaurentPolynomial.T n) =
      ((unitS012 K t ^ n : (Chart012 K t)ˣ) : Chart012 K t) := fun n => by
    rw [res12_012, show LaurentPolynomial.T n = (AddMonoidAlgebra.single n (1 : K) : LaurentPolynomial K) from rfl,
      AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]; simp [zpowHom]
  have hres2_02_T : ∀ (c : Kˣ) (k : ℤ),
      (Units.map (res2_02 K t).toMonoidHom
        (Units.map e2.symm.toRingHom.toMonoidHom ((laurentUnitsEquiv K).symm (c, Multiplicative.ofAdd k)))).1 =
        LaurentPolynomial.C (c : K) * LaurentPolynomial.T (-k) := by
    intro c k
    have hcomp : ∀ n : ℤ,
        res2_02 K t (e2.symm (LaurentPolynomial.T n)) = LaurentPolynomial.T (-n) := by
      intro n
      have h1 : res2_02 K t (e2.symm (LaurentPolynomial.T 1)) = LaurentPolynomial.T (-1) := by
        have hx0 : e2.symm (LaurentPolynomial.T 1) =
            Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
          apply e2.injective; rw [e2.apply_symm_apply]
          show LaurentPolynomial.T 1 = (MvPolynomial.aeval _ (MvPolynomial.X 0) : LaurentPolynomial K)
          simp
        rw [hx0]
        show MvPolynomial.eval₂Hom LaurentPolynomial.C _ (MvPolynomial.X 0) = _
        simp
      have hTm1 : Units.map ((res2_02 K t).comp e2.symm.toRingHom).toMonoidHom
          ((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1)) =
          (laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd (-1)) :=
        Units.ext (by
          change res2_02 K t (e2.symm (LaurentPolynomial.C 1 * LaurentPolynomial.T 1)) =
            LaurentPolynomial.C 1 * LaurentPolynomial.T (-1)
          rw [map_one, one_mul, one_mul, h1])
      have hz := congrArg (fun u : (LaurentPolynomial K)ˣ => u.1)
        ((map_zpow (Units.map ((res2_02 K t).comp e2.symm.toRingHom).toMonoidHom)
          ((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1)) n).trans (by rw [hTm1]))
      have hL : (((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1) ^ n : (LaurentPolynomial K)ˣ) :
          LaurentPolynomial K) = LaurentPolynomial.T n := by
        rw [← map_zpow, Prod.pow_def, one_zpow]
        change LaurentPolynomial.C (1 : K) *
          LaurentPolynomial.T (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n)) = LaurentPolynomial.T n
        rw [map_one, one_mul, toAdd_zpow]; simp
      have hR : (((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd (-1)) ^ n : (LaurentPolynomial K)ˣ) :
          LaurentPolynomial K) = LaurentPolynomial.T (-n) := by
        rw [← map_zpow, Prod.pow_def, one_zpow]
        change LaurentPolynomial.C (1 : K) *
          LaurentPolynomial.T (Multiplicative.toAdd ((Multiplicative.ofAdd (-1 : ℤ)) ^ n)) = LaurentPolynomial.T (-n)
        rw [map_one, one_mul, toAdd_zpow]; simp
      have hval : ∀ w : (LaurentPolynomial K)ˣ,
          (Units.map ((res2_02 K t).comp e2.symm.toRingHom).toMonoidHom w).1 =
            res2_02 K t (e2.symm w.1) := fun _ => rfl
      rw [hval, hL, hR] at hz
      exact hz
    change res2_02 K t (e2.symm (LaurentPolynomial.C (c : K) * LaurentPolynomial.T k)) = _
    rw [map_mul, map_mul, hcomp k]
    have hC : res2_02 K t (e2.symm (LaurentPolynomial.C (c : K))) = LaurentPolynomial.C (c : K) := by
      rw [show LaurentPolynomial.C (c : K) = algebraMap K (LaurentPolynomial K) (c : K) from rfl,
        e2.symm.commutes]
      change res2_02 K t (Ideal.Quotient.mk _ (MvPolynomial.C (c : K))) = _
      simp [res2_02]
    rw [hC]
  have hres2_12_T : ∀ (c : Kˣ) (k : ℤ),
      (Units.map (res2_12 K t).toMonoidHom
        (Units.map e2.symm.toRingHom.toMonoidHom ((laurentUnitsEquiv K).symm (c, Multiplicative.ofAdd k)))).1 =
        LaurentPolynomial.C ((c : K) * t ^ k) * LaurentPolynomial.T k := by
    intro c k
    have hcomp : ∀ n : ℤ,
        res2_12 K t (e2.symm (LaurentPolynomial.T n)) = LaurentPolynomial.C (t ^ n) * LaurentPolynomial.T n := by
      intro n
      have h1 : res2_12 K t (e2.symm (LaurentPolynomial.T 1)) =
          LaurentPolynomial.C t * LaurentPolynomial.T 1 := by
        have hx0 : e2.symm (LaurentPolynomial.T 1) =
            Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
          apply e2.injective; rw [e2.apply_symm_apply]
          show LaurentPolynomial.T 1 = (MvPolynomial.aeval _ (MvPolynomial.X 0) : LaurentPolynomial K)
          simp
        rw [hx0]
        show MvPolynomial.eval₂Hom LaurentPolynomial.C _ (MvPolynomial.X 0) = _
        simp
      let tu : Kˣ := Units.mk0 t ht
      have hTm1 : Units.map ((res2_12 K t).comp e2.symm.toRingHom).toMonoidHom
          ((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1)) =
          (laurentUnitsEquiv K).symm (tu, Multiplicative.ofAdd 1) :=
        Units.ext (by
          change res2_12 K t (e2.symm (LaurentPolynomial.C 1 * LaurentPolynomial.T 1)) =
            LaurentPolynomial.C t * LaurentPolynomial.T 1
          rw [map_one, one_mul, h1])
      have hz := congrArg (fun u : (LaurentPolynomial K)ˣ => u.1)
        ((map_zpow (Units.map ((res2_12 K t).comp e2.symm.toRingHom).toMonoidHom)
          ((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1)) n).trans (by rw [hTm1]))
      have hL : (((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd 1) ^ n : (LaurentPolynomial K)ˣ) :
          LaurentPolynomial K) = LaurentPolynomial.T n := by
        rw [← map_zpow, Prod.pow_def, one_zpow]
        change LaurentPolynomial.C (1 : K) *
          LaurentPolynomial.T (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n)) = LaurentPolynomial.T n
        rw [map_one, one_mul, toAdd_zpow]; simp
      have hR : (((laurentUnitsEquiv K).symm (tu, Multiplicative.ofAdd 1) ^ n : (LaurentPolynomial K)ˣ) :
          LaurentPolynomial K) = LaurentPolynomial.C (t ^ n) * LaurentPolynomial.T n := by
        rw [← map_zpow, Prod.pow_def]
        change LaurentPolynomial.C ((tu ^ n : Kˣ) : K) *
          LaurentPolynomial.T (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n)) = _
        rw [Units.val_zpow_eq_zpow_val, toAdd_zpow]; simp [tu]
      have hval : ∀ w : (LaurentPolynomial K)ˣ,
          (Units.map ((res2_12 K t).comp e2.symm.toRingHom).toMonoidHom w).1 =
            res2_12 K t (e2.symm w.1) := fun _ => rfl
      rw [hval, hL, hR] at hz
      exact hz
    change res2_12 K t (e2.symm (LaurentPolynomial.C (c : K) * LaurentPolynomial.T k)) = _
    rw [map_mul, map_mul, hcomp k]
    have hC : res2_12 K t (e2.symm (LaurentPolynomial.C (c : K))) = LaurentPolynomial.C (c : K) := by
      rw [show LaurentPolynomial.C (c : K) = algebraMap K (LaurentPolynomial K) (c : K) from rfl,
        e2.symm.commutes]
      change res2_12 K t (Ideal.Quotient.mk _ (MvPolynomial.C (c : K))) = _
      simp [res2_12]
    rw [hC, ← mul_assoc, ← map_mul]
  have hcob_eq : ConicCoboundary K t = degSum.ker := by
    apply le_antisymm
    · rintro g ⟨u₀, u₁, u₂, _, h02, h12⟩
      change laurentDeg K g.1.2.1 * laurentDeg K g.1.2.2 = 1
      rw [h02, h12, map_mul, map_mul, map_inv, map_inv, res0_02_units_deg, res1_12_units_deg,
        one_mul, one_mul]
      let w := laurentUnitsEquiv K (Units.map e2.toRingHom.toMonoidHom u₂)
      have hu2 : u₂ = Units.map e2.symm.toRingHom.toMonoidHom
          ((laurentUnitsEquiv K).symm (w.1, Multiplicative.ofAdd w.2.toAdd)) := by
        apply Units.ext
        have := congrArg Units.val ((laurentUnitsEquiv K).symm_apply_apply
          (Units.map e2.toRingHom.toMonoidHom u₂))
        simpa [w] using (congrArg e2.symm this).symm
      rw [hu2]
      have hd02 := laurentDeg_C_mul_T w.1 (-w.2.toAdd) _ (hres2_02_T w.1 w.2.toAdd)
      let ct : Kˣ := Units.mk0 ((w.1 : K) * t ^ w.2.toAdd) (mul_ne_zero w.1.ne_zero (zpow_ne_zero _ ht))
      have hd12 := laurentDeg_C_mul_T ct w.2.toAdd _ (hres2_12_T w.1 w.2.toAdd)
      rw [hd02, hd12, ← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add]
      simp
    · intro g hg
      have hsum : (laurentDeg K g.1.2.1).toAdd + (laurentDeg K g.1.2.2).toAdd = 0 := by
        have := congrArg Multiplicative.toAdd hg
        simpa [degSum, toAdd_mul] using this
      let w1 := laurentUnitsEquiv K g.1.2.1
      let w2 := laurentUnitsEquiv K g.1.2.2
      let k : ℤ := w1.2.toAdd
      have hw2 : w2.2.toAdd = -k := by have : w1.2.toAdd + w2.2.toAdd = 0 := hsum; omega
      let c1 : Kˣ := w1.1
      let c2 : Kˣ := w2.1
      let u₀ : (Chart0 K)ˣ := Units.map Polynomial.C.toMonoidHom c1
      let u₁ : (Chart1 K)ˣ := Units.map Polynomial.C.toMonoidHom
        (c2 * Units.mk0 (t ^ k) (zpow_ne_zero _ ht))
      let u₂ : (Chart2 K t)ˣ := Units.map e2.symm.toRingHom.toMonoidHom
        ((laurentUnitsEquiv K).symm (1, Multiplicative.ofAdd k))
      have h02 : g.1.2.1 =
          Units.map (res0_02 K).toMonoidHom u₀ * (Units.map (res2_02 K t).toMonoidHom u₂)⁻¹ := by
        apply Units.ext
        have hL : g.1.2.1.1 = LaurentPolynomial.C (c1 : K) * LaurentPolynomial.T k :=
          laurentUnitsEquiv_eq g.1.2.1
        have hR1 : (Units.map (res0_02 K).toMonoidHom u₀).1 = LaurentPolynomial.C (c1 : K) := by
          simp [u₀, res0_02]
        have hR2 : (Units.map (res2_02 K t).toMonoidHom u₂).1 = LaurentPolynomial.T (-k) := by
          have := hres2_02_T 1 k; simpa [u₂] using this
        have hR2inv : ((Units.map (res2_02 K t).toMonoidHom u₂)⁻¹).1 = LaurentPolynomial.T k := by
          apply mul_left_cancel₀ (show (Units.map (res2_02 K t).toMonoidHom u₂).1 ≠ 0 from Units.ne_zero _)
          rw [Units.mul_inv, hR2, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
        rw [hL, Units.val_mul, hR1, hR2inv]
      have h12 : g.1.2.2 =
          Units.map (res1_12 K).toMonoidHom u₁ * (Units.map (res2_12 K t).toMonoidHom u₂)⁻¹ := by
        apply Units.ext
        have hL : g.1.2.2.1 = LaurentPolynomial.C (c2 : K) * LaurentPolynomial.T (-k) := by
          have := laurentUnitsEquiv_eq g.1.2.2
          rw [show (laurentUnitsEquiv K g.1.2.2).2.toAdd = -k from hw2] at this
          exact this
        have hR1 : (Units.map (res1_12 K).toMonoidHom u₁).1 =
            LaurentPolynomial.C ((c2 : K) * t ^ k) := by
          simp [u₁, res1_12]
        have hR2 : (Units.map (res2_12 K t).toMonoidHom u₂).1 =
            LaurentPolynomial.C (t ^ k) * LaurentPolynomial.T k := by
          have := hres2_12_T 1 k; simpa [u₂] using this
        have hR2inv : ((Units.map (res2_12 K t).toMonoidHom u₂)⁻¹).1 =
            LaurentPolynomial.C ((t ^ k)⁻¹) * LaurentPolynomial.T (-k) := by
          apply mul_left_cancel₀ (show (Units.map (res2_12 K t).toMonoidHom u₂).1 ≠ 0 from Units.ne_zero _)
          rw [Units.mul_inv, hR2]
          symm
          calc LaurentPolynomial.C (t ^ k) * LaurentPolynomial.T k *
                (LaurentPolynomial.C ((t ^ k)⁻¹) * LaurentPolynomial.T (-k))
              = LaurentPolynomial.C (t ^ k * (t ^ k)⁻¹) *
                (LaurentPolynomial.T k * LaurentPolynomial.T (-k)) := by rw [map_mul]; ring
            _ = 1 := by
                rw [mul_inv_cancel₀ (zpow_ne_zero _ ht), map_one, ← LaurentPolynomial.T_add,
                  add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
        rw [hL, Units.val_mul, hR1, hR2inv, ← mul_assoc, ← map_mul, mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero _ ht), mul_one]
      have h01 : g.1.1 =
          Units.map (res0_01 K t).toMonoidHom u₀ * (Units.map (res1_01 K t).toMonoidHom u₁)⁻¹ := by
        have hcoc : Units.map (RingHom.id (Chart012 K t)).toMonoidHom g.1.1 *
            Units.map (res12_012 K t).toMonoidHom g.1.2.2 =
            Units.map (res02_012 K t).toMonoidHom g.1.2.1 := g.2
        have h1 : g.1.1 = Units.map (res02_012 K t).toMonoidHom g.1.2.1 *
            (Units.map (res12_012 K t).toMonoidHom g.1.2.2)⁻¹ :=
          eq_mul_inv_of_mul_eq (by simpa using hcoc)
        rw [h1, h02, h12]
        have he0 : Units.map (res02_012 K t).toMonoidHom (Units.map (res0_02 K).toMonoidHom u₀) =
            Units.map (res0_01 K t).toMonoidHom u₀ := by
          apply Units.ext
          change res02_012 K t (res0_02 K (Polynomial.C (c1 : K))) =
            algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C (c1 : K))
          rw [show res0_02 K (Polynomial.C (c1 : K)) = LaurentPolynomial.C (c1 : K) by simp [res0_02],
            hres02_012_C]
        have he1 : Units.map (res12_012 K t).toMonoidHom (Units.map (res1_12 K).toMonoidHom u₁) =
            Units.map (res1_01 K t).toMonoidHom u₁ := by
          apply Units.ext
          change res12_012 K t (res1_12 K (Polynomial.C ((c2 : K) * t ^ k))) =
            res1_01 K t (Polynomial.C ((c2 : K) * t ^ k))
          rw [show res1_12 K (Polynomial.C ((c2 : K) * t ^ k)) =
              LaurentPolynomial.C ((c2 : K) * t ^ k) by simp [res1_12],
            hres12_012_C]
          simp [res1_01]
        have he2 : Units.map (res12_012 K t).toMonoidHom (Units.map (res2_12 K t).toMonoidHom u₂) =
            Units.map (res02_012 K t).toMonoidHom (Units.map (res2_02 K t).toMonoidHom u₂) := by
          apply Units.ext
          have hr2_12C : ∀ c : K, res2_12 K t (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
              LaurentPolynomial.C c := fun c => by simp [res2_12]
          have hr2_02C : ∀ c : K, res2_02 K t (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
              LaurentPolynomial.C c := fun c => by simp [res2_02]
          have hr2_12_0 : res2_12 K t (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
              LaurentPolynomial.C t * LaurentPolynomial.T 1 := by simp [res2_12]
          have hr2_12_1 : res2_12 K t (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
              LaurentPolynomial.T (-1) := by simp [res2_12]
          have hr2_02_0 : res2_02 K t (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
              LaurentPolynomial.T (-1) := by simp [res2_02]
          have hr2_02_1 : res2_02 K t (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
              LaurentPolynomial.C t * LaurentPolynomial.T 1 := by simp [res2_02]
          have hl : (res12_012 K t).comp (res2_12 K t) = (res02_012 K t).comp (res2_02 K t) := by
            apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
            · intro c
              simp only [RingHom.comp_apply]
              rw [hr2_12C, hr2_02C, hres12_012_C, hres02_012_C]
            · intro i; fin_cases i
              · simp only [Fin.zero_eta, Fin.isValue, RingHom.comp_apply]
                rw [hr2_12_0, hr2_02_0, map_mul, hres12_012_C, hres12_012_T, hres02_012_T,
                  zpow_one, zpow_neg_one]; rfl
              · simp only [Fin.mk_one, Fin.isValue, RingHom.comp_apply]
                rw [hr2_12_1, hr2_02_1, map_mul, hres12_012_T, hres02_012_C, hres02_012_T,
                  zpow_one, zpow_neg_one]
                change algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t * Polynomial.X) =
                  algebraMap (Polynomial K) (Chart012 K t) (Polynomial.C t) *
                  algebraMap (Polynomial K) (Chart012 K t) Polynomial.X
                rw [map_mul]
          exact congrArg (fun f : Chart2 K t →+* Chart012 K t => f u₂.1) hl
        simp only [map_mul, map_inv, he0, he1, he2]; group
      exact ⟨u₀, u₁, u₂, h01, h02, h12⟩
  have hsurj : Function.Surjective degSum := fun d => by
    let g02 : (Chart02 K)ˣ := (laurentUnitsEquiv K).symm (1, d)
    let g01 : (Chart01 K t)ˣ := Units.map (res02_012 K t).toMonoidHom g02
    have hmem : (g01, g02, (1 : (Chart12 K)ˣ)) ∈ ConicCocycle K t := by
      change Units.map (RingHom.id (Chart012 K t)).toMonoidHom g01 *
        Units.map (res12_012 K t).toMonoidHom 1 = Units.map (res02_012 K t).toMonoidHom g02
      simp [g01]
    exact ⟨⟨(g01, g02, 1), hmem⟩, by simp [degSum, g02, laurentDeg]⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hcob_eq).trans
    (QuotientGroup.quotientKerEquivOfSurjective degSum hsurj)⟩

private lemma conicPic_zero_equiv_Z2 (K : Type u) [Field K] :
    Function.Bijective (normPullback K) ∧
    Nonempty (ConicPic K 0 ≃* Multiplicative (ℤ × ℤ)) := by
  haveI hsub : Subsingleton (Chart01 K 0) :=
    subsingleton_of_zero_eq_one (by
      have h := IsLocalization.Away.mul_invSelf (S := Chart01 K 0)
        (Polynomial.C (0 : K) * Polynomial.X : Polynomial K)
      simp only [map_zero, zero_mul] at h
      exact h)
  have hbij : Function.Bijective (normPullback K) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro q hq
      induction q using QuotientGroup.induction_on with | H g =>
      have h1 : (QuotientGroup.mk g.1.2.1 : P1Pic K) = 1 := congrArg Prod.fst hq
      have h2 : (QuotientGroup.mk g.1.2.2 : P1Pic K) = 1 := congrArg Prod.snd hq
      rw [QuotientGroup.eq_one_iff, P1Coboundary_eq_ker] at h1 h2
      have he1 := laurentUnitsEquiv_eq g.1.2.1
      have he2 := laurentUnitsEquiv_eq g.1.2.2
      rw [show (laurentUnitsEquiv K g.1.2.1).2 = 1 from h1, toAdd_one, LaurentPolynomial.T_zero, mul_one] at he1
      rw [show (laurentUnitsEquiv K g.1.2.2).2 = 1 from h2, toAdd_one, LaurentPolynomial.T_zero, mul_one] at he2
      rw [QuotientGroup.eq_one_iff]
      refine ⟨Units.map Polynomial.C.toMonoidHom (laurentUnitsEquiv K g.1.2.1).1,
        Units.map Polynomial.C.toMonoidHom (laurentUnitsEquiv K g.1.2.2).1, 1, ?_, ?_, ?_⟩
      · exact Units.ext (Subsingleton.elim _ _)
      · apply Units.ext; rw [he1]; simp [res0_02]
      · apply Units.ext; rw [he2]; simp [res1_12]
    · rintro ⟨q1, q2⟩
      induction q1 using QuotientGroup.induction_on with | H u1 =>
      induction q2 using QuotientGroup.induction_on with | H u2 =>
      exact ⟨QuotientGroup.mk ⟨(1, u1, u2), Units.ext (Subsingleton.elim _ _)⟩, rfl⟩
  let eProd : P1Pic K × P1Pic K ≃* Multiplicative (ℤ × ℤ) :=
    ((MulEquiv.prodCongr (p1PicEquivZ K) (p1PicEquivZ K)).trans
      { toFun := fun ⟨a, b⟩ => Multiplicative.ofAdd (a.toAdd, b.toAdd)
        invFun := fun p => (Multiplicative.ofAdd p.toAdd.1, Multiplicative.ofAdd p.toAdd.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl })
  exact ⟨hbij, ⟨(MulEquiv.ofBijective (normPullback K) hbij).trans eProd⟩⟩

private lemma no_inj_Z2_to_Z (φ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ) :
    ¬ Function.Injective φ := by
  intro hinj
  let a : ℤ := (φ (Multiplicative.ofAdd (1, 0))).toAdd
  let b : ℤ := (φ (Multiplicative.ofAdd (0, 1))).toAdd
  by_cases ha : a = 0
  · have h1 : φ (Multiplicative.ofAdd (1, 0)) = φ 1 := by
      apply Multiplicative.toAdd.injective; simp [a, ha]
    have := congrArg (fun x => (Multiplicative.toAdd x).1) (hinj h1)
    norm_num at this
  · let v : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (b, -a)
    have hpow : v = Multiplicative.ofAdd (1, 0) ^ b * Multiplicative.ofAdd (0, 1) ^ (-a) := by
      apply Multiplicative.toAdd.injective; simp [v, toAdd_mul, toAdd_zpow]
    have hv1 : φ v = φ 1 := by
      rw [hpow, map_mul, map_zpow, map_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_zpow, toAdd_zpow, map_one, toAdd_one]
      change b * a + (-a) * b = 0
      ring
    have := congrArg (fun x => (Multiplicative.toAdd x).2) (hinj hv1)
    simp [v] at this
    exact ha this

end MO108434

theorem OMA.solution : type_of% @OMA.S_mo_108434.main := by
  intro K _
  have hP1 : Nonempty (P1Pic K ≃* Multiplicative ℤ) := ⟨MO108434.p1PicEquivZ K⟩
  have hZ0 := MO108434.conicPic_zero_equiv_Z2 K
  refine ⟨?_, hP1, ?_, ?_, ?_⟩
  · intro t
    exact ⟨⟨MO108434.dehom0Equiv K t⟩, ⟨MO108434.dehom1Equiv K t⟩, ⟨MO108434.dehom2Equiv K t⟩,
      inferInstance, inferInstance, MO108434.subsingleton_pic_chart2 K t⟩
  · intro t ht
    obtain ⟨eZt⟩ := MO108434.conicPic_nonzero_equiv_Z K ht
    exact ⟨MO108434.veronese_injective K ht, ⟨eZt.trans (MO108434.p1PicEquivZ K).symm⟩, ⟨eZt⟩⟩
  · obtain ⟨hs0, hs1, hker⟩ := MO108434.branches_spec K
    exact ⟨hs0, hs1, hker, hZ0.1, hZ0.2⟩
  · intro t ht
    obtain ⟨eZt⟩ := MO108434.conicPic_nonzero_equiv_Z K ht
    obtain ⟨eZ0⟩ := hZ0.2
    have hno : ¬ ∃ φ : ConicPic K 0 →* ConicPic K t, Function.Injective φ := by
      rintro ⟨φ, hφ⟩
      let ψ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
        eZt.toMonoidHom.comp (φ.comp eZ0.symm.toMonoidHom)
      exact MO108434.no_inj_Z2_to_Z ψ (eZt.injective.comp (hφ.comp eZ0.symm.injective))
    exact ⟨hno, ⟨fun iso => hno ⟨iso.toMonoidHom, iso.injective⟩⟩⟩
