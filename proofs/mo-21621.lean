import OMAStatements.S_mo_21621
import Mathlib

-- Problem: Obstructions for reduced embedded deformation of Artinian rings
-- Source: https://mathoverflow.net/questions/21621
-- Credit: @yhay81

open OMA.S_mo_21621

private lemma antidiagonal_single_mem {i : Fin 2} {n : ℕ} {a b : Fin 2 →₀ ℕ}
    (h : a + b = Finsupp.single i n) :
    a = Finsupp.single i (a i) ∧ b = Finsupp.single i (b i) ∧ a i + b i = n := by
  have hi : a i + b i = n := by
    have := congrFun (congrArg DFunLike.coe h) i
    simpa using this
  have hother : ∀ j : Fin 2, j ≠ i → a j = 0 ∧ b j = 0 := by
    intro j hj
    have := congrFun (congrArg DFunLike.coe h) j
    simp [Finsupp.single_eq_of_ne hj] at this
    exact this
  refine ⟨?_, ?_, hi⟩
  · ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Finsupp.single_eq_of_ne hj, (hother j hj).1]
  · ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Finsupp.single_eq_of_ne hj, (hother j hj).2]

private lemma coeff_single_mul_ps {k : Type*} [Field k] (i : Fin 2) (n : ℕ)
    (f g : MvPowerSeries (Fin 2) k) :
    MvPowerSeries.coeff (Finsupp.single i n) (f * g) =
      PowerSeries.coeff n
        ((PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single i m) f) *
         (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single i m) g)) := by
  rw [MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ => (p.1 i, p.2 i)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    exact (antidiagonal_single_mem hp).2.2
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
    have h1 := antidiagonal_single_mem hp1
    have h2 := antidiagonal_single_mem hp2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by rw [h1.1, h2.1, heq.1]) (by rw [h1.2.1, h2.2.1, heq.2])
  · intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    refine ⟨(Finsupp.single i q.1, Finsupp.single i q.2), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add, hq]
    · simp
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := antidiagonal_single_mem hp
    simp only [PowerSeries.coeff_mk]
    rw [← h.1, ← h.2.1]

private lemma psProj_mem {k : Type*} [Field k] (f : MvPowerSeries (Fin 2) k) :
    (PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single 0 n) f,
     PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single 1 n) f) ∈ nodeSubalgebra k := by
  change PowerSeries.constantCoeff _ = PowerSeries.constantCoeff _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finsupp.single_zero, Finsupp.single_zero]

private noncomputable def psProjHom {k : Type*} [Field k] :
    MvPowerSeries (Fin 2) k →ₐ[k] nodeSubalgebra k where
  toFun f := ⟨(PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single 0 n) f,
               PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single 1 n) f),
              psProj_mem f⟩
  map_one' := Subtype.ext (Prod.ext
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) 1) =
        PowerSeries.coeff n (1 : PowerSeries k)
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPowerSeries.coeff_one]; simp)
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) 1) =
        PowerSeries.coeff n (1 : PowerSeries k)
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPowerSeries.coeff_one]; simp))
  map_mul' f g := Subtype.ext (Prod.ext
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) (f * g)) =
        PowerSeries.coeff n ((PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) f) *
          (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) g))
      rw [PowerSeries.coeff_mk]
      exact coeff_single_mul_ps 0 n f g)
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) (f * g)) =
        PowerSeries.coeff n ((PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) f) *
          (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) g))
      rw [PowerSeries.coeff_mk]
      exact coeff_single_mul_ps 1 n f g))
  map_zero' := Subtype.ext (Prod.ext
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) 0) = 0
      rw [PowerSeries.coeff_mk, map_zero])
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) 0) = 0
      rw [PowerSeries.coeff_mk, map_zero]))
  map_add' f g := Subtype.ext (Prod.ext
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) (f + g)) =
        PowerSeries.coeff n (PowerSeries.mk (fun m => MvPowerSeries.coeff (Finsupp.single 0 m) f) +
          PowerSeries.mk (fun m => MvPowerSeries.coeff (Finsupp.single 0 m) g))
      rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk])
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) (f + g)) =
        PowerSeries.coeff n (PowerSeries.mk (fun m => MvPowerSeries.coeff (Finsupp.single 1 m) f) +
          PowerSeries.mk (fun m => MvPowerSeries.coeff (Finsupp.single 1 m) g))
      rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]))
  commutes' c := Subtype.ext (Prod.ext
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) (MvPowerSeries.C c)) =
        PowerSeries.coeff n (PowerSeries.C c)
      rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_C, PowerSeries.coeff_C]; simp)
    (by
      ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) (MvPowerSeries.C c)) =
        PowerSeries.coeff n (PowerSeries.C c)
      rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_C, PowerSeries.coeff_C]; simp))

private lemma nodalPS_equiv {k : Type*} [Field k] :
    ∃ e : NodalPowerSeries k ≃ₐ[k] nodeSubalgebra k,
      e (tPS k) = ⟨(PowerSeries.X, -PowerSeries.X), by
        change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
          PowerSeries.constantCoeff (-PowerSeries.X)
        rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]⟩ := by
  let Φ := psProjHom (k := k)
  have hsingle_ne : ∀ (a b : Fin 2) (n : ℕ), a ≠ b →
      Finsupp.single a n ≠ Finsupp.single b 1 := by
    intro a b n hab he
    have := congrFun (congrArg DFunLike.coe he) b
    simp [Finsupp.single_eq_of_ne (Ne.symm hab)] at this
  have hsingle_eq_iff : ∀ (a : Fin 2) (n : ℕ),
      Finsupp.single a n = Finsupp.single a 1 ↔ n = 1 := by
    intro a n; constructor
    · intro he; have := congrFun (congrArg DFunLike.coe he) a; simpa using this
    · rintro rfl; rfl
  have hX0 : (Φ (MvPowerSeries.X 0)).1 = (PowerSeries.X, 0) := by
    apply Prod.ext
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) (MvPowerSeries.X 0)) =
        PowerSeries.coeff n PowerSeries.X
      rw [PowerSeries.coeff_mk, MvPowerSeries.X, MvPowerSeries.coeff_monomial, PowerSeries.coeff_X]
      simp only [hsingle_eq_iff]
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) (MvPowerSeries.X 0)) =
        PowerSeries.coeff n (0 : PowerSeries k)
      rw [PowerSeries.coeff_mk, MvPowerSeries.X, MvPowerSeries.coeff_monomial, if_neg (hsingle_ne 1 0 n (by decide)), map_zero]
  have hX1 : (Φ (MvPowerSeries.X 1)).1 = (0, PowerSeries.X) := by
    apply Prod.ext
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) (MvPowerSeries.X 1)) =
        PowerSeries.coeff n (0 : PowerSeries k)
      rw [PowerSeries.coeff_mk, MvPowerSeries.X, MvPowerSeries.coeff_monomial, if_neg (hsingle_ne 0 1 n (by decide)), map_zero]
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) (MvPowerSeries.X 1)) =
        PowerSeries.coeff n PowerSeries.X
      rw [PowerSeries.coeff_mk, MvPowerSeries.X, MvPowerSeries.coeff_monomial, PowerSeries.coeff_X]
      simp only [hsingle_eq_iff]
  let I : Ideal (MvPowerSeries (Fin 2) k) := Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}
  have hker : RingHom.ker Φ.toRingHom = I := by
    refine le_antisymm ?_ ?_
    · intro f hf
      have hf1 : ∀ n, MvPowerSeries.coeff (Finsupp.single 0 n) f = 0 := fun n => by
        have := congrArg (fun x : nodeSubalgebra k => PowerSeries.coeff n x.1.1) hf
        simpa [Φ, psProjHom, PowerSeries.coeff_mk] using this
      have hf2 : ∀ n, MvPowerSeries.coeff (Finsupp.single 1 n) f = 0 := fun n => by
        have := congrArg (fun x : nodeSubalgebra k => PowerSeries.coeff n x.1.2) hf
        simpa [Φ, psProjHom, PowerSeries.coeff_mk] using this
      rw [Ideal.mem_span_singleton]
      let g : MvPowerSeries (Fin 2) k :=
        fun m => MvPowerSeries.coeff (m + Finsupp.single 0 1 + Finsupp.single 1 1) f
      refine ⟨g, ?_⟩
      ext m
      let s01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hs01_0 : s01 0 = 1 := by simp [s01]
      have hs01_1 : s01 1 = 1 := by simp [s01]
      have hxy : (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) k) =
          MvPowerSeries.monomial s01 1 := by
        rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hxy, MvPowerSeries.coeff_mul]
      by_cases hm : 1 ≤ m 0 ∧ 1 ≤ m 1
      · let m' : Fin 2 →₀ ℕ := m - s01
        have hsum : s01 + m' = m := by
          ext i; fin_cases i
          · change (s01 + m') 0 = m 0; simp only [Finsupp.add_apply, Finsupp.tsub_apply, m', hs01_0]; omega
          · change (s01 + m') 1 = m 1; simp only [Finsupp.add_apply, Finsupp.tsub_apply, m', hs01_1]; omega
        rw [Finset.sum_eq_single (s01, m')]
        · rw [MvPowerSeries.coeff_monomial_same, one_mul]
          change MvPowerSeries.coeff m f =
            MvPowerSeries.coeff (m' + Finsupp.single 0 1 + Finsupp.single 1 1) f
          exact congrArg (fun u => MvPowerSeries.coeff u f) (by rw [add_assoc, add_comm m' s01, hsum])
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = s01
          · exfalso; apply hne
            exact Prod.ext hp1 (add_left_cancel ((hp1 ▸ hp).trans hsum.symm))
          · rw [MvPowerSeries.coeff_monomial, if_neg hp1, zero_mul]
        · intro hnot
          exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum)
      · have hzero : MvPowerSeries.coeff m f = 0 := by
          by_cases h0 : m 0 = 0
          · have hmeq : m = Finsupp.single 1 (m 1) := by
              ext i; fin_cases i
              · change m 0 = _; simp [h0]
              · change m 1 = _; simp
            rw [hmeq]; exact hf2 (m 1)
          · have h1 : m 1 = 0 := by omega
            have hmeq : m = Finsupp.single 0 (m 0) := by
              ext i; fin_cases i
              · change m 0 = _; simp
              · change m 1 = _; simp [h1]
            rw [hmeq]; exact hf1 (m 0)
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ s01 := by
          intro he
          have e0 := congrFun (congrArg DFunLike.coe hp) 0
          have e1 := congrFun (congrArg DFunLike.coe hp) 1
          simp only [Finsupp.add_apply, he, hs01_0, hs01_1] at e0 e1
          omega
        rw [MvPowerSeries.coeff_monomial, if_neg hp1, zero_mul]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      apply Subtype.ext
      change (Φ (MvPowerSeries.X 0 * MvPowerSeries.X 1)).1 = 0
      rw [map_mul]
      change (Φ (MvPowerSeries.X 0)).1 * (Φ (MvPowerSeries.X 1)).1 = 0
      rw [hX0, hX1]
      exact Prod.ext (mul_zero _) (zero_mul _)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨p, q⟩, hpq⟩
    let f : MvPowerSeries (Fin 2) k := fun m =>
      if m 1 = 0 then PowerSeries.coeff (m 0) p
      else if m 0 = 0 then PowerSeries.coeff (m 1) q
      else 0
    refine ⟨f, Subtype.ext (Prod.ext ?_ ?_)⟩
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 0 m) f) = PowerSeries.coeff n p
      rw [PowerSeries.coeff_mk]
      change (if (Finsupp.single (0 : Fin 2) n) 1 = 0 then PowerSeries.coeff ((Finsupp.single (0 : Fin 2) n) 0) p else _) = PowerSeries.coeff n p
      simp
    · ext n
      change PowerSeries.coeff n (PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single 1 m) f) = PowerSeries.coeff n q
      rw [PowerSeries.coeff_mk]
      change (if (Finsupp.single (1 : Fin 2) n) 1 = 0 then PowerSeries.coeff ((Finsupp.single (1 : Fin 2) n) 0) p else if (Finsupp.single (1 : Fin 2) n) 0 = 0 then PowerSeries.coeff ((Finsupp.single (1 : Fin 2) n) 1) q else 0) = PowerSeries.coeff n q
      by_cases hn : n = 0
      · subst hn
        simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, ite_true,
          PowerSeries.coeff_zero_eq_constantCoeff]
        exact hpq
      · simp [hn]
  let e : NodalPowerSeries k ≃ₐ[k] nodeSubalgebra k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  refine ⟨e, Subtype.ext ?_⟩
  change (Φ (MvPowerSeries.X 0 - MvPowerSeries.X 1)).1 = (PowerSeries.X, -PowerSeries.X)
  rw [map_sub]
  change (Φ (MvPowerSeries.X 0)).1 - (Φ (MvPowerSeries.X 1)).1 = (PowerSeries.X, -PowerSeries.X)
  rw [hX0, hX1]
  exact Prod.ext (sub_zero _) (zero_sub _)

private lemma dualNum_mod_X_sq {k : Type*} [Field k] (f : Polynomial k) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}) f =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial k)})
        (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨f.divX.divX, ?_⟩
  have hf := f.divX_mul_X_add
  have hf2 := f.divX.divX_mul_X_add
  rw [show f.divX.coeff 0 = f.coeff 1 by simp [Polynomial.coeff_divX]] at hf2
  linear_combination -hf - Polynomial.X * hf2

private lemma dualNumEquiv_of_ps {k : Type*} [Field k] :
    Nonempty ((nodeSubalgebra k ⧸ Ideal.span {(⟨(PowerSeries.X, -PowerSeries.X), by
      change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
        PowerSeries.constantCoeff (-PowerSeries.X)
      rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]⟩ : nodeSubalgebra k)}) ≃ₐ[k] DualNum k) := by
  let t : nodeSubalgebra k := ⟨(PowerSeries.X, -PowerSeries.X), by
    change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
      PowerSeries.constantCoeff (-PowerSeries.X)
    rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]⟩
  let mkA : Polynomial k →ₐ[k] DualNum k := Ideal.Quotient.mkₐ k _
  have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  let ψ : nodeSubalgebra k →ₐ[k] DualNum k :=
    { toFun := fun pair =>
        mkA (Polynomial.C (PowerSeries.coeff 0 pair.1.1) +
             Polynomial.C (PowerSeries.coeff 1 pair.1.1 + PowerSeries.coeff 1 pair.1.2) *
               Polynomial.X)
      map_one' := by
        change mkA (Polynomial.C (PowerSeries.coeff 0 1) +
          Polynomial.C (PowerSeries.coeff 1 1 + PowerSeries.coeff 1 1) * Polynomial.X) = 1
        simp [PowerSeries.coeff_one]
      map_mul' := fun a b => by
        have ha : PowerSeries.coeff 0 a.1.1 = PowerSeries.coeff 0 a.1.2 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact a.2
        have hb : PowerSeries.coeff 0 b.1.1 = PowerSeries.coeff 0 b.1.2 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact b.2
        have hc0 : PowerSeries.coeff 0 (a.1.1 * b.1.1) =
            PowerSeries.coeff 0 a.1.1 * PowerSeries.coeff 0 b.1.1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        have hc1 : PowerSeries.coeff 1 (a.1.1 * b.1.1) + PowerSeries.coeff 1 (a.1.2 * b.1.2) =
            PowerSeries.coeff 0 a.1.1 * (PowerSeries.coeff 1 b.1.1 + PowerSeries.coeff 1 b.1.2) +
            (PowerSeries.coeff 1 a.1.1 + PowerSeries.coeff 1 a.1.2) * PowerSeries.coeff 0 b.1.1 := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          rw [hanti1, Finset.sum_pair (by decide), Finset.sum_pair (by decide), ← ha, ← hb]; ring
        change mkA (Polynomial.C (PowerSeries.coeff 0 (a.1.1 * b.1.1)) +
          Polynomial.C (PowerSeries.coeff 1 (a.1.1 * b.1.1) + PowerSeries.coeff 1 (a.1.2 * b.1.2)) * Polynomial.X) =
          mkA (Polynomial.C (PowerSeries.coeff 0 a.1.1) +
            Polynomial.C (PowerSeries.coeff 1 a.1.1 + PowerSeries.coeff 1 a.1.2) * Polynomial.X) *
          mkA (Polynomial.C (PowerSeries.coeff 0 b.1.1) +
            Polynomial.C (PowerSeries.coeff 1 b.1.1 + PowerSeries.coeff 1 b.1.2) * Polynomial.X)
        rw [hc0, hc1, ← map_mul mkA]
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-Polynomial.C ((PowerSeries.coeff 1 a.1.1 + PowerSeries.coeff 1 a.1.2) *
          (PowerSeries.coeff 1 b.1.1 + PowerSeries.coeff 1 b.1.2)), ?_⟩
        simp only [Polynomial.C_mul, Polynomial.C_add]; ring
      map_zero' := by
        change mkA (Polynomial.C (PowerSeries.coeff 0 0) +
          Polynomial.C (PowerSeries.coeff 1 0 + PowerSeries.coeff 1 0) * Polynomial.X) = 0
        simp
      map_add' := fun a b => by
        change mkA _ = mkA _ + mkA _
        rw [← map_add]
        apply congrArg mkA
        simp only [Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, map_add]
        ring
      commutes' := fun c => by
        change mkA (Polynomial.C (PowerSeries.coeff 0 (PowerSeries.C c)) +
          Polynomial.C (PowerSeries.coeff 1 (PowerSeries.C c) + PowerSeries.coeff 1 (PowerSeries.C c)) * Polynomial.X) = _
        simp [PowerSeries.coeff_C]; rfl }
  have hker : RingHom.ker ψ.toRingHom = Ideal.span {t} := by
    refine le_antisymm ?_ ?_
    · intro a ha
      have hψa : mkA (Polynomial.C (PowerSeries.coeff 0 a.1.1) +
          Polynomial.C (PowerSeries.coeff 1 a.1.1 + PowerSeries.coeff 1 a.1.2) * Polynomial.X) = 0 := ha
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hψa)
      have h0 : PowerSeries.coeff 0 a.1.1 = 0 := by
        have := congrArg (Polynomial.coeff · 0) hq; simpa [Polynomial.coeff_X_pow] using this
      have h1 : PowerSeries.coeff 1 a.1.1 + PowerSeries.coeff 1 a.1.2 = 0 := by
        have := congrArg (Polynomial.coeff · 1) hq
        rw [pow_two, Polynomial.coeff_mul, hanti1, Finset.sum_pair (by decide)] at this; simp at this
        exact this
      have h0' : PowerSeries.coeff 0 a.1.2 = 0 := by
        have h := a.2
        change PowerSeries.constantCoeff a.1.1 = PowerSeries.constantCoeff a.1.2 at h
        rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h
        exact h.symm.trans h0
      let r1 : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) a.1.1
      let r2 : PowerSeries k := PowerSeries.mk fun n => -PowerSeries.coeff (n + 1) a.1.2
      have hr : (r1, r2) ∈ nodeSubalgebra k := by
        change PowerSeries.constantCoeff r1 = PowerSeries.constantCoeff r2
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        linear_combination h1
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨(r1, r2), hr⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · ext n; cases n with
        | zero => simp [t, h0]
        | succ m =>
          change PowerSeries.coeff (m + 1) a.1.1 = PowerSeries.coeff (m + 1) (PowerSeries.X * r1)
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      · ext n; cases n with
        | zero => simp [t, h0']
        | succ m =>
          change PowerSeries.coeff (m + 1) a.1.2 = PowerSeries.coeff (m + 1) (-PowerSeries.X * r2)
          rw [neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, neg_neg]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change mkA (Polynomial.C (PowerSeries.coeff 0 (PowerSeries.X : PowerSeries k)) +
        Polynomial.C (PowerSeries.coeff 1 PowerSeries.X + PowerSeries.coeff 1 (-PowerSeries.X)) * Polynomial.X) = 0
      simp [PowerSeries.coeff_X]
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨(PowerSeries.C (f.coeff 0) + PowerSeries.C (f.coeff 1) * PowerSeries.X,
              PowerSeries.C (f.coeff 0)), by
      change PowerSeries.constantCoeff _ = PowerSeries.constantCoeff _
      simp [PowerSeries.constantCoeff_X]⟩, ?_⟩
    change mkA _ = Ideal.Quotient.mk _ f
    rw [show PowerSeries.coeff 0 (PowerSeries.C (f.coeff 0) + PowerSeries.C (f.coeff 1) * PowerSeries.X) = f.coeff 0 by
          rw [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff,
            map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero],
        show PowerSeries.coeff 1 (PowerSeries.C (f.coeff 0) + PowerSeries.C (f.coeff 1) * PowerSeries.X) +
             PowerSeries.coeff 1 (PowerSeries.C (f.coeff 0)) = f.coeff 1 by
          rw [map_add, PowerSeries.coeff_C, if_neg one_ne_zero,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_pos rfl, mul_one, zero_add, add_zero]]
    exact (dualNum_mod_X_sq f).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩

private abbrev nodePolySub (k : Type*) [Field k] : Subalgebra k (Polynomial k × Polynomial k) where
  carrier := { pair | pair.1.coeff 0 = pair.2.coeff 0 }
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1).coeff 0 = (a.2 * b.2).coeff 0
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a.1 + b.1).coeff 0 = (a.2 + b.2).coeff 0
    change a.1.coeff 0 = a.2.coeff 0 at ha
    change b.1.coeff 0 = b.2.coeff 0 at hb
    rw [Polynomial.coeff_add, Polynomial.coeff_add, ha, hb]
  zero_mem' := rfl
  algebraMap_mem' _ := rfl

private noncomputable def nodalPolyGen (k : Type*) [Field k] : Fin 2 → nodePolySub k
  | 0 => ⟨(Polynomial.X, 0), by
      change (Polynomial.X : Polynomial k).coeff 0 = (0 : Polynomial k).coeff 0
      simp⟩
  | 1 => ⟨(0, Polynomial.X), by
      change (0 : Polynomial k).coeff 0 = (Polynomial.X : Polynomial k).coeff 0
      simp⟩

private lemma nodalPoly_hval_mon {k : Type*} [Field k] (m : Fin 2 →₀ ℕ) (c : k) :
    (MvPolynomial.aeval (nodalPolyGen k) (MvPolynomial.monomial m c)).1 =
      (if m 1 = 0 then Polynomial.C c * Polynomial.X ^ m 0 else 0,
       if m 0 = 0 then Polynomial.C c * Polynomial.X ^ m 1 else 0) := by
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun i _ => pow_zero _)]
  simp only [Fin.prod_univ_two, nodalPolyGen]
  apply Prod.ext
  · change Polynomial.C c * (Polynomial.X ^ m 0 * (0 : Polynomial k) ^ m 1) = _
    by_cases hm1 : m 1 = 0
    · rw [if_pos hm1, hm1, pow_zero, mul_one]
    · rw [if_neg hm1, zero_pow hm1, mul_zero, mul_zero]
  · change Polynomial.C c * ((0 : Polynomial k) ^ m 0 * Polynomial.X ^ m 1) = _
    by_cases hm0 : m 0 = 0
    · rw [if_pos hm0, hm0, pow_zero, one_mul]
    · rw [if_neg hm0, zero_pow hm0, zero_mul, mul_zero]

private lemma nodalPoly_hker {k : Type*} [Field k] :
    RingHom.ker (MvPolynomial.aeval (R := k) (nodalPolyGen k)) =
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)} := by
  let Φ : MvPolynomial (Fin 2) k →ₐ[k] nodePolySub k := MvPolynomial.aeval (nodalPolyGen k)
  refine le_antisymm ?_ ?_
  · intro f hf
    have hterm : ∀ m ∈ f.support, 1 ≤ m 0 ∧ 1 ≤ m 1 := by
      intro m hm
      by_contra h
      by_cases h1 : m 1 = 0
      · have hc : (Φ f).1.1.coeff (m 0) = f.coeff m := by
          conv_lhs => rw [f.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
            Prod.fst_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single m]
          · rw [nodalPoly_hval_mon]; simp [h1]
          · intro u _ hne
            rw [nodalPoly_hval_mon]
            by_cases hu1 : u 1 = 0
            · rw [if_pos hu1, Polynomial.coeff_C_mul_X_pow]
              split_ifs with hu0
              · exfalso; apply hne
                ext i; fin_cases i
                · exact hu0.symm
                · change u 1 = m 1; omega
              · rfl
            · rw [if_neg hu1, Polynomial.coeff_zero]
          · intro hnot; exact absurd hm hnot
        have : (Φ f).1.1 = 0 := congrArg (fun x : nodePolySub k => x.1.1) hf
        rw [this, Polynomial.coeff_zero] at hc
        exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
      · have h0 : m 0 = 0 := by omega
        have hc : (Φ f).1.2.coeff (m 1) = f.coeff m := by
          conv_lhs => rw [f.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
            Prod.snd_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single m]
          · rw [nodalPoly_hval_mon]; simp [h0]
          · intro u _ hne
            rw [nodalPoly_hval_mon]
            by_cases hu0 : u 0 = 0
            · rw [if_pos hu0, Polynomial.coeff_C_mul_X_pow]
              split_ifs with hu1
              · exfalso; apply hne
                ext i; fin_cases i
                · change u 0 = m 0; omega
                · exact hu1.symm
              · rfl
            · rw [if_neg hu0, Polynomial.coeff_zero]
          · intro hnot; exact absurd hm hnot
        have : (Φ f).1.2 = 0 := congrArg (fun x : nodePolySub k => x.1.2) hf
        rw [this, Polynomial.coeff_zero] at hc
        exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
    rw [Ideal.mem_span_singleton]
    let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    refine ⟨∑ m ∈ f.support, MvPolynomial.monomial ((m - s0) - s1) (f.coeff m), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
    exact congrArg (fun s => MvPolynomial.monomial s (f.coeff m)) (by
      ext i; fin_cases i
      · have e0 : ((s0 + s1) + ((m - s0) - s1)) 0 = 1 + (m 0 - 1) := by simp [s0, s1]
        exact e0.symm ▸ (Nat.add_sub_of_le (hterm m hm).1).symm
      · have e1 : ((s0 + s1) + ((m - s0) - s1)) 1 = 1 + (m 1 - 1) := by simp [s0, s1]
        exact e1.symm ▸ (Nat.add_sub_of_le (hterm m hm).2).symm)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul]
    change (Φ (MvPolynomial.X 0)).1 * (Φ (MvPolynomial.X 1)).1 = (0, 0)
    simp [Φ, nodalPolyGen]

private lemma nodalPoly_hsurj {k : Type*} [Field k] :
    Function.Surjective (MvPolynomial.aeval (R := k) (nodalPolyGen k)) := by
  let Φ : MvPolynomial (Fin 2) k →ₐ[k] nodePolySub k := MvPolynomial.aeval (nodalPolyGen k)
  rintro ⟨⟨p, q⟩, hpq⟩
  let mk0 : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X 0)
  let mk1 : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X 1)
  have h0 : ∀ r : Polynomial k, (Φ (mk0 r)).1 = (r, Polynomial.C (r.coeff 0)) := by
    intro r; induction r using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
      exact Prod.ext rfl (by simp [map_add])
    | monomial n c =>
      have hm : mk0 (Polynomial.monomial n c) = MvPolynomial.C c * MvPolynomial.X 0 ^ n := by
        simp [mk0, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [hm, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      simp only [Φ, nodalPolyGen, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      cases n with
      | zero => simp [Polynomial.monomial_zero_left]
      | succ m =>
        apply Prod.ext
        · change Polynomial.C c * Polynomial.X ^ (m + 1) = Polynomial.monomial (m + 1) c
          exact Polynomial.C_mul_X_pow_eq_monomial
        · change Polynomial.C c * (0 : Polynomial k) ^ (m + 1) = Polynomial.C ((Polynomial.monomial (m + 1) c).coeff 0)
          simp [zero_pow (Nat.succ_ne_zero m), Polynomial.coeff_monomial]
  have h1 : ∀ r : Polynomial k, (Φ (mk1 r)).1 = (Polynomial.C (r.coeff 0), r) := by
    intro r; induction r using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, Subalgebra.coe_add, ha, hb]
      exact Prod.ext (by simp [map_add]) rfl
    | monomial n c =>
      have hm : mk1 (Polynomial.monomial n c) = MvPolynomial.C c * MvPolynomial.X 1 ^ n := by
        simp [mk1, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [hm, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
      simp only [Φ, nodalPolyGen, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      cases n with
      | zero => simp [Polynomial.monomial_zero_left]
      | succ m =>
        apply Prod.ext
        · change Polynomial.C c * (0 : Polynomial k) ^ (m + 1) = Polynomial.C ((Polynomial.monomial (m + 1) c).coeff 0)
          simp [zero_pow (Nat.succ_ne_zero m), Polynomial.coeff_monomial]
        · change Polynomial.C c * Polynomial.X ^ (m + 1) = Polynomial.monomial (m + 1) c
          exact Polynomial.C_mul_X_pow_eq_monomial
  refine ⟨mk0 p + mk1 (q - Polynomial.C (q.coeff 0)), Subtype.ext ?_⟩
  change (Φ (mk0 p + mk1 (q - Polynomial.C (q.coeff 0)))).1 = (p, q)
  rw [map_add, Subalgebra.coe_add, h0, h1]
  have hpq' : p.coeff 0 = q.coeff 0 := hpq
  apply Prod.ext
  · simp
  · rw [hpq']
    change Polynomial.C (q.coeff 0) + (q - Polynomial.C (q.coeff 0)) = q
    ring

private lemma nodalPoly_equiv {k : Type*} [Field k] :
    ∃ e : NodalPoly k ≃ₐ[k] nodePolySub k,
      e (tPoly k) = ⟨(Polynomial.X, -Polynomial.X), by
        change (Polynomial.X : Polynomial k).coeff 0 = (-Polynomial.X : Polynomial k).coeff 0
        simp⟩ := by
  let e : NodalPoly k ≃ₐ[k] nodePolySub k :=
    (Ideal.quotientEquivAlgOfEq k (nodalPoly_hker (k := k)).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (nodalPoly_hsurj (k := k)))
  refine ⟨e, Subtype.ext ?_⟩
  have he : e (tPoly k) = MvPolynomial.aeval (R := k) (nodalPolyGen k) (MvPolynomial.X 0 - MvPolynomial.X 1) := by
    rw [show tPoly k = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})
          (MvPolynomial.X 0 - MvPolynomial.X 1) from rfl]
    change (Ideal.quotientKerAlgEquivOfSurjective (nodalPoly_hsurj (k := k)))
      ((Ideal.quotientEquivAlgOfEq k (nodalPoly_hker (k := k)).symm)
        (Ideal.Quotient.mk _ (MvPolynomial.X 0 - MvPolynomial.X 1))) = _
    rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [he, map_sub, Subalgebra.coe_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp [nodalPolyGen]

theorem OMA.solution : type_of% @OMA.S_mo_21621.main := by
  intro k _
  obtain ⟨ePS, htPS⟩ := nodalPS_equiv (k := k)
  obtain ⟨ePoly, htPoly⟩ := nodalPoly_equiv (k := k)
  -- 1. IsReduced (NodalPowerSeries k)
  have hred : IsReduced (NodalPowerSeries k) := by
    refine ⟨fun x ⟨n, hn⟩ => ePS.injective ?_⟩
    rw [map_zero]
    have hpow : (ePS x).1 ^ n = 0 :=
      congrArg (fun z : nodeSubalgebra k => z.1) (show ePS x ^ n = 0 by rw [← map_pow, hn, map_zero])
    exact Subtype.ext (Prod.ext
      (eq_zero_of_pow_eq_zero (congrArg Prod.fst hpow))
      (eq_zero_of_pow_eq_zero (congrArg Prod.snd hpow)))
  -- 2. IsLocalRing (NodalPowerSeries k)
  have hunit_iff : ∀ u : nodeSubalgebra k, IsUnit u ↔ PowerSeries.constantCoeff u.1.1 ≠ 0 := by
    intro u
    constructor
    · rintro ⟨⟨a, b, hab, _⟩, rfl⟩ hc
      have := congrArg (fun z : nodeSubalgebra k => PowerSeries.constantCoeff z.1.1) hab
      change PowerSeries.constantCoeff (a.1.1 * b.1.1) = 1 at this
      rw [map_mul, hc, zero_mul] at this
      exact zero_ne_one this
    · intro hc
      have hc2 : PowerSeries.constantCoeff u.1.2 ≠ 0 := u.2 ▸ hc
      obtain ⟨v1, hv1⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hc.isUnit
      obtain ⟨v2, hv2⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hc2.isUnit
      have hv_eq : ((↑v1⁻¹ : PowerSeries k), (↑v2⁻¹ : PowerSeries k)) ∈ nodeSubalgebra k := by
        change PowerSeries.constantCoeff (v1⁻¹ : (PowerSeries k)ˣ).1 =
          PowerSeries.constantCoeff (v2⁻¹ : (PowerSeries k)ˣ).1
        have h1 : PowerSeries.constantCoeff u.1.1 * PowerSeries.constantCoeff (v1⁻¹ : (PowerSeries k)ˣ).1 = 1 := by
          rw [← map_mul, ← hv1, Units.mul_inv, map_one]
        have h2 : PowerSeries.constantCoeff u.1.2 * PowerSeries.constantCoeff (v2⁻¹ : (PowerSeries k)ˣ).1 = 1 := by
          rw [← map_mul, ← hv2, Units.mul_inv, map_one]
        rw [u.2] at h1
        exact mul_left_cancel₀ hc2 (h1.trans h2.symm)
      refine ⟨⟨u, ⟨(↑v1⁻¹, ↑v2⁻¹), hv_eq⟩, ?_, ?_⟩, rfl⟩
      · exact Subtype.ext (Prod.ext
          (by change u.1.1 * (v1⁻¹ : (PowerSeries k)ˣ).1 = 1; rw [← hv1]; exact Units.mul_inv v1)
          (by change u.1.2 * (v2⁻¹ : (PowerSeries k)ˣ).1 = 1; rw [← hv2]; exact Units.mul_inv v2))
      · exact Subtype.ext (Prod.ext
          (by change (v1⁻¹ : (PowerSeries k)ˣ).1 * u.1.1 = 1; rw [← hv1]; exact Units.inv_mul v1)
          (by change (v2⁻¹ : (PowerSeries k)ˣ).1 * u.1.2 = 1; rw [← hv2]; exact Units.inv_mul v2))
  have hloc_sub : IsLocalRing (nodeSubalgebra k) :=
    IsLocalRing.of_nonunits_add (by
      intro a b ha hb
      rw [mem_nonunits_iff, hunit_iff, not_not] at ha hb ⊢
      change PowerSeries.constantCoeff (a.1.1 + b.1.1) = 0
      rw [map_add, ha, hb, add_zero])
  have hloc : IsLocalRing (NodalPowerSeries k) := ePS.symm.toRingEquiv.isLocalRing
  -- 3. tPS k ∈ nonZeroDivisors
  have hnzd : tPS k ∈ nonZeroDivisors (NodalPowerSeries k) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply ePS.injective
    rw [map_zero]
    have heq : (ePS x).1 * (ePS (tPS k)).1 = 0 :=
      congrArg (fun z : nodeSubalgebra k => z.1) (show ePS x * ePS (tPS k) = 0 by
        rw [← map_mul, hx, map_zero])
    rw [htPS] at heq
    have hx1 : (ePS x).1.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst heq)).resolve_right PowerSeries.X_ne_zero
    have hx2 : (ePS x).1.2 = 0 :=
      (mul_eq_zero.mp (congrArg Prod.snd heq)).resolve_right (neg_ne_zero.mpr PowerSeries.X_ne_zero)
    exact Subtype.ext (Prod.ext hx1 hx2)
  -- 4. ¬ IsUnit (tPS k)
  have hnotu : ¬ IsUnit (tPS k) := by
    intro hu
    have hu' : IsUnit (ePS (tPS k)) := hu.map ePS.toRingHom
    rw [htPS, hunit_iff] at hu'
    exact hu' PowerSeries.constantCoeff_X
  -- 5. NodalPowerSeries k ⧸ (tPS k) ≃ₐ[k] DualNum k
  have hdualPS : Nonempty ((NodalPowerSeries k ⧸ Ideal.span {tPS k}) ≃ₐ[k] DualNum k) := by
    obtain ⟨ed⟩ := dualNumEquiv_of_ps (k := k)
    let t0 : nodeSubalgebra k := ⟨(PowerSeries.X, -PowerSeries.X), by
      change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
        PowerSeries.constantCoeff (-PowerSeries.X)
      rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]⟩
    let eQ := Ideal.quotientEquivAlg (Ideal.span {tPS k}) (Ideal.span {t0}) ePS
      (by rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun z => Ideal.span {z}) htPS.symm)
    exact ⟨eQ.trans ed⟩
  -- 6. Flatness of nodeSubalgebra k over PowerSeries k
  have hflatPS : @Module.Flat (PowerSeries k) (nodeSubalgebra k) _ _ (paramPS k).toRingHom.toModule := by
    let : Module (PowerSeries k) (nodeSubalgebra k) := (paramPS k).toRingHom.toModule
    have : Module.IsTorsionFree (PowerSeries k) (nodeSubalgebra k) := by
      refine ⟨fun r hr x y hxy => ?_⟩
      have hr0 : r ≠ 0 := hr.ne_zero
      have hdiff : (paramPS k r).1 * (x - y).1 = 0 := by
        have h : paramPS k r * (x - y) = 0 := by
          rw [mul_sub, sub_eq_zero]; exact hxy
        exact congrArg Subtype.val h
      have hr2 : PowerSeries.rescale (-1) r ≠ 0 := by
        intro h0
        have hinv : PowerSeries.rescale (-1) (PowerSeries.rescale (-1) r) = r := by
          ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
          rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
        rw [h0, map_zero] at hinv
        exact hr0 hinv.symm
      have hd1 : (x - y).1.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst hdiff)).resolve_left hr0
      have hd2 : (x - y).1.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hdiff)).resolve_left hr2
      exact sub_eq_zero.mp (Subtype.ext (Prod.ext hd1 hd2))
    exact inferInstance
  -- 7. Flatness of NodalPoly k over Polynomial k
  have hflatPoly : @Module.Flat (Polynomial k) (NodalPoly k) _ _ (paramPoly k).toRingHom.toModule := by
    let : Module (Polynomial k) (NodalPoly k) := (paramPoly k).toRingHom.toModule
    have : Module.IsTorsionFree (Polynomial k) (NodalPoly k) := by
      refine ⟨fun r hr x y hxy => ePoly.injective ?_⟩
      have hr0 : r ≠ 0 := hr.ne_zero
      have hcomp_all : ∀ s : Polynomial k, ePoly (paramPoly k s) = ⟨(s, s.comp (-Polynomial.X)), by
          change s.coeff 0 = (s.comp (-Polynomial.X)).coeff 0
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
            Polynomial.eval_comp]; simp⟩ := by
        intro s
        induction s using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb]
          exact Subtype.ext (Prod.ext rfl (Polynomial.add_comp.symm))
        | monomial n c =>
          apply Subtype.ext
          change (ePoly (Polynomial.aeval (tPoly k) (Polynomial.monomial n c))).1 = _
          rw [Polynomial.aeval_monomial, map_mul, map_pow, ePoly.commutes, htPoly]
          apply Prod.ext
          · change Polynomial.C c * Polynomial.X ^ n = Polynomial.monomial n c
            exact Polynomial.C_mul_X_pow_eq_monomial
          · change Polynomial.C c * (-Polynomial.X) ^ n = (Polynomial.monomial n c).comp (-Polynomial.X)
            rw [Polynomial.monomial_comp]
      have hdiff : (ePoly (paramPoly k r)).1 * (ePoly x - ePoly y).1 = 0 := by
        have h : ePoly (paramPoly k r) * (ePoly x - ePoly y) = 0 := by
          rw [mul_sub, sub_eq_zero, ← map_mul, ← map_mul]; exact congrArg ePoly hxy
        exact congrArg Subtype.val h
      rw [hcomp_all r] at hdiff
      have hr2 : r.comp (-Polynomial.X) ≠ 0 := by
        intro h0
        have hinv : (r.comp (-Polynomial.X)).comp (-Polynomial.X) = r := by
          rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
        rw [h0, Polynomial.zero_comp] at hinv
        exact hr0 hinv.symm
      have hd1 : (ePoly x - ePoly y).1.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst hdiff)).resolve_left hr0
      have hd2 : (ePoly x - ePoly y).1.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hdiff)).resolve_left hr2
      exact sub_eq_zero.mp (Subtype.ext (Prod.ext hd1 hd2))
    exact inferInstance
  -- 8. NodalPoly k ⧸ (tPoly k) ≃ₐ[k] DualNum k
  have hdualPoly : Nonempty ((NodalPoly k ⧸ Ideal.span {tPoly k}) ≃ₐ[k] DualNum k) := by
    let mkA : Polynomial k →ₐ[k] DualNum k := Ideal.Quotient.mkₐ k _
    have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    let ψ : nodePolySub k →ₐ[k] DualNum k :=
      { toFun := fun a => mkA (Polynomial.C (a.1.1.coeff 0) +
          Polynomial.C (a.1.1.coeff 1 + a.1.2.coeff 1) * Polynomial.X)
        map_one' := by
          change mkA (Polynomial.C ((1 : Polynomial k).coeff 0) +
            Polynomial.C ((1 : Polynomial k).coeff 1 + (1 : Polynomial k).coeff 1) * Polynomial.X) = 1
          simp [Polynomial.coeff_one]
        map_mul' := fun a b => by
          have ha : a.1.1.coeff 0 = a.1.2.coeff 0 := a.2
          have hb : b.1.1.coeff 0 = b.1.2.coeff 0 := b.2
          have hc0 : (a.1.1 * b.1.1).coeff 0 = a.1.1.coeff 0 * b.1.1.coeff 0 :=
            Polynomial.mul_coeff_zero _ _
          have hc1 : (a.1.1 * b.1.1).coeff 1 + (a.1.2 * b.1.2).coeff 1 =
              a.1.1.coeff 0 * (b.1.1.coeff 1 + b.1.2.coeff 1) +
              (a.1.1.coeff 1 + a.1.2.coeff 1) * b.1.1.coeff 0 := by
            rw [Polynomial.coeff_mul, Polynomial.coeff_mul, hanti1,
              Finset.sum_pair (by decide), Finset.sum_pair (by decide), ← ha, ← hb]; ring
          change mkA (Polynomial.C ((a.1.1 * b.1.1).coeff 0) +
            Polynomial.C ((a.1.1 * b.1.1).coeff 1 + (a.1.2 * b.1.2).coeff 1) * Polynomial.X) =
            mkA _ * mkA _
          rw [hc0, hc1, ← map_mul]
          change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨-Polynomial.C ((a.1.1.coeff 1 + a.1.2.coeff 1) * (b.1.1.coeff 1 + b.1.2.coeff 1)), ?_⟩
          simp only [Polynomial.C_mul, Polynomial.C_add]; ring
        map_zero' := by
          change mkA (Polynomial.C ((0 : Polynomial k).coeff 0) +
            Polynomial.C ((0 : Polynomial k).coeff 1 + (0 : Polynomial k).coeff 1) * Polynomial.X) = 0
          simp
        map_add' := fun a b => by
          change mkA _ = mkA _ + mkA _
          rw [← map_add]
          apply congrArg mkA
          simp only [Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, Polynomial.coeff_add, Polynomial.C_add]
          ring
        commutes' := fun c => by simp [Polynomial.coeff_C]; rfl }
    have hker : RingHom.ker ψ.toRingHom = Ideal.span {ePoly (tPoly k)} := by
      rw [htPoly]
      refine le_antisymm ?_ ?_
      · intro a ha
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        have h0 : a.1.1.coeff 0 = 0 := by
          have := congrArg (Polynomial.coeff · 0) hq; simpa [Polynomial.coeff_X_pow] using this
        have h1 : a.1.1.coeff 1 + a.1.2.coeff 1 = 0 := by
          have := congrArg (Polynomial.coeff · 1) hq
          rw [pow_two, Polynomial.coeff_mul, hanti1, Finset.sum_pair (by decide)] at this; simp at this
          exact this
        have h0' : a.1.2.coeff 0 = 0 := a.2.symm.trans h0
        have hr : (a.1.1.divX, -a.1.2.divX) ∈ nodePolySub k := by
          change a.1.1.divX.coeff 0 = (-a.1.2.divX).coeff 0
          simp [Polynomial.coeff_divX]; linear_combination h1
        rw [Ideal.mem_span_singleton]
        refine ⟨⟨(a.1.1.divX, -a.1.2.divX), hr⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
        · have := a.1.1.divX_mul_X_add; rw [h0] at this; simpa [mul_comm] using this.symm
        · have := a.1.2.divX_mul_X_add; rw [h0'] at this; simpa [mul_comm] using this.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        change mkA (Polynomial.C (Polynomial.X.coeff 0) +
          Polynomial.C (Polynomial.X.coeff 1 + (-Polynomial.X).coeff 1) * Polynomial.X) = 0
        simp [Polynomial.coeff_X]
    have hsurj : Function.Surjective ψ := by
      intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      let g1 : Polynomial k := Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X
      let g2 : Polynomial k := Polynomial.C (f.coeff 0)
      refine ⟨⟨(g1, g2), by change g1.coeff 0 = g2.coeff 0; simp [g1, g2]⟩, ?_⟩
      change mkA (Polynomial.C (g1.coeff 0) + Polynomial.C (g1.coeff 1 + g2.coeff 1) * Polynomial.X) =
        Ideal.Quotient.mk _ f
      have hg0 : g1.coeff 0 = f.coeff 0 := by simp [g1]
      have hg1 : g1.coeff 1 + g2.coeff 1 = f.coeff 1 := by simp [g1, g2]
      rw [hg0, hg1]
      exact (dualNum_mod_X_sq f).symm
    let eQ := Ideal.quotientEquivAlg (Ideal.span {tPoly k})
      (Ideal.span {ePoly (tPoly k)}) ePoly
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    exact ⟨eQ.trans ((Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj))⟩
  -- 9. NodalPoly k ⧸ (tPoly k - α) ≃ₐ[k] k × k for α ≠ 0
  have hfiber : ∀ α : k, α ≠ 0 →
      Nonempty ((NodalPoly k ⧸ Ideal.span {tPoly k - algebraMap k (NodalPoly k) α}) ≃ₐ[k] (k × k)) := by
    intro α hα
    let χ : nodePolySub k →ₐ[k] (k × k) :=
      { toFun := fun a => (a.1.1.eval α, a.1.2.eval (-α))
        map_one' := by simp
        map_mul' := fun a b => by simp [Polynomial.eval_mul]
        map_zero' := by simp
        map_add' := fun a b => by simp [Polynomial.eval_add]
        commutes' := fun c => by simp }
    have hker : RingHom.ker χ.toRingHom =
        Ideal.span {ePoly (tPoly k - algebraMap k (NodalPoly k) α)} := by
      have htα : ePoly (tPoly k - algebraMap k (NodalPoly k) α) =
          ⟨(Polynomial.X - Polynomial.C α, -Polynomial.X - Polynomial.C α), by
            change (Polynomial.X - Polynomial.C α).coeff 0 =
              (-Polynomial.X - Polynomial.C α).coeff 0
            simp⟩ := by
        rw [map_sub, htPoly, ePoly.commutes]
        exact Subtype.ext (Prod.ext rfl rfl)
      rw [htα]
      refine le_antisymm ?_ ?_
      · intro a ha
        have h1 : a.1.1.eval α = 0 := congrArg Prod.fst ha
        have h2 : a.1.2.eval (-α) = 0 := congrArg Prod.snd ha
        obtain ⟨r1, hr1⟩ := Polynomial.dvd_iff_isRoot.mpr h1
        obtain ⟨r2', hr2'⟩ := Polynomial.dvd_iff_isRoot.mpr h2
        let r2 := -r2'
        have hr2 : a.1.2 = (-Polynomial.X - Polynomial.C α) * r2 := by
          rw [hr2', map_neg]; ring
        have h01 : a.1.1.coeff 0 = -α * r1.coeff 0 := by
          have := congrArg (Polynomial.coeff · 0) hr1
          rw [Polynomial.mul_coeff_zero] at this; simpa using this
        have h02 : a.1.2.coeff 0 = -α * r2.coeff 0 := by
          have := congrArg (Polynomial.coeff · 0) hr2
          rw [Polynomial.mul_coeff_zero] at this; simpa using this
        have hr : (r1, r2) ∈ nodePolySub k := by
          apply mul_left_cancel₀ (neg_ne_zero.mpr hα)
          rw [← h01, ← h02, a.2]
        rw [Ideal.mem_span_singleton]
        exact ⟨⟨(r1, r2), hr⟩, Subtype.ext (Prod.ext hr1 hr2)⟩
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        apply Prod.ext <;> simp [χ]
    have hsurj : Function.Surjective χ := by
      rintro ⟨u, v⟩
      refine ⟨⟨(Polynomial.C (u * α⁻¹) * Polynomial.X,
                Polynomial.C (v * (-α)⁻¹) * Polynomial.X), by
        change (Polynomial.C (u * α⁻¹) * Polynomial.X).coeff 0 =
          (Polynomial.C (v * (-α)⁻¹) * Polynomial.X).coeff 0
        simp⟩, ?_⟩
      apply Prod.ext
      · change (Polynomial.C (u * α⁻¹) * Polynomial.X).eval α = u
        simp [mul_assoc, inv_mul_cancel₀ hα]
      · change (Polynomial.C (v * (-α)⁻¹) * Polynomial.X).eval (-α) = v
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_assoc,
          inv_mul_cancel₀ (neg_ne_zero.mpr hα), mul_one]
    let eQ := Ideal.quotientEquivAlg (Ideal.span {tPoly k - algebraMap k (NodalPoly k) α})
      (Ideal.span {ePoly (tPoly k - algebraMap k (NodalPoly k) α)}) ePoly
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)
    exact ⟨eQ.trans ((Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj))⟩
  exact ⟨hred, hloc, hnzd, hnotu, hdualPS, ⟨ePS, htPS, hflatPS⟩, hflatPoly, hdualPoly, hfiber⟩
