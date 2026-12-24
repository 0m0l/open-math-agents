import OMAStatements.S_mo_144955

-- Credit: @pankajarm

open OMA.S_mo_144955
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace

namespace OMA.P_mo_144955

variable {K : Type} [Field K] {n : ℕ}

noncomputable def curve (a : ℕ ↪ K) (m : ℕ) : Pol K n :=
  ∏ r ∈ Finset.range m, (X (some 0) - C (a r))

def line (b : K) : Coord n → K
  | none => 0
  | some j => if j = 0 then b else 0

lemma curve_zero (a : ℕ ↪ K) (m r : ℕ) :
    aeval (line (n := n) (a r)) (curve a m) = 0 ↔ r < m := by
  simp [curve, map_prod, Finset.prod_eq_zero_iff, line, aeval_C, sub_eq_zero]

noncomputable def subst (g : Pol K n) (i : Fin (n + 2)) : Pol K n →ₐ[K] Pol K n :=
  aeval fun
    | none => if i.val = n + 1 then X none else g
    | some j => if j.val ≤ i.val then X (some j) else 0

lemma subst_curve (a : ℕ ↪ K) (m : ℕ) (g : Pol K n) (i : Fin (n + 2)) :
    subst g i (curve a m) = curve a m := by
  simp [curve, map_prod, subst, aeval_C]

noncomputable def graphFlag (a : ℕ ↪ K) (m : ℕ) : Flag K n where
  ideal i := RingHom.ker (subst (curve a m) i).toRingHom
  prime i := RingHom.ker_isPrime _
  ambient := by
    have h : subst (curve a m : Pol K n) (Fin.last (n + 1)) = AlgHom.id K _ := by
      ext c
      cases c with
      | none => simp [subst]
      | some j => simp [subst, Nat.le_of_lt j.isLt]
    rw [h, RingHom.ker_eq_bot_iff_eq_zero]
    exact fun _ hp => hp
  strict := by
    intro i j hij
    let g : Pol K n := curve a m
    have hcomp : (subst g i).comp (subst g j) = subst g i := by
      ext c
      cases c with
      | none =>
        by_cases hj : j.val = n + 1
        · simp [AlgHom.comp_apply, subst, hj]
        · have hi : i.val ≠ n + 1 := by omega
          simp only [AlgHom.comp_apply]
          have hs (k : Fin (n + 2)) (hk : k.val ≠ n + 1) :
              subst g k (X none) = g := by simp [subst, hk]
          rw [hs j hj, subst_curve, hs i hi]
      | some k =>
        have hs (l : Fin (n + 2)) :
            subst g l (X (some k)) = if k.val ≤ l.val then X (some k) else 0 := by
          simp [subst]
        simp only [AlgHom.comp_apply]
        rw [hs j]
        split_ifs with hk
        · rfl
        · rw [map_zero, hs i, if_neg (by omega)]
    refine lt_of_le_not_ge (fun p hp => ?_) (fun h => ?_)
    · rw [RingHom.mem_ker] at hp ⊢
      change subst g j p = 0 at hp
      change subst g i p = 0
      rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
    · by_cases hj : j.val = n + 1
      · have hi : i.val ≠ n + 1 := by omega
        have hz : X none - g ∈ RingHom.ker (subst g i).toRingHom := by
          change subst g i (X none - g) = 0
          rw [map_sub, subst_curve]
          simp [subst, hi, g]
        have he : subst g j (X none - g) = 0 := h hz
        rw [map_sub, subst_curve, sub_eq_zero] at he
        have he' : (X none : Pol K n) = g := by simpa [subst, hj] using he
        have hc : aeval (line (n := n) (a m)) (curve a m) = 0 := by
          simpa [line, g] using (congrArg (aeval (line (n := n) (a m))) he').symm
        exact (Nat.lt_irrefl m) ((curve_zero (n := n) a m m).mp hc)
      · let k : Fin (n + 1) := ⟨j.val, by omega⟩
        have hik : ¬ k.val ≤ i.val := by change ¬ j.val ≤ i.val; omega
        have hkj : k.val ≤ j.val := le_rfl
        have hz : X (some k) ∈ RingHom.ker (subst g i).toRingHom := by
          change subst g i (X (some k)) = 0
          simp [subst, hik]
        have he : subst g j (X (some k)) = 0 := h hz
        exact X_ne_zero (R := K) (some k) (by simpa [subst, hkj] using he)

lemma on_graphFlag (a : ℕ ↪ K) (m r : ℕ) :
    On ((graphFlag (n := n) a m).ideal 0) (line (a r)) ↔ r < m := by
  let g : Pol K n := curve a m
  have hn : (0 : Fin (n + 2)).val ≠ n + 1 := by simp
  change (∀ p ∈ RingHom.ker (subst g 0).toRingHom, aeval (line (a r)) p = 0) ↔ _
  constructor
  · intro h
    have hz : X none - g ∈ RingHom.ker (subst g 0).toRingHom := by
      change subst g 0 (X none - g) = 0
      rw [map_sub, subst_curve]
      simp [subst, hn, g]
    apply (curve_zero (n := n) a m r).mp
    simpa [line, g] using h _ hz
  · intro hr p hp
    have hg : aeval (line (n := n) (a r)) g = 0 := (curve_zero a m r).mpr hr
    have hc : (aeval (line (n := n) (a r))).comp (subst g 0) = aeval (line (a r)) := by
      ext c
      cases c with
      | none =>
        have hs : subst g 0 (X none) = g := by simp [subst, hn]
        simp [AlgHom.comp_apply, hs, hg, line]
      | some j =>
        have hs : subst g 0 (X (some j)) = if j = 0 then X (some j) else 0 := by
          simp [subst, Fin.val_eq_zero_iff]
        simp only [AlgHom.comp_apply, aeval_X, hs]
        by_cases hj : j = 0 <;> simp [hj, line]
    change subst g 0 p = 0 at hp
    rw [← hc, AlgHom.comp_apply, hp, map_zero]

end OMA.P_mo_144955

open OMA.P_mo_144955

theorem OMA.solution : type_of% @OMA.S_mo_144955.main := by
  intro K _ _ n
  constructor
  · intro F
    refine ⟨?_, ?_, ?_⟩
    · intro i
      letI := F.prime i
      exact ⟨inferInstance, inferInstance⟩
    · intro i j hij
      exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (F.strict hij).le)
    · intro i x
      constructor
      · intro h
        exact ⟨Ideal.Quotient.liftₐ _ (aeval x) h, fun _ => rfl⟩
      · rintro ⟨e, he⟩ p hp
        rw [← he, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · intro P π _ _ Z hZ
    letI : IsNoetherian P :=
      { __ := LocallyOfFiniteType.isLocallyNoetherian π
        __ := QuasiCompact.compactSpace_of_compactSpace π }
    classical
    by_contra! h
    let a := Infinite.natEmbedding K
    let D (m : ℕ) : Closeds P :=
      ⟨⋂ r : {r : ℕ // r < m}, (atPoint π (line (a r.val))) ⁻¹' Z,
        isClosed_iInter fun r => hZ.preimage (atPoint π (line (a r.val))).continuous⟩
    have hD (m : ℕ) (t : P) : t ∈ D m ↔ ∀ r < m, atPoint π (line (a r)) t ∈ Z := by
      change (t ∈ ⋂ r : {r : ℕ // r < m}, (atPoint π (line (a r.val))) ⁻¹' Z) ↔ _
      simp
    apply not_strictAnti_of_wellFoundedLT D
    apply strictAnti_nat_of_succ_lt
    intro m
    obtain ⟨t, ht⟩ := h (graphFlag a m)
    refine lt_of_le_not_ge (fun s hs => (hD m s).mpr fun r hr => (hD _ s).mp hs r (by omega)) ?_
    intro hle
    have hm : t ∈ D m := (hD m t).mpr fun r hr => (ht _).mpr ((on_graphFlag a m r).mpr hr)
    exact (Nat.lt_irrefl m) ((on_graphFlag a m m).mp
      ((ht _).mp ((hD _ t).mp (hle hm) m (by omega))))
