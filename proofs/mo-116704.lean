import OMAStatements.S_mo_116704

namespace DiagonalEndomorphisms
open OMA.S_mo_116704
open scoped BigOperators
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private noncomputable def variableAt (b : Bool) (i : Fin n) : Polys k n := X (b,i)

private lemma act_variable (g : G n) (b : Bool) (i : Fin n) :
    g • (variableAt b i : Polys k n) = variableAt b (g i) :=
  rename_X _ _

private lemma fixed_mul (T : Module.End (Invariants k n) (Polys k n))
    (c p : Polys k n) (hc : ∀ g : G n, g • c = c) : T (c*p) = c*T p :=
  T.map_smul (⟨c,hc⟩ : Invariants k n) p

private lemma trace_fixed (p : Polys k n) (g : G n) :
    g • (∑ h : G n, h • p) = ∑ h : G n, h • p := by
  rw [Finset.smul_sum]
  simp only [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G n => h • p)

private noncomputable def weight (b : Bool) (s : Finset (Fin n × Fin n))
    (g : G n) : Polys k n :=
  ∏ ij ∈ s, (variableAt b (g ij.1) - variableAt b ij.2)

private lemma expand (T : Module.End (Invariants k n) (Polys k n))
    (b : Bool) (s : Finset (Fin n × Fin n)) (a : Polys k n) :
    ∃ c : G n → Polys k n, ∀ q,
      T (a * ∑ g : G n, weight b s g * (g • q)) = ∑ g : G n, c g * (g • q) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨fun _ => T a, fun q => ?_⟩
    simp only [weight, Finset.prod_empty, one_mul, ← Finset.mul_sum]
    rw [mul_comm a, fixed_mul T _ _ (trace_fixed q), mul_comm]
  | @insert ij s hs ih =>
    obtain ⟨c,hc⟩ := ih a
    obtain ⟨d,hd⟩ := ih (a * variableAt b ij.2)
    refine ⟨fun g => c g * variableAt b (g ij.1) - d g, fun q => ?_⟩
    have heq :
        a * (∑ g : G n, weight b (insert ij s) g * (g • q)) =
        a * (∑ g : G n, weight b s g * (g • (variableAt b ij.1 * q))) -
        (a * variableAt b ij.2) * (∑ g : G n, weight b s g * (g • q)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      simp only [weight, Finset.prod_insert hs, MulSemiringAction.smul_mul, act_variable]
      ring
    rw [heq, map_sub, hc, hd, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [MulSemiringAction.smul_mul, act_variable]
    ring

private abbrev pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.offDiag

private noncomputable def discr (b : Bool) : Polys k n :=
  ∏ ij ∈ pairs n, (variableAt b ij.1 - variableAt b ij.2)

private lemma discr_ne (b : Bool) : (discr b : Polys k n) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  apply sub_ne_zero.mpr
  intro he
  exact (Finset.mem_offDiag.mp hij).2.2 (congrArg Prod.snd (X_injective he))

private lemma discr_fixed (b : Bool) (g : G n) :
    g • (discr b : Polys k n) = discr b := by
  classical
  change (MulSemiringAction.toRingHom (G n) (Polys k n) g) _ = _
  simp only [discr, map_prod, map_sub, MulSemiringAction.toRingHom_apply, act_variable]
  apply Finset.prod_equiv (g.prodCongr g)
  · intro ij
    simp [pairs, Finset.mem_offDiag, g.injective.eq_iff]
  · intro ij _
    rfl

private lemma localized (T : Module.End (Invariants k n) (Polys k n)) (b : Bool) :
    ∃ c : G n → Polys k n, ∀ q, discr b * T q = ∑ g : G n, c g * (g • q) := by
  classical
  obtain ⟨c,hc⟩ := expand T b (pairs n) 1
  refine ⟨c, fun q => ?_⟩
  have hw (g : G n) (hg : g ≠ 1) : (weight b (pairs n) g : Polys k n) = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, g i ≠ i := by
      by_contra! h
      exact hg (Equiv.ext h)
    apply Finset.prod_eq_zero (i := (i,g i))
    · simp [pairs, Finset.mem_offDiag, Ne.symm hi]
    · exact sub_self _
  have hs : (∑ g : G n, weight b (pairs n) g * (g • q)) = discr b * q := by
    rw [Finset.sum_eq_single (1 : G n)]
    · simp [weight, discr]
    · intro g _ hg
      simp [hw g hg]
    · simp
  simpa only [one_mul, hs, fixed_mul T _ _ (discr_fixed b)] using hc q

private lemma uniqueCoeffs (c d : G n → Polys k n)
    (h : ∀ q : Polys k n, ∑ g, c g * (g • q) = ∑ g, d g * (g • q)) :
    ∀ g, c g = d g := by
  let f (g : G n) := MulDistribMulAction.toMonoidHom (Polys k n) g
  have hf : Function.Injective f := by
    intro g h e
    apply Equiv.ext
    intro i
    have hh : g • (variableAt false i : Polys k n) = h • variableAt false i :=
      DFunLike.congr_fun e _
    rw [act_variable, act_variable] at hh
    exact congrArg Prod.snd (X_injective hh)
  have li := (linearIndependent_monoidHom (Polys k n) (Polys k n)).comp f hf
  apply (Fintype.linearIndependent_iffₛ.mp li) c d
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  exact h q

private lemma block_of_mem (b : Bool) {v : Bool × Fin n} (hv : v ∈ (discr b : Polys k n).vars) :
    v.1 = b := by
  classical
  obtain ⟨ij,_,hm⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
  have hm' := Finset.mem_union.mp (vars_sub_subset _ hm)
  rcases hm' with hh | hh <;>
    simp only [variableAt, vars_X, Finset.mem_singleton] at hh <;> simp [hh]

private lemma discr_relPrime : IsRelPrime (discr false : Polys k n) (discr true) := by
  classical
  intro p h₀ h₁
  have sub (b : Bool) (h : p ∣ discr b) : p.vars ⊆ (discr b : Polys k n).vars := by
    obtain ⟨z,hz⟩ := h
    have hn := discr_ne (k := k) (n := n) b
    rw [hz] at hn ⊢
    have ⟨hp, hq⟩ := mul_ne_zero_iff.mp hn
    simp [vars_def, degrees_mul_eq hp hq]
  have he : p.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h₀' := block_of_mem false (sub false h₀ hv)
    have h₁' := block_of_mem true (sub true h₁ hv)
    simp_all
  have hp := vars_eq_empty_iff_eq_C.mp he
  have hn : p.coeff 0 ≠ 0 := by
    intro hz
    have : p = 0 := hp.trans (by simp [hz])
    exact discr_ne false (zero_dvd_iff.mp (this ▸ h₀))
  rw [hp]
  exact (isUnit_iff_ne_zero.mpr hn).map C

private lemma represent (T : Module.End (Invariants k n) (Polys k n)) :
    ∃ c : G n → Polys k n, ∀ q, T q = ∑ g, c g * (g • q) := by
  classical
  obtain ⟨u,hu⟩ := localized T false
  obtain ⟨v,hv⟩ := localized T true
  have he := uniqueCoeffs (fun g => discr true * u g) (fun g => discr false * v g) (by
    intro q
    simp only [mul_assoc, ← Finset.mul_sum, ← hu, ← hv]
    ring)
  have hd (g : G n) : discr false ∣ u g := by
    apply discr_relPrime.dvd_of_dvd_mul_left
    exact ⟨v g, he g⟩
  choose c hc using hd
  refine ⟨c, fun q => mul_left_cancel₀ (discr_ne false) ?_⟩
  rw [hu, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by rw [hc]; ring)

private noncomputable def operators : G n →* Module.End (Invariants k n) (Polys k n) where
  toFun g :=
    { toFun := (g • ·)
      map_add' := smul_add g
      map_smul' := fun b p => by
        change g • (b.val * p) = b.val * (g • p)
        rw [MulSemiringAction.smul_mul, b.property g] }
  map_one' := LinearMap.ext (one_smul _)
  map_mul' g h := LinearMap.ext (mul_smul g h)

private noncomputable def multipliers : Polys k n →+* Module.End (Invariants k n) (Polys k n) where
  toFun a :=
    { toFun := (a * ·)
      map_add' := mul_add a
      map_smul' := fun b p => by
        change a * (b.val * p) = b.val * (a * p)
        ring }
  map_zero' := LinearMap.ext zero_mul
  map_one' := LinearMap.ext one_mul
  map_add' a b := LinearMap.ext (add_mul a b)
  map_mul' a b := LinearMap.ext (mul_assoc a b)

private noncomputable def actionHom : SkewMonoidAlgebra (Polys k n) (G n) →+*
    Module.End (Invariants k n) (Polys k n) :=
  SkewMonoidAlgebra.liftNCRingHom
    multipliers operators
    (fun {x g} => LinearMap.ext (fun p => (MulSemiringAction.smul_mul g x p).symm))

private lemma action_single (g : G n) (p q : Polys k n) :
    actionHom (SkewMonoidAlgebra.single g p) q = p * (g • q) := by
  change (SkewMonoidAlgebra.liftNC multipliers.toAddMonoidHom operators
    (SkewMonoidAlgebra.single g p)) q = _
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

private lemma action_apply (z : SkewMonoidAlgebra (Polys k n) (G n)) (q : Polys k n) :
    actionHom z q = ∑ g, z.coeff g * (g • q) := by
  classical
  induction z using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g p => simp [action_single, SkewMonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply, hz, hw, SkewMonoidAlgebra.coeff_add,
      Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

end DiagonalEndomorphisms

open OMA.S_mo_116704 DiagonalEndomorphisms in
theorem OMA.solution : type_of% @OMA.S_mo_116704.main := by
  intro k _ _ n
  classical
  refine ⟨RingEquiv.ofBijective actionHom ⟨?_, ?_⟩, action_single⟩
  · intro x y e
    apply SkewMonoidAlgebra.coeff_injective
    exact Finsupp.ext (uniqueCoeffs _ _ fun q => by rw [← action_apply, ← action_apply, e])
  · intro T
    obtain ⟨c,hc⟩ := represent T
    refine ⟨⟨Finsupp.equivFunOnFinite.symm c⟩, LinearMap.ext fun q => ?_⟩
    rw [action_apply, hc]
    rfl
