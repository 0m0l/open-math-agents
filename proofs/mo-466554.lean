import OMAStatements.S_mo_466554
import Mathlib

namespace Aux466554

universe u

lemma burn (k : Type u) [Field k] (n : ℕ)
    (H : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (hirr : ∀ W : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k),
      (∀ (g : H) (v : Fin n → AlgebraicClosure k), v ∈ W →
        (g.val.val.map (algebraMap k (AlgebraicClosure k))).mulVec v ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (x : Matrix (Fin n) (Fin n) k)
    (hx : ∀ g : H, Matrix.trace (x * g.val.val) = 0) : x = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    ext i
    exact i.elim0
  let ρ : H →* Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k) :=
    { toFun := fun g => Matrix.toLin' (g.val.val.map (algebraMap k (AlgebraicClosure k)))
      map_one' := by
        simp [Matrix.map_one]
        rfl
      map_mul' := by
        intro a b
        simp [Matrix.map_mul, Matrix.toLin'_mul]
        rfl }
  let R : Subalgebra (AlgebraicClosure k) (Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k)) :=
    Algebra.adjoin (AlgebraicClosure k) (MonoidHom.mrange ρ : Set _)
  have hsimple : IsSimpleModule R (Fin n → AlgebraicClosure k) := by
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    have hnt : Nontrivial (Submodule R (Fin n → AlgebraicClosure k)) := inferInstance
    refine { toNontrivial := hnt, eq_bot_or_eq_top := fun W => ?_ }
    let W' : Submodule (AlgebraicClosure k) (Fin n → AlgebraicClosure k) :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun c v hv => by
          have h1 := W.smul_mem (algebraMap (AlgebraicClosure k) R c) hv
          exact h1 }
    rcases hirr W' (fun g v hv => by
        have h1 := W.smul_mem (⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : R) hv
        exact h1) with h | h
    · left
      rw [eq_bot_iff]
      intro v hv
      have h2 : v ∈ W' := hv
      rw [h] at h2
      exact h2
    · right
      rw [eq_top_iff]
      intro v _
      have h2 : v ∈ W' := by rw [h]; trivial
      exact h2
  have hschur := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := R)
    (V := (Fin n → AlgebraicClosure k)) (AlgebraicClosure k)
  have hfin : Module.Finite (Module.End R (Fin n → AlgebraicClosure k)) (Fin n → AlgebraicClosure k) :=
    Module.Finite.of_restrictScalars_finite (AlgebraicClosure k) _ _
  have hdens := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R)
    (M := (Fin n → AlgebraicClosure k))
  have htop : ∀ f : Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k), f ∈ R := by
    intro f
    let F : Module.End (Module.End R (Fin n → AlgebraicClosure k)) (Fin n → AlgebraicClosure k) :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := by
          intro φ v
          obtain ⟨c, rfl⟩ := hschur.2 φ
          simp }
    obtain ⟨r, hr⟩ := hdens F
    have h3 : (r : Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k)) = f := by
      apply LinearMap.ext
      intro v
      exact congrArg (fun G => G v) hr
    rw [← h3]
    exact r.2
  have hspan : ∀ f : Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k),
      f ∈ Submodule.span (AlgebraicClosure k) (MonoidHom.mrange ρ : Set _) := by
    intro f
    have h1 := htop f
    have h2 := Algebra.adjoin_eq_span (AlgebraicClosure k) (MonoidHom.mrange ρ : Set (Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k)))
    rw [Submonoid.closure_eq] at h2
    rw [← h2]
    exact h1
  have hzero : ∀ f : Module.End (AlgebraicClosure k) (Fin n → AlgebraicClosure k),
      Matrix.trace (x.map (algebraMap k (AlgebraicClosure k)) * LinearMap.toMatrix' f) = 0 := by
    intro f
    refine Submodule.span_induction (p := fun f _ => Matrix.trace (x.map (algebraMap k (AlgebraicClosure k)) * LinearMap.toMatrix' f) = 0) ?_ ?_ ?_ ?_ (hspan f)
    · rintro _ ⟨g, rfl⟩
      show Matrix.trace (x.map (algebraMap k (AlgebraicClosure k)) * LinearMap.toMatrix' (Matrix.toLin' (g.val.val.map (algebraMap k (AlgebraicClosure k))))) = 0
      rw [LinearMap.toMatrix'_toLin', ← Matrix.map_mul, ← (algebraMap k (AlgebraicClosure k)).map_zero, ← hx g]
      simp [Matrix.trace, Matrix.diag]
    · simp
    · intro a b _ _ ha hb
      simp [Matrix.mul_add, Matrix.trace_add, ha, hb]
    · intro c a _ ha
      simp [ha]
  have hxt : x.map (algebraMap k (AlgebraicClosure k)) = 0 := by
    ext i j
    have h4 := hzero (Matrix.toLin' (Matrix.single j i (1 : AlgebraicClosure k)))
    rw [LinearMap.toMatrix'_toLin'] at h4
    have h4s : (∑ a, ∑ b, if j = b ∧ i = a then
        (algebraMap k (AlgebraicClosure k)) (x a b) else 0) = 0 := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply] using h4
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at h4s
    · simpa using h4s
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [Ne.symm ha]
    · simp
  ext i j
  have h5 := congrFun (congrFun hxt i) j
  simpa using h5

lemma conj_sum {k : Type u} [Field k] {n : ℕ} (u : (Matrix (Fin n) (Fin n) k)ˣ)
    (x : Matrix (Fin n) (Fin n) k) (m : ℕ) (hm : u ^ m = 1) :
    u.val * (∑ j ∈ Finset.range m, (u^j).val * x * ((u^j)⁻¹).val) * (u⁻¹).val
      = ∑ j ∈ Finset.range m, (u^j).val * x * ((u^j)⁻¹).val := by
  rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ j, u.val * ((u^j).val * x * ((u^j)⁻¹).val) * (u⁻¹).val
      = (u^(j+1)).val * x * ((u^(j+1))⁻¹).val := by
    intro j
    rw [pow_succ' u j, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  simp only [h1]
  have h2 := Finset.sum_range_succ (fun j => (u^j).val * x * ((u^j)⁻¹).val) m
  have h3 := Finset.sum_range_succ' (fun j => (u^j).val * x * ((u^j)⁻¹).val) m
  rw [h2] at h3
  simp only [hm, pow_zero] at h3
  exact (add_right_cancel h3).symm

lemma tr_term {k : Type u} [Field k] {n : ℕ} (u a : (Matrix (Fin n) (Fin n) k)ˣ)
    (hc : a⁻¹ * u * a = u)
    (x : Matrix (Fin n) (Fin n) k) :
    Matrix.trace (a.val * x * (a⁻¹).val * u.val) = Matrix.trace (x * u.val) := by
  rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc]
  congr 2
  have := congrArg Units.val hc
  simpa [mul_assoc] using this

end Aux466554

theorem OMA.solution : type_of% @OMA.S_mo_466554.main := by
  intro k _ _ p n _ _ hn H hcop hirr conjH stable A htr hst hne hirrA
  by_contra hcon
  push Not at hcon
  apply hne
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Aux466554.burn k n H hirr
  intro g
  by_cases hg : g = 1
  · subst hg
    simpa using htr x hx
  · have hpow : ∀ j : ℕ, (g ^ j).val = g.val ^ j := fun j => by simp
    have hmem : ∀ j : ℕ, ((g.val ^ j).val * x * ((g.val ^ j)⁻¹).val) ∈ A := by
      intro j
      have := hst (g ^ j) x hx
      simpa [conjH, hpow] using this
    have hN : (∑ j ∈ Finset.range (orderOf g.val), (g.val ^ j).val * x * ((g.val ^ j)⁻¹).val) ∈ A :=
      Submodule.sum_mem _ (fun j _ => hmem j)
    have hfix := Aux466554.conj_sum g.val x (orderOf g.val) (pow_orderOf_eq_one _)
    have hN0 : (∑ j ∈ Finset.range (orderOf g.val), (g.val ^ j).val * x * ((g.val ^ j)⁻¹).val) = 0 := by
      by_contra h0
      exact hcon _ hN h0 g hg hfix
    have htrace := congrArg (fun y => Matrix.trace (y * g.val.val)) hN0
    simp only [Finset.sum_mul, Matrix.trace_sum, zero_mul, Matrix.trace_zero] at htrace
    have hterm : ∀ j : ℕ, Matrix.trace ((g.val ^ j).val * x * ((g.val ^ j)⁻¹).val * g.val.val)
        = Matrix.trace (x * g.val.val) := by
      intro j
      apply Aux466554.tr_term
      rw [mul_assoc, ← pow_succ', pow_succ, ← mul_assoc, inv_mul_cancel, one_mul]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htrace
    rcases mul_eq_zero.mp htrace with h | h
    · exfalso
      rw [CharP.cast_eq_zero_iff k p] at h
      have hd : orderOf g.val ∣ Nat.card H := by
        have : orderOf g.val = orderOf g := by simp
        rw [this]
        exact orderOf_dvd_natCard g
      have hp : p ∣ Nat.card H := h.trans hd
      have hp1 := Nat.eq_one_of_dvd_coprimes hcop hp (dvd_refl p)
      exact (Fact.out : p.Prime).one_lt.ne' hp1
    · exact h
