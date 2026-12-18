import OMAStatements.S_mo_126771

open OMA.S_mo_126771

noncomputable def epsGen (n : ℕ) : Gen n → ℂ
  | Gen.E _ => 0
  | Gen.F _ => 0
  | Gen.K _ => -1
  | Gen.Kinv _ => -1

theorem eps_exists (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) :
    ∃ ε : Uq n A d q →ₐ[ℂ] ℂ, ∀ i, ε (Kel n A d q i) = -1 := by
  let f : FreeAlgebra ℂ (Gen n) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ (epsGen n)
  have hf : ∀ a b, UqRel n A d q a b → f a = f b := by
    intro a b h
    cases h <;> simp [f, epsGen]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨f, hf⟩, ?_⟩
  intro i
  simp [Kel, f, epsGen]

theorem oq_sub (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) :
    (Oq n A d q : Set (Uq n A d q → ℂ)) ⊆ HopfDual n A d q := by
  intro c hc
  obtain ⟨ε, _⟩ := eps_exists n A d q
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨V, _, _, _, ρ, φ, v, _, h2⟩ := hx
    refine ⟨Module.End ℂ V, inferInstance, inferInstance, inferInstance, ρ,
      φ.comp (LinearMap.applyₗ v), ?_⟩
    intro u
    simp [h2]
  | zero =>
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, ε, 0, fun u => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨B1, i1, a1, f1, π1, g1, h1⟩ := hx
    obtain ⟨B2, i2, a2, f2, π2, g2, h2⟩ := hy
    refine ⟨B1 × B2, inferInstance, inferInstance, inferInstance, AlgHom.prod π1 π2,
      g1.comp (LinearMap.fst ℂ B1 B2) + g2.comp (LinearMap.snd ℂ B1 B2), ?_⟩
    intro u
    simp [h1, h2]
  | smul t x _ hx =>
    obtain ⟨B1, i1, a1, f1, π1, g1, h1⟩ := hx
    refine ⟨B1, inferInstance, inferInstance, inferInstance, π1, t • g1, ?_⟩
    intro u
    simp [h1]

/-- exponential sum representation of the sequence `k ↦ c (K_i^k)` -/
def ExpSum (e : ℕ) (q : ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ a : ℤ →₀ ℂ, ∀ k : ℕ, c k = a.sum fun m z => z * (q ^ ((e : ℤ) * m)) ^ k

theorem eigen_expsum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ)
    (i0 : Fin n) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Uq n A d q →ₐ[ℂ] Module.End ℂ V) (h1 : IsType1 n A d q ρ) (φ : V →ₗ[ℂ] ℂ) (v : V) :
    ExpSum (d i0) q (fun k => φ (ρ (Kel n A d q i0 ^ k) v)) := by
  have hv : v ∈ Submodule.span ℂ {v : V | ∃ m : Fin n → ℤ,
      ∀ i, ρ (Kel n A d q i) v = q ^ ((d i : ℤ) * m i) • v} := by
    unfold IsType1 at h1
    rw [h1]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm⟩ := hx
    refine ⟨Finsupp.single (m i0) (φ x), fun k => ?_⟩
    have hk : ∀ k : ℕ, ρ (Kel n A d q i0 ^ k) x = (q ^ ((d i0 : ℤ) * m i0)) ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, map_mul, Module.End.mul_apply, hm i0, map_smul, ih, smul_smul, pow_succ]
        ring_nf
    beta_reduce
    rw [hk k, Finsupp.sum_single_index (by simp)]
    simp [mul_comm]
  | zero =>
    exact ⟨0, fun k => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun k => ?_⟩
    have ha' := ha k
    have hb' := hb k
    beta_reduce at ha' hb' ⊢
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), ← ha', ← hb', map_add, map_add]
  | smul t x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨t • a, fun k => ?_⟩
    have ha' := ha k
    beta_reduce at ha' ⊢
    rw [Finsupp.sum_smul_index' (by simp), map_smul, map_smul, smul_eq_mul, ha', Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

theorem oq_expsum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ) (q : ℂ) (i0 : Fin n)
    (c : Uq n A d q → ℂ) (hc : c ∈ Oq n A d q) :
    ExpSum (d i0) q (fun k => c (Kel n A d q i0 ^ k)) := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨V, _, _, _, ρ, φ, v, h1, h2⟩ := hx
    have := eigen_expsum n A d q i0 ρ h1 φ v
    simpa [h2] using this
  | zero => exact ⟨0, fun k => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun k => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring)]
    have ha' := ha k
    have hb' := hb k
    beta_reduce at ha' hb' ⊢
    simp only [Pi.add_apply]
    rw [ha', hb']
  | smul t x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨t • a, fun k => ?_⟩
    rw [Finsupp.sum_smul_index' (by simp)]
    have ha' := ha k
    beta_reduce at ha' ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ha', Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

theorem zpow_ne_neg_one (q : ℂ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (N : ℤ) : q ^ N ≠ -1 := by
  intro h
  by_cases hN : N = 0
  · subst hN
    simp at h
    have : (2 : ℂ) = 0 := by linear_combination h
    norm_num at this
  · have ht : q ^ N.natAbs = -1 := by
      rcases Int.natAbs_eq N with h' | h'
      · rw [← zpow_natCast, ← h']; exact h
      · have h'' : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← zpow_natCast, h'', zpow_neg, h]; norm_num
    apply hq (2 * N.natAbs) (by omega)
    rw [pow_mul', ht]; norm_num

theorem not_expsum (e : ℕ) (q : ℂ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    ¬ ExpSum e q (fun k => ((-1 : ℂ)) ^ k) := by
  rintro ⟨a, ha⟩
  have hp : ∀ p : Polynomial ℂ, p.eval (-1) = a.sum fun m z => z * p.eval (q ^ ((e : ℤ) * m)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [Polynomial.eval_add, hp, hr, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun m _ => ?_
      rw [Polynomial.eval_add]; ring
    | monomial k z =>
      simp only [Polynomial.eval_monomial]
      have ha' := ha k
      beta_reduce at ha'
      rw [ha', Finsupp.mul_sum]
      refine Finsupp.sum_congr fun m _ => ?_
      ring
  have h0 := hp (a.support.prod fun m => Polynomial.X - Polynomial.C (q ^ ((e : ℤ) * m)))
  rw [Polynomial.eval_prod] at h0
  have hz : (a.sum fun m z => z * (a.support.prod fun m' =>
      Polynomial.X - Polynomial.C (q ^ ((e : ℤ) * m'))).eval (q ^ ((e : ℤ) * m))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    dsimp only
    rw [Polynomial.eval_prod, Finset.prod_eq_zero hm (by simp), mul_zero]
  rw [hz] at h0
  have hne : (a.support.prod fun m => (Polynomial.X - Polynomial.C (q ^ ((e : ℤ) * m))).eval
      (-1 : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m _ h
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    exact zpow_ne_neg_one q hq _ (by linear_combination -h)
  exact hne h0

theorem OMA.solution : type_of% @OMA.S_mo_126771.main := by
  intro n hn A d _hd _hA q _hq0 hq
  refine ⟨oq_sub n A d q, ?_⟩
  obtain ⟨ε, hε⟩ := eps_exists n A d q
  refine ⟨(ε : Uq n A d q → ℂ), ⟨ℂ, inferInstance, inferInstance, inferInstance, ε,
    LinearMap.id, fun u => rfl⟩, ?_⟩
  intro hmem
  have i0 : Fin n := ⟨0, hn⟩
  have h := oq_expsum n A d q ⟨0, hn⟩ _ hmem
  apply not_expsum (d ⟨0, hn⟩) q hq
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun k => ?_⟩
  rw [← ha k]
  simp [hε]
