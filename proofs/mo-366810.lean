import OMAStatements.S_mo_366810

open Representation Module
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  {V : I → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]

  {W : Type} [AddCommGroup W] [Module ℂ W]

private theorem weighted (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0) (f : G → ℂ) :
    ∑ k, (finrank ℂ (V k) : ℂ) * ∑ g, (U k).character g * f g =
      (Nat.card G : ℂ) * f 1 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, table]
  simp

-- Sum translates of a rank-one map to obtain an intertwiner.
omit [DecidableEq G] in
private theorem trace_zero {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (X : Representation ℂ G W) (R : Representation ℂ G Y)
    (x : W) (hx : ∀ T : IntertwiningMap X R, T x = 0) (l : Dual ℂ W) :
    ∑ g, R.character g * l (X g⁻¹ x) = 0 := by
  let A := linHom X R
  have h (y : Y) : ∑ g, l (X g⁻¹ x) • R g y = 0 := by
    let F : W →ₗ[ℂ] Y := l.smulRight y
    have hi : (∑ g, A g F) ∈ A.invariants := by
      intro t
      rw [map_sum]
      simp_rw [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft t) (fun g => A g F)
    have hT := hx (invariantsEquivIntertwiningMap X R ⟨_, hi⟩)
    change (∑ g, A g F) x = 0 at hT
    rw [LinearMap.sum_apply] at hT
    simpa [A, linHom, F] using hT
  have hz : (∑ g, l (X g⁻¹ x) • R g) = 0 := by
    ext y
    simpa [LinearMap.sum_apply] using h y
  have ht := congrArg (LinearMap.trace ℂ Y) hz
  simpa [map_sum, character, mul_comm] using ht

theorem OMA.solution : type_of% @OMA.S_mo_366810.main := by
  intro G I _ _ _ _ V _ _ _ U _ table i j X n C
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  have hm (k : I) := card_inv_mul_sum_char_mul_char_eq_finrank X (U k)
  constructor
  · intro k
    simpa only [n, X, char_tensor, Pi.mul_apply] using (hm k).symm
  refine ⟨⟨fun k => Module.finBasis ℂ (IntertwiningMap X (U k))⟩, ?_⟩
  intro b
  let L : TensorProduct ℂ (V i) (V j) →ₗ[ℂ] (∀ k, Fin (n k) → V k) :=
    LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hall (k : I) (T : IntertwiningMap X (U k)) : T x = 0 := by
      rw [← (b k).sum_repr T, IntertwiningMap.sum_apply]
      apply Finset.sum_eq_zero
      intro a _
      have ha : b k a x = 0 := congrFun (congrFun hx k) a
      rw [IntertwiningMap.smul_apply, ha, smul_zero]
    apply (forall_dual_apply_eq_zero_iff ℂ x).mp
    intro l
    have hw := weighted U table (fun g => l (X g⁻¹ x))
    simp_rw [fun k => trace_zero X (U k) x (hall k) l] at hw
    simpa [hc] using hw.symm
  have dim : finrank ℂ (TensorProduct ℂ (V i) (V j)) =
      finrank ℂ (∀ k, Fin (n k) → V k) := by
    simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    apply Nat.cast_injective (R := ℂ)
    simp only [Nat.cast_sum, Nat.cast_mul, n, ← hm]
    have hw := weighted U table (fun g => X.character g⁻¹)
    rw [inv_one, char_one] at hw
    rw [← inv_mul_cancel_left₀ hc (finrank ℂ (TensorProduct ℂ (V i) (V j)) : ℂ),
      ← hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let e := LinearEquiv.ofBijective L ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e.trans C.symm, ?_, ?_⟩
  · intro x k a
    exact congrFun (congrFun (C.apply_symm_apply (e x)) k) a
  · intro g x k a
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact IntertwiningMap.isIntertwining X (U k) (b k a) g x
