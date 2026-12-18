import OMAStatements.S_mo_116719

open TensorProduct Polynomial OMA.S_mo_116719

namespace OMA.P_mo_116719

section general

variable {R : Type} [CommRing R]

theorem charPI (N : Type) [AddCommGroup N] [Module R N] :
    IsPureInjective R (CharacterModule N) := by
  intro X Y _ _ _ _ f _ hpure g
  obtain ⟨h, hh⟩ := (rTensor_injective_iff_lcomp_surjective.mp (hpure N)) g
  exact ⟨h, hh⟩

noncomputable def evC (L : Type) [AddCommGroup L] [Module R L] :
    L →ₗ[R] CharacterModule (CharacterModule L) where
  toFun l := AddMonoidHom.mk' (fun c : CharacterModule L => c l) (fun _ _ => rfl)
  map_add' a b := by
    ext c
    exact map_add c a b
  map_smul' r a := by
    ext c
    rfl

theorem evC_injective (L : Type) [AddCommGroup L] [Module R L] :
    Function.Injective (evC (R := R) L) := by
  refine (injective_iff_map_eq_zero (evC (R := R) L)).mpr fun l hl => ?_
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  have := congrArg (fun φ : CharacterModule (CharacterModule L) => φ c) hl
  exact this

theorem evC_pure (L : Type) [AddCommGroup L] [Module R L] : IsPure R (evC (R := R) L) := by
  intro N _ _
  rw [rTensor_injective_iff_lcomp_surjective]
  intro g
  let gt : N →ₗ[R] CharacterModule L :=
    { toFun := fun n => AddMonoidHom.mk' (fun l => g l n) (fun a b => by rw [map_add]; rfl)
      map_add' := fun n n' => by
        ext l
        exact map_add (g l) n n'
      map_smul' := fun r n => by
        ext l
        show g l (r • n) = g (r • l) n
        rw [g.map_smul r l]
        rfl }
  exact ⟨CharacterModule.dual gt, LinearMap.ext fun l => DFunLike.ext _ _ fun n => rfl⟩

theorem retract_of_PI {L : Type} [AddCommGroup L] [Module R L] (h : IsPureInjective R L) :
    ∃ p : CharacterModule (CharacterModule L) →ₗ[R] L, ∀ l, p (evC (R := R) L l) = l := by
  obtain ⟨p, hp⟩ := h L (CharacterModule (CharacterModule L)) (evC (R := R) L)
    (evC_injective L) (evC_pure L) LinearMap.id
  exact ⟨p, fun l => LinearMap.congr_fun hp l⟩

def SerComplete (r : R) (L : Type) [AddCommGroup L] [Module R L] : Prop :=
  ∀ b : ℕ → L, ∃ x : L, ∀ n : ℕ, ∃ z : L, x - ∑ i ∈ Finset.range n, r ^ i • b i = r ^ n • z

def torsR (r : R) (N : Type) [AddCommGroup N] [Module R N] : Submodule R N where
  carrier := {t | ∃ n : ℕ, r ^ n • t = 0}
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have ha : r ^ (m + n) • a = 0 := by rw [pow_add, mul_comm, mul_smul, hm, smul_zero]
    have hb : r ^ (m + n) • b = 0 := by rw [pow_add, mul_smul, hn, smul_zero]
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨n, hn⟩
    exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

theorem mem_torsR (r : R) {N : Type} [AddCommGroup N] [Module R N] (t : N) :
    t ∈ torsR r N ↔ ∃ n : ℕ, r ^ n • t = 0 := Iff.rfl

theorem pow_kill (r : R) {N : Type} [AddCommGroup N] [Module R N] {t : N} {m : ℕ}
    (hm : r ^ m • t = 0) (k : ℕ) (hk : m ≤ k) : r ^ k • t = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, mul_comm, mul_smul, hm, smul_zero]

theorem stab (r : R) {N : Type} [AddCommGroup N] [Module R N] (b : ℕ → CharacterModule N)
    (t : N) (m : ℕ) (hm : r ^ m • t = 0) (n : ℕ) (hn : m ≤ n) :
    ∑ i ∈ Finset.range n, b i (r ^ i • t) = ∑ i ∈ Finset.range m, b i (r ^ i • t) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [Finset.sum_range_succ, ih, pow_kill r hm n hmn, map_zero, add_zero]

theorem F_eq (r : R) {N : Type} [AddCommGroup N] [Module R N] (b : ℕ → CharacterModule N)
    (t : N) (m n : ℕ) (hm : r ^ m • t = 0) (hn : r ^ n • t = 0) :
    ∑ i ∈ Finset.range m, b i (r ^ i • t) = ∑ i ∈ Finset.range n, b i (r ^ i • t) := by
  rw [← stab r b t m hm (m + n) (by omega), ← stab r b t n hn (m + n) (by omega)]

theorem F_add (r : R) {N : Type} [AddCommGroup N] [Module R N] (b : ℕ → CharacterModule N)
    (t t' : N) (n : ℕ) :
    ∑ i ∈ Finset.range n, b i (r ^ i • (t + t')) =
      ∑ i ∈ Finset.range n, b i (r ^ i • t) + ∑ i ∈ Finset.range n, b i (r ^ i • t') := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add, map_add]

noncomputable def chiT (r : R) {N : Type} [AddCommGroup N] [Module R N]
    (b : ℕ → CharacterModule N) : CharacterModule (torsR r N) :=
  AddMonoidHom.mk'
    (fun t => ∑ i ∈ Finset.range (Classical.choose ((mem_torsR r (t : N)).mp t.2)),
      b i (r ^ i • (t : N))) (by
    intro t t'
    have h1 := Classical.choose_spec ((mem_torsR r (t : N)).mp t.2)
    have h2 := Classical.choose_spec ((mem_torsR r (t' : N)).mp t'.2)
    have h3 := Classical.choose_spec ((mem_torsR r ((t + t' : torsR r N) : N)).mp (t + t').2)
    set m := Classical.choose ((mem_torsR r (t : N)).mp t.2)
    set m' := Classical.choose ((mem_torsR r (t' : N)).mp t'.2)
    set m'' := Classical.choose ((mem_torsR r ((t + t' : torsR r N) : N)).mp (t + t').2)
    have e1 : r ^ (m + m') • (t : N) = 0 := pow_kill r h1 _ (by omega)
    have e2 : r ^ (m + m') • (t' : N) = 0 := pow_kill r h2 _ (by omega)
    have e3 : r ^ (m + m') • ((t + t' : torsR r N) : N) = 0 := by
      rw [Submodule.coe_add, smul_add, e1, e2, add_zero]
    rw [F_eq r b _ m'' (m + m') h3 e3, Submodule.coe_add, F_add, F_eq r b _ (m + m') m e1 h1,
      F_eq r b _ (m + m') m' e2 h2])

theorem chiT_apply (r : R) {N : Type} [AddCommGroup N] [Module R N]
    (b : ℕ → CharacterModule N) (t : N) (n : ℕ) (ht : r ^ n • t = 0) :
    chiT r b ⟨t, ⟨n, ht⟩⟩ = ∑ i ∈ Finset.range n, b i (r ^ i • t) := by
  show ∑ i ∈ Finset.range (Classical.choose ((mem_torsR r t).mp ⟨n, ht⟩)), b i (r ^ i • t) = _
  exact F_eq r b t _ n (Classical.choose_spec ((mem_torsR r t).mp ⟨n, ht⟩)) ht

theorem L1 {N : Type} [AddCommGroup N] [Module R N] (a : R) (φ : CharacterModule N)
    (h : ∀ t : N, a • t = 0 → φ t = 0) : ∃ z : CharacterModule N, φ = a • z := by
  let μ : N →ₗ[R] N := a • LinearMap.id
  let f : N →+ LinearMap.range μ := μ.rangeRestrict.toAddMonoidHom
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict μ
  let φ' : N →+ AddCircle (1 : ℚ) := AddMonoidHom.mk' (fun x => φ x) (fun a b => map_add φ a b)
  have hker : f.ker ≤ φ'.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    apply h
    have := congrArg Subtype.val hx
    exact this
  let ζ : LinearMap.range μ →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.liftOfRightInverse f (Function.surjInv hf) (Function.rightInverse_surjInv hf)
      ⟨φ', hker⟩
  have hζ : ∀ x, ζ (f x) = φ x := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply f (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) _ x
  obtain ⟨z, hz⟩ := CharacterModule.dual_surjective_of_injective (LinearMap.range μ).subtype
    (Submodule.injective_subtype _) (ζ : CharacterModule (LinearMap.range μ))
  refine ⟨z, DFunLike.ext _ _ fun m => ?_⟩
  rw [CharacterModule.smul_apply, ← hζ m]
  have := congrArg (fun c : CharacterModule (LinearMap.range μ) => c (f m)) hz
  exact this.symm

theorem char_ser (r : R) (N : Type) [AddCommGroup N] [Module R N] :
    SerComplete r (CharacterModule N) := by
  intro b
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective (torsR r N).subtype
    (Submodule.injective_subtype _) (chiT r b)
  refine ⟨χ, fun n => L1 _ _ fun t ht => ?_⟩
  let evt : CharacterModule N →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun c => c t) (fun _ _ => rfl)
  have e1 : χ t = chiT r b ⟨t, ⟨n, ht⟩⟩ := by
    have := congrArg (fun c : CharacterModule (torsR r N) => c ⟨t, ⟨n, ht⟩⟩) hχ
    exact this
  show evt (χ - ∑ i ∈ Finset.range n, r ^ i • b i) = 0
  rw [map_sub, map_sum]
  show χ t - ∑ i ∈ Finset.range n, b i (r ^ i • t) = 0
  rw [e1, chiT_apply r b t n ht, sub_self]

theorem ser_of_PI {L : Type} [AddCommGroup L] [Module R L] (h : IsPureInjective R L) (r : R) :
    SerComplete r L := by
  obtain ⟨p, hp⟩ := retract_of_PI h
  intro b
  obtain ⟨χ, hχ⟩ := char_ser r (CharacterModule L) (fun i => evC (R := R) L (b i))
  refine ⟨p χ, fun n => ?_⟩
  obtain ⟨z, hz⟩ := hχ n
  refine ⟨p z, ?_⟩
  have := congrArg p hz
  rw [map_sub, map_sum, map_smul] at this
  simpa [map_smul, hp] using this

end general

section concrete

abbrev AA := ℕ → AddCircle (1 : ℚ)

noncomputable abbrev sh : Module.End ℤ AA :=
  LinearMap.funLeft ℤ (AddCircle (1 : ℚ)) (fun j : ℕ => j + 1)

abbrev NN := Module.AEval' sh

abbrev MM := CharacterModule NN

noncomputable abbrev SS : Submonoid ℤ[X] := Submonoid.powers X

abbrev LL := LocalizedModule SS MM

def IsCh (ν : ℕ → NN) : Prop := ∀ k, (X : ℤ[X]) • ν (k + 1) = ν k

theorem chain_pow {ν : ℕ → NN} (hν : IsCh ν) (j : ℕ) :
    ∀ k, (X ^ j : ℤ[X]) • ν (k + j) = ν k := by
  induction j with
  | zero => intro k; simp
  | succ j ih =>
    intro k
    rw [pow_succ, mul_smul, show k + (j + 1) = (k + j) + 1 by omega, hν, ih]

theorem chain_smul {ν : ℕ → NN} (hν : IsCh ν) (a : ℤ[X]) : IsCh (fun k => a • ν k) := by
  intro k
  show (X : ℤ[X]) • a • ν (k + 1) = a • ν k
  rw [smul_comm, hν]

theorem natDeg_SS (s : SS) : ∃ k : ℕ, (s : ℤ[X]) = X ^ k ∧ (s : ℤ[X]).natDegree = k := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  exact ⟨k, hk.symm, by rw [← hk, Polynomial.natDegree_X_pow]⟩

noncomputable def evFun (ν : ℕ → NN) (p : MM × SS) : AddCircle (1 : ℚ) :=
  p.1 (ν (p.2 : ℤ[X]).natDegree)

theorem evFun_wd {ν : ℕ → NN} (hν : IsCh ν) (p p' : MM × SS) (h : p ≈ p') :
    evFun ν p = evFun ν p' := by
  obtain ⟨φ, s⟩ := p
  obtain ⟨φ', s'⟩ := p'
  have h' : LocalizedModule.r SS MM (φ, s) (φ', s') := h
  obtain ⟨u, hu⟩ := h'
  obtain ⟨k, hk, hkd⟩ := natDeg_SS s
  obtain ⟨k', hk', hkd'⟩ := natDeg_SS s'
  obtain ⟨a, ha, -⟩ := natDeg_SS u
  simp only [evFun, hkd, hkd']
  simp only [Submonoid.smul_def, hk, hk', ha] at hu
  have := congrArg (fun c : MM => c (ν (k + k' + a))) hu
  simp only [CharacterModule.smul_apply] at this
  rw [chain_pow hν a (k + k'), chain_pow hν k' k] at this
  rw [this, add_comm k k', chain_pow hν k k']

noncomputable def EvL (ν : ℕ → NN) (hν : IsCh ν) : LL →+ AddCircle (1 : ℚ) where
  toFun y := LocalizedModule.liftOn y (evFun ν) (evFun_wd hν)
  map_zero' := by
    have h0 : (0 : LL) = LocalizedModule.mk (0 : MM) (1 : SS) := by
      rw [LocalizedModule.zero_mk]
    show LocalizedModule.liftOn 0 _ _ = 0
    rw [h0, LocalizedModule.liftOn_mk]
    rfl
  map_add' := by
    intro y y'
    induction y, y' using LocalizedModule.induction_on₂ with
    | h φ φ' s s' =>
      obtain ⟨k, hk, hkd⟩ := natDeg_SS s
      obtain ⟨k', hk', hkd'⟩ := natDeg_SS s'
      have hd : ((s * s' : SS) : ℤ[X]).natDegree = k + k' := by
        rw [Submonoid.coe_mul, hk, hk', ← pow_add, Polynomial.natDegree_X_pow]
      simp only [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk]
      simp only [evFun]
      rw [hd, hkd, hkd']
      show (s' • φ) (ν (k + k')) + (s • φ') (ν (k + k')) = φ (ν k) + φ' (ν k')
      rw [Submonoid.smul_def, Submonoid.smul_def, CharacterModule.smul_apply,
        CharacterModule.smul_apply, hk, hk', chain_pow hν k' k, add_comm k k', chain_pow hν k k']

theorem EvL_mk {ν : ℕ → NN} (hν : IsCh ν) (φ : MM) (s : SS) :
    EvL ν hν (LocalizedModule.mk φ s) = φ (ν (s : ℤ[X]).natDegree) := by
  show LocalizedModule.liftOn (LocalizedModule.mk φ s) (evFun ν) (evFun_wd hν) = _
  rw [LocalizedModule.liftOn_mk]
  rfl

theorem EvL_smul {ν : ℕ → NN} (hν : IsCh ν) (a : ℤ[X]) (y : LL) :
    EvL ν hν (a • y) = EvL (fun k => a • ν k) (chain_smul hν a) y := by
  induction y using LocalizedModule.induction_on with
  | h φ s =>
    rw [LocalizedModule.smul'_mk, EvL_mk, EvL_mk]
    rfl

theorem EvL_zero {ν : ℕ → NN} (hν : IsCh ν) (h0 : ∀ k, ν k = 0) (y : LL) :
    EvL ν hν y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h φ s => rw [EvL_mk, h0, map_zero]

noncomputable def cc : MM :=
  AddMonoidHom.mk' (fun x : NN => ((Module.AEval'.of sh).symm x) 0) (fun x y => by
    rw [map_add]; rfl)

theorem cc_of (f : AA) : cc (Module.AEval'.of sh f) = f 0 := by
  show ((Module.AEval'.of sh).symm (Module.AEval'.of sh f)) 0 = f 0
  rw [LinearEquiv.symm_apply_apply]

theorem Csmul_of (t : ℤ) (f : AA) :
    (C t : ℤ[X]) • Module.AEval'.of sh f = Module.AEval'.of sh (t • f) := by
  rw [Module.AEval.C_smul, map_smul]
  rfl

noncomputable def bb (i : ℕ) : LL :=
  LocalizedModule.mk cc ⟨X ^ i, (Submonoid.mem_powers_iff _ _).mpr ⟨i, rfl⟩⟩

theorem not_ser : ¬ SerComplete (C 2 : ℤ[X]) LL := by
  intro H
  obtain ⟨x, hx⟩ := H bb
  induction x using LocalizedModule.induction_on with
  | h χ t =>
  obtain ⟨K, hK, hKd⟩ := natDeg_SS t
  set q : AddCircle (1 : ℚ) := ((1 / 2 ^ (K + 2) : ℚ) : AddCircle (1 : ℚ)) with hq
  have h2q : ((2 : ℤ) ^ (K + 2)) • q = 0 := by
    rw [hq, ← AddCircle.coe_zsmul]
    have : ((2 : ℤ) ^ (K + 2)) • (1 / 2 ^ (K + 2) : ℚ) = 1 := by
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    rw [this, AddCircle.coe_period]
  have h1q : ((2 : ℤ) ^ (K + 1)) • q ≠ 0 := by
    rw [hq, ← AddCircle.coe_zsmul]
    have : ((2 : ℤ) ^ (K + 1)) • (1 / 2 ^ (K + 2) : ℚ) = 1 / 2 := by
      rw [zsmul_eq_mul]
      push_cast
      rw [pow_succ (2 : ℚ) (K + 1)]
      field_simp
    rw [this, Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℚ) = 1 := by rw [hn]; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  let ν : ℕ → NN := fun k => Module.AEval'.of sh (fun j => if j + K + 1 = k then q else 0)
  have hν : IsCh ν := by
    intro k
    show (X : ℤ[X]) • Module.AEval'.of sh _ = Module.AEval'.of sh _
    rw [Module.AEval'.X_smul_of]
    congr 1
    funext j
    rw [LinearMap.funLeft_apply]
    by_cases hj : j + K + 1 = k
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]
  have hνK : ν K = 0 := by
    show Module.AEval'.of sh _ = 0
    rw [show (fun j : ℕ => if j + K + 1 = K then q else (0 : AddCircle (1 : ℚ))) = 0 from
      funext fun j => if_neg (by omega), map_zero]
  have hz0 : ∀ k, (C 2 : ℤ[X]) ^ (K + 2) • ν k = 0 := by
    intro k
    show (C 2 : ℤ[X]) ^ (K + 2) • Module.AEval'.of sh _ = 0
    rw [← Polynomial.C_pow, Csmul_of]
    rw [show ((2 : ℤ) ^ (K + 2)) • (fun j : ℕ => if j + K + 1 = k then q else
      (0 : AddCircle (1 : ℚ))) = 0 from ?_, map_zero]
    funext j
    rw [Pi.smul_apply]
    split_ifs
    · exact h2q
    · exact smul_zero _
  have hterm : ∀ i ∈ Finset.range (K + 2), EvL ν hν ((C 2 : ℤ[X]) ^ i • bb i) =
      if K + 1 = i then ((2 : ℤ) ^ i) • q else 0 := by
    intro i _
    rw [EvL_smul, bb, EvL_mk]
    simp only [Polynomial.natDegree_X_pow]
    show cc ((C 2 : ℤ[X]) ^ i • Module.AEval'.of sh _) = _
    rw [← Polynomial.C_pow, Csmul_of, cc_of, Pi.smul_apply]
    by_cases hi : K + 1 = i
    · rw [if_pos (by omega), if_pos hi]
    · rw [if_neg (by omega), if_neg hi, smul_zero]
  obtain ⟨z, hz⟩ := hx (K + 2)
  have key := congrArg (EvL ν hν) hz
  rw [map_sub, map_sum, EvL_mk, hKd, hνK, map_zero, EvL_smul, EvL_zero _ hz0 z,
    Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos (by simp), zero_sub,
    neg_eq_zero] at key
  exact h1q key

theorem final : ¬ ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (S : Submonoid R) (M : Type)
      [AddCommGroup M] [Module R M],
      IsPureInjective R M → IsPureInjective R (LocalizedModule S M) := by
  intro H
  exact not_ser (ser_of_PI (H ℤ[X] SS MM (charPI NN)) (C 2))

end concrete

end OMA.P_mo_116719

theorem OMA.solution : type_of% @OMA.S_mo_116719.main := OMA.P_mo_116719.final
