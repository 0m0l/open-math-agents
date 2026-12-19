import OMAStatements.S_mo_205998
import Mathlib
-- Credit: @pankajarm

namespace OMA.X205998

open OMA.S_mo_205998

theorem part1 (K A M : Type) [Field K] [Ring A] [AddCommGroup M] [Module K M] [Module A M]
    (h : IsBrick K A M) : IsIndecomposable A M := by
  refine ⟨h.1, fun U V hUV => ?_⟩
  obtain ⟨c, hc⟩ := h.2 (U.subtype ∘ₗ Submodule.linearProjOfIsCompl U V hUV)
  by_contra hne
  push Not at hne
  obtain ⟨hU, hV⟩ := hne
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have e1 := hc x
  have e2 := hc y
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at e1 e2
  have p1 : (U.linearProjOfIsCompl V hUV x : M) = x :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hUV ⟨x, hxU⟩)
  have p2 : (U.linearProjOfIsCompl V hUV y : M) = 0 :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hUV ⟨y, hyV⟩)
  rw [p1] at e1
  rw [p2] at e2
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at e1; exact hx0 e1
  exact hy0 ((smul_eq_zero.mp e2.symm).resolve_left hc0)

theorem part2 (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M] (h : Module.finrank K M = 1) :
    IsBrick K A M := by
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (by rw [h]; norm_num)
  refine ⟨inferInstance, fun f => ?_⟩
  obtain ⟨v, hv, hspan⟩ := (finrank_eq_one_iff' (K := K) (V := M)).mp h
  obtain ⟨c, hc⟩ := hspan (f v)
  refine ⟨c, fun x => ?_⟩
  obtain ⟨d, rfl⟩ := hspan x
  rw [← algebraMap_smul A d v, f.map_smul, algebraMap_smul, ← hc, smul_comm, algebraMap_smul]

section P3
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (m : Ideal A)

theorem quot_finrank (hm : m ≠ ⊤) (hc : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m) :
    Module.finrank K (A ⧸ m) = 1 := by
  have : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm
  rw [finrank_eq_one_iff_of_nonzero' (1 : A ⧸ m) one_ne_zero]
  intro w
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨c, hc⟩ := hc a
  refine ⟨c, ?_⟩
  rw [Algebra.smul_def, mul_one, ← Ideal.Quotient.mk_algebraMap]
  exact (Ideal.Quotient.eq.mpr hc).symm

variable {M : Type} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

theorem m_acts_zero (hr : ∃ r : ℕ, m ^ r = ⊥) (hB : IsBrick K A M) :
    ∀ a ∈ m, ∀ x : M, a • x = 0 := by
  intro a ha x
  obtain ⟨r, hr⟩ := hr
  have hnt := hB.1
  obtain ⟨c, hc⟩ := hB.2 (a • LinearMap.id)
  have hc' : ∀ y : M, a • y = c • y := fun y => by simpa using hc y
  have hpow : ∀ n : ℕ, ∀ y : M, a ^ n • y = c ^ n • y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, mul_smul, hc', ih, pow_succ, mul_smul, smul_comm]
  have har : a ^ r = 0 := by
    have : a ^ r ∈ m ^ r := Ideal.pow_mem_pow ha r
    rw [hr] at this
    exact (Submodule.mem_bot A).mp this
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have : c ^ r • y = 0 := by rw [← hpow, har, zero_smul]
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp this).resolve_right hy)
  rw [hc', hc0, zero_smul]

theorem act_scalar (hr : ∃ r : ℕ, m ^ r = ⊥) (hB : IsBrick K A M) (a : A) (c : K)
    (hac : a - algebraMap K A c ∈ m) (x : M) : a • x = c • x := by
  have := m_acts_zero m hr hB _ hac x
  rw [sub_smul, algebraMap_smul, sub_eq_zero] at this
  exact this

theorem brick_finrank (hc : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    (hr : ∃ r : ℕ, m ^ r = ⊥) (hB : IsBrick K A M) : Module.finrank K M = 1 := by
  have hnt := hB.1
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  rw [finrank_eq_one_iff_of_nonzero' v hv]
  intro w
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K M, φ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).mp hcon)
  let g : M →ₗ[K] M := (φ v)⁻¹ • φ.smulRight w
  let g' : M →ₗ[A] M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro a x
        obtain ⟨c, hac⟩ := hc a
        simp only [RingHom.id_apply]
        rw [act_scalar m hr hB a c hac, g.map_smul, act_scalar m hr hB a c hac] }
  obtain ⟨d, hd⟩ := hB.2 g'
  refine ⟨d, ?_⟩
  rw [← hd v]
  show (φ v)⁻¹ • (φ v • w) = w
  rw [smul_smul, inv_mul_cancel₀ hφ, one_smul]

theorem brick_iso (hc : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m)
    (hr : ∃ r : ℕ, m ^ r = ⊥) (hB : IsBrick K A M) : Nonempty (M ≃ₗ[A] A ⧸ m) := by
  have hnt := hB.1
  have h1 := brick_finrank m hc hr hB
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hsp := (finrank_eq_one_iff_of_nonzero' v hv).mp h1
  let L : A →ₗ[A] M := LinearMap.toSpanSingleton A M v
  have hL : m ≤ LinearMap.ker L := by
    intro a ha
    rw [LinearMap.mem_ker]
    exact m_acts_zero m hr hB a ha v
  let Q : (A ⧸ m) →ₗ[A] M := Submodule.liftQ m L hL
  have hinj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective m q
    have e : a • v = 0 := hq
    obtain ⟨c, hac⟩ := hc a
    rw [act_scalar m hr hB a c hac] at e
    have hc0 : c = 0 := (smul_eq_zero.mp e).resolve_right hv
    rw [hc0, map_zero, sub_zero] at hac
    exact (Submodule.Quotient.mk_eq_zero m).mpr hac
  have hsurj : Function.Surjective Q := by
    intro w
    obtain ⟨c, rfl⟩ := hsp w
    refine ⟨Submodule.Quotient.mk (algebraMap K A c), ?_⟩
    show algebraMap K A c • v = c • v
    rw [algebraMap_smul]
  exact ⟨(LinearEquiv.ofBijective Q ⟨hinj, hsurj⟩).symm⟩

end P3

theorem part3 : ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] (m : Ideal A),
      m ≠ ⊤ →
      (∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m) →
      (∃ r : ℕ, m ^ r = ⊥) →
      IsBrick K A (A ⧸ m) ∧
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M]
        [IsScalarTower K A M] [Module.Finite K M],
        (IsBrick K A M ↔ Module.finrank K M = 1) ∧
        (IsBrick K A M → Nonempty (M ≃ₗ[A] A ⧸ m)) := by
  intro K A _ _ _ m hm hc hr
  refine ⟨part2 K A (A ⧸ m) (quot_finrank m hm hc), fun M _ _ _ _ _ => ⟨⟨brick_finrank m hc hr,
    part2 K A M⟩, brick_iso m hc hr⟩⟩

def FF (K : Type) (_μ : K) : Type := K × K

instance FF.instACG (K : Type) [Field K] (μ : K) : AddCommGroup (FF K μ) :=
  inferInstanceAs (AddCommGroup (K × K))

instance FF.instModK (K : Type) [Field K] (μ : K) : Module K (FF K μ) :=
  inferInstanceAs (Module K (K × K))

def FF.mk {K : Type} (μ : K) (x y : K) : FF K μ := (x, y)

theorem FF.add_fst {K : Type} [Field K] {μ : K} (v w : FF K μ) : (v + w).1 = v.1 + w.1 := rfl
theorem FF.add_snd {K : Type} [Field K] {μ : K} (v w : FF K μ) : (v + w).2 = v.2 + w.2 := rfl
theorem FF.zero_fst {K : Type} [Field K] {μ : K} : (0 : FF K μ).1 = 0 := rfl
theorem FF.zero_snd {K : Type} [Field K] {μ : K} : (0 : FF K μ).2 = 0 := rfl
theorem FF.smul_fst {K : Type} [Field K] {μ : K} (c : K) (v : FF K μ) : (c • v).1 = c * v.1 := rfl
theorem FF.smul_snd {K : Type} [Field K] {μ : K} (c : K) (v : FF K μ) : (c • v).2 = c * v.2 := rfl
theorem FF.ext' {K : Type} {μ : K} {v w : FF K μ} (h1 : v.1 = w.1) (h2 : v.2 = w.2) : v = w :=
  Prod.ext h1 h2

abbrev TT (K : Type) [Field K] := TrivSqZeroExt K (K × K)

def FF.act {K : Type} [Field K] (μ : K) (a : TT K) (v : FF K μ) : FF K μ :=
  ((a.fst * v.1, a.fst * v.2 + (a.snd.1 + μ * a.snd.2) * v.1) : K × K)

theorem FF.act_fst {K : Type} [Field K] (μ : K) (a : TT K) (v : FF K μ) :
    (FF.act μ a v).1 = a.fst * v.1 := rfl
theorem FF.act_snd {K : Type} [Field K] (μ : K) (a : TT K) (v : FF K μ) :
    (FF.act μ a v).2 = a.fst * v.2 + (a.snd.1 + μ * a.snd.2) * v.1 := rfl

instance FF.instModT (K : Type) [Field K] (μ : K) : Module (TT K) (FF K μ) where
  smul := FF.act μ
  one_smul v := by
    show FF.act μ 1 v = v
    apply FF.ext' <;> simp [FF.act_fst, FF.act_snd]
  mul_smul a b v := by
    show FF.act μ (a * b) v = FF.act μ a (FF.act μ b v)
    apply FF.ext' <;>
      simp only [FF.act_fst, FF.act_snd, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, op_smul_eq_smul] <;>
      ring
  smul_zero a := by
    show FF.act μ a 0 = 0
    apply FF.ext' <;> simp [FF.act_fst, FF.act_snd, FF.zero_fst, FF.zero_snd]
  smul_add a v w := by
    show FF.act μ a (v + w) = FF.act μ a v + FF.act μ a w
    apply FF.ext' <;> simp only [FF.act_fst, FF.act_snd, FF.add_fst, FF.add_snd] <;> ring
  add_smul a b v := by
    show FF.act μ (a + b) v = FF.act μ a v + FF.act μ b v
    apply FF.ext' <;> simp only [FF.act_fst, FF.act_snd, FF.add_fst, FF.add_snd,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.fst_add, Prod.snd_add] <;> ring
  zero_smul v := by
    show FF.act μ 0 v = 0
    apply FF.ext' <;> simp [FF.act_fst, FF.act_snd, FF.zero_fst, FF.zero_snd]

theorem FF.tsmul_fst {K : Type} [Field K] {μ : K} (a : TT K) (v : FF K μ) :
    (a • v).1 = a.fst * v.1 := rfl
theorem FF.tsmul_snd {K : Type} [Field K] {μ : K} (a : TT K) (v : FF K μ) :
    (a • v).2 = a.fst * v.2 + (a.snd.1 + μ * a.snd.2) * v.1 := rfl

instance FF.instTower (K : Type) [Field K] (μ : K) : IsScalarTower K (TT K) (FF K μ) where
  smul_assoc c a v := by
    apply FF.ext'
    · simp only [FF.tsmul_fst, FF.smul_fst, TrivSqZeroExt.fst_smul, smul_eq_mul]; ring
    · simp only [FF.tsmul_snd, FF.smul_snd, FF.smul_fst, FF.tsmul_fst, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring

theorem FF.top_of {K : Type} [Field K] {μ : K} (W : Submodule (TT K) (FF K μ)) (w : FF K μ)
    (hw : w ∈ W) (h1 : w.1 ≠ 0) : W = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let a : TT K := TrivSqZeroExt.inl (z.1 / w.1) + TrivSqZeroExt.inr ((z.2 - z.1 / w.1 * w.2) / w.1, 0)
  have : a • w = z := by
    apply FF.ext'
    · rw [FF.tsmul_fst]; simp [a]; field_simp
    · rw [FF.tsmul_snd]; simp [a]; field_simp; ring
  rw [← this]
  exact W.smul_mem a hw

theorem FF.indec (K : Type) [Field K] (μ : K) : IsIndecomposable (TT K) (FF K μ) := by
  refine ⟨inferInstanceAs (Nontrivial (K × K)), fun U V hUV => ?_⟩
  have hmem : FF.mk μ (1 : K) 0 ∈ U ⊔ V := by rw [hUV.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  have h1 : u.1 + v.1 = 1 := by
    have : (u + v).1 = 1 := by rw [huv]; rfl
    rwa [FF.add_fst] at this
  by_cases hu1 : u.1 = 0
  · left
    have hV := FF.top_of V v hv (by rw [hu1] at h1; rw [zero_add] at h1; rw [h1]; exact one_ne_zero)
    have := hUV.inf_eq_bot
    rwa [hV, inf_top_eq] at this
  · right
    have hU := FF.top_of U u hu hu1
    have := hUV.inf_eq_bot
    rwa [hU, top_inf_eq] at this

theorem FF.noniso (K : Type) [Field K] (μ ν : K) (h : μ ≠ ν)
    (φ : FF K μ ≃ₗ[TT K] FF K ν) : False := by
  let e : TT K := TrivSqZeroExt.inr (-μ, 1)
  have he : ∀ v : FF K μ, e • v = 0 := by
    intro v; apply FF.ext'
    · rw [FF.tsmul_fst]; simp [e, FF.zero_fst]
    · rw [FF.tsmul_snd]; simp [e, FF.zero_snd]
  have key : ∀ v : FF K μ, (φ v).1 = 0 := by
    intro v
    have h2 := φ.map_smul e v
    rw [he, map_zero] at h2
    have h3 := congrArg (fun z : FF K ν => z.2) h2
    simp only [FF.tsmul_snd, FF.zero_snd] at h3
    simp [e] at h3
    rcases h3 with h3 | h3
    · exact (h (by linear_combination -h3)).elim
    · exact h3
  have := key (φ.symm (FF.mk ν 1 0))
  simp only [LinearEquiv.apply_symm_apply] at this
  exact one_ne_zero this

theorem part4 : ∀ (K : Type) [Field K],
      Module.finrank K (TrivSqZeroExt K (K × K)) = 3 ∧
      (∃ m : Ideal (TrivSqZeroExt K (K × K)),
        m ≠ ⊤ ∧
        m ^ 2 = ⊥ ∧
        ∀ a : TrivSqZeroExt K (K × K),
          ∃ c : K, a - algebraMap K (TrivSqZeroExt K (K × K)) c ∈ m) ∧
      ∃ (F : K → Type) (_ : ∀ μ, AddCommGroup (F μ)) (_ : ∀ μ, Module K (F μ))
        (_ : ∀ μ, Module (TrivSqZeroExt K (K × K)) (F μ)),
        (∀ μ, IsScalarTower K (TrivSqZeroExt K (K × K)) (F μ)) ∧
        (∀ μ, Module.finrank K (F μ) = 2) ∧
        (∀ μ, IsIndecomposable (TrivSqZeroExt K (K × K)) (F μ)) ∧
        (∀ μ ν, μ ≠ ν → ¬ Nonempty (F μ ≃ₗ[TrivSqZeroExt K (K × K)] F ν)) := by
  intro K _
  refine ⟨?_, ?_, ⟨fun μ => FF K μ, fun μ => FF.instACG K μ, fun μ => FF.instModK K μ,
    fun μ => FF.instModT K μ, fun μ => FF.instTower K μ, ?_, fun μ => FF.indec K μ,
    fun μ ν h ⟨φ⟩ => FF.noniso K μ ν h φ⟩⟩
  · show Module.finrank K (K × (K × K)) = 3
    simp [Module.finrank_prod]
  · refine ⟨RingHom.ker (TrivSqZeroExt.fstHom K K (K × K)).toRingHom, ?_, ?_, ?_⟩
    · intro h
      have : (1 : TrivSqZeroExt K (K × K)) ∈ RingHom.ker (TrivSqZeroExt.fstHom K K (K × K)).toRingHom := by
        rw [h]; trivial
      simp at this
    · rw [pow_two, eq_bot_iff]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply] at ha hb
      rw [Submodule.mem_bot]
      ext
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · intro a
      refine ⟨a.fst, ?_⟩
      simp [RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl]
  · intro μ
    show Module.finrank K (K × K) = 2
    simp [Module.finrank_prod]

theorem solution' : type_of% @OMA.S_mo_205998.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.X205998

theorem OMA.solution : type_of% @OMA.S_mo_205998.main := OMA.X205998.solution'

