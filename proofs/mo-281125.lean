import OMAStatements.S_mo_281125
import Mathlib

namespace OMA_H_S
open unitInterval CategoryTheory
open scoped ContinuousMap

lemma eh {Y : Type*} [TopologicalSpace Y] [HSpace Y] (p q : Path (HSpace.e : Y) HSpace.e) :
    (p.trans q).Homotopic (q.trans p) := by
  have he : HSpace.hmul ((HSpace.e : Y), (HSpace.e : Y)) = HSpace.e := HSpace.hmul_e_e
  let m : C(Y × Y, Y) := HSpace.hmul
  let M : ∀ (a b : Path (HSpace.e : Y) HSpace.e), Path (HSpace.e : Y) HSpace.e :=
    fun a b => ((a.prod b).map m.continuous).cast he.symm he.symm
  let r : Path (HSpace.e : Y) HSpace.e := Path.refl _
  have h1 : (M p r).Homotopic p := by
    refine ⟨{ toHomotopy := (HSpace.hmulE.toHomotopy.compContinuousMap p.toContinuousMap).cast ?_ ?_, prop' := ?_ }⟩
    · ext t; rfl
    · ext t; rfl
    · intro s t ht
      have key : ∀ y : Y, y = HSpace.e → HSpace.hmulE.toHomotopy (s, y) = m (y, HSpace.e) := by
        intro y hy
        exact HSpace.hmulE.prop' s y hy
      rcases ht with rfl | rfl
      · exact key _ p.source
      · exact key _ p.target
  have h2 : (M r q).Homotopic q := by
    refine ⟨{ toHomotopy := (HSpace.eHmul.toHomotopy.compContinuousMap q.toContinuousMap).cast ?_ ?_, prop' := ?_ }⟩
    · ext t; rfl
    · ext t; rfl
    · intro s t ht
      have key : ∀ y : Y, y = HSpace.e → HSpace.eHmul.toHomotopy (s, y) = m (HSpace.e, y) := by
        intro y hy
        exact HSpace.eHmul.prop' s y hy
      rcases ht with rfl | rfl
      · exact key _ q.source
      · exact key _ q.target
  have hM : ∀ a b c d : Path (HSpace.e : Y) HSpace.e,
      (M a b).trans (M c d) = M (a.trans c) (b.trans d) := by
    intro a b c d
    ext t
    simp only [M, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.prod_coe]
    split_ifs <;> rfl
  have hc : ∀ a b c d : Path (HSpace.e : Y) HSpace.e, a.Homotopic c → b.Homotopic d →
      (M a b).Homotopic (M c d) := by
    rintro a b c d ⟨F⟩ ⟨G⟩
    refine ⟨{ toFun := fun x => m (F x, G x), continuous_toFun := by fun_prop,
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro t; simp [M]
    · intro t; simp [M]
    · intro s t ht
      change m (F (s, t), G (s, t)) = m (a t, b t)
      rw [F.eq_fst s ht, G.eq_fst s ht]
      rfl
  have a1 : ((M p r).trans (M r q)).Homotopic (M p q) := by
    rw [hM]
    exact hc _ _ _ _ ⟨(Path.Homotopy.transRefl p).symm.symm⟩ ⟨Path.Homotopy.reflTrans q⟩
  have a2 : ((M r q).trans (M p r)).Homotopic (M p q) := by
    rw [hM]
    exact hc _ _ _ _ ⟨Path.Homotopy.reflTrans p⟩ ⟨Path.Homotopy.transRefl q⟩
  exact ((Path.Homotopic.hcomp h1 h2).symm.trans (a1.trans a2.symm)).trans (Path.Homotopic.hcomp h2 h1)

lemma comm_e {Y : Type*} [TopologicalSpace Y] [HSpace Y]
    (α β : FundamentalGroup Y HSpace.e) : α * β = β * α := by
  have key : ∀ a b : Path.Homotopic.Quotient (HSpace.e : Y) HSpace.e, a.trans b = b.trans a := by
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q => exact Quotient.sound (eh p q)
  exact key _ _

noncomputable def eqv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (h : Y ≃ₕ Z) (y : Y) :
    FundamentalGroup Y y ≃* FundamentalGroup Z (h y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h).functor).mulEquivEnd (FundamentalGroupoid.mk y)

lemma gf {X : Type*} [TopologicalSpace X] {x : X} (w : Path x x) :
    ∃ f g : C(Path x x, Path x x), (∀ a, f a = a.trans w.symm) ∧ (∀ a, g a = a.trans w) ∧
      (g.comp f).Homotopic (ContinuousMap.id _) := by
  have ct : ∀ v : Path x x, Continuous (fun a : Path x x => a.trans v) :=
    fun v => continuous_id.path_trans continuous_const
  refine ⟨⟨_, ct w.symm⟩, ⟨_, ct w⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  let k : C(Path x x, Path x x) := ⟨_, ct (w.symm.trans w)⟩
  have h1 : (ContinuousMap.comp ⟨_, ct w⟩ ⟨_, ct w.symm⟩).Homotopic k := by
    let φ : I → ℝ := fun t => Path.Homotopy.transAssocReparamAux t
    have hφ : Continuous φ := Path.Homotopy.continuous_transAssocReparamAux
    let u : I × I → I := fun z => Set.projIcc 0 1 zero_le_one ((1 - (z.1 : ℝ)) * φ z.2 + (z.1 : ℝ) * z.2)
    have hu : Continuous u := by
      refine continuous_projIcc.comp ?_
      fun_prop
    have u0 : ∀ s : I, u (s, 0) = 0 := by
      intro s
      simp [u, φ, Path.Homotopy.transAssocReparamAux_zero]
    have u1 : ∀ s : I, u (s, 1) = 1 := by
      intro s
      simp [u, φ, Path.Homotopy.transAssocReparamAux_one]
    let H : I × Path x x → Path x x := fun z =>
      { toFun := fun t => (z.2.trans (w.symm.trans w)) (u (z.1, t))
        continuous_toFun := (Path.continuous _).comp (hu.comp (by fun_prop))
        source' := by simp only [u0, Path.source]
        target' := by simp only [u1, Path.target] }
    have hH : Continuous H := by
      apply Path.continuous_uncurry_iff.mp
      change Continuous (fun q : (I × Path x x) × I => (q.1.2.trans (w.symm.trans w)) (u (q.1.1, q.2)))
      have c : Continuous (fun q : Path x x × I => (q.1.trans (w.symm.trans w)) q.2) :=
        continuous_eval.comp (((ct (w.symm.trans w)).comp continuous_fst).prodMk continuous_snd)
      exact c.comp ((continuous_snd.comp continuous_fst).prodMk (hu.comp (by fun_prop)))
    refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro a
      change H (0, a) = (a.trans w.symm).trans w
      rw [Path.Homotopy.trans_assoc_reparam a w.symm w]
      ext t
      have : u (0, t) = ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩ := by
        simp only [u, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        exact Set.projIcc_of_mem _ (Path.Homotopy.transAssocReparamAux_mem_I t)
      exact congrArg (a.trans (w.symm.trans w)) this
    · intro a
      ext t
      have : u (1, t) = t := by simp [u]
      exact congrArg (a.trans (w.symm.trans w)) this
  have h2 : k.Homotopic ⟨_, ct (Path.refl x)⟩ := by
    obtain ⟨F⟩ : (w.symm.trans w).Homotopic (Path.refl x) := ⟨(Path.Homotopy.reflSymmTrans w).symm⟩
    refine ⟨{ toFun := fun z => z.2.trans (F.eval z.1), continuous_toFun := ?_,
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · refine Continuous.path_trans continuous_snd ?_
      apply Path.continuous_uncurry_iff.mp
      exact F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · intro a; simp [k]
    · intro a; simp
  have h3 : (⟨_, ct (Path.refl x)⟩ : C(Path x x, Path x x)).Homotopic (ContinuousMap.id _) := by
    refine ⟨(HSpace.hmulE (X := Path x x)).toHomotopy.cast ?_ rfl⟩
    ext1 a; rfl
  exact h1.trans (h2.trans h3)

lemma comm_any {X : Type*} [TopologicalSpace X] {x : X} (w : Path x x)
    (α β : FundamentalGroup (Path x x) w) : α * β = β * α := by
  obtain ⟨f, g, hf, hg, h1⟩ := gf w
  obtain ⟨f', g', hf', hg', h2⟩ := gf w.symm
  have e1 : f' = g := by
    ext1 a; rw [hf', hg, Path.symm_symm]
  have e2 : g' = f := by
    ext1 a; rw [hg', hf]
  rw [e1, e2] at h2
  let h : Path x x ≃ₕ Path x x := ⟨f, g, h1, h2⟩
  have j : Joined (h w) (HSpace.e : Path x x) := by
    change Joined (f w) (Path.refl x)
    rw [hf]
    obtain ⟨F⟩ : (w.trans w.symm).Homotopic (Path.refl x) := ⟨(Path.Homotopy.reflTransSymm w).symm⟩
    refine ⟨{ toFun := fun s => F.eval s, continuous_toFun := ?_, source' := ?_, target' := ?_ }⟩
    · apply Path.continuous_uncurry_iff.mp
      exact F.continuous
    · simp
    · simp
  obtain ⟨γ⟩ := j
  let E := (eqv h w).trans (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
  apply E.injective
  rw [map_mul, map_mul]
  exact comm_e _ _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_281125.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _
    have hk : (OMA.S_mo_281125.conjHom G).ker = Subgroup.center G := by
      ext g
      rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
      constructor
      · intro h x
        have := DFunLike.congr_fun h x
        simp [OMA.S_mo_281125.conjHom, MulAut.conj_apply] at this
        exact (mul_inv_eq_iff_eq_mul.mp this).symm
      · intro h
        ext x
        simp [OMA.S_mo_281125.conjHom, MulAut.conj_apply, ← h x]
    exact ⟨hk, ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩⟩
  · intro X _ x₀ ω α β
    exact OMA_H_S.comm_any (x := x₀) ω α β
  · intro G _ BG _ b₀ X _ x₀ ⟨e⟩ ⟨h⟩ a b
    let h' : ContinuousMap.HomotopyEquiv BG (Path x₀ x₀) := h
    let E := e.symm.trans (OMA_H_S.eqv h' b₀)
    apply E.injective
    rw [map_mul, map_mul]
    exact OMA_H_S.comm_any _ _ _
