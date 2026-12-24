import OMAStatements.S_mo_347189
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear

open OMA.S_mo_347189

namespace OMA.P_mo_347189

lemma part1a {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} (d σ : L →ₗ[ℚ] L)
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (h : IsDGLA d σ br) :
    ∃ hbr : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d,
      ∀ (x y : LinearMap.ker d),
        hbr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          Submodule.Quotient.mk ⟨br x.1 y.1, by
            have := x.2; have := y.2; simp_all [h.2.2.2]⟩ := by
  let p := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let B : LinearMap.ker d →ₗ[ℚ] LinearMap.ker d →ₗ[ℚ] LinearMap.ker d :=
    LinearMap.mk₂ ℚ (fun x y => ⟨br x.1 y.1, by have := x.2; have := y.2; simp_all [h.2.2.2]⟩)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
  refine ⟨(B.compr₂ p.mkQ).liftQ₂ p p ?_ ?_, fun x y => rfl⟩
  · rintro x ⟨a, ha : d a = x.1⟩
    ext y
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨br a y.1, show d (br a y.1) = br x.1 y.1 by simp [h.2.2.2, ha]⟩
  · rintro y ⟨b, hb : d b = y.1⟩
    ext x
    have : d (σ x.1) = 0 := by simpa using (h.2.2.1 x.1).symm
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨br (σ x.1) b, show d (br (σ x.1) b) = br x.1 y.1 by
      rw [h.2.2.2, this, h.2.1, hb]; simp⟩

lemma ha_of_qi {L₁ L₂ : Type} {i1 : AddCommGroup L₁} {m1 : Module ℚ L₁}
    {i2 : AddCommGroup L₂} {m2 : Module ℚ L₂}
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (h₁ : IsDGLA d₁ σ₁ br₁) (h₂ : IsDGLA d₂ σ₂ br₂)
    {f : L₁ →ₗ[ℚ] L₂} (hf : IsQuasiIso d₁ br₁ d₂ br₂ f) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  obtain ⟨hmor, hbij⟩ := hf
  obtain ⟨B, hB⟩ := part1a d₁ σ₁ br₁ h₁
  obtain ⟨C, hC⟩ := part1a d₂ σ₂ br₂ h₂
  have key : ∀ a b, inducedHomology f hmor.1 (B a b) =
      C (inducedHomology f hmor.1 a) (inducedHomology f hmor.1 b) := by
    rintro ⟨x⟩ ⟨y⟩
    refine (congrArg _ (hB x y)).trans (Eq.trans ?_ (hC _ _).symm)
    exact congrArg _ (Subtype.ext (hmor.2 _ _))
  have iff : ∀ {L : Type} [AddCommGroup L] [Module ℚ L] (d : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L)
      (B : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d)
      (_ : ∀ x y : LinearMap.ker d, ∃ h, B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ⟨br x.1 y.1, h⟩),
      HomologyAbelian d br ↔ ∀ a b, B a b = 0 := by
    intro L _ _ d br B hB
    constructor
    · rintro H ⟨x⟩ ⟨y⟩
      obtain ⟨_, e⟩ := hB x y
      exact e.trans ((Submodule.Quotient.mk_eq_zero _).2 (H _ _ x.2 y.2))
    · intro H x y hx hy
      obtain ⟨_, e⟩ := hB ⟨x, hx⟩ ⟨y, hy⟩
      rw [H] at e
      have := (Submodule.Quotient.mk_eq_zero _).1 e.symm
      exact this
  rw [iff d₁ br₁ B (fun x y => ⟨_, hB x y⟩), iff d₂ br₂ C (fun x y => ⟨_, hC x y⟩)]
  constructor
  · intro H a b
    obtain ⟨a, rfl⟩ := hbij.2 a
    obtain ⟨b, rfl⟩ := hbij.2 b
    rw [← key, H, map_zero]
  · intro H a b
    apply hbij.1
    rw [key, H, map_zero]

lemma zz {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} {d σ : L →ₗ[ℚ] L}
    {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (h : IsDGLA d σ br) (hz : ZigZagAbelian d br) :
    HomologyAbelian d br := by
  obtain ⟨k, V, hAG, hMod, ds, σs, brs, hD, h0, hs, hl0, hl1⟩ := hz
  have all : ∀ t, @HomologyAbelian (V t) (hAG t) (hMod t) (ds t) (brs t) := by
    intro t
    induction t using Fin.reverseInduction with
    | last => simp [HomologyAbelian, hl1]
    | cast t ih =>
      rcases hs t with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact (ha_of_qi (hD _) (hD _) hf).2 ih
      · exact (ha_of_qi (hD _) (hD _) hf).1 ih
  rcases h0 with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact (ha_of_qi h (hD _) hf).2 (all 0)
  · exact (ha_of_qi (hD _) h hf).1 (all 0)

lemma part2a {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} (σ : L →ₗ[ℚ] L)
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (h : IsDGLA (0 : L →ₗ[ℚ] L) σ br) :
    ZigZagAbelian (0 : L →ₗ[ℚ] L) br ↔ br = 0 := by
  constructor
  · intro hz
    ext x y
    obtain ⟨a, ha⟩ := zz h hz x y rfl rfl
    exact ha.symm
  · rintro rfl
    refine ⟨0, fun _ => L, fun _ => i1, fun _ => m1, fun _ => 0, fun _ => σ, fun _ => 0,
      fun _ => h, Or.inl ⟨LinearMap.id, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩,
      fun t => t.elim0, rfl, rfl⟩
    convert Function.bijective_id
    funext q
    obtain ⟨_⟩ := q
    rfl

lemma posBr_single (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] (a b : ℕ) (x y : 𝔤) :
    posLoopBracket 𝔤 (Finsupp.single a x) (Finsupp.single b y) =
      Finsupp.single (a + b + 1) ⁅x, y⁆ := by
  simp [posLoopBracket]

lemma posBr_zero (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    posLoopBracket 𝔤 = 0 ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    simpa [h, eq_comm] using posBr_single 𝔤 0 0 x y
  · intro h
    ext a x b y : 4
    simp [posBr_single, h]

lemma posDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) := by
  refine ⟨fun _ => rfl, fun x => ?_, by simp, by simp⟩
  exact LinearMap.congr_fun (show (posLoopParity 𝔤).comp (posLoopParity 𝔤) = .id by
    ext; simp [posLoopParity, smul_smul, ← mul_pow]) x

lemma sl_nonab : ¬ ∀ x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ, ⁅x, y⁆ = 0 :=
  fun h => LieAlgebra.SpecialLinear.sl_non_abelian (n := Fin 2) (R := ℚ) (by simp) ⟨h⟩

lemma coneDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩ <;> intros <;> ext <;>
    simp [coneDiff, coneParity, coneBracket]
  · abel
  · rw [← lie_skew, neg_add_cancel]

lemma coneSub (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    Subsingleton (Homology (coneDiff 𝔤)) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨⟨x, y⟩, h⟩ -
  exact ⟨(0, x), Prod.ext rfl (congrArg Prod.fst h).symm⟩

lemma coneZZ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤) := by
  have := coneSub 𝔤
  refine ⟨0, fun _ => PUnit.{1}, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    Or.inl ⟨0, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩, fun t => t.elim0, rfl, rfl⟩
  exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end OMA.P_mo_347189

open OMA.P_mo_347189 in
theorem OMA.solution : type_of% @OMA.S_mo_347189.main := by
  refine ⟨⟨fun L _ _ d σ br h => part1a d σ br h, fun L _ _ d σ br h hz => zz h hz⟩,
    ⟨fun L _ _ σ br h => part2a σ br h,
     fun 𝔤 _ _ => ⟨posDGLA 𝔤, (part2a _ _ (posDGLA 𝔤)).trans (posBr_zero 𝔤)⟩, ?_⟩,
    ⟨fun 𝔤 _ _ => ⟨coneDGLA 𝔤, coneSub 𝔤, coneZZ 𝔤⟩, ?_, ?_⟩⟩
  · rw [(part2a _ _ (posDGLA _)).trans (posBr_zero _)]
    exact sl_nonab
  · exact fun h0 => sl_nonab fun x y => congrArg (fun B => (B (x, 0) (y, 0)).1) h0
  · exact fun 𝔤 _ _ => ⟨fun h x y => (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
      fun α => neg_eq_zero.mp (h α x y), fun h α x y => by simp [h]⟩
