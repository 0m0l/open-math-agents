import OMAStatements.S_mo_347189
import Mathlib.LinearAlgebra.Dual.Lemmas

open OMA.S_mo_347189

namespace OMA.P_mo_347189

lemma cyc_br {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} {d σ : L →ₗ[ℚ] L}
    {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (h : IsDGLA d σ br) {x y : L} (hx : d x = 0) (hy : d y = 0) :
    d (br x y) = 0 := by
  rw [h.2.2.2, hx, hy]; simp

lemma br_bd_left {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} {d σ : L →ₗ[ℚ] L}
    {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (h : IsDGLA d σ br) (a : L) {z : L} (hz : d z = 0) :
    br (d a) z ∈ LinearMap.range d :=
  LinearMap.mem_range.mpr ⟨br a z, by rw [h.2.2.2, hz]; simp⟩

lemma br_bd_right {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} {d σ : L →ₗ[ℚ] L}
    {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (h : IsDGLA d σ br) {z : L} (hz : d z = 0) (b : L) :
    br z (d b) ∈ LinearMap.range d := by
  have h1 : d (σ z) = 0 := by
    have := h.2.2.1 z
    rw [hz, map_zero] at this
    exact neg_eq_zero.mp this.symm
  exact LinearMap.mem_range.mpr ⟨br (σ z) b, by rw [h.2.2.2, h1, h.2.1]; simp⟩

lemma ha_of_qi {L₁ L₂ : Type} {i1 : AddCommGroup L₁} {m1 : Module ℚ L₁}
    {i2 : AddCommGroup L₂} {m2 : Module ℚ L₂}
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (h₁ : IsDGLA d₁ σ₁ br₁) (h₂ : IsDGLA d₂ σ₂ br₂)
    {f : L₁ →ₗ[ℚ] L₂} (hf : IsQuasiIso d₁ br₁ d₂ br₂ f) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  obtain ⟨hmor, hbij⟩ := hf
  have key : ∀ (z : LinearMap.ker d₁), inducedHomology f hmor.1 (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z.1, by
        rw [LinearMap.mem_ker, hmor.1, LinearMap.mem_ker.mp z.2, map_zero]⟩ := fun z => rfl
  constructor
  · intro H x' y' hx' hy'
    obtain ⟨q, hq⟩ := hbij.2 (Submodule.Quotient.mk (⟨x', hx'⟩ : LinearMap.ker d₂))
    obtain ⟨r, hr⟩ := hbij.2 (Submodule.Quotient.mk (⟨y', hy'⟩ : LinearMap.ker d₂))
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    rw [key, Submodule.Quotient.eq] at hq hr
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hq)
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hr)
    have ha' : x' = f x - d₂ a := by rw [ha]; simp
    have hb' : y' = f y - d₂ b := by rw [hb]; simp
    have hx : d₁ x.1 = 0 := LinearMap.mem_ker.mp x.2
    have hy : d₁ y.1 = 0 := LinearMap.mem_ker.mp y.2
    have hfx : d₂ (f x.1) = 0 := by rw [hmor.1, hx, map_zero]
    have hfy : d₂ (f y.1) = 0 := by rw [hmor.1, hy, map_zero]
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (H x.1 y.1 hx hy)
    rw [ha', hb']
    simp only [map_sub, LinearMap.sub_apply]
    refine sub_mem (sub_mem ?_ ?_) (sub_mem ?_ ?_)
    · rw [← hmor.2, ← hc, ← hmor.1]; exact LinearMap.mem_range_self _ _
    · exact br_bd_left h₂ a hfy
    · exact br_bd_right h₂ hfx b
    · exact br_bd_left h₂ a (by rw [h₂.1])
  · intro H x y hx hy
    have hz : d₁ (br₁ x y) = 0 := cyc_br h₁ hx hy
    have e : inducedHomology f hmor.1
        (Submodule.Quotient.mk (⟨br₁ x y, LinearMap.mem_ker.mpr hz⟩ : LinearMap.ker d₁)) =
        inducedHomology f hmor.1 0 := by
      rw [map_zero]
      refine (key _).trans ?_
      rw [Submodule.Quotient.mk_eq_zero]
      show f (br₁ x y) ∈ LinearMap.range d₂
      rw [hmor.2]
      exact H _ _ (by rw [hmor.1, hx, map_zero]) (by rw [hmor.1, hy, map_zero])
    have := hbij.1 e
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact this

lemma zz {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} {d σ : L →ₗ[ℚ] L}
    {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (h : IsDGLA d σ br) (hz : ZigZagAbelian d br) :
    HomologyAbelian d br := by
  obtain ⟨k, V, hAG, hMod, ds, σs, brs, hD, h0, hs, hl0, hl1⟩ := hz
  have all : ∀ t, @HomologyAbelian (V t) (hAG t) (hMod t) (ds t) (brs t) := by
    intro t
    induction t using Fin.reverseInduction with
    | last =>
      intro x y _ _
      rw [hl1, LinearMap.zero_apply, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | cast t ih =>
      rcases hs t with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact (ha_of_qi (hD t.castSucc) (hD t.succ) hf).2 ih
      · exact (ha_of_qi (hD t.succ) (hD t.castSucc) hf).1 ih
  rcases h0 with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact (ha_of_qi h (hD 0) hf).2 (all 0)
  · exact (ha_of_qi (hD 0) h hf).1 (all 0)

lemma part1a {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} (d σ : L →ₗ[ℚ] L)
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (h : IsDGLA d σ br) :
    ∃ hbr : Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d,
      ∀ (x y : LinearMap.ker d),
        hbr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          Submodule.Quotient.mk ⟨br x.1 y.1,
            cyc_br h (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2)⟩ := by
  let p := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let B : LinearMap.ker d →ₗ[ℚ] LinearMap.ker d →ₗ[ℚ] LinearMap.ker d :=
    LinearMap.mk₂ ℚ (fun x y => ⟨br x.1 y.1,
        cyc_br h (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2)⟩)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
  let g := B.compr₂ p.mkQ
  have h1 : p ≤ LinearMap.ker g := by
    intro x hx
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
    have ha' : d a = x.1 := ha
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    show (Submodule.Quotient.mk (B x y) : Homology d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    show br x.1 y.1 ∈ LinearMap.range d
    rw [← ha']
    exact br_bd_left h a (LinearMap.mem_ker.mp y.2)
  let G := p.liftQ g h1
  have h2 : p ≤ LinearMap.ker G.flip := by
    intro y hy
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hy)
    have hb' : d b = y.1 := hb
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun X => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ X
    show (Submodule.Quotient.mk (B x y) : Homology d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    show br x.1 y.1 ∈ LinearMap.range d
    rw [← hb']
    exact br_bd_right h (LinearMap.mem_ker.mp x.2) b
  exact ⟨(p.liftQ G.flip h2).flip, fun x y => rfl⟩

lemma ind_id {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} (d : L →ₗ[ℚ] L)
    (hf : ∀ x : L, d (LinearMap.id x) = LinearMap.id (d x)) :
    Function.Bijective (inducedHomology (d₁ := d) (d₂ := d) LinearMap.id hf) := by
  have e : ∀ q, inducedHomology (d₁ := d) (d₂ := d) LinearMap.id hf q = q := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  exact ⟨fun a b hab => by rwa [e, e] at hab, fun b => ⟨b, e b⟩⟩

lemma part2a {L : Type} {i1 : AddCommGroup L} {m1 : Module ℚ L} (σ : L →ₗ[ℚ] L)
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (h : IsDGLA (0 : L →ₗ[ℚ] L) σ br) :
    ZigZagAbelian (0 : L →ₗ[ℚ] L) br ↔ br = 0 := by
  constructor
  · intro hz
    have H := zz h hz
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (H x y (LinearMap.zero_apply x) (LinearMap.zero_apply y))
    rw [← ha]; rfl
  · rintro rfl
    refine ⟨0, fun _ => L, fun _ => i1, fun _ => m1, fun _ => 0, fun _ => σ, fun _ => 0,
      fun _ => h, Or.inl ⟨LinearMap.id, ⟨fun x => rfl, fun x y => rfl⟩, ind_id _ _⟩,
      fun t => t.elim0, rfl, rfl⟩

lemma posBr_single (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] (a b : ℕ) (x y : 𝔤) :
    posLoopBracket 𝔤 (Finsupp.single a x) (Finsupp.single b y) =
      Finsupp.single (a + b + 1) ⁅x, y⁆ := by
  simp [posLoopBracket]

lemma posBr_zero (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    posLoopBracket 𝔤 = 0 ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    have := congrArg (fun B => B (Finsupp.single 0 x) (Finsupp.single 0 y)) h
    simp only [posBr_single, LinearMap.zero_apply] at this
    exact Finsupp.single_eq_zero.mp this
  · intro h
    refine Finsupp.lhom_ext fun a x => Finsupp.lhom_ext fun b y => ?_
    rw [posBr_single, h]
    simp

lemma posDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) := by
  refine ⟨fun _ => rfl, fun x => ?_, fun x => by simp, fun x y => by simp⟩
  have : (posLoopParity 𝔤).comp (posLoopParity 𝔤) = LinearMap.id := by
    refine Finsupp.lhom_ext fun a b => ?_
    simp [posLoopParity, smul_smul, ← mul_pow]
  exact LinearMap.congr_fun this x

lemma sl_nonab : ¬ ∀ x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ, ⁅x, y⁆ = 0 := by
  intro h
  exact LieAlgebra.SpecialLinear.sl_non_abelian (n := Fin 2) (R := ℚ) (by simp) ⟨fun x y => h x y⟩

lemma coneDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) := by
  refine ⟨fun p => rfl, fun p => Prod.ext rfl (neg_neg _), fun p => ?_, fun p q => ?_⟩
  · exact Prod.ext (neg_neg _).symm (by simp [coneDiff, coneParity])
  · apply Prod.ext
    · simp [coneDiff, coneParity, coneBracket]; abel
    · simp [coneDiff, coneParity, coneBracket]
      exact (add_eq_zero_iff_eq_neg.mpr (lie_skew p.2 q.2).symm).symm

lemma coneSub (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    Subsingleton (Homology (coneDiff 𝔤)) := by
  suffices H : ∀ q : Homology (coneDiff 𝔤), q = 0 from ⟨fun a b => by rw [H a, H b]⟩
  intro q
  obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  have hy : y = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hxy)
  subst hy
  show (x, (0 : 𝔤)) ∈ LinearMap.range (coneDiff 𝔤)
  exact LinearMap.mem_range.mpr ⟨(0, x), rfl⟩

lemma coneZZ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤) := by
  haveI := coneSub 𝔤
  have hs : ∀ a b : Homology (0 : PUnit.{1} →ₗ[ℚ] PUnit.{1}), a = b := by
    intro a b
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact congrArg _ (Subsingleton.elim x y)
  refine ⟨0, fun _ => PUnit.{1}, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    Or.inl ⟨0, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩, fun t => t.elim0, rfl, rfl⟩
  exact ⟨Function.injective_of_subsingleton _, fun b => ⟨0, hs _ _⟩⟩

end OMA.P_mo_347189

open OMA.P_mo_347189 in
theorem OMA.solution : type_of% @OMA.S_mo_347189.main := by
  refine ⟨⟨fun L _ _ d σ br h => part1a d σ br h, fun L _ _ d σ br h hz => zz h hz⟩,
    ⟨fun L _ _ σ br h => part2a σ br h,
     fun 𝔤 _ _ => ⟨posDGLA 𝔤, (part2a _ _ (posDGLA 𝔤)).trans (posBr_zero 𝔤)⟩, ?_⟩,
    ⟨fun 𝔤 _ _ => ⟨coneDGLA 𝔤, coneSub 𝔤, coneZZ 𝔤⟩, ?_, ?_⟩⟩
  · rw [(part2a _ _ (posDGLA _)).trans (posBr_zero _)]
    exact sl_nonab
  · intro h0
    apply sl_nonab
    intro x y
    exact congrArg (fun B => (B (x, 0) (y, 0)).1) h0
  · intro 𝔤 _ _
    constructor
    · intro h x y
      by_contra hne
      obtain ⟨α, hα⟩ : ∃ α : Module.Dual ℚ 𝔤, α ⁅x, y⁆ ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp hc)
      exact hα (neg_eq_zero.mp (h α x y))
    · intro h α x y
      rw [h]; simp
