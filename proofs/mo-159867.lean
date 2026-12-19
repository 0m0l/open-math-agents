import OMAStatements.S_mo_159867
import Mathlib

-- Problem: mo-159867
-- Upstream: https://mathoverflow.net/questions/159867
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_159867
namespace OMA.Aux_mo_159867

variable {X : Type} [TopologicalSpace X] {f g h k : X ≃ₜ X}

lemma same (f : X ≃ₜ X) : Isotopic f f :=
  ⟨fun _ => f, f.continuous.comp continuous_snd, f.symm.continuous.comp continuous_snd, rfl, rfl⟩

lemma combine (a : Isotopic f g) (b : Isotopic h k) :
    Isotopic (f.trans h) (g.trans k) := by
  obtain ⟨F,u,v,rfl,rfl⟩ := a
  obtain ⟨H,w,z,rfl,rfl⟩ := b
  exact ⟨fun t => (F t).trans (H t), w.comp (continuous_fst.prodMk u),
    v.comp (continuous_fst.prodMk z), rfl, rfl⟩

lemma shift : Isotopic f g ↔ Isotopic (Homeomorph.refl X) (f.symm.trans g) := by
  constructor
  · intro a
    simpa using combine (same f.symm) a
  · intro a
    have e : f.trans (f.symm.trans g) = g := by ext; simp
    simpa [e] using! combine (same f) a

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

lemma based {f g : G ≃ₜ G} (a : f 1 = 1) (b : g 1 = 1) :
    Isotopic f g ↔ IsotopicRelOne f g := by
  constructor
  · rintro ⟨F,u,v,rfl,rfl⟩
    have w : Continuous (fun p : unitInterval × G => F p.1 1) :=
      u.comp (continuous_fst.prodMk continuous_const)
    refine ⟨fun t => (F t).trans (Homeomorph.mulLeft (F t 1)⁻¹),
      w.inv.mul u, v.comp (continuous_fst.prodMk (w.inv.inv.mul continuous_snd)), ?_, ?_, ?_⟩
    · intro t
      exact inv_mul_cancel _
    · ext x
      change (F 0 1)⁻¹ * F 0 x = _
      simp [a]
    · ext x
      change (F 1 1)⁻¹ * F 1 x = _
      simp [b]
  · rintro ⟨F,u,v,_,rfl,rfl⟩
    exact ⟨F,u,v,rfl,rfl⟩

lemma translate [PathConnectedSpace G] (g : G) :
    Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft g) := by
  let p := PathConnectedSpace.somePath (1 : G) g
  have u := p.continuous.comp (continuous_fst (Y := G))
  refine ⟨fun t => Homeomorph.mulLeft (p t), u.mul continuous_snd,
    u.inv.mul continuous_snd, ?_, by simp only [p.target]⟩
  simp only [p.source]
  ext x
  exact one_mul x

lemma conjugate {g : G} (p : Path 1 g) :
    AutIsotopic (ContinuousMulEquiv.refl G) (innerAut g) := by
  have u := p.continuous.comp (continuous_fst (Y := G))
  refine ⟨fun t => innerAut (p t), (u.mul continuous_snd).mul u.inv,
    (u.inv.mul continuous_snd).mul u, ?_, by simp only [p.target]⟩
  simp only [p.source]
  ext x
  change 1 * x * (1 : G)⁻¹ = x
  simp

omit [IsTopologicalGroup G] in
lemma forgetAut {φ ψ : G ≃ₜ* G} (a : AutIsotopic φ ψ) :
    Isotopic φ.toHomeomorph ψ.toHomeomorph := by
  obtain ⟨F,u,v,rfl,rfl⟩ := a
  exact ⟨fun t => (F t).toHomeomorph,u,v,rfl,rfl⟩

lemma productPaths {a b c d : Path (1 : G) 1} (F : a.Homotopy b) (H : c.Homotopy d) :
    (loopMul a c).Homotopic (loopMul b d) := by
  refine ⟨{ toFun := fun p => F p * H p
            continuous_toFun := F.continuous.mul H.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro s
    exact congrArg₂ (· * ·) (F.map_zero_left s) (H.map_zero_left s)
  · intro s
    exact congrArg₂ (· * ·) (F.map_one_left s) (H.map_one_left s)
  · intro t s hs
    rcases hs with rfl | hs
    · change F (t,0) * H (t,0) = a 0 * c 0
      rw [F.source,H.source,a.source,c.source]
    · have e : s = 1 := hs
      subst s
      change F (t,1) * H (t,1) = a 1 * c 1
      rw [F.target,H.target,a.target,c.target]

omit [IsTopologicalGroup G] in
lemma convertPath {a b : Path (1 : G) 1} (h : a.Homotopic b) : PathHomotopic a b := by
  obtain ⟨F⟩ := h
  exact ⟨F,F.continuous,F.map_zero_left,F.map_one_left,F.source,F.target⟩

lemma loops (a b : Path (1 : G) 1) :
    PathHomotopic (loopMul a b) (a.trans b) ∧ PathHomotopic (a.trans b) (b.trans a) := by
  have u := productPaths (Path.Homotopy.transRefl a) (Path.Homotopy.reflTrans b)
  have v := productPaths (Path.Homotopy.reflTrans a) (Path.Homotopy.transRefl b)
  have e : loopMul (a.trans (Path.refl 1)) ((Path.refl 1).trans b) = a.trans b := by
    ext t
    change (a.trans _) t * (Path.trans _ b) t = _
    simp only [Path.trans_apply]
    split <;> simp
  have d : loopMul ((Path.refl 1).trans a) (b.trans (Path.refl 1)) = b.trans a := by
    ext t
    change (Path.trans _ a) t * (b.trans _) t = _
    simp only [Path.trans_apply]
    split <;> simp
  rw [e] at u
  rw [d] at v
  exact ⟨convertPath u.symm, convertPath (u.trans v.symm)⟩

lemma scalarPath {c : ℝ} (hc : 0 < c) :
    ∃ r : unitInterval → ℝ, Continuous r ∧ (∀ t, 0 < r t) ∧ r 0 = 1 ∧ r 1 = c := by
  refine ⟨fun t => 1 - t.val + t.val * c, by fun_prop, ?_, by simp, by simp⟩
  intro t
  rcases t.property.2.eq_or_lt with h | h
  · simp [h,hc]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg t.property.1 hc.le)

lemma scales (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Isotopic (Homeomorph.refl (Fin n → ℝ)) (scaleAddAut n c hc.ne').toHomeomorph := by
  obtain ⟨r,u,v,a,b⟩ := scalarPath hc
  refine ⟨fun t => (scaleAddAut n (r t) (v t).ne').toHomeomorph, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i => (u.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  · exact continuous_pi fun i => ((u.inv₀ fun t => (v t).ne').comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)
  · ext x i
    change r 0 * x i = x i
    rw [a,one_mul]
  · ext x i
    change r 1 * x i = c * x i
    rw [b]

lemma realScale (c : ℝ) (hc : c ≠ 0) :
    Isotopic (Homeomorph.refl ℝ) (scaleRealAut c hc).toHomeomorph ↔ 0 < c := by
  constructor
  · rintro ⟨F,u,_,a,b⟩
    let d := fun t => F t 0 - F t 1
    have cont : Continuous d :=
      (u.comp (continuous_id.prodMk continuous_const)).sub
        (u.comp (continuous_id.prodMk continuous_const))
    by_contra! h
    have hz : (0 : ℝ) ∈ Set.Icc (d 0) (d 1) := by
      unfold d
      rw [a,b]
      change (0 : ℝ) ∈ Set.Icc (0 - 1) (c * 0 - c * 1)
      simp [h]
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 by exact zero_le_one)
      cont.continuousOn hz
    exact zero_ne_one ((F t).injective (sub_eq_zero.mp ht))
  · intro h
    obtain ⟨r,u,v,a,b⟩ := scalarPath h
    refine ⟨fun t => (scaleRealAut (r t) (v t).ne').toHomeomorph,
      (u.comp continuous_fst).mul continuous_snd,
      ((u.inv₀ fun t => (v t).ne').comp continuous_fst).mul continuous_snd, ?_, ?_⟩
    · ext x
      change r 0 * x = x
      rw [a,one_mul]
    · ext x
      change r 1 * x = c * x
      rw [b]

end OMA.Aux_mo_159867
open OMA.Aux_mo_159867

theorem OMA.solution : type_of% @OMA.S_mo_159867.main := by
  refine ⟨⟨?_, fun _ _ _ _ _ _ => combine, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨fun _ _ _ _ => loops, ?_⟩, ?_, realScale⟩
  · intro X _ f g h
    refine ⟨same f, ?_, ?_, ?_, shift⟩
    · rintro ⟨F,u,v,rfl,rfl⟩
      have w : Continuous (fun p : unitInterval × X => (unitInterval.symm p.1,p.2)) := by
        fun_prop
      exact ⟨fun t => F (unitInterval.symm t), u.comp w, v.comp w, by simp, by simp⟩
    · intro a b
      have e : g.trans (g.symm.trans h) = h := by ext; simp
      simpa [e] using! combine a (shift.mp b)
    · rintro ⟨F,u,v,rfl,rfl⟩
      exact ⟨fun t => (F t).symm,v,u,rfl,rfl⟩
  · intro G _ _ _ φ ψ
    refine ⟨?_, shift (f := φ.toHomeomorph) (g := ψ.toHomeomorph)⟩
    intro e
    ext x
    exact DFunLike.congr_fun e x
  · intro G _ _ _ f
    refine ⟨f 1, ⟨f.trans (Homeomorph.mulLeft (f 1)⁻¹), inv_mul_cancel _, ?_⟩, ?_⟩
    · ext x
      exact (mul_inv_cancel_left (f 1) (f x)).symm
    · rintro g ⟨h,a,rfl⟩
      change g = g * h 1
      rw [a,mul_one]
  · intro G _ _ _ f g
    exact based
  · intro G _ _ _ _ g f
    exact ⟨translate g, f.trans (Homeomorph.mulLeft (f 1)⁻¹), inv_mul_cancel _,
      combine (same f) (translate (f 1)⁻¹)⟩
  · intro G _ _ _ φ ψ a
    exact (based (map_one φ) (map_one ψ)).mp (forgetAut a)
  · rintro G _ _ _ g φ ⟨p⟩
    exact ⟨conjugate p, combine (same φ.toHomeomorph) (forgetAut (conjugate p))⟩
  · intro G _ _ _ _ g
    exact forgetAut (conjugate (PathConnectedSpace.somePath 1 g))
  · intro G _ _ _ φ ψ α a
    obtain ⟨F,u,_,w,e,d⟩ := (based (f := φ.toHomeomorph) (g := ψ.toHomeomorph)
      (map_one φ) (map_one ψ)).mp a
    refine ⟨fun p => F p.1 (α p.2), u.comp (continuous_fst.prodMk (α.continuous.comp continuous_snd)),
      ?_, ?_, ?_, ?_⟩
    · intro s
      simp only [e]
      rfl
    · intro s
      simp only [d]
      rfl
    · intro t
      simp [w]
    · intro t
      simp [w]
  · intro n hn c hc h
    refine ⟨?_, scales n hc⟩
    intro e
    have q := congrArg (fun F : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) =>
      F (fun _ => 1) ⟨0,hn⟩) e
    change c * 1 = 1 at q
    exact h (by simpa using q)
