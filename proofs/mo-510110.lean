import OMAStatements.S_mo_510110

open OMA.S_mo_510110 TangleCube TangleTube TangleCube.Classes
open Set
namespace OMA.P_mo_510110

noncomputable section

lemma rb (p : tube0) :
    0 < radius p.val.1 p.val.2.val.1 ∧ radius p.val.1 p.val.2.val.1 < 1/4 ∧
    -(radius p.val.1 p.val.2.val.1) ≤ p.val.2.val.1 ∧
    p.val.2.val.1 ≤ radius p.val.1 p.val.2.val.1 ∧
    (p.val.1 : ℝ) ≤ radius p.val.1 p.val.2.val.1 := by
  have h := p.property.2
  have hs : radius p.val.1 p.val.2.val.1 ^ 2 = (p.val.1 : ℝ)^2 + p.val.2.val.1^2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ radius p.val.1 p.val.2.val.1 := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p.val.2.val.2.1), sq_nonneg (p.val.1 : ℝ), sq_nonneg p.val.2.val.1, p.val.1.property.1]

def r (d : Disk) : ℝ := 1/8 + d.val.1

lemma dr (d : Disk) : 0 < r d ∧ r d < 1/4 ∧ d.val.2^2 < (1/16 : ℝ)^2 := by
  have h := d.property
  unfold r
  constructor
  · nlinarith [sq_nonneg d.val.2, sq_nonneg (d.val.1 + 1/16)]
  constructor
  · nlinarith [sq_nonneg d.val.2, sq_nonneg (d.val.1 - 1/16)]
  · nlinarith [sq_nonneg d.val.1]

def a (u : I) : ℝ := 2*(u : ℝ)-1
lemma ab (u : I) : -1 ≤ a u ∧ a u ≤ 1 := by
  unfold a
  exact ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
lemma asq (u : I) : a u ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-a u by linarith [(ab u).2]) (show 0 ≤ 1+a u by linarith [(ab u).1])]
def t (u : I) (d : Disk) : ℝ := r d * Real.sqrt (1-a u^2)
def x (u : I) (d : Disk) : ℝ := r d * a u
lemma txsq (u : I) (d : Disk) : t u d ^ 2 + x u d ^ 2 = r d ^ 2 := by
  unfold t x
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (asq u)), mul_pow]
  ring
lemma tn (u : I) (d : Disk) : 0 ≤ t u d :=
  mul_nonneg (dr d).1.le (Real.sqrt_nonneg _)
lemma zpos (u : I) (d : Disk) : 0 < 1-x u d^2-d.val.2^2 := by
  have h := txsq u d
  obtain ⟨hp, hq, hy⟩ := dr d
  nlinarith [sq_nonneg (t u d)]
def forward (p : I × Disk) : tube0 := by
  obtain ⟨u,d⟩ := p
  refine ⟨(⟨t u d, tn u d, ?_⟩, ⟨(x u d, d.val.2, Real.sqrt (1-x u d^2-d.val.2^2)), ?_⟩), ?_⟩
  · nlinarith [txsq u d, sq_nonneg (x u d), tn u d, (dr d).1, (dr d).2.1]
  · rw [Real.sq_sqrt (zpos u d).le]; ring
  · change 0 < Real.sqrt _ ∧ (radius (t u d) (x u d) - 1/8)^2+d.val.2^2 < _
    refine ⟨Real.sqrt_pos_of_pos (zpos u d), ?_⟩
    rw [radius, txsq, Real.sqrt_sq_eq_abs, abs_of_pos (dr d).1]
    simpa [r] using d.property

def backward (p : tube0) : I × Disk :=
  (⟨(p.val.2.val.1 / radius p.val.1 p.val.2.val.1 + 1)/2, by
    have h := rb p
    constructor
    · have := (le_div_iff₀ h.1).2 (by linarith [h.2.2.1] : -1 * radius p.val.1 p.val.2.val.1 ≤ p.val.2.val.1)
      linarith
    · have := (div_le_iff₀ h.1).2 (by linarith [h.2.2.2.1] : p.val.2.val.1 ≤ 1 * radius p.val.1 p.val.2.val.1)
      linarith⟩, ⟨(radius p.val.1 p.val.2.val.1 - 1/8, p.val.2.val.2.1), p.property.2⟩)

lemma rad_forward (u : I) (d : Disk) : radius (t u d) (x u d) = r d := by
  rw [radius, txsq, Real.sqrt_sq_eq_abs, abs_of_pos (dr d).1]

lemma leftinv (p : I × Disk) : backward (forward p) = p := by
  obtain ⟨u,d⟩ := p
  apply Prod.ext
  · apply Subtype.ext
    change (x u d / radius (t u d) (x u d) + 1)/2 = (u : ℝ)
    rw [rad_forward, x, mul_div_cancel_left₀ _ (dr d).1.ne']
    unfold a
    ring
  · apply Subtype.ext
    change (radius (t u d) (x u d) - 1/8, d.val.2) = d.val
    rw [rad_forward]
    apply Prod.ext <;> simp [r]

lemma rightinv (p : tube0) : forward (backward p) = p := by
  have hr : r (backward p).2 = radius p.val.1 p.val.2.val.1 := by simp [r, backward]
  have ha : a (backward p).1 = p.val.2.val.1 / radius p.val.1 p.val.2.val.1 := by
    simp [a, backward]; ring
  have hx : x (backward p).1 (backward p).2 = p.val.2.val.1 := by
    rw [x, hr, ha, mul_div_cancel₀ _ (rb p).1.ne']
  have ht : t (backward p).1 (backward p).2 = (p.val.1 : ℝ) := by
    have h := txsq (backward p).1 (backward p).2
    rw [hx, hr, radius, Real.sq_sqrt (by positivity)] at h
    nlinarith [tn (backward p).1 (backward p).2, p.val.1.property.1]
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext ht
  · apply Subtype.ext
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · rfl
      · change Real.sqrt (1-x (backward p).1 (backward p).2^2-p.val.2.val.2.1^2) = p.val.2.val.2.2
        rw [hx]
        have h := p.val.2.property
        have hz := p.property.1
        rw [show 1-p.val.2.val.1^2-p.val.2.val.2.1^2 = p.val.2.val.2.2^2 by linarith, Real.sqrt_sq_eq_abs, abs_of_pos hz]

def chart : I × Disk ≃ₜ tube0 where
  toFun := forward
  invFun := backward
  left_inv := leftinv
  right_inv := rightinv
  continuous_toFun := by unfold forward t x r a; fun_prop
  continuous_invFun := by
    unfold backward radius
    fun_prop (disch := intro p; exact (rb p).1.ne')

def reflected : tube0 ≃ₜ tube1 where
  toFun p := ⟨(TangleTube.flip p.val.1,p.val.2), by
    change (TangleTube.flip (TangleTube.flip p.val.1), p.val.2) ∈ tube0
    have : TangleTube.flip (TangleTube.flip p.val.1) = p.val.1 := Subtype.ext (by simp [TangleTube.flip])
    rw [this]; exact p.property⟩
  invFun p := ⟨(TangleTube.flip p.val.1,p.val.2), p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp [TangleTube.flip]
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp [TangleTube.flip]
    · rfl
  continuous_toFun := by unfold TangleTube.flip; fun_prop
  continuous_invFun := by unfold TangleTube.flip; fun_prop

lemma edge (u : I) (d : Disk) : (chart (u,d)).val.1 = 0 ↔ u = 0 ∨ u = 1 := by
  change (⟨t u d, _⟩ : I) = 0 ↔ _
  rw [Subtype.ext_iff]
  change t u d = 0 ↔ _
  rw [t, mul_eq_zero, or_iff_right (dr d).1.ne', Real.sqrt_eq_zero (sub_nonneg.mpr (asq u))]
  constructor
  · intro h
    have hh : (a u - 1)*(a u + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · right; apply Subtype.ext; change (u : ℝ) = 1; unfold a at h; linarith
    · left; apply Subtype.ext; change (u : ℝ) = 0; unfold a at h; linarith
  · rintro (rfl | rfl) <;> norm_num [a]

lemma core_closed (e : I × Disk ≃ₜ tube0) :
    Topology.IsClosedEmbedding (fun u : I => (e (u,diskZero)).val) := by
  apply Continuous.isClosedEmbedding
  · fun_prop
  · intro u v h
    exact congrArg Prod.fst (e.injective (Subtype.ext h))

lemma core_closed1 (e : I × Disk ≃ₜ tube1) :
    Topology.IsClosedEmbedding (fun u : I => (e (u,diskZero)).val) := by
  apply Continuous.isClosedEmbedding
  · fun_prop
  · intro u v h
    exact congrArg Prod.fst (e.injective (Subtype.ext h))

def lerp (s a b : I) : I := ⟨(1-(s:ℝ))*(a:ℝ)+(s:ℝ)*(b:ℝ), by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1) (mul_nonneg s.property.1 b.property.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr a.property.2),
      mul_nonneg s.property.1 (sub_nonneg.mpr b.property.2)]⟩

lemma lerp_zero (a b : I) : lerp 0 a b = a := Subtype.ext (by simp [lerp])
lemma lerp_one (a b : I) : lerp 1 a b = b := Subtype.ext (by simp [lerp])
lemma lerp_self (s a : I) : lerp s a a = a := Subtype.ext (by dsimp [lerp]; ring)

lemma kill (A : Set X) (b : Sphere) (hm : ∀ z : Sphere, (half,z) ∈ A)
    (f : C(Square,X)) (hf : Absolute (half,b) f) :
    ContinuousMap.HomotopicWith f (ContinuousMap.const Square (half,b)) (Relative A (half,b)) := by
  let g : C(Square,X) := ⟨fun p => (half,(f p).2), by fun_prop⟩
  refine ContinuousMap.HomotopicWith.trans (g := g) ?_ ?_
  · refine ⟨{toHomotopy := {toFun := fun q => (lerp q.1 (f q.2).1 half,(f q.2).2)
                            continuous_toFun := by unfold lerp; fun_prop
                            map_zero_left := fun p => by simp [lerp_zero]
                            map_one_left := fun p => by simp [lerp_one,g]}
             prop' := ?_}⟩
    intro s
    constructor
    · intro p hp
      change (lerp s (f p).1 half,(f p).2) = _
      rw [hf p (Or.inl hp), lerp_self]
    · intro u
      change (lerp s (f (u,0)).1 half,(f (u,0)).2) ∈ A
      rw [hf (u,0) (Or.inr rfl),lerp_self]; exact hm b
  · refine ⟨{toHomotopy := {toFun := fun q => g (q.2.1,lerp q.1 q.2.2 1)
                            continuous_toFun := by unfold lerp; fun_prop
                            map_zero_left := fun p => by simp [lerp_zero]
                            map_one_left := ?_}
             prop' := ?_}⟩
    · intro p
      change g (p.1,lerp 1 p.2 1) = _
      rw [lerp_one]
      change (half,(f (p.1,1)).2) = _
      rw [hf _ (Or.inl (Or.inr (Or.inr rfl)))]; rfl
    · intro s
      constructor
      · intro p hp
        change (half,(f (p.1,lerp s p.2 1)).2) = _
        have h : FixedFaces (p.1,lerp s p.2 1) := by
          rcases hp with h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by rw [h,lerp_self]))
        rw [hf _ (Or.inl h)]
      · intro u
        exact hm _

end
end OMA.P_mo_510110
open OMA.P_mo_510110

theorem OMA.solution : type_of% @OMA.S_mo_510110.main := by
  have ho : IsOpen tube0 := by
    apply IsOpen.inter
    · exact isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous (fun p : X => p.2.val.2.2) by fun_prop)
    · exact isOpen_lt (show Continuous (fun p : X => (radius p.1 p.2.val.1 - 1/8)^2 + p.2.val.2.1^2) by unfold radius; fun_prop) (continuous_const (y := (1/16:ℝ)^2))
  have hflip : Continuous (fun p : X => (TangleTube.flip p.1,p.2)) := by unfold TangleTube.flip; fun_prop
  have h0 : ∀ p ∈ tube0, (p.1 : ℝ) < 1/4 := fun p hp => lt_of_le_of_lt (rb ⟨p,hp⟩).2.2.2.2 (rb ⟨p,hp⟩).2.1
  have h1 : ∀ p ∈ tube1, 3/4 < (p.1 : ℝ) := by
    intro p hp
    have h := h0 (TangleTube.flip p.1,p.2) hp
    change 1-(p.1 : ℝ) < 1/4 at h
    linarith
  have hm : ∀ b : Sphere, (half,b) ∈ (tube0 ∪ tube1)ᶜ := by
    intro b h
    rcases h with h|h
    · have := h0 _ h; norm_num [half] at this
    · have := h1 _ h; norm_num [half] at this
  refine ⟨ho, ho.preimage hflip, Set.disjoint_left.mpr (fun p hp hq => by linarith [h0 p hp,h1 p hq]), h0, h1,
    ⟨chart, chart.trans reflected, core_closed chart, core_closed1 _, edge, ?_⟩, hm, ?_⟩
  · intro u d
    rw [← edge u d]
    change TangleTube.flip (chart (u,d)).val.1 = 1 ↔ _
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change 1-((chart (u,d)).val.1 : ℝ) = 1 ↔ ((chart (u,d)).val.1 : ℝ) = 0
    constructor <;> intro h <;> linarith
  · intro b hb
    have h : ∀ c, canonical (tube0 ∪ tube1)ᶜ (half,b) hb c = zeroClass _ _ hb := by
      intro c
      induction c using Quotient.inductionOn with
      | _ f =>
        apply Quotient.sound
        exact kill _ b hm _ (squareOfLoop f).property
    refine ⟨h, ?_⟩
    intro f hi
    have hh : (0:ℤ) = 1 := hi ((h (f 0)).trans (h (f 1)).symm)
    norm_num at hh
