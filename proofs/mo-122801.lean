import OMAStatements.S_mo_122801

open OMA.S_mo_122801

namespace OMA.P_mo_122801

-- ============================================================
-- Section 1: 3D vector algebra, Rodrigues rotations, Rigid motions
-- ============================================================

lemma dot_eq (x y : Point) : dotProduct x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma cross_0 (u v : Point) : crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [crossProduct]

lemma cross_1 (u v : Point) : crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [crossProduct]

lemma cross_2 (u v : Point) : crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossProduct]

noncomputable def rotVec (u : Point) (α : ℝ) (v : Point) : Point :=
  Real.cos α • v + Real.sin α • crossProduct u v + ((1 - Real.cos α) * dotProduct u v) • u

lemma rotate_eq_add_rotVec (o u : Point) (α : ℝ) (x : Point) :
    rotate o u α x = o + rotVec u α (x - o) := by
  unfold rotate rotVec
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma rotVec_add_vec (u : Point) (α : ℝ) (v w : Point) :
    rotVec u α (v + w) = rotVec u α v + rotVec u α w := by
  unfold rotVec
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2]
  fin_cases i <;> simp [cross_0, cross_1, cross_2] <;> ring

lemma rotVec_smul (u : Point) (α r : ℝ) (v : Point) :
    rotVec u α (r • v) = r • rotVec u α v := by
  unfold rotVec
  ext i
  fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2] <;> ring

lemma rotVec_zero (u : Point) (v : Point) : rotVec u 0 v = v := by
  unfold rotVec
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma rotVec_comp (u : Point) (α β : ℝ) (hu : dotProduct u u = 1) (v : Point) :
    rotVec u α (rotVec u β v) = rotVec u (α + β) v := by
  rw [dot_eq] at hu
  have h1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
  ext i
  fin_cases i
  · change rotVec u α (rotVec u β v) 0 = rotVec u (α + β) v 0
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2,
      Real.cos_add, Real.sin_add]
    grind
  · change rotVec u α (rotVec u β v) 1 = rotVec u (α + β) v 1
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2,
      Real.cos_add, Real.sin_add]
    grind
  · change rotVec u α (rotVec u β v) 2 = rotVec u (α + β) v 2
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2,
      Real.cos_add, Real.sin_add]
    grind

lemma rotVec_neg_left (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v : Point) :
    rotVec u (-α) (rotVec u α v) = v := by
  rw [rotVec_comp u (-α) α hu v, neg_add_cancel, rotVec_zero]

lemma rotVec_neg_right (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v : Point) :
    rotVec u α (rotVec u (-α) v) = v := by
  rw [rotVec_comp u α (-α) hu v, add_neg_cancel, rotVec_zero]

lemma dot_rotVec (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v w : Point) :
    dotProduct (rotVec u α v) (rotVec u α w) = dotProduct v w := by
  rw [dot_eq] at hu
  have hcs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
  simp only [dot_eq, rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
  grind

lemma dot_u_rotVec (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v : Point) :
    dotProduct u (rotVec u α v) = dotProduct u v := by
  rw [dot_eq] at hu
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
  simp only [dot_eq, rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
  grind

lemma dot_u_rotate_sub (o u : Point) (α : ℝ) (hu : dotProduct u u = 1) (x : Point) :
    dotProduct u (rotate o u α x - x) = 0 := by
  have h1 : rotate o u α x - x = rotVec u α (x - o) - (x - o) := by
    rw [rotate_eq_add_rotVec]; ext i; simp; ring
  rw [h1]
  have h2 : dotProduct u (rotVec u α (x - o) - (x - o)) =
      dotProduct u (rotVec u α (x - o)) - dotProduct u (x - o) := by
    simp [dot_eq]
  rw [h2, dot_u_rotVec u α hu, sub_self]

lemma rotVec_cross (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v w : Point) :
    rotVec u α (crossProduct v w) = crossProduct (rotVec u α v) (rotVec u α w) := by
  rw [dot_eq] at hu
  have hcs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
  ext i
  fin_cases i
  · change rotVec u α (crossProduct v w) 0 = crossProduct (rotVec u α v) (rotVec u α w) 0
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2]
    grind
  · change rotVec u α (crossProduct v w) 1 = crossProduct (rotVec u α v) (rotVec u α w) 1
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2]
    grind
  · change rotVec u α (crossProduct v w) 2 = crossProduct (rotVec u α v) (rotVec u α w) 2
    simp only [rotVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, cross_0, cross_1, cross_2]
    grind

lemma rotVec_sub_self_sq (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v : Point) :
    dotProduct (rotVec u α v - v) (rotVec u α v - v) =
      4 * (Real.sin (α / 2)) ^ 2 * (dotProduct v v - (dotProduct u v) ^ 2) := by
  rw [dot_eq] at hu
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by linarith
  have hcs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul' (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  simp only [dot_eq, rotVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross_0, cross_1, cross_2]
  grind

lemma rotVec_sub_self_le (u : Point) (α : ℝ) (hu : dotProduct u u = 1) (v : Point)
    (hv : dotProduct v v = 1) :
    dotProduct (rotVec u α v - v) (rotVec u α v - v) ≤ α ^ 2 := by
  rw [rotVec_sub_self_sq u α hu v, hv]
  have h1 : 1 - dotProduct u v ^ 2 ≤ 1 := by nlinarith
  have h2 : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
    have habs : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (α / 2)), sq_abs (α / 2),
      abs_nonneg (Real.sin (α / 2)), abs_nonneg (α / 2)]
  nlinarith [sq_nonneg (Real.sin (α / 2))]

structure Rigid where
  L : Point → Point
  c : Point
  L_add : ∀ x y, L (x + y) = L x + L y
  L_smul : ∀ (r : ℝ) x, L (r • x) = r • L x
  L_dot : ∀ x y, dotProduct (L x) (L y) = dotProduct x y
  L_cross : ∀ x y, L (crossProduct x y) = crossProduct (L x) (L y)
  L_inv : Point → Point
  L_inv_left : ∀ x, L_inv (L x) = x
  L_inv_right : ∀ x, L (L_inv x) = x

def Rigid.apply (g : Rigid) (x : Point) : Point := g.L x + g.c

lemma Rigid.L_sub (g : Rigid) (x y : Point) : g.L (x - y) = g.L x - g.L y := by
  have h : x - y = x + (-1 : ℝ) • y := by ext i; simp; ring
  rw [h, g.L_add, g.L_smul]
  ext i; simp; ring

lemma Rigid.L_neg (g : Rigid) (x : Point) : g.L (-x) = -g.L x := by
  have h : -x = (-1 : ℝ) • x := by ext i; simp
  rw [h, g.L_smul]; ext i; simp

lemma Rigid.L_inj (g : Rigid) {x y : Point} (h : g.L x = g.L y) : x = y := by
  have := congrArg g.L_inv h
  rwa [g.L_inv_left, g.L_inv_left] at this

lemma Rigid.apply_sub (g : Rigid) (x y : Point) : g.apply x - g.apply y = g.L (x - y) := by
  simp only [Rigid.apply]
  rw [g.L_sub]; ext i; simp

def Rigid.id : Rigid where
  L := _root_.id
  c := 0
  L_add _ _ := rfl
  L_smul _ _ := rfl
  L_dot _ _ := rfl
  L_cross _ _ := rfl
  L_inv := _root_.id
  L_inv_left _ := rfl
  L_inv_right _ := rfl

lemma Rigid.id_apply (x : Point) : Rigid.id.apply x = x := by
  simp [Rigid.id, Rigid.apply]

def Rigid.comp (g₁ g₂ : Rigid) : Rigid where
  L x := g₁.L (g₂.L x)
  c := g₁.L g₂.c + g₁.c
  L_add x y := by rw [g₂.L_add, g₁.L_add]
  L_smul r x := by rw [g₂.L_smul, g₁.L_smul]
  L_dot x y := by rw [g₁.L_dot, g₂.L_dot]
  L_cross x y := by rw [g₂.L_cross, g₁.L_cross]
  L_inv x := g₂.L_inv (g₁.L_inv x)
  L_inv_left x := by rw [g₁.L_inv_left, g₂.L_inv_left]
  L_inv_right x := by rw [g₂.L_inv_right, g₁.L_inv_right]

lemma Rigid.comp_apply (g₁ g₂ : Rigid) (x : Point) :
    (g₁.comp g₂).apply x = g₁.apply (g₂.apply x) := by
  simp only [Rigid.comp, Rigid.apply, g₁.L_add]
  ext i; simp; ring

def Rigid.inv (g : Rigid) : Rigid where
  L := g.L_inv
  c := -g.L_inv g.c
  L_add x y := g.L_inj (by rw [g.L_inv_right, g.L_add, g.L_inv_right, g.L_inv_right])
  L_smul r x := g.L_inj (by rw [g.L_inv_right, g.L_smul, g.L_inv_right])
  L_dot x y := by rw [← g.L_dot (g.L_inv x) (g.L_inv y), g.L_inv_right, g.L_inv_right]
  L_cross x y := g.L_inj (by rw [g.L_inv_right, g.L_cross, g.L_inv_right, g.L_inv_right])
  L_inv := g.L
  L_inv_left := g.L_inv_right
  L_inv_right := g.L_inv_left

lemma Rigid.inv_apply_apply (g : Rigid) (x : Point) : g.inv.apply (g.apply x) = x := by
  simp only [Rigid.inv, Rigid.apply]
  have hadd : g.L_inv (g.L x + g.c) = g.L_inv (g.L x) + g.L_inv g.c :=
    g.inv.L_add (g.L x) g.c
  rw [hadd, g.L_inv_left]
  ext i; simp

lemma Rigid.apply_inv_apply (g : Rigid) (x : Point) : g.apply (g.inv.apply x) = x := by
  simp only [Rigid.inv, Rigid.apply]
  rw [g.L_add, g.L_neg, g.L_inv_right, g.L_inv_right]
  ext i; simp

def Rigid.ofTrans (v : Point) : Rigid where
  L := _root_.id
  c := v
  L_add _ _ := rfl
  L_smul _ _ := rfl
  L_dot _ _ := rfl
  L_cross _ _ := rfl
  L_inv := _root_.id
  L_inv_left _ := rfl
  L_inv_right _ := rfl

lemma Rigid.ofTrans_apply (v x : Point) : (Rigid.ofTrans v).apply x = x + v := rfl

noncomputable def Rigid.ofRot (o u : Point) (α : ℝ) (hu : dotProduct u u = 1) : Rigid where
  L := rotVec u α
  c := o - rotVec u α o
  L_add := rotVec_add_vec u α
  L_smul := rotVec_smul u α
  L_dot := dot_rotVec u α hu
  L_cross := rotVec_cross u α hu
  L_inv := rotVec u (-α)
  L_inv_left := rotVec_neg_left u α hu
  L_inv_right := rotVec_neg_right u α hu

lemma Rigid.ofRot_apply (o u : Point) (α : ℝ) (hu : dotProduct u u = 1) (x : Point) :
    (Rigid.ofRot o u α hu).apply x = rotate o u α x := by
  rw [rotate_eq_add_rotVec]
  simp only [Rigid.ofRot, Rigid.apply]
  have hsub : rotVec u α (x - o) = rotVec u α x - rotVec u α o := by
    have h1 : x - o = x + (-1 : ℝ) • o := by ext i; simp; ring
    rw [h1, rotVec_add_vec, rotVec_smul]; ext i; simp; ring
  rw [hsub]; ext i; simp; ring

lemma allowedMotion_rigid {f : ℝ → Point → Point} (hf : AllowedMotion true f) (t : ℝ) :
    ∃ g : Rigid, ∀ x, g.apply x = f t x := by
  rcases hf with ⟨v, hv⟩ | ⟨_, o, u, θ, hu, hrot⟩
  · refine ⟨Rigid.ofTrans (t • v), fun x => ?_⟩
    rw [Rigid.ofTrans_apply, hv]
  · refine ⟨Rigid.ofRot o u (t * θ) hu, fun x => ?_⟩
    rw [Rigid.ofRot_apply, hrot]

lemma allowedMotion_conj (g : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) :
    AllowedMotion true (fun t x => g.apply (f t (g.inv.apply x))) := by
  rcases hf with ⟨v, hv⟩ | ⟨_, o, u, θ, hu, hrot⟩
  · left
    refine ⟨g.L v, fun t x => ?_⟩
    dsimp only
    rw [hv]
    simp only [Rigid.apply, g.L_add, g.L_smul]
    have h := g.apply_inv_apply x
    simp only [Rigid.apply, g.L_add] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · right
    refine ⟨rfl, g.apply o, g.L u, θ, by rw [g.L_dot, hu], fun t x => ?_⟩
    dsimp only
    rw [hrot, rotate_eq_add_rotVec, rotate_eq_add_rotVec]
    have hsub : g.inv.apply x - o = g.inv.L (x - g.apply o) := by
      have := g.inv.apply_sub x (g.apply o)
      rw [g.inv_apply_apply] at this
      exact this
    have hrot_conj : g.L (rotVec u (t * θ) (g.inv.L (x - g.apply o))) =
        rotVec (g.L u) (t * θ) (x - g.apply o) := by
      unfold rotVec
      rw [g.L_add, g.L_add, g.L_smul, g.L_smul, g.L_smul, g.L_cross]
      have hd : dotProduct u (g.inv.L (x - g.apply o)) = dotProduct (g.L u) (x - g.apply o) := by
        rw [← g.L_dot u (g.inv.L (x - g.apply o))]; simp only [Rigid.inv, g.L_inv_right]
      rw [hd]
      simp only [Rigid.inv, g.L_inv_right]
    rw [hsub]
    nth_rw 1 [Rigid.apply]
    rw [g.L_add, hrot_conj]
    ext i; simp [Rigid.apply]; ring

lemma allowedMotion_inv {f : ℝ → Point → Point} (hf : AllowedMotion true f) :
    ∃ f' : ℝ → Point → Point, AllowedMotion true f' ∧
      (∀ t x, f' t (f t x) = x) ∧ (∀ t x, f t (f' t x) = x) := by
  rcases hf with ⟨v, hv⟩ | ⟨_, o, u, θ, hu, hrot⟩
  · refine ⟨fun t x => x + t • (-v), Or.inl ⟨-v, fun _ _ => rfl⟩, fun t x => ?_, fun t x => ?_⟩
    · dsimp only; rw [hv]; ext i; simp
    · dsimp only; rw [hv]; ext i; simp
  · refine ⟨fun t x => rotate o u (t * (-θ)) x,
      Or.inr ⟨rfl, o, u, -θ, hu, fun _ _ => rfl⟩, fun t x => ?_, fun t x => ?_⟩
    · dsimp only; rw [hrot, rotate_eq_add_rotVec, rotate_eq_add_rotVec]
      have h1 : o + rotVec u (t * θ) (x - o) - o = rotVec u (t * θ) (x - o) := by ext i; simp
      rw [h1, show t * -θ = -(t * θ) by ring, rotVec_neg_left u (t * θ) hu]
      ext i; simp
    · dsimp only; rw [hrot, rotate_eq_add_rotVec, rotate_eq_add_rotVec]
      have h1 : o + rotVec u (t * -θ) (x - o) - o = rotVec u (t * -θ) (x - o) := by ext i; simp
      rw [h1, show t * -θ = -(t * θ) by ring, rotVec_neg_right u (t * θ) hu]
      ext i; simp

lemma planeSeparated_rigid (g : Rigid) {a b : Set Point}
    (h : PlaneSeparated (g.apply '' a, g.apply '' b)) :
    PlaneSeparated (a, b) := by
  rcases h with ⟨w, c, hw, ha, hb⟩
  refine ⟨g.inv.L w, c - dotProduct w g.c, ?_, ?_, ?_⟩
  · intro h0
    apply hw
    have := congrArg g.L h0
    simp only [Rigid.inv, g.L_inv_right] at this
    have hz : g.L 0 = 0 := by
      have := g.L_smul 0 0; simpa using this
    rw [hz] at this; exact this
  · intro x hx
    have h1 := ha (g.apply x) ⟨x, hx, rfl⟩
    simp only [Rigid.apply] at h1
    have hd : dotProduct (g.inv.L w) x = dotProduct w (g.L x) := by
      rw [← g.L_dot (g.inv.L w) x]; simp only [Rigid.inv, g.L_inv_right]
    have hadd : dotProduct w (g.L x + g.c) = dotProduct w (g.L x) + dotProduct w g.c := by
      simp [dot_eq]
    linarith
  · intro y hy
    have h1 := hb (g.apply y) ⟨y, hy, rfl⟩
    simp only [Rigid.apply] at h1
    have hd : dotProduct (g.inv.L w) y = dotProduct w (g.L y) := by
      rw [← g.L_dot (g.inv.L w) y]; simp only [Rigid.inv, g.L_inv_right]
    have hadd : dotProduct w (g.L y + g.c) = dotProduct w (g.L y) + dotProduct w g.c := by
      simp [dot_eq]
    linarith

def FixedBSeparates : ℕ → Rigid → Set Point → Set Point → Prop
  | 0, M, a, b => PlaneSeparated (M.apply '' a, b)
  | k + 1, M, a, b => ∃ f, AllowedMotion true f ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (f t '' (M.apply '' a)) b) ∧
      ∃ M', (∀ x, M'.apply x = f 1 (M.apply x)) ∧ FixedBSeparates k M' a b

lemma disjoint_image_of_rigid (g : Rigid) {s t : Set Point} (h : Disjoint s t) :
    Disjoint (g.apply '' s) (g.apply '' t) := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hxy : x = y := by
    have := congrArg g.inv.apply heq
    rw [g.inv_apply_apply, g.inv_apply_apply] at this
    exact this.symm
  exact h hx (hxy ▸ hy)

lemma separatesIn_to_fixedB : ∀ {k : ℕ} {a b : Set Point} (ga gb : Rigid),
    SeparatesIn true k (ga.apply '' a, gb.apply '' b) →
    FixedBSeparates k (gb.inv.comp ga) a b
  | 0, a, b, ga, gb, h => by
    have h1 : PlaneSeparated (gb.apply '' ((gb.inv.comp ga).apply '' a), gb.apply '' b) := by
      have heq : gb.apply '' ((gb.inv.comp ga).apply '' a) = ga.apply '' a := by
        ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [Rigid.comp_apply, gb.apply_inv_apply]; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(gb.inv.comp ga).apply x, ⟨x, hx, rfl⟩, ?_⟩
          rw [Rigid.comp_apply, gb.apply_inv_apply]
      rw [heq]; exact h
    exact planeSeparated_rigid gb h1
  | k + 1, a, b, ga, gb, ⟨q, hstep, hrest⟩ => by
    rcases hstep with ⟨⟨f, hf, hdisj, hq1⟩, hq2⟩ | ⟨⟨f, hf, hdisj, hq2⟩, hq1⟩
    · -- a moved by f, b stayed at gb
      obtain ⟨gf, hgf⟩ := allowedMotion_rigid hf 1
      have hq_eq : q = ((gf.comp ga).apply '' a, gb.apply '' b) := by
        ext1
        · rw [hq1]; ext y; simp [Rigid.comp_apply, hgf]
        · exact hq2
      rw [hq_eq] at hrest
      have ih := separatesIn_to_fixedB (gf.comp ga) gb hrest
      let f' : ℝ → Point → Point := fun t x => gb.inv.apply (f t (gb.apply x))
      have hf' : AllowedMotion true f' := by
        have := allowedMotion_conj gb.inv hf
        have heq : (fun t x => gb.inv.apply (f t (gb.inv.inv.apply x))) = f' := by
          funext t x; congr 2
          have h2 := gb.inv.apply_inv_apply x
          have h3 := congrArg gb.apply h2
          rw [gb.apply_inv_apply] at h3
          exact h3
        rwa [heq] at this
      refine ⟨f', hf', ?_, gb.inv.comp (gf.comp ga), ?_, ih⟩
      · intro t ht
        have hd := disjoint_image_of_rigid gb.inv (hdisj t ht)
        have h1 : gb.inv.apply '' (f t '' (ga.apply '' a)) =
            f' t '' ((gb.inv.comp ga).apply '' a) := by
          ext y; constructor
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            refine ⟨(gb.inv.comp ga).apply x, ⟨x, hx, rfl⟩, ?_⟩
            simp only [f', Rigid.comp_apply, gb.apply_inv_apply]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨f t (ga.apply x), ⟨ga.apply x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
            simp only [f', Rigid.comp_apply, gb.apply_inv_apply]
        have h2 : gb.inv.apply '' (gb.apply '' b) = b := by
          ext y; constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [gb.inv_apply_apply]; exact hx
          · intro hy; exact ⟨gb.apply y, ⟨y, hy, rfl⟩, gb.inv_apply_apply y⟩
        rw [← h1, ← h2]; exact hd
      · intro x
        simp only [f', Rigid.comp_apply, gb.apply_inv_apply, hgf]
    · -- b moved by f, a stayed at ga
      obtain ⟨gf, hgf⟩ := allowedMotion_rigid hf 1
      have hq_eq : q = (ga.apply '' a, (gf.comp gb).apply '' b) := by
        ext1
        · exact hq1
        · rw [hq2]; ext y; simp [Rigid.comp_apply, hgf]
      rw [hq_eq] at hrest
      have ih := separatesIn_to_fixedB ga (gf.comp gb) hrest
      obtain ⟨finv, hfinv, hfinv_l, hfinv_r⟩ := allowedMotion_inv hf
      let f' : ℝ → Point → Point := fun t x => gb.inv.apply (finv t (gb.apply x))
      have hf' : AllowedMotion true f' := by
        have := allowedMotion_conj gb.inv hfinv
        have heq : (fun t x => gb.inv.apply (finv t (gb.inv.inv.apply x))) = f' := by
          funext t x; congr 2
          have h2 := gb.inv.apply_inv_apply x
          have h3 := congrArg gb.apply h2
          rw [gb.apply_inv_apply] at h3
          exact h3
        rwa [heq] at this
      refine ⟨f', hf', ?_, (gf.comp gb).inv.comp ga, ?_, ih⟩
      · intro t ht
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hy
        have hd := hdisj t ht
        rw [Set.disjoint_left] at hd
        apply hd (a := f t (gb.apply (gb.inv.apply (finv t (gb.apply ((gb.inv.comp ga).apply x))))))
        · exact ⟨gb.apply _, ⟨_, hy, rfl⟩, rfl⟩
        · rw [gb.apply_inv_apply, hfinv_r, Rigid.comp_apply, gb.apply_inv_apply]
          exact ⟨x, hx, rfl⟩
      · intro x
        simp only [f', Rigid.comp_apply, gb.apply_inv_apply]
        have h1 : (gf.comp gb).apply (gb.inv.apply (finv 1 (ga.apply x))) = ga.apply x := by
          rw [Rigid.comp_apply, gb.apply_inv_apply, hgf, hfinv_r]
        have h2 := congrArg (gf.comp gb).inv.apply h1
        rw [(gf.comp gb).inv_apply_apply] at h2
        exact h2.symm

-- ============================================================
-- Section 2: Construction of aEps and bEps (Chain 19)
-- ============================================================

noncomputable def aVerts : Fin 20 → Point := fun i =>
  if i.val < 19 then ![0, 0, -5 + (i.val : ℝ) * (10 / 18)] else ![2, 0, 5]

lemma aVerts_lt {i : Fin 20} (h : i.val < 19) :
    aVerts i = ![0, 0, -5 + (i.val : ℝ) * (10 / 18)] := if_pos h

lemma aVerts_19 : aVerts 19 = ![2, 0, 5] := by
  simp [aVerts]

lemma aVerts_18 : aVerts 18 = ![0, 0, 5] := by
  rw [aVerts_lt (by omega)]
  ext k; fin_cases k <;> simp; norm_num

lemma edge_aVerts_lt {i : Fin 19} (hi : i.val < 18) (t : ℝ) :
    edge aVerts i t = ![0, 0, -5 + ((i.val : ℝ) + t) * (10 / 18)] := by
  unfold edge
  rw [aVerts_lt (by simp only [Fin.val_castSucc]; omega), aVerts_lt (by simp only [Fin.val_succ]; omega)]
  ext k; fin_cases k <;> simp [AffineMap.lineMap_apply_module] <;> ring

lemma edge_aVerts_18 (t : ℝ) :
    edge aVerts 18 t = ![2 * t, 0, 5] := by
  unfold edge
  have h1 : (18 : Fin 19).castSucc = (18 : Fin 20) := rfl
  have h2 : (18 : Fin 19).succ = (19 : Fin 20) := rfl
  rw [h1, h2, aVerts_18, aVerts_19]
  ext k; fin_cases k <;> simp [AffineMap.lineMap_apply_module] <;> ring

noncomputable def aChain : Chain 19 where
  vertex := aVerts
  simple := by
    intro i j s t hs ht heq
    by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18
    · rw [edge_aVerts_lt hi, edge_aVerts_lt hj] at heq
      have h2 := congrFun heq 2
      simp at h2; linarith
    · have hj18 : j = 18 := Fin.ext (by omega)
      subst hj18
      rw [edge_aVerts_lt hi, edge_aVerts_18] at heq
      have h0 := congrFun heq 0
      have h2 := congrFun heq 2
      simp at h0 h2 ⊢
      linarith
    · have hi18 : i = 18 := Fin.ext (by omega)
      subst hi18
      rw [edge_aVerts_18, edge_aVerts_lt hj] at heq
      have h0 := congrFun heq 0
      have h2 := congrFun heq 2
      simp at h0 h2 ⊢
      linarith
    · have hi18 : i = 18 := Fin.ext (by omega)
      have hj18 : j = 18 := Fin.ext (by omega)
      subst hi18; subst hj18
      rw [edge_aVerts_18, edge_aVerts_18] at heq
      have h0 := congrFun heq 0
      simp at h0; linarith

lemma mem_aChain_rod {z : ℝ} (hz : z ∈ Set.Icc (-5 : ℝ) 5) :
    ![0, 0, z] ∈ aChain.trace := by
  have hu : 0 ≤ (z + 5) * (18 / 10) := by linarith [hz.1]
  have hu2 : (z + 5) * (18 / 10) ≤ 18 := by linarith [hz.2]
  by_cases h18 : (z + 5) * (18 / 10) = 18
  · refine ⟨17, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [show aChain.vertex = aVerts from rfl, edge_aVerts_lt (by norm_num)]
    ext k; fin_cases k <;> simp <;> linarith
  · have hlt : (z + 5) * (18 / 10) < 18 := lt_of_le_of_ne hu2 h18
    let k : ℕ := Nat.floor ((z + 5) * (18 / 10))
    have hk_lt : k < 18 := (Nat.floor_lt hu).mpr (by exact_mod_cast hlt)
    let t : ℝ := (z + 5) * (18 / 10) - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hu)
    have ht1 : t ≤ 1 := by
      have := Nat.lt_floor_add_one ((z + 5) * (18 / 10))
      dsimp [t, k]; linarith
    refine ⟨⟨k, by omega⟩, t, ⟨ht0, ht1⟩, ?_⟩
    rw [show aChain.vertex = aVerts from rfl, edge_aVerts_lt hk_lt]
    ext m; fin_cases m <;> simp [t] <;> ring

lemma mem_aChain_pin {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 2) :
    ![r, 0, 5] ∈ aChain.trace := by
  refine ⟨18, r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  rw [show aChain.vertex = aVerts from rfl, edge_aVerts_18]
  ext m; fin_cases m <;> simp <;> ring

lemma mem_aChain_cases {x : Point} (hx : x ∈ aChain.trace) :
    (x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Set.Icc (-5 : ℝ) 5) ∨
    (x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 = 0 ∧ x 2 = 5) := by
  rcases hx with ⟨i, t, ht, rfl⟩
  rw [show aChain.vertex = aVerts from rfl]
  by_cases hi : i.val < 18
  · left
    rw [edge_aVerts_lt hi]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      simp; linarith [ht.1]
    · have : (i.val : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ hi
      simp; linarith [ht.2]
  · right
    have hi18 : i = 18 := Fin.ext (by omega)
    subst hi18
    rw [edge_aVerts_18]
    exact ⟨⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩, rfl, rfl⟩

noncomputable def bVerts (ε : ℝ) (i : Fin 20) : Point :=
  match i.val with
  | 0  => ![-1, ε, 0]
  | 1  => ![1, ε, 0]
  | 2  => ![ε, 1, ε]
  | 3  => ![ε, -1, ε]
  | 4  => ![1, -ε, 2 * ε]
  | 5  => ![-1, -ε, 2 * ε]
  | 6  => ![-ε, -1, 3 * ε]
  | 7  => ![-ε, 1, 3 * ε]
  | 8  => ![-1, ε, 2]
  | 9  => ![1, ε, 2]
  | 10 => ![ε, 1, 2 + ε]
  | 11 => ![ε, -1, 2 + ε]
  | 12 => ![1, -ε, 2 + 2 * ε]
  | 13 => ![-1, -ε, 2 + 2 * ε]
  | 14 => ![-ε, -1, 2 + 3 * ε]
  | 15 => ![-ε, 1, 2 + 3 * ε]
  | 16 => ![1, 1, 6 - 10 * ε]
  | 17 => ![1, -1/10, 49/10 - 10 * ε]
  | 18 => ![1, -1/10, 49/10 + 10 * ε]
  | _  => ![1, 1, 6 + 10 * ε]

-- Helper to classify z-ranges of bVerts edges for proving simple
lemma bVerts_z_le_15 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (i : Fin 19) (hi : i.val < 16) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edge (bVerts ε) i t 2 ∈ Set.Icc (bVerts ε i.castSucc 2) (bVerts ε i.succ 2) := by
  unfold edge
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Set.mem_Icc]
  have hle : bVerts ε i.castSucc 2 ≤ bVerts ε i.succ 2 := by
    fin_cases i <;> simp [bVerts] at hi ⊢ <;> linarith
  constructor <;> nlinarith [ht.1, ht.2]

lemma bVerts_z_step {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (k : Fin 16) : bVerts ε ⟨k.val, by omega⟩ 2 ≤ bVerts ε ⟨k.val + 1, by omega⟩ 2 := by
  fin_cases k <;> simp [bVerts] <;> linarith

lemma bVerts_z_mono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 16) :
    bVerts ε ⟨a, by omega⟩ 2 ≤ bVerts ε ⟨b, by omega⟩ 2 := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans (ih (by omega)) (bVerts_z_step hε0 hε1 ⟨m, by omega⟩)

lemma bVerts_z_strict {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (i j : Fin 19) (hj : j.val < 16) (hgap : i.val + 3 ≤ j.val) :
    bVerts ε i.succ 2 < bVerts ε j.castSucc 2 := by
  have h1 : bVerts ε i.succ 2 < bVerts ε ⟨i.val + 3, by omega⟩ 2 := by
    have hi : i.val < 13 := by omega
    fin_cases i <;> simp [bVerts] at hi ⊢ <;> linarith
  have h2 : bVerts ε ⟨i.val + 3, by omega⟩ 2 ≤ bVerts ε j.castSucc 2 :=
    bVerts_z_mono hε0 hε1 hgap (by omega)
  exact lt_of_lt_of_le h1 h2

set_option maxHeartbeats 800000 in
lemma bVerts_simple {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∀ (i j : Fin 19) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      edge (bVerts ε) i s = edge (bVerts ε) j t → (i.val : ℝ) + s = (j.val : ℝ) + t := by
  -- Helper: prove for i.val ≤ j.val, then conclude by symmetry
  suffices hsym : ∀ (i j : Fin 19), i.val ≤ j.val → ∀ (s t : ℝ),
      s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      edge (bVerts ε) i s = edge (bVerts ε) j t → (i.val : ℝ) + s = (j.val : ℝ) + t by
    intro i j s t hs ht heq
    rcases le_total i.val j.val with hij | hji
    · exact hsym i j hij s t hs ht heq
    · exact (hsym j i hji t s ht hs heq.symm).symm
  intro i j hij s t hs ht heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  simp only [edge, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  -- Split by whether j < 16 or not
  by_cases hj16 : j.val < 16
  · have hi16 : i.val < 16 := lt_of_le_of_lt hij hj16
    by_cases hsame : i = j
    · subst hsame
      fin_cases i <;> simp [bVerts] at hi16 h0 h1 h2 ⊢ <;>
        nlinarith [hs.1, hs.2, ht.1, ht.2, hε0, hε1]
    · -- i < j < 16: z is non-decreasing, so only adjacent or z-overlapping cases survive
      have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => hsame (Fin.ext h))
      -- Compare z endpoints
      have hz_i := bVerts_z_le_15 hε0 hε1 i hi16 s hs
      have hz_j := bVerts_z_le_15 hε0 hε1 j hj16 t ht
      rw [heq] at hz_i
      -- So bVerts j.castSucc 2 ≤ bVerts i.succ 2
      have hcomp : bVerts ε j.castSucc 2 ≤ bVerts ε i.succ 2 := le_trans hz_j.1 hz_i.2
      by_cases hgap : i.val + 3 ≤ j.val
      · exact False.elim (not_lt_of_ge hcomp (bVerts_z_strict hε0 hε1 i j hj16 hgap))
      · have hdiff : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
        rcases hdiff with hj1 | hj2
        · have hi15 : i.val < 15 := by omega
          have hjeq : j = ⟨i.val + 1, Nat.lt_trans (Nat.succ_lt_succ hi15) (by decide)⟩ := Fin.ext hj1
          rw [hjeq] at h0 h1 h2 ⊢
          fin_cases i <;> simp [bVerts] at hi15 h0 h1 h2 ⊢ <;>
            first | linarith | nlinarith [hs.1, hs.2, ht.1, ht.2, hε0, hε1]
        · have hi14 : i.val < 14 := by omega
          have hjeq : j = ⟨i.val + 2, by exact Nat.lt_trans (Nat.add_lt_add_right hi14 2) (by decide)⟩ := Fin.ext hj2
          rw [hjeq] at hcomp h0 h1 h2 ⊢
          fin_cases i <;> simp [bVerts] at hi14 hcomp h0 h1 h2 ⊢ <;>
            first | linarith | nlinarith [hs.1, hs.2, ht.1, ht.2, hε0, hε1]
  · -- j ∈ {16, 17, 18}
    by_cases hi15 : i.val < 15
    · -- z(i) ≤ 2 + 3ε < 4 < 4.9 - 10ε ≤ z(j)
      have hzi : edge (bVerts ε) i s 2 ≤ 2 + 3 * ε := by
        have := (bVerts_z_le_15 hε0 hε1 i (by omega) s hs).2
        have hle : bVerts ε i.succ 2 ≤ 2 + 3 * ε := by
          fin_cases i <;> simp [bVerts] at hi15 ⊢ <;> linarith
        exact le_trans this hle
      have hzj : 4 ≤ edge (bVerts ε) j t 2 := by
        fin_cases j <;> simp [edge, AffineMap.lineMap_apply_module, bVerts] at hj16 ⊢ <;>
          nlinarith [ht.1, ht.2, hε0, hε1]
      rw [heq] at hzi; linarith
    · -- i ∈ {15, 16, 17, 18} and j ∈ {16, 17, 18}
      fin_cases i <;> fin_cases j <;> simp [bVerts] at hi15 hj16 hij h0 h1 h2 ⊢ <;>
        first | linarith | nlinarith [hs.1, hs.2, ht.1, ht.2, hε0, hε1]

noncomputable def bChain (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) : Chain 19 where
  vertex := bVerts ε
  simple := bVerts_simple hε0 hε1

-- Useful facts about bChain.trace
lemma bChain_not_z_axis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {x : Point} (hx : x ∈ (bChain ε hε0 hε1).trace) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rcases hx with ⟨i, t, ht, rfl⟩
  rw [show (bChain ε hε0 hε1).vertex = bVerts ε from rfl]
  simp only [edge, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [bVerts] <;>
    first | (left; nlinarith [ht.1, ht.2, hε0, hε1]) | (right; nlinarith [ht.1, ht.2, hε0, hε1])

lemma bChain_z_le_7 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {x : Point} (hx : x ∈ (bChain ε hε0 hε1).trace) :
    x 2 ≤ 7 := by
  rcases hx with ⟨i, t, ht, rfl⟩
  rw [show (bChain ε hε0 hε1).vertex = bVerts ε from rfl]
  simp only [edge, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [bVerts] <;> nlinarith [ht.1, ht.2, hε0, hε1]

-- Membership of key segments in bChain.trace
lemma mem_bChain_L1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ![x, ε, 0] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨0, (x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ![ε, y, ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨2, (1 - y) / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L3 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ![x, -ε, 2 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨4, (1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ![-ε, y, 3 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨6, (y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L1' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ![x, ε, 2] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨8, (x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L2' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ![ε, y, 2 + ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨10, (1 - y) / 2, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L3' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ![x, -ε, 2 + 2 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨12, (1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_L4' {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ![-ε, y, 2 + 3 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨14, (y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_R1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 / 10 : ℝ) 1) :
    ![1, y, 5 + y - 10 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨16, (1 - y) / (11 / 10), ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

lemma mem_bChain_R0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {w : ℝ}
    (hw : w ∈ Set.Icc (49 / 10 - 10 * ε : ℝ) (49 / 10 + 10 * ε)) :
    ![1, -1 / 10, w] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨17, (w - (49 / 10 - 10 * ε)) / (20 * ε),
    ⟨div_nonneg (by linarith [hw.1]) (by linarith),
     (div_le_one (by linarith)).mpr (by linarith [hw.2])⟩, ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε0
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;>
    (try field_simp [hεne]) <;> ring

lemma mem_bChain_R2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 / 10 : ℝ) 1) :
    ![1, y, 5 + y + 10 * ε] ∈ (bChain ε hε0 hε1).trace := by
  refine ⟨18, (y + 1 / 10) / (11 / 10), ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  ext k; fin_cases k <;> simp [bChain, edge, AffineMap.lineMap_apply_module, bVerts] <;> ring

-- ============================================================
-- Section 3: Upper bound — aChain and bChain ε are separable
-- ============================================================

noncomputable def eZ : Point := ![0, 0, 1]

lemma dot_eZ_eZ : dotProduct eZ eZ = 1 := by
  simp [dot_eq, eZ]

noncomputable def pose (z θ : ℝ) (x : Point) : Point :=
  rotate 0 eZ θ x + ![0, 0, z]

lemma pose_zero : pose 0 0 '' aChain.trace = aChain.trace := by
  have h0 : ∀ x, pose 0 0 x = x := fun x => by
    unfold pose; rw [rotate_eq_add_rotVec, sub_zero, zero_add, rotVec_zero]
    ext k; fin_cases k <;> simp
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rwa [h0]
  · intro hy; exact ⟨y, hy, h0 y⟩

lemma pose_rod (z θ h : ℝ) : pose z θ ![0, 0, h] = ![0, 0, h + z] := by
  have hc : crossProduct eZ ![0, 0, h] = 0 := by
    ext k; fin_cases k <;> simp [eZ, cross_0, cross_1, cross_2]
  have hd : dotProduct eZ ![0, 0, h] = h := by
    simp [eZ, dot_eq]
  unfold pose
  rw [rotate_eq_add_rotVec, sub_zero, zero_add]
  unfold rotVec
  rw [hc, hd]
  ext k; fin_cases k <;> simp [eZ] <;> ring

lemma pose_pin (z θ r : ℝ) :
    pose z θ ![r, 0, 5] = ![r * Real.cos θ, r * Real.sin θ, 5 + z] := by
  have hc : crossProduct eZ ![r, 0, 5] = ![0, r, 0] := by
    ext k; fin_cases k <;> simp [eZ, cross_0, cross_1, cross_2]
  have hd : dotProduct eZ ![r, 0, 5] = 5 := by
    simp [eZ, dot_eq]
  unfold pose
  rw [rotate_eq_add_rotVec, sub_zero, zero_add]
  unfold rotVec
  rw [hc, hd]
  ext k; fin_cases k <;> simp [eZ] <;> ring

lemma pose_add_z (z θ δ : ℝ) (x : Point) :
    pose z θ x + ![0, 0, δ] = pose (z + δ) θ x := by
  unfold pose
  rw [add_assoc]
  congr 1
  ext k; fin_cases k <;> simp

lemma pose_add_theta (z θ Δθ : ℝ) (x : Point) :
    rotate 0 eZ Δθ (pose z θ x) = pose z (θ + Δθ) x := by
  have h1 : pose z θ x = rotVec eZ θ x + ![0, 0, z] := by
    simp [pose, rotate_eq_add_rotVec]
  rw [h1, rotate_eq_add_rotVec, sub_zero, zero_add, rotVec_add_vec]
  rw [rotVec_comp eZ Δθ θ dot_eZ_eZ x, add_comm Δθ θ]
  have h2 : rotVec eZ Δθ ![0, 0, z] = ![0, 0, z] := by
    have hze : ![0, 0, z] = z • eZ := by ext k; fin_cases k <;> simp [eZ]
    rw [hze, rotVec_smul]
    congr 1
    unfold rotVec
    rw [dot_eZ_eZ]
    have hc : crossProduct eZ eZ = 0 := by
      ext k; fin_cases k <;> simp [eZ, cross_0, cross_1, cross_2]
    rw [hc]
    ext k; simp; ring
  rw [h2]
  simp [pose, rotate_eq_add_rotVec]

lemma disjoint_pose {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {z θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.arctan (11 / 10))
    (hz : |z - Real.tan θ| ≤ ε ∨ (Real.tan θ = 11 / 10 ∧ 11 / 10 ≤ z)) :
    Disjoint (pose z θ '' aChain.trace) (bChain ε hε0 hε1).trace := by
  have hcos_pos : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · exact lt_of_le_of_lt hθ1 (Real.arctan_lt_pi_div_two _)
  have htan_nonneg : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      (le_trans (le_of_lt (lt_of_le_of_lt hθ1 (Real.arctan_lt_pi_div_two _))) (by linarith [Real.pi_pos])))
      (le_of_lt hcos_pos)
  have htan_le : Real.tan θ ≤ 11 / 10 := by
    rw [← Real.tan_arctan (11 / 10)]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hθ1 (Real.arctan_lt_pi_div_two _)⟩
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hθ1
  rw [Set.disjoint_left]
  rintro p ⟨x, hx, rfl⟩ hb
  rcases mem_aChain_cases hx with ⟨hx0, hx1, _⟩ | ⟨hr, hx1, hx2⟩
  · -- x is on the rod
    have hxeq : x = ![0, 0, x 2] := by ext k; fin_cases k <;> simp [hx0, hx1]
    rw [hxeq, pose_rod] at hb
    rcases bChain_not_z_axis hε0 hε1 hb with h | h <;> simp at h
  · -- x is on the pin
    have hxeq : x = ![x 0, 0, 5] := by ext k; fin_cases k <;> simp [hx1, hx2]
    rw [hxeq, pose_pin] at hb
    rcases hb with ⟨i, t, ht, heq⟩
    rw [show (bChain ε hε0 hε1).vertex = bVerts ε from rfl] at heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [edge, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hz_ge : -ε ≤ z := by
      rcases hz with h | ⟨_, h⟩
      · linarith [(abs_le.mp h).1]
      · linarith
    by_cases hi15 : i.val < 15
    · -- Edges 0..14 all have z ≤ 2 + 3ε < 5 + z
      have hbz : bVerts ε i.castSucc 2 * (1 - t) + bVerts ε i.succ 2 * t ≤ 2 + 3 * ε := by
        fin_cases i <;> simp [bVerts] at hi15 ⊢ <;> nlinarith [ht.1, ht.2, hε0, hε1]
      linarith
    · fin_cases i <;> simp [bVerts] at hi15 h0 h1 h2
      · -- Edge 15: y = 1, x ≤ 1, z ≤ 6 - 10ε
        have hsin_eq : x 0 * Real.sin θ = 1 := by linarith
        have hcos_le : x 0 * Real.cos θ ≤ 1 := by nlinarith [ht.1, ht.2, hε0, hε1]
        have hx0_pos : 0 < x 0 := by
          by_contra hle; push_neg at hle
          have hsin_nn : 0 ≤ Real.sin θ :=
            Real.sin_nonneg_of_nonneg_of_le_pi hθ0
              (le_trans (le_of_lt (lt_of_le_of_lt hθ1 (Real.arctan_lt_pi_div_two _))) (by linarith [Real.pi_pos]))
          nlinarith
        have htan_ge_1 : 1 ≤ Real.tan θ := by
          rw [Real.tan_eq_sin_div_cos, one_le_div hcos_pos]
          nlinarith
        have hz_ge_1 : 1 - ε ≤ z := by
          rcases hz with h | ⟨_, h⟩
          · linarith [(abs_le.mp h).1]
          · linarith
        nlinarith [ht.1, ht.2]
      · -- Edge 16 (R1): x = 1, z = 5 + y - 10ε, y ≤ 1
        have hrc : x 0 * Real.cos θ = 1 := by linarith
        have hrs : x 0 * Real.sin θ = Real.tan θ := by
          rw [Real.tan_eq_sin_div_cos, eq_div_iff (ne_of_gt hcos_pos)]
          calc x 0 * Real.sin θ * Real.cos θ = (x 0 * Real.cos θ) * Real.sin θ := by ring
            _ = 1 * Real.sin θ := by rw [hrc]
            _ = Real.sin θ := one_mul _
        rcases hz with h | ⟨htan11, _⟩
        · linarith [(abs_le.mp h).1, ht.1, ht.2]
        · linarith [ht.1, ht.2]
      · -- Edge 17 (R0): x = 1, y = -1/10
        have hrc : x 0 * Real.cos θ = 1 := by linarith
        have hrs : x 0 * Real.sin θ = Real.tan θ := by
          rw [Real.tan_eq_sin_div_cos, eq_div_iff (ne_of_gt hcos_pos)]
          calc x 0 * Real.sin θ * Real.cos θ = (x 0 * Real.cos θ) * Real.sin θ := by ring
            _ = 1 * Real.sin θ := by rw [hrc]
            _ = Real.sin θ := one_mul _
        linarith
      · -- Edge 18 (R2): x = 1, z = 5 + y + 10ε, y ≤ 1
        have hrc : x 0 * Real.cos θ = 1 := by linarith
        have hrs : x 0 * Real.sin θ = Real.tan θ := by
          rw [Real.tan_eq_sin_div_cos, eq_div_iff (ne_of_gt hcos_pos)]
          calc x 0 * Real.sin θ * Real.cos θ = (x 0 * Real.cos θ) * Real.sin θ := by ring
            _ = 1 * Real.sin θ := by rw [hrc]
            _ = Real.sin θ := one_mul _
        rcases hz with h | ⟨htan11, _⟩
        · linarith [(abs_le.mp h).2, ht.1, ht.2]
        · linarith [ht.1, ht.2]

lemma separatesIn_from_exit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    SeparatesIn true 1
      (pose (11 / 10) (Real.arctan (11 / 10)) '' aChain.trace, (bChain ε hε0 hε1).trace) := by
  refine ⟨(pose (11 / 10 + 100) (Real.arctan (11 / 10)) '' aChain.trace, (bChain ε hε0 hε1).trace),
    Or.inl ⟨⟨fun t x => x + t • ![0, 0, 100], Or.inl ⟨![0, 0, 100], fun _ _ => rfl⟩, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro t ht
    have heq : (fun x => x + t • ![0, 0, 100]) ''
        (pose (11 / 10) (Real.arctan (11 / 10)) '' aChain.trace) =
        pose (11 / 10 + t * 100) (Real.arctan (11 / 10)) '' aChain.trace := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [← pose_add_z]; ext k; fin_cases k <;> simp
      · rintro ⟨x, hx, rfl⟩
        refine ⟨pose (11 / 10) (Real.arctan (11 / 10)) x, ⟨x, hx, rfl⟩, ?_⟩
        rw [← pose_add_z]; ext k; fin_cases k <;> simp
    rw [heq]
    exact disjoint_pose hε0 hε1 (le_of_lt (Real.arctan_pos.mpr (by norm_num))) le_rfl
      (Or.inr ⟨Real.tan_arctan _, by linarith [ht.1]⟩)
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨pose (11 / 10) (Real.arctan (11 / 10)) x, ⟨x, hx, rfl⟩, ?_⟩
      rw [← pose_add_z]; ext k; fin_cases k <;> simp
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [← pose_add_z]; ext k; fin_cases k <;> simp
  · -- PlaneSeparated with w = ![0, 0, -1], b = -50
    refine ⟨![0, 0, -1], -50, ?_, ?_, ?_⟩
    · intro h; have := congrFun h 2; simp at this
    · rintro _ ⟨x, hx, rfl⟩
      have hxz : -5 ≤ x 2 := by
        rcases mem_aChain_cases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact h.1
        · linarith
      have hpz : pose (11 / 10 + 100) (Real.arctan (11 / 10)) x 2 = x 2 + (11 / 10 + 100) := by
        simp only [pose, rotate, eZ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          dot_eq, cross_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, sub_zero, zero_add]
        ring
      rw [dot_eq, hpz]; simp; linarith
    · intro y hy
      have hyz := bChain_z_le_7 hε0 hε1 hy
      rw [dot_eq]; simp; linarith

lemma separatesIn_step_zigzag {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 11 / 10) (hstep : y₁ ≤ y₂) (hdiff : y₂ - y₁ ≤ ε)
    {k : ℕ}
    (hnext : SeparatesIn true k (pose y₂ (Real.arctan y₂) '' aChain.trace, (bChain ε hε0 hε1).trace)) :
    SeparatesIn true (k + 2) (pose y₁ (Real.arctan y₁) '' aChain.trace, (bChain ε hε0 hε1).trace) := by
  -- Step 1: translate z from y₁ to y₂; Step 2: rotate θ from arctan y₁ to arctan y₂
  let q1 : Configuration := (pose y₂ (Real.arctan y₁) '' aChain.trace, (bChain ε hε0 hε1).trace)
  let q2 : Configuration := (pose y₂ (Real.arctan y₂) '' aChain.trace, (bChain ε hε0 hε1).trace)
  refine ⟨q1, Or.inl ⟨⟨fun t x => x + t • ![0, 0, y₂ - y₁],
    Or.inl ⟨![0, 0, y₂ - y₁], fun _ _ => rfl⟩, ?_, ?_⟩, rfl⟩,
    ⟨q2, Or.inl ⟨⟨fun t x => rotate 0 eZ (t * (Real.arctan y₂ - Real.arctan y₁)) x,
      Or.inr ⟨rfl, 0, eZ, Real.arctan y₂ - Real.arctan y₁, dot_eZ_eZ, fun _ _ => rfl⟩, ?_, ?_⟩, rfl⟩,
      hnext⟩⟩
  · intro t ht
    have heq : (fun x => x + t • ![0, 0, y₂ - y₁]) ''
        (pose y₁ (Real.arctan y₁) '' aChain.trace) =
        pose (y₁ + t * (y₂ - y₁)) (Real.arctan y₁) '' aChain.trace := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [← pose_add_z]; ext m; fin_cases m <;> simp
      · rintro ⟨x, hx, rfl⟩
        refine ⟨pose y₁ (Real.arctan y₁) x, ⟨x, hx, rfl⟩, ?_⟩
        rw [← pose_add_z]; ext m; fin_cases m <;> simp
    rw [heq]
    exact disjoint_pose hε0 hε1
      (Real.arctan_nonneg.mpr hy₁)
      (Real.arctan_mono (le_trans hstep hy₂))
      (Or.inl (by
        rw [Real.tan_arctan, abs_le]
        constructor <;> nlinarith [ht.1, ht.2]))
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨pose y₁ (Real.arctan y₁) x, ⟨x, hx, rfl⟩, ?_⟩
      dsimp only; rw [one_smul, pose_add_z]; congr 1; ring
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only; rw [one_smul, pose_add_z]; congr 1; ring
  · intro t ht
    have heq : (fun x => rotate 0 eZ (t * (Real.arctan y₂ - Real.arctan y₁)) x) ''
        (pose y₂ (Real.arctan y₁) '' aChain.trace) =
        pose y₂ (Real.arctan y₁ + t * (Real.arctan y₂ - Real.arctan y₁)) '' aChain.trace := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (pose_add_theta _ _ _ _).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨pose y₂ (Real.arctan y₁) x, ⟨x, hx, rfl⟩, pose_add_theta _ _ _ _⟩
    rw [heq]
    have hθ_ge : Real.arctan y₁ ≤ Real.arctan y₁ + t * (Real.arctan y₂ - Real.arctan y₁) := by
      have hm : Real.arctan y₁ ≤ Real.arctan y₂ := Real.arctan_mono hstep
      nlinarith [ht.1]
    have hθ_le : Real.arctan y₁ + t * (Real.arctan y₂ - Real.arctan y₁) ≤ Real.arctan y₂ := by
      have hm : Real.arctan y₁ ≤ Real.arctan y₂ := Real.arctan_mono hstep
      nlinarith [ht.2]
    have htan_ge : y₁ ≤ Real.tan (Real.arctan y₁ + t * (Real.arctan y₂ - Real.arctan y₁)) := by
      nth_rw 1 [← Real.tan_arctan y₁]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
        ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) hθ_ge,
         lt_of_le_of_lt hθ_le (Real.arctan_lt_pi_div_two _)⟩ hθ_ge
    have htan_le : Real.tan (Real.arctan y₁ + t * (Real.arctan y₂ - Real.arctan y₁)) ≤ y₂ := by
      nth_rw 2 [← Real.tan_arctan y₂]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) hθ_ge,
         lt_of_le_of_lt hθ_le (Real.arctan_lt_pi_div_two _)⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hθ_le
    exact disjoint_pose hε0 hε1
      (le_trans (Real.arctan_nonneg.mpr hy₁) hθ_ge)
      (le_trans hθ_le (Real.arctan_mono hy₂))
      (Or.inl (by rw [abs_le]; constructor <;> linarith))
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨pose y₂ (Real.arctan y₁) x, ⟨x, hx, rfl⟩, ?_⟩
      dsimp only; rw [one_mul, pose_add_theta]; congr 1; ring
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only; rw [one_mul, pose_add_theta]; congr 1; ring

lemma exists_separatesIn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ k, SeparatesIn true k (aChain.trace, (bChain ε hε0 hε1).trace) := by
  have hgen : ∀ (m : ℕ) (y : ℝ), 0 ≤ y → y ≤ 11 / 10 → 11 / 10 - y ≤ (m : ℝ) * ε →
      ∃ k, SeparatesIn true k (pose y (Real.arctan y) '' aChain.trace, (bChain ε hε0 hε1).trace) := by
    intro m
    induction m with
    | zero =>
      intro y hy0 hy1 hle
      have hy_eq : y = 11 / 10 := by simp at hle; linarith
      subst hy_eq
      exact ⟨1, separatesIn_from_exit hε0 hε1⟩
    | succ m ih =>
      intro y hy0 hy1 hle
      let y' : ℝ := min (11 / 10) (y + ε)
      have hy'0 : 0 ≤ y' := le_min (by norm_num) (by linarith)
      have hy'1 : y' ≤ 11 / 10 := min_le_left _ _
      have hy_le : y ≤ y' := le_min hy1 (by linarith)
      have hdiff : y' - y ≤ ε := by linarith [min_le_right (11 / 10 : ℝ) (y + ε)]
      have hrem : 11 / 10 - y' ≤ (m : ℝ) * ε := by
        simp only [y', Nat.cast_succ] at hle ⊢
        rcases min_cases (11 / 10 : ℝ) (y + ε) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; nlinarith
        · rw [h]; linarith
      obtain ⟨k, hk⟩ := ih y' hy'0 hy'1 hrem
      exact ⟨k + 2, separatesIn_step_zigzag hε0 hε1 hy0 hy'1 hy_le hdiff hk⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((11 / 10 : ℝ) / ε)
  have hbound : (11 / 10 : ℝ) - 0 ≤ (m : ℝ) * ε := by
    have := (div_lt_iff₀ hε0).mp hm
    linarith
  obtain ⟨k, hk⟩ := hgen m 0 le_rfl (by norm_num) hbound
  rw [Real.arctan_zero, pose_zero] at hk
  exact ⟨k, hk⟩

-- ============================================================
-- Section 4: Lower bound — InSlot invariant & single-move bound
-- ============================================================

noncomputable def P1 (M : Rigid) : Point := M.apply ![0, 0, -5]
noncomputable def P2 (M : Rigid) : Point := M.apply ![0, 0, 5]
noncomputable def P3 (M : Rigid) : Point := M.apply ![2, 0, 5]

noncomputable def rodPt (M : Rigid) (z : ℝ) : Point :=
  P1 M + ((z - P1 M 2) / (P2 M 2 - P1 M 2)) • (P2 M - P1 M)

noncomputable def pinPt (M : Rigid) : Point :=
  P2 M + ((1 - P2 M 0) / (P3 M 0 - P2 M 0)) • (P3 M - P2 M)

def InSlot (ε : ℝ) (M : Rigid) : Prop :=
  P1 M 2 < -1 ∧ 4 < P2 M 2 ∧ P2 M 2 < 7 ∧
  rodPt M 0 1 < ε ∧ rodPt M ε 0 < ε ∧ -ε < rodPt M (2 * ε) 1 ∧ -ε < rodPt M (3 * ε) 0 ∧
  rodPt M 2 1 < ε ∧ rodPt M (2 + ε) 0 < ε ∧ -ε < rodPt M (2 + 2 * ε) 1 ∧ -ε < rodPt M (2 + 3 * ε) 0 ∧
  P2 M 0 < 1 ∧ 11 / 10 < P3 M 0 ∧
  -1 / 10 < pinPt M 1 ∧ pinPt M 1 < 1 ∧
  5 + pinPt M 1 - 10 * ε < pinPt M 2 ∧ pinPt M 2 < 5 + pinPt M 1 + 10 * ε

def InSlotClosed (ε : ℝ) (M : Rigid) : Prop :=
  P1 M 2 ≤ -1 ∧ 4 ≤ P2 M 2 ∧ P2 M 2 ≤ 7 ∧
  rodPt M 0 1 ≤ ε ∧ rodPt M ε 0 ≤ ε ∧ -ε ≤ rodPt M (2 * ε) 1 ∧ -ε ≤ rodPt M (3 * ε) 0 ∧
  rodPt M 2 1 ≤ ε ∧ rodPt M (2 + ε) 0 ≤ ε ∧ -ε ≤ rodPt M (2 + 2 * ε) 1 ∧ -ε ≤ rodPt M (2 + 3 * ε) 0 ∧
  P2 M 0 ≤ 1 ∧ 11 / 10 ≤ P3 M 0 ∧
  -1 / 10 ≤ pinPt M 1 ∧ pinPt M 1 ≤ 1 ∧
  5 + pinPt M 1 - 10 * ε ≤ pinPt M 2 ∧ pinPt M 2 ≤ 5 + pinPt M 1 + 10 * ε

lemma inSlot_imp_closed {ε : ℝ} {M : Rigid} (h : InSlot ε M) : InSlotClosed ε M := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3, le_of_lt h4, le_of_lt h5, le_of_lt h6, le_of_lt h7,
    le_of_lt h8, le_of_lt h9, le_of_lt h10, le_of_lt h11, le_of_lt h12, le_of_lt h13,
    le_of_lt h14, le_of_lt h15, le_of_lt h16, le_of_lt h17⟩

lemma rodPt_mem_image {M : Rigid} {z : ℝ} (h1 : P1 M 2 ≤ z) (h2 : z ≤ P2 M 2)
    (hlt : P1 M 2 < P2 M 2) :
    rodPt M z ∈ M.apply '' aChain.trace := by
  let s : ℝ := (z - P1 M 2) / (P2 M 2 - P1 M 2)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨![0, 0, -5 + 10 * s], mem_aChain_rod ⟨by linarith, by linarith⟩, ?_⟩
  have hlin : ![0, 0, -5 + 10 * s] = ![0, 0, -5] + s • (![0, 0, 5] - ![0, 0, -5]) := by
    ext k; fin_cases k <;> simp; ring
  rw [hlin]
  simp only [rodPt, P1, P2, Rigid.apply, M.L_add, M.L_smul, M.L_sub, s]
  ext k; simp; ring

lemma rodPt_z {M : Rigid} (hlt : P1 M 2 < P2 M 2) (z : ℝ) : rodPt M z 2 = z := by
  simp only [rodPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hne : P2 M 2 - P1 M 2 ≠ 0 := by linarith
  field_simp; ring

lemma pinPt_mem_image {M : Rigid} (h1 : P2 M 0 ≤ 1) (h2 : 1 ≤ P3 M 0) (hlt : P2 M 0 < P3 M 0) :
    pinPt M ∈ M.apply '' aChain.trace := by
  let s : ℝ := (1 - P2 M 0) / (P3 M 0 - P2 M 0)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨![2 * s, 0, 5], mem_aChain_pin ⟨by linarith, by linarith⟩, ?_⟩
  have hlin : ![2 * s, 0, 5] = ![0, 0, 5] + s • (![2, 0, 5] - ![0, 0, 5]) := by
    ext k; fin_cases k <;> simp; ring
  rw [hlin]
  simp only [pinPt, P2, P3, Rigid.apply, M.L_add, M.L_smul, M.L_sub, s]
  ext k; simp; ring

lemma pinPt_x {M : Rigid} (hlt : P2 M 0 < P3 M 0) : pinPt M 0 = 1 := by
  simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hne : P3 M 0 - P2 M 0 ≠ 0 := by linarith
  field_simp; ring

lemma inSlot_id {ε : ℝ} (hε0 : 0 < ε) : InSlot ε Rigid.id := by
  have hP1 : P1 Rigid.id = ![0, 0, -5] := Rigid.id_apply _
  have hP2 : P2 Rigid.id = ![0, 0, 5] := Rigid.id_apply _
  have hP3 : P3 Rigid.id = ![2, 0, 5] := Rigid.id_apply _
  have hrod : ∀ z, rodPt Rigid.id z = ![0, 0, z] := by
    intro z; ext k; fin_cases k <;> simp [rodPt, hP1, hP2]
  have hpin : pinPt Rigid.id = ![1, 0, 5] := by
    ext k; fin_cases k <;> simp [pinPt, hP2, hP3]
  simp only [InSlot, hP1, hP2, hP3, hrod, hpin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by norm_num, by norm_num, by norm_num, hε0, hε0, by linarith, by linarith,
    hε0, hε0, by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith⟩

lemma inSlot_not_planeSeparated {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {M : Rigid}
    (h : InSlot ε M) : ¬ PlaneSeparated (M.apply '' aChain.trace, (bChain ε hε0 hε1).trace) := by
  rintro ⟨w, c, _, ha, hb⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h12, h13, h14, h15, h16, h17⟩
  let y := pinPt M 1
  let z := pinPt M 2
  have hpin_mem : pinPt M ∈ M.apply '' aChain.trace :=
    pinPt_mem_image (le_of_lt h12) (by linarith) (by linarith)
  have hpx : pinPt M 0 = 1 := pinPt_x (by linarith)
  have hA : ![1, y, 5 + y - 10 * ε] ∈ (bChain ε hε0 hε1).trace :=
    mem_bChain_R1 hε0 hε1 ⟨le_of_lt h14, le_of_lt h15⟩
  have hB : ![1, y, 5 + y + 10 * ε] ∈ (bChain ε hε0 hε1).trace :=
    mem_bChain_R2 hε0 hε1 ⟨le_of_lt h14, le_of_lt h15⟩
  have hltA : c < dotProduct w ![1, y, 5 + y - 10 * ε] := hb _ hA
  have hltB : c < dotProduct w ![1, y, 5 + y + 10 * ε] := hb _ hB
  have hltP : dotProduct w (pinPt M) < c := ha _ hpin_mem
  let lam : ℝ := (z - (5 + y - 10 * ε)) / (20 * ε)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcomb : dotProduct w (pinPt M) =
      (1 - lam) * dotProduct w ![1, y, 5 + y - 10 * ε] +
      lam * dotProduct w ![1, y, 5 + y + 10 * ε] := by
    simp only [dot_eq, hpx, y, z, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp; ring
  nlinarith

-- Geometric bounds from InSlotClosed
lemma rod_vec_norm_sq (M : Rigid) :
    dotProduct (P2 M - P1 M) (P2 M - P1 M) = 100 := by
  have h : P2 M - P1 M = M.L ![0, 0, 10] := by
    rw [P2, P1, M.apply_sub]
    congr 1; ext k; fin_cases k <;> simp; norm_num
  rw [h, M.L_dot, dot_eq]; simp [Matrix.cons_val_two]; norm_num

lemma pin_vec_norm_sq (M : Rigid) :
    dotProduct (P3 M - P2 M) (P3 M - P2 M) = 4 := by
  have h : P3 M - P2 M = M.L ![2, 0, 0] := by
    rw [P3, P2, M.apply_sub]
    congr 1; ext k; fin_cases k <;> simp
  rw [h, M.L_dot, dot_eq]; simp [Matrix.cons_val_two]; norm_num

lemma rod_pin_ortho (M : Rigid) :
    dotProduct (P2 M - P1 M) (P3 M - P2 M) = 0 := by
  have h1 : P2 M - P1 M = M.L ![0, 0, 10] := by
    rw [P2, P1, M.apply_sub]; congr 1; ext k; fin_cases k <;> simp; norm_num
  have h2 : P3 M - P2 M = M.L ![2, 0, 0] := by
    rw [P3, P2, M.apply_sub]; congr 1; ext k; fin_cases k <;> simp
  rw [h1, h2, M.L_dot, dot_eq]; simp [Matrix.cons_val_two]

lemma rodPt_linear (M : Rigid) (z₁ z₂ : ℝ) (k : Fin 3) :
    rodPt M z₂ k - rodPt M z₁ k =
      (z₂ - z₁) * ((P2 M k - P1 M k) / (P2 M 2 - P1 M 2)) := by
  simp only [rodPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

structure SlotBounds (ε : ℝ) (M : Rigid) : Prop where
  slopeX : |(P2 M 0 - P1 M 0) / (P2 M 2 - P1 M 2)| ≤ 2 * ε
  slopeY : |(P2 M 1 - P1 M 1) / (P2 M 2 - P1 M 2)| ≤ 2 * ε
  rodX_bound : ∀ z ∈ Set.Icc (0 : ℝ) 3, |rodPt M z 0| ≤ 7 * ε
  rodY_bound : ∀ z ∈ Set.Icc (0 : ℝ) 3, |rodPt M z 1| ≤ 7 * ε
  P2x_bound : |P2 M 0| ≤ 21 * ε
  P2y_bound : |P2 M 1| ≤ 21 * ε
  e_dist_sq : dotProduct ((1 / 10 : ℝ) • (P2 M - P1 M) - eZ)
                         ((1 / 10 : ℝ) • (P2 M - P1 M) - eZ) ≤ 16 * ε ^ 2
  qz_bound : |(1 / 2 : ℝ) * (P3 M 2 - P2 M 2)| ≤ 4 * ε
  qx_ge : 1 / 2 < (1 / 2 : ℝ) * (P3 M 0 - P2 M 0)
  P2z_pin : |P2 M 2 - (5 + pinPt M 1)| ≤ 18 * ε
  P1z_lt : P1 M 2 < -2
  P2z_gt : 47 / 10 < P2 M 2
  P2z_lt : P2 M 2 < 63 / 10
  P3x_gt : 12 / 10 < P3 M 0

set_option maxHeartbeats 800000 in
lemma slotBounds_of_closed {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {M : Rigid}
    (h : InSlotClosed ε M) : SlotBounds ε M := by
  rcases h with ⟨hP1z, hP2z_lo, hP2z_hi, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    hP2x_le, hP3x_ge, hy_lo, hy_hi, hw_lo, hw_hi⟩
  have hdz_pos : 0 < P2 M 2 - P1 M 2 := by linarith
  let ax := (P2 M 0 - P1 M 0) / (P2 M 2 - P1 M 2)
  let ay := (P2 M 1 - P1 M 1) / (P2 M 2 - P1 M 2)
  -- Bound ay from hc1 (z=0), hc3 (z=2ε), hc5 (z=2), hc7 (z=2+2ε)
  have hay_lo : -2 * ε ≤ ay := by
    have hdiff := rodPt_linear M 0 (2 + 2 * ε) 1
    have : -2 * ε ≤ (2 + 2 * ε) * ay := by linarith
    nlinarith
  have hay_hi : ay ≤ 2 * ε := by
    have hdiff := rodPt_linear M (2 * ε) 2 1
    have : (2 - 2 * ε) * ay ≤ 2 * ε := by linarith
    nlinarith
  have hax_lo : -2 * ε ≤ ax := by
    have hdiff := rodPt_linear M ε (2 + 3 * ε) 0
    have : -2 * ε ≤ (2 + 2 * ε) * ax := by linarith
    nlinarith
  have hax_hi : ax ≤ 2 * ε := by
    have hdiff := rodPt_linear M (3 * ε) (2 + ε) 0
    have : (2 - 2 * ε) * ax ≤ 2 * ε := by linarith
    nlinarith
  have hax_abs : |ax| ≤ 2 * ε := abs_le.mpr ⟨by linarith, hax_hi⟩
  have hay_abs : |ay| ≤ 2 * ε := abs_le.mpr ⟨by linarith, hay_hi⟩
  have hrodX : ∀ z ∈ Set.Icc (0 : ℝ) 3, |rodPt M z 0| ≤ 7 * ε := by
    intro z hz
    have hhi := rodPt_linear M ε z 0
    have hlo := rodPt_linear M (3 * ε) z 0
    rw [abs_le]
    constructor
    · -- rodPt M z 0 ≥ rodPt M (3ε) 0 + (z - 3ε) * ax ≥ -ε - 3 * (2ε) = -7ε
      have h1 : -(3 * (2 * ε)) ≤ (z - 3 * ε) * ax := by
        nlinarith [hz.1, hz.2, hax_lo, hax_hi]
      linarith
    · have h1 : (z - ε) * ax ≤ 3 * (2 * ε) := by
        nlinarith [hz.1, hz.2, hax_lo, hax_hi]
      linarith
  have hrodY : ∀ z ∈ Set.Icc (0 : ℝ) 3, |rodPt M z 1| ≤ 7 * ε := by
    intro z hz
    have hhi := rodPt_linear M 0 z 1
    have hlo := rodPt_linear M (2 * ε) z 1
    rw [abs_le]
    constructor
    · have h1 : -(3 * (2 * ε)) ≤ (z - 2 * ε) * ay := by
        nlinarith [hz.1, hz.2, hay_lo, hay_hi]
      linarith
    · have h1 : z * ay ≤ 3 * (2 * ε) := by
        nlinarith [hz.1, hz.2, hay_lo, hay_hi]
      linarith
  have hrodP2x : rodPt M (P2 M 2) 0 = P2 M 0 := by
    simp only [rodPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_self (ne_of_gt hdz_pos)]; ring
  have hrodP2y : rodPt M (P2 M 2) 1 = P2 M 1 := by
    simp only [rodPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_self (ne_of_gt hdz_pos)]; ring
  have hP2x : |P2 M 0| ≤ 21 * ε := by
    have h0 := hrodX 0 ⟨le_rfl, by norm_num⟩
    have hdiff := rodPt_linear M 0 (P2 M 2) 0
    rw [hrodP2x] at hdiff
    rw [abs_le] at h0 ⊢
    constructor <;> nlinarith only [h0.1, h0.2, hdiff, hax_lo, hax_hi, hP2z_lo, hP2z_hi]
  have hP2y : |P2 M 1| ≤ 21 * ε := by
    have h0 := hrodY 0 ⟨le_rfl, by norm_num⟩
    have hdiff := rodPt_linear M 0 (P2 M 2) 1
    rw [hrodP2y] at hdiff
    rw [abs_le] at h0 ⊢
    constructor <;> nlinarith only [h0.1, h0.2, hdiff, hay_lo, hay_hi, hP2z_lo, hP2z_hi]
  -- Rod unit vector e = (1/10) (P2 - P1)
  have hnorm_rod := rod_vec_norm_sq M
  rw [dot_eq] at hnorm_rod
  simp only [Pi.sub_apply] at hnorm_rod
  have hdx_eq : P2 M 0 - P1 M 0 = ax * (P2 M 2 - P1 M 2) := by
    dsimp [ax]; field_simp [ne_of_gt hdz_pos]
  have hdy_eq : P2 M 1 - P1 M 1 = ay * (P2 M 2 - P1 M 2) := by
    dsimp [ay]; field_simp [ne_of_gt hdz_pos]
  have hdz_le_10 : P2 M 2 - P1 M 2 ≤ 10 := by nlinarith only [hnorm_rod, hdz_pos]
  have hdz_ge : 10 * (1 - 4 * ε ^ 2) ≤ P2 M 2 - P1 M 2 := by
    have hsq : (P2 M 2 - P1 M 2) ^ 2 * (1 + ax ^ 2 + ay ^ 2) = 100 := by
      rw [hdx_eq, hdy_eq] at hnorm_rod; linarith
    have hax2 : ax ^ 2 ≤ 4 * ε ^ 2 := by nlinarith only [hax_lo, hax_hi]
    have hay2 : ay ^ 2 ≤ 4 * ε ^ 2 := by nlinarith only [hay_lo, hay_hi]
    have h1 : 100 ≤ (P2 M 2 - P1 M 2) ^ 2 * (1 + 8 * ε ^ 2) := by
      nlinarith only [hsq, hax2, hay2, sq_nonneg (P2 M 2 - P1 M 2)]
    have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith only [hε0, hε1]
    have h2 : (10 * (1 - 4 * ε ^ 2)) ^ 2 * (1 + 8 * ε ^ 2) ≤ 100 := by
      have h3 : (10 * (1 - 4 * ε ^ 2)) ^ 2 * (1 + 8 * ε ^ 2) =
          100 - 4800 * ε ^ 4 + 12800 * ε ^ 6 := by ring
      rw [h3]
      have h4 : ε ^ 6 ≤ ε ^ 4 := by
        have : ε ^ 6 = ε ^ 4 * ε ^ 2 := by ring
        rw [this]; nlinarith only [hε2, sq_nonneg (ε ^ 2)]
      nlinarith only [hε2, sq_nonneg (ε ^ 2), show ε ^ 6 = ε ^ 4 * ε ^ 2 by ring]
    have hsq_le : (10 * (1 - 4 * ε ^ 2)) ^ 2 ≤ (P2 M 2 - P1 M 2) ^ 2 := by
      nlinarith only [h1, h2, sq_nonneg ε]
    nlinarith only [hsq_le, hdz_pos, hε2]
  have he_dist : dotProduct ((1 / 10 : ℝ) • (P2 M - P1 M) - eZ)
      ((1 / 10 : ℝ) • (P2 M - P1 M) - eZ) ≤ 16 * ε ^ 2 := by
    simp only [dot_eq, eZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hex : (1 / 10 * (P2 M 0 - P1 M 0)) ^ 2 ≤ 4 * ε ^ 2 := by
      have h1 : |1 / 10 * (P2 M 0 - P1 M 0)| ≤ 2 * ε := by
        rw [hdx_eq, abs_le]; constructor <;> nlinarith only [hax_lo, hax_hi, hdz_pos, hdz_le_10]
      have h2 := abs_le.mp h1; nlinarith only [h2.1, h2.2]
    have hey : (1 / 10 * (P2 M 1 - P1 M 1)) ^ 2 ≤ 4 * ε ^ 2 := by
      have h1 : |1 / 10 * (P2 M 1 - P1 M 1)| ≤ 2 * ε := by
        rw [hdy_eq, abs_le]; constructor <;> nlinarith only [hay_lo, hay_hi, hdz_pos, hdz_le_10]
      have h2 := abs_le.mp h1; nlinarith only [h2.1, h2.2]
    have hez : (1 / 10 * (P2 M 2 - P1 M 2) - 1) ^ 2 ≤ (4 * ε ^ 2) ^ 2 := by
      nlinarith only [hdz_ge, hdz_le_10]
    have hez2 : (4 * ε ^ 2) ^ 2 ≤ 8 * ε ^ 2 := by
      have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith only [hε0, hε1]
      nlinarith only [hε2, sq_nonneg ε]
    simp only [sub_zero]
    nlinarith only [hex, hey, hez, hez2]
  -- Pin unit vector q = (1/2) (P3 - P2)
  have hnorm_pin := pin_vec_norm_sq M
  rw [dot_eq] at hnorm_pin; simp only [Pi.sub_apply] at hnorm_pin
  have hortho := rod_pin_ortho M
  rw [dot_eq] at hortho; simp only [Pi.sub_apply] at hortho
  have hqz : |(1 / 2 : ℝ) * (P3 M 2 - P2 M 2)| ≤ 4 * ε := by
    have hqx2 : (P3 M 0 - P2 M 0) ^ 2 ≤ 4 := by nlinarith only [hnorm_pin]
    have hqy2 : (P3 M 1 - P2 M 1) ^ 2 ≤ 4 := by nlinarith only [hnorm_pin]
    have hqx_abs : |P3 M 0 - P2 M 0| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hqx2]
    have hqy_abs : |P3 M 1 - P2 M 1| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hqy2]
    rw [hdx_eq, hdy_eq] at hortho
    have h1 : (P3 M 2 - P2 M 2) = -(ax * (P3 M 0 - P2 M 0) + ay * (P3 M 1 - P2 M 1)) := by
      have : (P2 M 2 - P1 M 2) * (ax * (P3 M 0 - P2 M 0) + ay * (P3 M 1 - P2 M 1) +
          (P3 M 2 - P2 M 2)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    rw [h1, abs_le]
    have hqx' := abs_le.mp hqx_abs
    have hqy' := abs_le.mp hqy_abs
    constructor <;> nlinarith only [hax_lo, hax_hi, hay_lo, hay_hi, hqx'.1, hqx'.2, hqy'.1, hqy'.2]
  have hqx_ge : 1 / 2 < (1 / 2 : ℝ) * (P3 M 0 - P2 M 0) := by
    have := (abs_le.mp hP2x).2
    linarith
  -- Bound P2 M 2 - (5 + pinPt M 1)
  have hs_pin_0 : 0 ≤ (1 - P2 M 0) / (P3 M 0 - P2 M 0) :=
    div_nonneg (by linarith [(abs_le.mp hP2x).2]) (by linarith)
  have hs_pin_1 : (1 - P2 M 0) / (P3 M 0 - P2 M 0) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hP2z_pin : |P2 M 2 - (5 + pinPt M 1)| ≤ 18 * ε := by
    have hpinz : pinPt M 2 - P2 M 2 =
        ((1 - P2 M 0) / (P3 M 0 - P2 M 0)) * (P3 M 2 - P2 M 2) := by
      simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hdiff : |pinPt M 2 - P2 M 2| ≤ 8 * ε := by
      rw [hpinz, abs_mul, abs_of_nonneg hs_pin_0]
      have hqz2 : |P3 M 2 - P2 M 2| ≤ 8 * ε := by
        rw [abs_le] at hqz ⊢; constructor <;> linarith
      nlinarith only [hs_pin_0, hs_pin_1, hqz2, abs_nonneg (P3 M 2 - P2 M 2)]
    rw [abs_le] at hdiff ⊢
    constructor <;> linarith
  have hP2z_gt : 47 / 10 < P2 M 2 := by linarith [(abs_le.mp hP2z_pin).1]
  have hP2z_lt : P2 M 2 < 63 / 10 := by linarith [(abs_le.mp hP2z_pin).2]
  have hP1z_lt : P1 M 2 < -2 := by nlinarith only [hdz_ge, hP2z_lt, hε0, hε1]
  -- Bound P3 M 0 > 1.2
  have hP3x_gt : 12 / 10 < P3 M 0 := by
    -- Horizontal distance from P2 to pinPt is ≤ sqrt(1.03^2 + 1.03^2) < 1.5,
    -- while horizontal length of pin is ≥ sqrt(4 - 64 ε^2) > 1.9
    let dx := P3 M 0 - P2 M 0
    let dy := P3 M 1 - P2 M 1
    let dz := P3 M 2 - P2 M 2
    have hdz2 : dz ^ 2 ≤ 64 * ε ^ 2 := by
      have hq := abs_le.mp hqz; nlinarith only [hq.1, hq.2]
    have hxy2 : dx ^ 2 + dy ^ 2 ≥ 39 / 10 := by
      nlinarith only [hnorm_pin, hdz2, hε0, hε1]
    have hpin_y : pinPt M 1 - P2 M 1 = ((1 - P2 M 0) / dx) * dy := by
      simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dx, dy]; ring
    have h1x : 1 - P2 M 0 ≥ 9 / 10 := by linarith [(abs_le.mp hP2x).2]
    have h1x_le : 1 - P2 M 0 ≤ 11 / 10 := by linarith [(abs_le.mp hP2x).1]
    have hpy_abs : |pinPt M 1 - P2 M 1| ≤ 11 / 10 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hP2y).1, (abs_le.mp hP2y).2]
    -- Since dy = dx * (pinPt M 1 - P2 M 1) / (1 - P2 M 0), |dy| ≤ (11/9) * dx
    have hdy_le : |dy| ≤ (11 / 9) * dx := by
      have hdx_pos : 0 < dx := by linarith
      have hdy_eq : dy = dx * (pinPt M 1 - P2 M 1) / (1 - P2 M 0) := by
        field_simp [ne_of_gt hdx_pos, show 1 - P2 M 0 ≠ 0 by linarith] at hpin_y ⊢
        linarith
      rw [hdy_eq, abs_div, abs_mul, abs_of_pos hdx_pos, abs_of_pos (show 0 < 1 - P2 M 0 by linarith)]
      rw [div_le_iff₀ (show 0 < 1 - P2 M 0 by linarith)]
      nlinarith only [hpy_abs, h1x, hdx_pos, abs_nonneg (pinPt M 1 - P2 M 1)]
    have hdy2 : dy ^ 2 ≤ (11 / 9) ^ 2 * dx ^ 2 := by
      nlinarith only [hdy_le, sq_abs dy, abs_nonneg dy]
    -- dx^2 * (1 + 121/81) ≥ 3.9 => dx^2 ≥ 3.9 * 81 / 202 > 1.56 => dx > 1.24
    have hdx_pos : 0 < dx := by linarith
    have hdx_gt : 124 / 100 < dx := by nlinarith only [hxy2, hdy2, hdx_pos]
    linarith [(abs_le.mp hP2x).1]
  exact ⟨hax_abs, hay_abs, hrodX, hrodY, hP2x, hP2y, he_dist, hqz, hqx_ge, hP2z_pin,
    hP1z_lt, hP2z_gt, hP2z_lt, hP3x_gt⟩

-- If InSlotClosed holds and M(aChain) is disjoint from bChain, then either InSlot holds or pinPt M 1 = 1
lemma inSlotClosed_disjoint_implies {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {M : Rigid}
    (hc : InSlotClosed ε M)
    (hdisj : Disjoint (M.apply '' aChain.trace) (bChain ε hε0 hε1).trace) :
    InSlot ε M ∨ pinPt M 1 = 1 := by
  have hb := slotBounds_of_closed hε0 hε1 hc
  rcases hc with ⟨_, _, _, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    _, _, hy_lo, hy_hi, hw_lo, hw_hi⟩
  by_cases hy1 : pinPt M 1 = 1
  · exact Or.inr hy1
  · left
    have hlt_z : P1 M 2 < P2 M 2 := by linarith [hb.P1z_lt, hb.P2z_gt]
    have hlt_x : P2 M 0 < P3 M 0 := by linarith [(abs_le.mp hb.P2x_bound).2, hb.P3x_gt]
    have hdisj_pt : ∀ p, p ∈ M.apply '' aChain.trace → p ∈ (bChain ε hε0 hε1).trace → False :=
      fun p hp1 hp2 => Set.disjoint_left.mp hdisj hp1 hp2
    have hrod_in : ∀ z ∈ Set.Icc (0 : ℝ) 3, rodPt M z ∈ M.apply '' aChain.trace := fun z hz =>
      rodPt_mem_image (by linarith [hb.P1z_lt, hz.1]) (by linarith [hb.P2z_gt, hz.2]) hlt_z
    have hpin_in : pinPt M ∈ M.apply '' aChain.trace :=
      pinPt_mem_image (by linarith [(abs_le.mp hb.P2x_bound).2]) (by linarith [hb.P3x_gt]) hlt_x
    have hpx : pinPt M 0 = 1 := pinPt_x hlt_x
    refine ⟨by linarith [hb.P1z_lt], by linarith [hb.P2z_gt], by linarith [hb.P2z_lt],
      lt_of_le_of_ne hc1 (fun heq => hdisj_pt (rodPt M 0) (hrod_in 0 ⟨le_rfl, by norm_num⟩) ?_),
      lt_of_le_of_ne hc2 (fun heq => hdisj_pt (rodPt M ε) (hrod_in ε ⟨le_of_lt hε0, by linarith⟩) ?_),
      lt_of_le_of_ne hc3 (fun heq => hdisj_pt (rodPt M (2*ε)) (hrod_in (2*ε) ⟨by linarith, by linarith⟩) ?_),
      lt_of_le_of_ne hc4 (fun heq => hdisj_pt (rodPt M (3*ε)) (hrod_in (3*ε) ⟨by linarith, by linarith⟩) ?_),
      lt_of_le_of_ne hc5 (fun heq => hdisj_pt (rodPt M 2) (hrod_in 2 ⟨by norm_num, by norm_num⟩) ?_),
      lt_of_le_of_ne hc6 (fun heq => hdisj_pt (rodPt M (2+ε)) (hrod_in (2+ε) ⟨by linarith, by linarith⟩) ?_),
      lt_of_le_of_ne hc7 (fun heq => hdisj_pt (rodPt M (2+2*ε)) (hrod_in (2+2*ε) ⟨by linarith, by linarith⟩) ?_),
      lt_of_le_of_ne hc8 (fun heq => hdisj_pt (rodPt M (2+3*ε)) (hrod_in (2+3*ε) ⟨by linarith, by linarith⟩) ?_),
      by linarith [(abs_le.mp hb.P2x_bound).2],
      by linarith [hb.P3x_gt],
      lt_of_le_of_ne hy_lo (fun heq => hdisj_pt (pinPt M) hpin_in ?_),
      lt_of_le_of_ne hy_hi hy1,
      lt_of_le_of_ne hw_lo (fun heq => hdisj_pt (pinPt M) hpin_in ?_),
      lt_of_le_of_ne hw_hi (fun heq => hdisj_pt (pinPt M) hpin_in ?_)⟩
    · have hpt : rodPt M 0 = ![rodPt M 0 0, ε, 0] := by
        ext k; fin_cases k <;> simp [heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L1 hε0 hε1 (by
        have := abs_le.mp (hb.rodX_bound 0 ⟨le_rfl, by norm_num⟩); constructor <;> linarith)
    · have hpt : rodPt M ε = ![ε, rodPt M ε 1, ε] := by
        ext k; fin_cases k <;> simp [heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L2 hε0 hε1 (by
        have := abs_le.mp (hb.rodY_bound ε ⟨le_of_lt hε0, by linarith⟩); constructor <;> linarith)
    · have hpt : rodPt M (2*ε) = ![rodPt M (2*ε) 0, -ε, 2*ε] := by
        ext k; fin_cases k <;> simp [← heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L3 hε0 hε1 (by
        have := abs_le.mp (hb.rodX_bound (2*ε) ⟨by linarith, by linarith⟩); constructor <;> linarith)
    · have hpt : rodPt M (3*ε) = ![-ε, rodPt M (3*ε) 1, 3*ε] := by
        ext k; fin_cases k <;> simp [← heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L4 hε0 hε1 (by
        have := abs_le.mp (hb.rodY_bound (3*ε) ⟨by linarith, by linarith⟩); constructor <;> linarith)
    · have hpt : rodPt M 2 = ![rodPt M 2 0, ε, 2] := by
        ext k; fin_cases k <;> simp [heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L1' hε0 hε1 (by
        have := abs_le.mp (hb.rodX_bound 2 ⟨by norm_num, by norm_num⟩); constructor <;> linarith)
    · have hpt : rodPt M (2+ε) = ![ε, rodPt M (2+ε) 1, 2+ε] := by
        ext k; fin_cases k <;> simp [heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L2' hε0 hε1 (by
        have := abs_le.mp (hb.rodY_bound (2+ε) ⟨by linarith, by linarith⟩); constructor <;> linarith)
    · have hpt : rodPt M (2+2*ε) = ![rodPt M (2+2*ε) 0, -ε, 2+2*ε] := by
        ext k; fin_cases k <;> simp [← heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L3' hε0 hε1 (by
        have := abs_le.mp (hb.rodX_bound (2+2*ε) ⟨by linarith, by linarith⟩); constructor <;> linarith)
    · have hpt : rodPt M (2+3*ε) = ![-ε, rodPt M (2+3*ε) 1, 2+3*ε] := by
        ext k; fin_cases k <;> simp [← heq, rodPt_z hlt_z]
      rw [hpt]; exact mem_bChain_L4' hε0 hε1 (by
        have := abs_le.mp (hb.rodY_bound (2+3*ε) ⟨by linarith, by linarith⟩); constructor <;> linarith)
    · have hpt : pinPt M = ![1, -1/10, pinPt M 2] := by
        ext k; fin_cases k <;> simp [hpx, ← heq]
      rw [hpt]; exact mem_bChain_R0 hε0 hε1 ⟨by linarith, by linarith⟩
    · have hpt : pinPt M = ![1, pinPt M 1, 5 + pinPt M 1 - 10 * ε] := by
        ext k; fin_cases k <;> simp [hpx, ← heq]
      rw [hpt]; exact mem_bChain_R1 hε0 hε1 ⟨hy_lo, hy_hi⟩
    · have hpt : pinPt M = ![1, pinPt M 1, 5 + pinPt M 1 + 10 * ε] := by
        ext k; fin_cases k <;> simp [hpx, heq]
      rw [hpt]; exact mem_bChain_R2 hε0 hε1 ⟨hy_lo, hy_hi⟩

-- Continuity of f t (M.apply x) for AllowedMotion true f
lemma continuous_allowedMotion {f : ℝ → Point → Point} (hf : AllowedMotion true f) (x : Point) (k : Fin 3) :
    Continuous (fun t => f t x k) := by
  rcases hf with ⟨v, hv⟩ | ⟨_, o, u, θ, _, hrot⟩
  · simp_rw [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp_rw [hrot, rotate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

-- Define a time-parameterized Rigid family for an AllowedMotion
noncomputable def moveRigid (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    (t : ℝ) : Rigid :=
  (Classical.choose (allowedMotion_rigid hf t)).comp M

lemma moveRigid_apply (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    (t : ℝ) (x : Point) :
    (moveRigid M hf t).apply x = f t (M.apply x) := by
  simp only [moveRigid, Rigid.comp_apply]
  exact Classical.choose_spec (allowedMotion_rigid hf t) (M.apply x)

lemma moveRigid_zero_P (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) (x : Point) :
    (moveRigid M hf 0).apply x = M.apply x := by
  rw [moveRigid_apply]
  rcases hf with ⟨v, hv⟩ | ⟨_, o, u, θ, _, hrot⟩
  · rw [hv]; simp
  · rw [hrot, zero_mul, rotate_eq_add_rotVec, rotVec_zero]; ext k; simp

lemma continuous_P1 (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) (k : Fin 3) :
    Continuous (fun t => P1 (moveRigid M hf t) k) := by
  simp_rw [P1, moveRigid_apply]; exact continuous_allowedMotion hf _ k

lemma continuous_P2 (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) (k : Fin 3) :
    Continuous (fun t => P2 (moveRigid M hf t) k) := by
  simp_rw [P2, moveRigid_apply]; exact continuous_allowedMotion hf _ k

lemma continuous_P3 (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) (k : Fin 3) :
    Continuous (fun t => P3 (moveRigid M hf t) k) := by
  simp_rw [P3, moveRigid_apply]; exact continuous_allowedMotion hf _ k

lemma continuousAt_rodPt (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    {t : ℝ} (hdz : P2 (moveRigid M hf t) 2 - P1 (moveRigid M hf t) 2 ≠ 0) (z : ℝ) (k : Fin 3) :
    ContinuousAt (fun s => rodPt (moveRigid M hf s) z k) t := by
  simp only [rodPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h1 := (continuous_P1 M hf k).continuousAt (x := t)
  have h2 := (continuous_P2 M hf k).continuousAt (x := t)
  have h1z := (continuous_P1 M hf 2).continuousAt (x := t)
  have h2z := (continuous_P2 M hf 2).continuousAt (x := t)
  exact h1.add (((continuousAt_const.sub h1z).div (h2z.sub h1z) hdz).mul (h2.sub h1))

lemma continuousAt_pinPt (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    {t : ℝ} (hdx : P3 (moveRigid M hf t) 0 - P2 (moveRigid M hf t) 0 ≠ 0) (k : Fin 3) :
    ContinuousAt (fun s => pinPt (moveRigid M hf s) k) t := by
  simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h2 := (continuous_P2 M hf k).continuousAt (x := t)
  have h3 := (continuous_P3 M hf k).continuousAt (x := t)
  have h2x := (continuous_P2 M hf 0).continuousAt (x := t)
  have h3x := (continuous_P3 M hf 0).continuousAt (x := t)
  exact h2.add (((continuousAt_const.sub h2x).div (h3x.sub h2x) hdx).mul (h3.sub h2))

lemma isOpen_inSlot {ε : ℝ} (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f) :
    IsOpen {t : ℝ | InSlot ε (moveRigid M hf t)} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hdz : P2 (moveRigid M hf t) 2 - P1 (moveRigid M hf t) 2 ≠ 0 := by linarith
  have hdx : P3 (moveRigid M hf t) 0 - P2 (moveRigid M hf t) 0 ≠ 0 := by linarith
  have cP1z := (continuous_P1 M hf 2).continuousAt (x := t)
  have cP2z := (continuous_P2 M hf 2).continuousAt (x := t)
  have cP2x := (continuous_P2 M hf 0).continuousAt (x := t)
  have cP3x := (continuous_P3 M hf 0).continuousAt (x := t)
  have cpy := continuousAt_pinPt M hf hdx 1
  have cpz := continuousAt_pinPt M hf hdx 2
  have e1 := cP1z.eventually (gt_mem_nhds h1)
  have e2 := cP2z.eventually (lt_mem_nhds h2)
  have e3 := cP2z.eventually (gt_mem_nhds h3)
  have e4 := (continuousAt_rodPt M hf hdz 0 1).eventually (gt_mem_nhds h4)
  have e5 := (continuousAt_rodPt M hf hdz ε 0).eventually (gt_mem_nhds h5)
  have e6 := (continuousAt_rodPt M hf hdz (2*ε) 1).eventually (lt_mem_nhds h6)
  have e7 := (continuousAt_rodPt M hf hdz (3*ε) 0).eventually (lt_mem_nhds h7)
  have e8 := (continuousAt_rodPt M hf hdz 2 1).eventually (gt_mem_nhds h8)
  have e9 := (continuousAt_rodPt M hf hdz (2+ε) 0).eventually (gt_mem_nhds h9)
  have e10 := (continuousAt_rodPt M hf hdz (2+2*ε) 1).eventually (lt_mem_nhds h10)
  have e11 := (continuousAt_rodPt M hf hdz (2+3*ε) 0).eventually (lt_mem_nhds h11)
  have e12 := cP2x.eventually (gt_mem_nhds h12)
  have e13 := cP3x.eventually (lt_mem_nhds h13)
  have e14 := cpy.eventually (lt_mem_nhds h14)
  have e15 := cpy.eventually (gt_mem_nhds h15)
  have e16 := (cpz.sub cpy).eventually (lt_mem_nhds (show 5 - 10 * ε < pinPt (moveRigid M hf t) 2 - pinPt (moveRigid M hf t) 1 by linarith))
  have e17 := (cpz.sub cpy).eventually (gt_mem_nhds (show pinPt (moveRigid M hf t) 2 - pinPt (moveRigid M hf t) 1 < 5 + 10 * ε by linarith))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
    with s s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
  simp only [Pi.sub_apply] at s16 s17
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    by linarith, by linarith⟩

lemma inSlotClosed_of_Ico {ε : ℝ} (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    {T : ℝ} (hT : 0 < T) (hIco : ∀ t ∈ Set.Ico 0 T, InSlot ε (moveRigid M hf t)) :
    InSlotClosed ε (moveRigid M hf T) := by
  have hmem : ∀ {g : ℝ → ℝ} {c : ℝ}, ContinuousAt g T →
      (∀ t ∈ Set.Ico 0 T, g t < c) → g T ≤ c := by
    intro g c hg hlt
    exact le_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht
        exact le_of_lt (hlt t ⟨le_of_lt ht.1, ht.2⟩))
  have hmem' : ∀ {g : ℝ → ℝ} {c : ℝ}, ContinuousAt g T →
      (∀ t ∈ Set.Ico 0 T, c < g t) → c ≤ g T := by
    intro g c hg hlt
    exact ge_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht
        exact le_of_lt (hlt t ⟨le_of_lt ht.1, ht.2⟩))
  have h1 : P1 (moveRigid M hf T) 2 ≤ -1 :=
    hmem (continuous_P1 M hf 2).continuousAt (fun t ht => (hIco t ht).1)
  have h2 : 4 ≤ P2 (moveRigid M hf T) 2 :=
    hmem' (continuous_P2 M hf 2).continuousAt (fun t ht => (hIco t ht).2.1)
  have h3 : P2 (moveRigid M hf T) 2 ≤ 7 :=
    hmem (continuous_P2 M hf 2).continuousAt (fun t ht => (hIco t ht).2.2.1)
  have h12 : P2 (moveRigid M hf T) 0 ≤ 1 :=
    hmem (continuous_P2 M hf 0).continuousAt (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.2.2.1)
  have h13 : 11 / 10 ≤ P3 (moveRigid M hf T) 0 :=
    hmem' (continuous_P3 M hf 0).continuousAt (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hdz : P2 (moveRigid M hf T) 2 - P1 (moveRigid M hf T) 2 ≠ 0 := by linarith
  have hdx : P3 (moveRigid M hf T) 0 - P2 (moveRigid M hf T) 0 ≠ 0 := by linarith
  have cpy := continuousAt_pinPt M hf hdx 1
  have cpz := continuousAt_pinPt M hf hdx 2
  refine ⟨h1, h2, h3,
    hmem (continuousAt_rodPt M hf hdz 0 1) (fun t ht => (hIco t ht).2.2.2.1),
    hmem (continuousAt_rodPt M hf hdz ε 0) (fun t ht => (hIco t ht).2.2.2.2.1),
    hmem' (continuousAt_rodPt M hf hdz (2*ε) 1) (fun t ht => (hIco t ht).2.2.2.2.2.1),
    hmem' (continuousAt_rodPt M hf hdz (3*ε) 0) (fun t ht => (hIco t ht).2.2.2.2.2.2.1),
    hmem (continuousAt_rodPt M hf hdz 2 1) (fun t ht => (hIco t ht).2.2.2.2.2.2.2.1),
    hmem (continuousAt_rodPt M hf hdz (2+ε) 0) (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.1),
    hmem' (continuousAt_rodPt M hf hdz (2+2*ε) 1) (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.1),
    hmem' (continuousAt_rodPt M hf hdz (2+3*ε) 0) (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.2.1),
    h12, h13,
    hmem' cpy (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    hmem cpy (fun t ht => (hIco t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    ?_, ?_⟩
  · have csub : ContinuousAt (fun s => pinPt (moveRigid M hf s) 2 - pinPt (moveRigid M hf s) 1) T :=
      cpz.sub cpy
    have := hmem' (c := 5 - 10 * ε) csub (fun t ht => by linarith [(hIco t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    linarith
  · have csub : ContinuousAt (fun s => pinPt (moveRigid M hf s) 2 - pinPt (moveRigid M hf s) 1) T :=
      cpz.sub cpy
    have := hmem (c := 5 + 10 * ε) csub (fun t ht => by linarith [(hIco t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    linarith

-- Single-move progress bound
set_option maxHeartbeats 800000 in
lemma single_move_progress {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (M : Rigid) {f : ℝ → Point → Point} (hf : AllowedMotion true f)
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hIco : ∀ t ∈ Set.Ico 0 T, InSlot ε (moveRigid M hf t))
    (hEnd : InSlotClosed ε (moveRigid M hf T)) :
    |pinPt (moveRigid M hf T) 1 - pinPt M 1| ≤ 400 * ε := by
  have hM0_eq : ∀ x, (moveRigid M hf 0).apply x = M.apply x := moveRigid_zero_P M hf
  have hP1_0 : P1 (moveRigid M hf 0) = P1 M := hM0_eq _
  have hP2_0 : P2 (moveRigid M hf 0) = P2 M := hM0_eq _
  have hP3_0 : P3 (moveRigid M hf 0) = P3 M := hM0_eq _
  have hpin_0 : pinPt (moveRigid M hf 0) = pinPt M := by simp [pinPt, hP2_0, hP3_0]
  rw [← hpin_0]
  let M0 := moveRigid M hf 0
  let MT := moveRigid M hf T
  have hb0 : SlotBounds ε M0 := slotBounds_of_closed hε0 hε1 (inSlot_imp_closed (hIco 0 ⟨le_rfl, hT0⟩))
  have hbT : SlotBounds ε MT := slotBounds_of_closed hε0 hε1 hEnd
  -- Helper: bound |pinPt MT 1 - pinPt M0 1| from |qT - q0| ≤ δ
  have hbound_from_q : ∀ δ : ℝ, 0 ≤ δ →
      |((1 / 2 : ℝ) * (P3 MT 0 - P2 MT 0)) - ((1 / 2 : ℝ) * (P3 M0 0 - P2 M0 0))| ≤ δ →
      |((1 / 2 : ℝ) * (P3 MT 1 - P2 MT 1)) - ((1 / 2 : ℝ) * (P3 M0 1 - P2 M0 1))| ≤ δ →
      |pinPt MT 1 - pinPt M0 1| ≤ 210 * ε + 8 * δ := by
    intro δ hδ hqx_d hqy_d
    let q0x := (1 / 2 : ℝ) * (P3 M0 0 - P2 M0 0)
    let qTx := (1 / 2 : ℝ) * (P3 MT 0 - P2 MT 0)
    let q0y := (1 / 2 : ℝ) * (P3 M0 1 - P2 M0 1)
    let qTy := (1 / 2 : ℝ) * (P3 MT 1 - P2 MT 1)
    let s0 := (1 - P2 M0 0) / q0x
    let sT := (1 - P2 MT 0) / qTx
    have hq0x : 1 / 2 < q0x := hb0.qx_ge
    have hqTx : 1 / 2 < qTx := hbT.qx_ge
    have hq0y_abs : |q0y| ≤ 1 := by
      have hn := pin_vec_norm_sq M0; rw [dot_eq] at hn; simp only [Pi.sub_apply] at hn
      dsimp [q0y]; rw [abs_le]; constructor <;> nlinarith only [hn]
    have hqTy_abs : |qTy| ≤ 1 := by
      have hn := pin_vec_norm_sq MT; rw [dot_eq] at hn; simp only [Pi.sub_apply] at hn
      dsimp [qTy]; rw [abs_le]; constructor <;> nlinarith only [hn]
    have hpin0y : pinPt M0 1 = P2 M0 1 + s0 * q0y := by
      have hne : P3 M0 0 - P2 M0 0 ≠ 0 := by dsimp [q0x] at hq0x; linarith
      simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s0, q0x, q0y]
      field_simp [hne]
    have hpinTy : pinPt MT 1 = P2 MT 1 + sT * qTy := by
      have hne : P3 MT 0 - P2 MT 0 ≠ 0 := by dsimp [qTx] at hqTx; linarith
      simp only [pinPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sT, qTx, qTy]
      field_simp [hne]
    have hsT_le : |sT| ≤ 3 := by
      have h1 : |1 - P2 MT 0| ≤ 11 / 10 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hbT.P2x_bound).1, (abs_le.mp hbT.P2x_bound).2]
      dsimp [sT]
      rw [abs_div, abs_of_pos (show 0 < qTx by linarith), div_le_iff₀ (show 0 < qTx by linarith)]
      linarith
    have hs_diff : |sT - s0| ≤ 168 * ε + 5 * δ := by
      have hqTx_pos : 0 < qTx := by linarith
      have hq0x_pos : 0 < q0x := by linarith
      have heq : sT - s0 = ((P2 M0 0 - P2 MT 0) * q0x + (1 - P2 M0 0) * (q0x - qTx)) / (qTx * q0x) := by
        dsimp [sT, s0]; field_simp [ne_of_gt hqTx_pos, ne_of_gt hq0x_pos]; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hqTx_pos hq0x_pos)]
      have hq0x_le : q0x ≤ 1 := by
        have hn := pin_vec_norm_sq M0; rw [dot_eq] at hn; simp only [Pi.sub_apply] at hn
        dsimp [q0x]; nlinarith only [hn]
      have hnum : |(P2 M0 0 - P2 MT 0) * q0x + (1 - P2 M0 0) * (q0x - qTx)| ≤ 42 * ε + 11 / 10 * δ := by
        have h1 : |(P2 M0 0 - P2 MT 0) * q0x| ≤ 42 * ε := by
          rw [abs_mul, abs_of_pos hq0x_pos]
          have hdx : |P2 M0 0 - P2 MT 0| ≤ 42 * ε := by
            rw [abs_le]; constructor <;>
              linarith [(abs_le.mp hb0.P2x_bound).1, (abs_le.mp hb0.P2x_bound).2,
                        (abs_le.mp hbT.P2x_bound).1, (abs_le.mp hbT.P2x_bound).2]
          nlinarith only [hdx, hq0x_pos, hq0x_le, abs_nonneg (P2 M0 0 - P2 MT 0)]
        have h2 : |(1 - P2 M0 0) * (q0x - qTx)| ≤ 11 / 10 * δ := by
          rw [abs_mul]
          have ha : |1 - P2 M0 0| ≤ 11 / 10 := by
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hb0.P2x_bound).1, (abs_le.mp hb0.P2x_bound).2]
          have hb : |q0x - qTx| ≤ δ := by rwa [abs_sub_comm]
          nlinarith only [ha, hb, abs_nonneg (1 - P2 M0 0), abs_nonneg (q0x - qTx)]
        linarith [abs_add_le ((P2 M0 0 - P2 MT 0) * q0x) ((1 - P2 M0 0) * (q0x - qTx))]
      rw [div_le_iff₀ (mul_pos hqTx_pos hq0x_pos)]
      have hden : 1 / 4 ≤ qTx * q0x := by nlinarith only [hqTx, hq0x]
      nlinarith only [hnum, hden, hε0, hδ]
    rw [hpinTy, hpin0y]
    have hsplit : P2 MT 1 + sT * qTy - (P2 M0 1 + s0 * q0y) =
        (P2 MT 1 - P2 M0 1) + (sT - s0) * q0y + sT * (qTy - q0y) := by ring
    rw [hsplit]
    have h1 : |P2 MT 1 - P2 M0 1| ≤ 42 * ε := by
      rw [abs_le]; constructor <;>
        linarith [(abs_le.mp hb0.P2y_bound).1, (abs_le.mp hb0.P2y_bound).2,
                  (abs_le.mp hbT.P2y_bound).1, (abs_le.mp hbT.P2y_bound).2]
    have h2 : |(sT - s0) * q0y| ≤ 168 * ε + 5 * δ := by
      rw [abs_mul]; nlinarith [abs_nonneg (sT - s0), abs_nonneg q0y]
    have h3 : |sT * (qTy - q0y)| ≤ 3 * δ := by
      rw [abs_mul]; nlinarith [abs_nonneg sT, abs_nonneg (qTy - q0y)]
    linarith [abs_add_le ((P2 MT 1 - P2 M0 1) + (sT - s0) * q0y) (sT * (qTy - q0y)),
              abs_add_le (P2 MT 1 - P2 M0 1) ((sT - s0) * q0y)]
  -- Case split on AllowedMotion true f
  have hf_cases := hf
  rcases hf_cases with ⟨v, hv⟩ | ⟨_, o, u, θ, hu, hrot⟩
  · -- Case 1: Pure translation
    have hq_same : ∀ k, P3 MT k - P2 MT k = P3 M0 k - P2 M0 k := by
      intro k
      dsimp only [MT, M0, P3, P2]
      rw [moveRigid_apply, moveRigid_apply, moveRigid_apply, moveRigid_apply, hv, hv, hv, hv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h := hbound_from_q 0 le_rfl (by rw [hq_same 0]; simp) (by rw [hq_same 1]; simp)
    linarith
  · -- Case 2: Pure rotation around (o, u) by θ
    by_cases huz : 1 / 2 ≤ |u 2|
    · -- Subcase 2a: |u 2| ≥ 1/2
      have hd_eq : P2 MT - P2 M0 = rotate o u (T * θ) (P2 M0) - P2 M0 := by
        dsimp only [MT, M0, P2]
        rw [moveRigid_apply, hrot, moveRigid_zero_P]
      have hortho : dotProduct u (P2 MT - P2 M0) = 0 := by
        rw [hd_eq]; exact dot_u_rotate_sub o u (T * θ) hu (P2 M0)
      rw [dot_eq] at hortho
      simp only [Pi.sub_apply] at hortho
      have hu0 : |u 0| ≤ 1 := by
        rw [dot_eq] at hu; rw [abs_le]; constructor <;> nlinarith
      have hu1 : |u 1| ≤ 1 := by
        rw [dot_eq] at hu; rw [abs_le]; constructor <;> nlinarith
      have hdx : |P2 MT 0 - P2 M0 0| ≤ 42 * ε := by
        rw [abs_le]; constructor <;>
          linarith [(abs_le.mp hb0.P2x_bound).1, (abs_le.mp hb0.P2x_bound).2,
                    (abs_le.mp hbT.P2x_bound).1, (abs_le.mp hbT.P2x_bound).2]
      have hdy : |P2 MT 1 - P2 M0 1| ≤ 42 * ε := by
        rw [abs_le]; constructor <;>
          linarith [(abs_le.mp hb0.P2y_bound).1, (abs_le.mp hb0.P2y_bound).2,
                    (abs_le.mp hbT.P2y_bound).1, (abs_le.mp hbT.P2y_bound).2]
      have hdz : |P2 MT 2 - P2 M0 2| ≤ 168 * ε := by
        have h1 : |u 2 * (P2 MT 2 - P2 M0 2)| ≤ 84 * ε := by
          have heq : u 2 * (P2 MT 2 - P2 M0 2) =
              -(u 0 * (P2 MT 0 - P2 M0 0) + u 1 * (P2 MT 1 - P2 M0 1)) := by linarith
          rw [heq, abs_neg]
          have ha : |u 0 * (P2 MT 0 - P2 M0 0)| ≤ 42 * ε := by
            rw [abs_mul]; nlinarith [abs_nonneg (u 0), abs_nonneg (P2 MT 0 - P2 M0 0)]
          have hb : |u 1 * (P2 MT 1 - P2 M0 1)| ≤ 42 * ε := by
            rw [abs_mul]; nlinarith [abs_nonneg (u 1), abs_nonneg (P2 MT 1 - P2 M0 1)]
          linarith [abs_add_le (u 0 * (P2 MT 0 - P2 M0 0)) (u 1 * (P2 MT 1 - P2 M0 1))]
        rw [abs_mul] at h1
        nlinarith [abs_nonneg (P2 MT 2 - P2 M0 2)]
      -- Use |P2 M 2 - (5 + pinPt M 1)| ≤ 18 * ε at 0 and T
      have h0z := abs_le.mp hb0.P2z_pin
      have hTz := abs_le.mp hbT.P2z_pin
      have hdz' := abs_le.mp hdz
      rw [abs_le]; constructor <;> linarith
    · -- Subcase 2b: |u 2| < 1/2
      push Not at huz
      -- For all t ∈ [0, T], |sin(t * θ / 2)| ≤ 5 * ε
      have hsin_le : ∀ t ∈ Set.Icc 0 T, |Real.sin (t * θ / 2)| ≤ 5 * ε := by
        intro t ht
        have hbt : SlotBounds ε (moveRigid M hf t) := by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · exact hbT
          · exact slotBounds_of_closed hε0 hε1 (inSlot_imp_closed (hIco t ⟨ht.1, hlt⟩))
        let e0 : Point := (1 / 10 : ℝ) • (P2 M0 - P1 M0)
        let et : Point := (1 / 10 : ℝ) • (P2 (moveRigid M hf t) - P1 (moveRigid M hf t))
        have het_eq : et = rotVec u (t * θ) e0 := by
          have hsub : P2 (moveRigid M hf t) - P1 (moveRigid M hf t) =
              rotVec u (t * θ) (P2 M0 - P1 M0) := by
            dsimp only [P2, P1, M0]
            rw [moveRigid_apply, moveRigid_apply, moveRigid_zero_P, moveRigid_zero_P, hrot, hrot,
              rotate_eq_add_rotVec, rotate_eq_add_rotVec]
            have h1 : o + rotVec u (t * θ) (M.apply ![0, 0, 5] - o) -
                (o + rotVec u (t * θ) (M.apply ![0, 0, -5] - o)) =
                rotVec u (t * θ) (M.apply ![0, 0, 5] - o) -
                rotVec u (t * θ) (M.apply ![0, 0, -5] - o) := by ext k; simp
            rw [h1]
            have h2 : M.apply ![0, 0, 5] - M.apply ![0, 0, -5] =
                (M.apply ![0, 0, 5] - o) + (-1 : ℝ) • (M.apply ![0, 0, -5] - o) := by ext k; simp
            rw [h2, rotVec_add_vec, rotVec_smul]; ext k; simp; ring
          simp only [et, e0, hsub, rotVec_smul]
        -- Triangle inequality: ‖R eZ - eZ‖² ≤ 2 ‖R (eZ - e0)‖² + 2 ‖et - eZ‖² = 2 ‖e0 - eZ‖² + 2 ‖et - eZ‖² ≤ 64 ε²
        have htri : dotProduct (rotVec u (t * θ) eZ - eZ) (rotVec u (t * θ) eZ - eZ) ≤ 64 * ε ^ 2 := by
          let a : Point := rotVec u (t * θ) (eZ - e0)
          let b : Point := et - eZ
          have hsum : rotVec u (t * θ) eZ - eZ = a + b := by
            have h1 : eZ - e0 = eZ + (-1 : ℝ) • e0 := by ext k; simp; ring
            simp only [a, b, het_eq, h1, rotVec_add_vec, rotVec_smul]; ext k; simp; ring
          have ha2 : dotProduct a a ≤ 16 * ε ^ 2 := by
            rw [dot_rotVec u (t * θ) hu]
            have hneg : dotProduct (eZ - e0) (eZ - e0) = dotProduct (e0 - eZ) (e0 - eZ) := by
              simp [dot_eq]; ring
            rw [hneg]; exact hb0.e_dist_sq
          have hb2 : dotProduct b b ≤ 16 * ε ^ 2 := hbt.e_dist_sq
          have h2ab : dotProduct (a + b) (a + b) ≤ 2 * dotProduct a a + 2 * dotProduct b b := by
            have hnn : 0 ≤ dotProduct (a - b) (a - b) := by
              simp only [dot_eq]; nlinarith
            simp only [dot_eq, Pi.add_apply, Pi.sub_apply] at hnn ⊢
            linarith
          rw [hsum]; linarith
        rw [rotVec_sub_self_sq u (t * θ) hu eZ, dot_eZ_eZ] at htri
        have hdu : dotProduct u eZ = u 2 := by
          simp only [dot_eq, eZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring
        rw [hdu] at htri
        have hu2_lt : u 2 ^ 2 < 1 / 4 := by
          have := abs_lt.mp huz; nlinarith
        -- 4 * sin^2 * (3/4) < 64 ε^2 => 3 * sin^2 ≤ 64 ε^2 => sin^2 ≤ 25 ε^2
        have hsin2 : Real.sin (t * θ / 2) ^ 2 ≤ (5 * ε) ^ 2 := by nlinarith
        rw [← sq_abs (Real.sin (t * θ / 2))] at hsin2
        nlinarith [abs_nonneg (Real.sin (t * θ / 2))]
      -- Since |sin(t * θ / 2)| ≤ 5 * ε < 1 for all t ∈ [0, T], we have |T * θ / 2| < π / 2
      have hangle_lt : |T * θ / 2| < Real.pi / 2 := by
        by_contra hge
        push Not at hge
        have hne : θ ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_div, abs_zero] at hge; linarith [Real.pi_pos]
        let t0 : ℝ := Real.pi / |θ|
        have ht0_pos : 0 ≤ t0 := div_nonneg (le_of_lt Real.pi_pos) (abs_nonneg θ)
        have ht0_le : t0 ≤ T := by
          rw [div_le_iff₀ (abs_pos.mpr hne)]
          have h1 : |T * θ / 2| = T * |θ| / 2 := by
            rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hsin1 := hsin_le t0 ⟨ht0_pos, ht0_le⟩
        have hval : |Real.sin (t0 * θ / 2)| = 1 := by
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have : t0 * θ / 2 = -(Real.pi / 2) := by
              dsimp [t0]; rw [abs_of_neg hneg]; field_simp [ne_of_lt hneg]
            rw [this, Real.sin_neg, Real.sin_pi_div_two]; norm_num
          · have : t0 * θ / 2 = Real.pi / 2 := by
              dsimp [t0]; rw [abs_of_pos hpos]; field_simp [ne_of_gt hpos]
            rw [this, Real.sin_pi_div_two]; norm_num
        linarith
      -- On (-π/2, π/2), |x| ≤ (π/2) * |sin x| ≤ 2 * |sin x|
      have hangle_le : |T * θ| ≤ 20 * ε := by
        have hsinT := hsin_le T ⟨le_of_lt hT0, le_rfl⟩
        have hle_sin : (2 / Real.pi) * |T * θ / 2| ≤ |Real.sin (T * θ / 2)| := by
          have h1 := Real.mul_le_sin (x := |T * θ / 2|) (abs_nonneg _) (le_of_lt hangle_lt)
          have h2 : |Real.sin (T * θ / 2)| = Real.sin |T * θ / 2| := by
            rcases le_total 0 (T * θ / 2) with hnn | hnp
            · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [abs_of_nonneg hnn, Real.pi_pos]))]
            · have hnn : 0 ≤ -(T * θ / 2) := by linarith
              have hle : -(T * θ / 2) ≤ Real.pi := by linarith [abs_of_nonpos hnp, Real.pi_pos]
              have hsn : 0 ≤ Real.sin (-(T * θ / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
              rw [abs_of_nonpos hnp]
              have : Real.sin (T * θ / 2) = -Real.sin (-(T * θ / 2)) := by
                rw [Real.sin_neg, neg_neg]
              rw [this, abs_neg, abs_of_nonneg hsn]
          rw [h2]; exact h1
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have h1 : |T * θ / 2| ≤ (Real.pi / 2) * |Real.sin (T * θ / 2)| := by
          have hpi : 0 < Real.pi := Real.pi_pos
          have := mul_le_mul_of_nonneg_left hle_sin (show 0 ≤ Real.pi / 2 by linarith)
          have hsimp : Real.pi / 2 * (2 / Real.pi * |T * θ / 2|) = |T * θ / 2| := by
            field_simp [ne_of_gt hpi]
          linarith
        have h2 : |T * θ| = 2 * |T * θ / 2| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        nlinarith [abs_nonneg (Real.sin (T * θ / 2))]
      -- Bound |qT - q0| ≤ |T * θ| ≤ 20 * ε
      let q0 : Point := (1 / 2 : ℝ) • (P3 M0 - P2 M0)
      let qT : Point := (1 / 2 : ℝ) • (P3 MT - P2 MT)
      have hqT_eq : qT = rotVec u (T * θ) q0 := by
        have hsub : P3 MT - P2 MT = rotVec u (T * θ) (P3 M0 - P2 M0) := by
          dsimp only [P3, P2, MT, M0]
          rw [moveRigid_apply, moveRigid_apply, moveRigid_zero_P, moveRigid_zero_P, hrot, hrot,
            rotate_eq_add_rotVec, rotate_eq_add_rotVec]
          have h1 : o + rotVec u (T * θ) (M.apply ![2, 0, 5] - o) -
              (o + rotVec u (T * θ) (M.apply ![0, 0, 5] - o)) =
              rotVec u (T * θ) (M.apply ![2, 0, 5] - o) -
              rotVec u (T * θ) (M.apply ![0, 0, 5] - o) := by ext k; simp
          rw [h1]
          have h2 : M.apply ![2, 0, 5] - M.apply ![0, 0, 5] =
              (M.apply ![2, 0, 5] - o) + (-1 : ℝ) • (M.apply ![0, 0, 5] - o) := by ext k; simp
          rw [h2, rotVec_add_vec, rotVec_smul]; ext k; simp; ring
        simp only [qT, q0, hsub, rotVec_smul]
      have hq0_norm : dotProduct q0 q0 = 1 := by
        have h := pin_vec_norm_sq M0
        simp only [q0, dot_eq, Pi.smul_apply, smul_eq_mul] at h ⊢
        linarith
      have hq_sq : dotProduct (qT - q0) (qT - q0) ≤ (20 * ε) ^ 2 := by
        rw [hqT_eq]
        have h1 := rotVec_sub_self_le u (T * θ) hu q0 hq0_norm
        have h2 : (T * θ) ^ 2 ≤ (20 * ε) ^ 2 := by
          rw [← sq_abs (T * θ)]; nlinarith [abs_nonneg (T * θ)]
        linarith
      rw [dot_eq] at hq_sq
      have hqx_d : |qT 0 - q0 0| ≤ 20 * ε := by
        have h1 : (qT 0 - q0 0) ^ 2 ≤ (20 * ε) ^ 2 := by
          simp only [Pi.sub_apply] at hq_sq; nlinarith
        rw [← sq_abs] at h1; nlinarith [abs_nonneg (qT 0 - q0 0)]
      have hqy_d : |qT 1 - q0 1| ≤ 20 * ε := by
        have h1 : (qT 1 - q0 1) ^ 2 ≤ (20 * ε) ^ 2 := by
          simp only [Pi.sub_apply] at hq_sq; nlinarith
        rw [← sq_abs] at h1; nlinarith [abs_nonneg (qT 1 - q0 1)]
      have h := hbound_from_q (20 * ε) (by linarith) hqx_d hqy_d
      linarith

-- Main lower-bound induction on k
lemma fixedBSeparates_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∀ {k : ℕ} {M : Rigid},
      FixedBSeparates k M aChain.trace (bChain ε hε0 hε1).trace →
      InSlot ε M →
      1 - pinPt M 1 ≤ (k : ℝ) * (400 * ε)
  | 0, M, hsep, hslot => False.elim (inSlot_not_planeSeparated hε0 hε1 hslot hsep)
  | k + 1, M, ⟨f, hf, hdisj, M', hM', hrest⟩, hslot => by
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ¬ InSlot ε (moveRigid M hf t)}
    have hslot0 : InSlot ε (moveRigid M hf 0) := by
      have hP1 : P1 (moveRigid M hf 0) = P1 M := moveRigid_zero_P M hf _
      have hP2 : P2 (moveRigid M hf 0) = P2 M := moveRigid_zero_P M hf _
      have hP3 : P3 (moveRigid M hf 0) = P3 M := moveRigid_zero_P M hf _
      simpa only [InSlot, rodPt, pinPt, hP1, hP2, hP3] using hslot
    by_cases hS : S.Nonempty
    · -- First exit time t* = sInf S
      let tStar : ℝ := sInf S
      have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      have htStar_le : tStar ≤ 1 := csInf_le_of_le hS_bdd hS.some_mem hS.some_mem.1.2
      have hopen := isOpen_inSlot (ε := ε) M hf
      have h0_nhds : {t : ℝ | InSlot ε (moveRigid M hf t)} ∈ nhds 0 := hopen.mem_nhds hslot0
      obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp h0_nhds
      have htStar_pos : 0 < tStar := by
        have hle : min (1 : ℝ) (δ / 2) ≤ tStar := by
          apply le_csInf hS
          intro t ht
          by_contra hlt; push Not at hlt
          have hdist : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
            linarith [min_le_right (1 : ℝ) (δ / 2)]
          exact ht.2 (hδ hdist)
        have : 0 < min (1 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
        linarith
      have hIco : ∀ t ∈ Set.Ico 0 tStar, InSlot ε (moveRigid M hf t) := by
        intro t ht
        by_contra hnot
        have htS : t ∈ S := ⟨⟨ht.1, le_trans (le_of_lt ht.2) htStar_le⟩, hnot⟩
        have := csInf_le hS_bdd htS
        linarith [ht.2]
      have hclosed : InSlotClosed ε (moveRigid M hf tStar) :=
        inSlotClosed_of_Ico M hf htStar_pos hIco
      have hnot_in : ¬ InSlot ε (moveRigid M hf tStar) := by
        intro hin
        obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hin)
        obtain ⟨t, htS, ht_lt⟩ := Real.lt_sInf_add_pos hS hr0
        have hge : tStar ≤ t := csInf_le hS_bdd htS
        have hdist : dist t tStar < r := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        exact htS.2 (hr hdist)
      have hdisj_tStar : Disjoint ((moveRigid M hf tStar).apply '' aChain.trace)
          (bChain ε hε0 hε1).trace := by
        have heq : (moveRigid M hf tStar).apply '' aChain.trace =
            f tStar '' (M.apply '' aChain.trace) := by
          ext y; simp [moveRigid_apply]
        rw [heq]; exact hdisj tStar ⟨le_of_lt htStar_pos, htStar_le⟩
      have hexit : pinPt (moveRigid M hf tStar) 1 = 1 := by
        rcases inSlotClosed_disjoint_implies hε0 hε1 hclosed hdisj_tStar with hin | heq
        · exact False.elim (hnot_in hin)
        · exact heq
      have hprog := single_move_progress hε0 hε1 M hf htStar_pos htStar_le hIco hclosed
      rw [hexit] at hprog
      have h1 : 1 - pinPt M 1 ≤ 400 * ε := (abs_le.mp hprog).2
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    · -- S is empty: InSlot holds for all t ∈ [0, 1]
      rw [Set.not_nonempty_iff_eq_empty] at hS
      have hall : ∀ t ∈ Set.Icc (0 : ℝ) 1, InSlot ε (moveRigid M hf t) := by
        intro t ht
        by_contra hnot
        have : t ∈ S := ⟨ht, hnot⟩
        rw [hS] at this; exact this
      have hIco : ∀ t ∈ Set.Ico (0 : ℝ) 1, InSlot ε (moveRigid M hf t) :=
        fun t ht => hall t ⟨ht.1, le_of_lt ht.2⟩
      have hclosed1 : InSlotClosed ε (moveRigid M hf 1) := inSlot_imp_closed (hall 1 ⟨by norm_num, le_rfl⟩)
      have hprog := single_move_progress hε0 hε1 M hf (by norm_num) le_rfl hIco hclosed1
      have hP1' : P1 M' = P1 (moveRigid M hf 1) := by
        simp [P1, hM', moveRigid_apply]
      have hP2' : P2 M' = P2 (moveRigid M hf 1) := by
        simp [P2, hM', moveRigid_apply]
      have hP3' : P3 M' = P3 (moveRigid M hf 1) := by
        simp [P3, hM', moveRigid_apply]
      have hslot' : InSlot ε M' := by
        simpa only [InSlot, rodPt, pinPt, hP1', hP2', hP3'] using hall 1 ⟨by norm_num, le_rfl⟩
      have hpin' : pinPt M' 1 = pinPt (moveRigid M hf 1) 1 := by
        simp [pinPt, hP2', hP3']
      have ih := fixedBSeparates_lower_bound hε0 hε1 hrest hslot'
      rw [hpin'] at ih
      have h1 : pinPt (moveRigid M hf 1) 1 - pinPt M 1 ≤ 400 * ε := (abs_le.mp hprog).2
      push_cast; linarith

end OMA.P_mo_122801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122801.main) := by
  intro hmain
  have hub : UniformBound true := hmain.1.1
  obtain ⟨bound, hbound⟩ := hub 19 (by norm_num)
  let ε : ℝ := 1 / (1000 * ((bound : ℝ) + 1))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 1000 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ (bound : ℝ) := Nat.cast_nonneg bound
    linarith
  have hex := OMA.P_mo_122801.exists_separatesIn hε0 hε1
  obtain ⟨k, hk_le, hk_sep⟩ := hbound OMA.P_mo_122801.aChain (OMA.P_mo_122801.bChain ε hε0 hε1) hex
  have hk_sep' : SeparatesIn true k
      (OMA.P_mo_122801.Rigid.id.apply '' OMA.P_mo_122801.aChain.trace,
       OMA.P_mo_122801.Rigid.id.apply '' (OMA.P_mo_122801.bChain ε hε0 hε1).trace) := by
    simpa [OMA.P_mo_122801.Rigid.id_apply] using hk_sep
  have hfixed := OMA.P_mo_122801.separatesIn_to_fixedB
    OMA.P_mo_122801.Rigid.id OMA.P_mo_122801.Rigid.id hk_sep'
  have ha : ∀ x, (OMA.P_mo_122801.Rigid.id.inv.comp OMA.P_mo_122801.Rigid.id).apply x =
      OMA.P_mo_122801.Rigid.id.apply x := fun x => by
    rw [OMA.P_mo_122801.Rigid.comp_apply, OMA.P_mo_122801.Rigid.inv_apply_apply,
      OMA.P_mo_122801.Rigid.id_apply]
  have hslot_id : OMA.P_mo_122801.InSlot ε
      (OMA.P_mo_122801.Rigid.id.inv.comp OMA.P_mo_122801.Rigid.id) := by
    simpa only [OMA.P_mo_122801.InSlot, OMA.P_mo_122801.rodPt, OMA.P_mo_122801.pinPt,
      OMA.P_mo_122801.P1, OMA.P_mo_122801.P2, OMA.P_mo_122801.P3, ha]
      using OMA.P_mo_122801.inSlot_id hε0
  have hlb := OMA.P_mo_122801.fixedBSeparates_lower_bound hε0 hε1 hfixed hslot_id
  have hpin0 : OMA.P_mo_122801.pinPt
      (OMA.P_mo_122801.Rigid.id.inv.comp OMA.P_mo_122801.Rigid.id) 1 = 0 := by
    simp only [OMA.P_mo_122801.pinPt, OMA.P_mo_122801.P2, OMA.P_mo_122801.P3, ha,
      OMA.P_mo_122801.Rigid.id_apply]
    simp
  rw [hpin0, sub_zero] at hlb
  have hk_real : (k : ℝ) ≤ (bound : ℝ) := Nat.cast_le.mpr hk_le
  have hmul : (k : ℝ) * (400 * ε) ≤ (bound : ℝ) * (400 * ε) := by nlinarith
  have hlt1 : (bound : ℝ) * (400 * ε) < 1 := by
    dsimp [ε]
    have hpos : (0 : ℝ) < 1000 * ((bound : ℝ) + 1) := by positivity
    rw [show (bound : ℝ) * (400 * (1 / (1000 * ((bound : ℝ) + 1)))) =
        400 * (bound : ℝ) / (1000 * ((bound : ℝ) + 1)) by ring]
    rw [div_lt_one hpos]
    have : (0 : ℝ) ≤ (bound : ℝ) := Nat.cast_nonneg bound
    linarith
  linarith
