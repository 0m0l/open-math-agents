import OMAStatements.S_mo_89681

open OMA.S_mo_89681 OMA.S_mo_89681.Projection
noncomputable section
namespace Twelve

-- Reye configuration in the coordinate frame of four of its points.
def pts : List Space :=
  [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
   (1,1,-1,1),(-1,1,-1,1),(-1,1,1,1),(-1,-1,1,1),
   (1,-1,1,1),(1,-1,-1,1),(1,1,1,1),(-1,-1,-1,1)]

lemma span_pts : Spans pts := by
  intro r s t u h
  simp [pts] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

set_option maxHeartbeats 2000000 in
lemma no_quad : ¬ Quadric pts := by
  rintro ⟨A,B,C,D,E,F,G,H,I,J,ne,h⟩
  apply ne
  norm_num [pts] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  refine ⟨h1,h2,h3,h4,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (h5 - h6 - h7 + h8 - h9 - h10 + h11 + h12) / 8
  · linear_combination (- h5 + h6 - h7 - h8 + h9 - h10 + h11 + h12) / 8
  · linear_combination (h5 - h6 - h7 - h8 + h9 + h10 + h11 - h12) / 8
  · linear_combination (- h5 - h6 + h7 - h8 - h9 + h10 + h11 + h12) / 8
  · linear_combination (h5 + h6 + h7 - h8 - h9 - h10 + h11 - h12) / 8
  · linear_combination (- h5 - h6 + h7 + h8 + h9 - h10 + h11 - h12) / 8

def top (p : Plane) := p.1 + 2*p.2.1 + p.2.2
def bot (p : Plane) := p.1 + p.2.1 + 2*p.2.2
def sep (p q : Plane) := top p * bot q - top q * bot p ≠ 0
def good (L : List Plane) := (∀ p ∈ L, bot p ≠ 0) ∧ L.Pairwise sep

lemma red {a b c : ℂ} {L : List Space} (h : good (L.map (proj a b c))) :
    Reduced L ∧ Reduced (L.map (proj a b c)) := by
  have hr : Reduced (L.map (proj a b c)) := by
    refine ⟨fun p hp e => h.1 p hp (by rw [e]; simp [bot]), h.2.imp ?_⟩
    intro p q hs t e
    apply hs
    rw [e]
    simp [top, bot]
    ring
  refine ⟨⟨?_, ?_⟩, hr⟩
  · intro p hp e
    exact hr.1 _ (List.mem_map_of_mem (f := proj a b c) hp) (by rw [e]; simp [proj])
  · apply (List.pairwise_map.mp hr.2).imp
    intro p q hs t e
    apply hs t
    rw [e]
    ext <;> simp [proj] <;> ring

lemma allBasic {α : Type} (L : List α) (P : α → ℂ → ℂ → ℂ → Prop)
    (h : ∀ p, Basic (P p)) : Basic (fun a b c => ∀ p ∈ L, P p a b c) := by
  induction L with
  | nil => simpa using Basic.univ
  | cons p L ih => simpa only [List.forall_mem_cons] using (h p).inter ih

lemma pbot (p : Space) : Poly (fun a b c => bot (proj a b c p)) :=
  ((Projection.Poly.const p.1).add (Projection.Poly.x.mul (.const p.2.2.2))).add
    ((Projection.Poly.const p.2.1).add (Projection.Poly.y.mul (.const p.2.2.2))) |>.add
      ((Projection.Poly.const 2).mul ((Projection.Poly.const p.2.2.1).add (Projection.Poly.z.mul (.const p.2.2.2))))

lemma ptop (p : Space) : Poly (fun a b c => top (proj a b c p)) :=
  ((Projection.Poly.const p.1).add (Projection.Poly.x.mul (.const p.2.2.2))).add
    ((Projection.Poly.const 2).mul ((Projection.Poly.const p.2.1).add (Projection.Poly.y.mul (.const p.2.2.2)))) |>.add
      ((Projection.Poly.const p.2.2.1).add (Projection.Poly.z.mul (.const p.2.2.2)))

lemma basicGood (L : List Space) : Basic (fun a b c => good (L.map (proj a b c))) := by
  simp only [good, List.forall_mem_map, List.pairwise_map]
  refine Basic.inter (allBasic L (fun p a b c => bot (proj a b c p) ≠ 0)
    (fun p => .nz (pbot p))) ?_
  induction L with
  | nil => simpa using Basic.univ
  | cons p L ih =>
    simp only [List.pairwise_cons]
    exact (allBasic L (fun q a b c => sep (proj a b c p) (proj a b c q))
      (fun q => .nz (((ptop p).mul (pbot q)).sub ((ptop q).mul (pbot p))))).inter ih

set_option maxHeartbeats 2000000 in
lemma sample : good (pts.map (proj 2 4 8)) := by
  norm_num [good, pts, List.pairwise_cons, sep, top, bot, proj]

def cubic (a b c x y z : ℂ) :=
  (a*(1-c*c))*x*y*y + (a*(b*b-1))*x*z*z +
  (b*(c*c-1))*y*x*x + (b*(1-a*a))*y*z*z +
  (c*(1-b*b))*z*x*x + (c*(a*a-1))*z*y*y

def quartic (a b c x y z : ℂ) :=
  ((b+1)*z-(c-1)*y) * ((c+1)*x-(a-1)*z) *
  ((a+1)*y-(b-1)*x) * ((a-b)*z-(a-c)*y+(b-c)*x)

lemma cubicForm (a b c : ℂ) : Form 3 (cubic a b c) :=
  ((((((Form.const (a*(1-c*c))).mul .x |>.mul .y |>.mul .y).add
    ((Form.const (a*(b*b-1))).mul .x |>.mul .z |>.mul .z)).add
    ((Form.const (b*(c*c-1))).mul .y |>.mul .x |>.mul .x)).add
    ((Form.const (b*(1-a*a))).mul .y |>.mul .z |>.mul .z)).add
    ((Form.const (c*(1-b*b))).mul .z |>.mul .x |>.mul .x)).add
    ((Form.const (c*(a*a-1))).mul .z |>.mul .y |>.mul .y)

lemma quarticForm (a b c : ℂ) : Form 4 (quartic a b c) :=
  ((((Form.const (b+1)).mul .z).sub ((Form.const (c-1)).mul .y)).mul
    (((Form.const (c+1)).mul .x).sub ((Form.const (a-1)).mul .z)) |>.mul
    (((Form.const (a+1)).mul .y).sub ((Form.const (b-1)).mul .x)) |>.mul
    ((((Form.const (a-b)).mul .z).sub ((Form.const (a-c)).mul .y)).add
      ((Form.const (b-c)).mul .x)))

def ray (v p : Plane) := ∃ t : ℂ, v = t • p

lemma line (v p q r : Plane) (M : ℂ → ℂ → Plane) (L F : Plane → ℂ) (k : ℂ)
    (hk : k ≠ 0)
    (param : L v = 0 ↔ ∃ t u, v = M t u)
    (factor : ∀ t u, F (M t u) = k*u*(t-u)*(t+u))
    (e₁ : ∀ t, M t 0 = t • p)
    (e₂ : ∀ t, M t t = t • q)
    (e₃ : ∀ t, M (-t) t = t • r) :
    (F v = 0 ∧ L v = 0) ↔ ray v p ∨ ray v q ∨ ray v r := by
  rw [param]
  constructor
  · rintro ⟨h,t,u,e⟩
    rw [e, factor] at h
    simp only [mul_eq_zero, hk, false_or, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
    rcases h with ((h|h)|h)
    · exact .inl ⟨t, by rw [e,h,e₁]⟩
    · exact .inr (.inl ⟨u, by rw [e,h,e₂]⟩)
    · exact .inr (.inr ⟨u, by rw [e,h,e₃]⟩)
  · rintro (⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)
    · rw [e, ← e₁]
      exact ⟨by rw [factor]; ring, t, 0, rfl⟩
    · rw [e, ← e₂]
      exact ⟨by rw [factor]; ring, t, t, rfl⟩
    · rw [e, ← e₃]
      exact ⟨by rw [factor]; ring, -t, t, rfl⟩

lemma ray_neg (v p : Plane) : ray v (-p) ↔ ray v p := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨-t, by simp⟩
  · rintro ⟨t,rfl⟩
    exact ⟨-t, by simp⟩

set_option maxHeartbeats 2000000 in
lemma row1 (a b c x y z : ℂ) (hd : b+1 ≠ 0) (hk : (b+1)*(b+c)*(c-1) ≠ 0) :
    (cubic a b c x y z = 0 ∧ (b+1)*z-(c-1)*y = 0) ↔
    ray (x,y,z) (proj a b c (1,0,0,0)) ∨ ray (x,y,z) (proj a b c (1,1,-1,1)) ∨ ray (x,y,z) (proj a b c (-1,1,-1,1)) := by
  refine line (x,y,z) (proj a b c (1,0,0,0)) (proj a b c (1,1,-1,1)) (proj a b c (-1,1,-1,1))
    (fun t u => (t+u*a,u*(b+1),u*(c-1)))
    (fun v => (b+1)*v.2.2-(c-1)*v.2.1) (fun v => cubic a b c v.1 v.2.1 v.2.2)
    _ hk ?_ ?_ ?_ ?_ ?_
  · simp only [Prod.mk.injEq]
    constructor
    · intro h
      let u := y/(b+1)
      have hu : u*(b+1) = y := div_mul_cancel₀ _ hd
      refine ⟨x-u*a,u,?_,?_,?_⟩
      · ring
      · exact hu.symm
      · apply mul_left_cancel₀ hd
        linear_combination h - (c-1)*hu
    · rintro ⟨t,u,rfl,rfl,rfl⟩
      ring
  · intro t u
    unfold cubic
    ring
  all_goals intro t; ext <;> simp only [proj, Prod.smul_mk, smul_eq_mul] <;> ring

set_option maxHeartbeats 2000000 in
lemma row2 (a b c x y z : ℂ) (hd : c+1 ≠ 0) (hk : (a-1)*(a+c)*(c+1) ≠ 0) :
    (cubic a b c x y z = 0 ∧ (c+1)*x-(a-1)*z = 0) ↔
    ray (x,y,z) (proj a b c (0,1,0,0)) ∨ ray (x,y,z) (proj a b c (-1,1,1,1)) ∨ ray (x,y,z) (proj a b c (-1,-1,1,1)) := by
  refine line (x,y,z) (proj a b c (0,1,0,0)) (proj a b c (-1,1,1,1)) (proj a b c (-1,-1,1,1))
    (fun t u => (u*(a-1),t+u*b,u*(c+1)))
    (fun v => (c+1)*v.1-(a-1)*v.2.2) (fun v => cubic a b c v.1 v.2.1 v.2.2)
    _ hk ?_ ?_ ?_ ?_ ?_
  · simp only [Prod.mk.injEq]
    constructor
    · intro h
      let u := z/(c+1)
      have hu : u*(c+1) = z := div_mul_cancel₀ _ hd
      refine ⟨y-u*b,u,?_,?_,?_⟩
      · apply mul_left_cancel₀ hd
        linear_combination h - (a-1)*hu
      · ring
      · exact hu.symm
    · rintro ⟨t,u,rfl,rfl,rfl⟩
      ring
  · intro t u
    unfold cubic
    ring
  all_goals intro t; ext <;> simp only [proj, Prod.smul_mk, smul_eq_mul] <;> ring

set_option maxHeartbeats 2000000 in
lemma row3 (a b c x y z : ℂ) (hd : a+1 ≠ 0) (hk : (a+1)*(a+b)*(b-1) ≠ 0) :
    (cubic a b c x y z = 0 ∧ (a+1)*y-(b-1)*x = 0) ↔
    ray (x,y,z) (proj a b c (0,0,1,0)) ∨ ray (x,y,z) (proj a b c (1,-1,1,1)) ∨ ray (x,y,z) (proj a b c (1,-1,-1,1)) := by
  refine line (x,y,z) (proj a b c (0,0,1,0)) (proj a b c (1,-1,1,1)) (proj a b c (1,-1,-1,1))
    (fun t u => (u*(a+1),u*(b-1),t+u*c))
    (fun v => (a+1)*v.2.1-(b-1)*v.1) (fun v => cubic a b c v.1 v.2.1 v.2.2)
    _ hk ?_ ?_ ?_ ?_ ?_
  · simp only [Prod.mk.injEq]
    constructor
    · intro h
      let u := x/(a+1)
      have hu : u*(a+1) = x := div_mul_cancel₀ _ hd
      refine ⟨z-u*c,u,?_,?_,?_⟩
      · exact hu.symm
      · apply mul_left_cancel₀ hd
        linear_combination h - (b-1)*hu
      · ring
    · rintro ⟨t,u,rfl,rfl,rfl⟩
      ring
  · intro t u
    unfold cubic
    ring
  all_goals intro t; ext <;> simp only [proj, Prod.smul_mk, smul_eq_mul] <;> ring

set_option maxHeartbeats 2000000 in
lemma row4 (a b c x y z : ℂ) (hd : a-b ≠ 0) (hk : (a-b)*(a-c)*(b-c) ≠ 0) :
    (cubic a b c x y z = 0 ∧ (a-b)*z-(a-c)*y+(b-c)*x = 0) ↔
    ray (x,y,z) (proj a b c (0,0,0,1)) ∨ ray (x,y,z) (proj a b c (1,1,1,1)) ∨ ray (x,y,z) (proj a b c (-1,-1,-1,1)) := by
  rw [← ray_neg (x,y,z) (proj a b c (-1,-1,-1,1))]
  refine line (x,y,z) (proj a b c (0,0,0,1)) (proj a b c (1,1,1,1)) (-(proj a b c (-1,-1,-1,1)))
    (fun t u => (t*a+u,t*b+u,t*c+u))
    (fun v => (a-b)*v.2.2-(a-c)*v.2.1+(b-c)*v.1) (fun v => cubic a b c v.1 v.2.1 v.2.2)
    _ hk ?_ ?_ ?_ ?_ ?_
  · simp only [Prod.mk.injEq]
    constructor
    · intro h
      let t := (x-y)/(a-b)
      have ht : t*(a-b) = x-y := div_mul_cancel₀ _ hd
      refine ⟨t,x-t*a,?_,?_,?_⟩
      · ring
      · linear_combination ht
      · apply mul_left_cancel₀ hd
        linear_combination h + (a-c)*ht
    · rintro ⟨t,u,rfl,rfl,rfl⟩
      ring
  · intro t u
    unfold cubic
    ring
  all_goals intro t; ext <;> simp [proj] <;> ring

def ok (a b c : ℂ) :=
  (b+1)*(b+c)*(c-1) ≠ 0 ∧ (a-1)*(a+c)*(c+1) ≠ 0 ∧
  (a+1)*(a+b)*(b-1) ≠ 0 ∧ (a-b)*(a-c)*(b-c) ≠ 0

lemma okBasic : Basic ok := by
  have A := Projection.Poly.x
  have B := Projection.Poly.y
  have C := Projection.Poly.z
  have I := Projection.Poly.const 1
  exact Basic.inter (.nz (((B.add I).mul (B.add C)).mul (C.sub I))) <|
    Basic.inter (.nz (((A.sub I).mul (A.add C)).mul (C.add I))) <|
    Basic.inter (.nz (((A.add I).mul (A.add B)).mul (B.sub I)))
      (.nz (((A.sub B).mul (A.sub C)).mul (B.sub C)))

set_option maxHeartbeats 2000000 in
lemma projected : General (fun a b c => CI 3 4 (pts.map (proj a b c))) := by
  refine ⟨_, okBasic.inter (basicGood pts), ⟨2,4,8,by norm_num [ok],sample⟩, ?_⟩
  rintro a b c ⟨⟨h₁,h₂,h₃,h₄⟩,hg⟩
  refine ⟨rfl, (red hg).2, cubic a b c, quartic a b c, cubicForm a b c,
    quarticForm a b c, ?_⟩
  intro x y z
  have d₁ : b+1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₁)
  have d₂ : c+1 ≠ 0 := right_ne_zero_of_mul h₂
  have d₃ : a+1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₃)
  have d₄ : a-b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₄)
  simp only [quartic, mul_eq_zero, and_or_left]
  rw [row1 a b c x y z d₁ h₁, row2 a b c x y z d₂ h₂,
    row3 a b c x y z d₃ h₃, row4 a b c x y z d₄ h₄]
  simp only [pts, List.map_cons, List.map_nil, List.exists_mem_cons_iff,
    List.not_mem_nil, false_and, exists_false, or_false, ray]
  apply Iff.of_eq
  ac_rfl

end Twelve
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89681.main) := by
  intro h
  exact Twelve.no_quad (h 3 4 Twelve.pts (by decide) (by decide) rfl
    (Twelve.red Twelve.sample).1 Twelve.span_pts Twelve.projected)
