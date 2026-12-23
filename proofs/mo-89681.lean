import OMAStatements.S_mo_89681

open OMA.S_mo_89681.Projection

namespace OMA_Helpers

noncomputable section

def pts : List Space :=
  [(1,0,-1,0),(0,1,-1,0),(1,-1,0,0),
   (1,1,0,0),(1,0,0,1),(0,-1,0,1),
   (0,1,1,0),(0,1,0,1),(0,0,-1,1),
   (1,0,1,0),(0,0,1,1),(-1,0,0,1)]

def F (a b c x y z : ℂ) : ℂ :=
  b*c*x*(x*x-y*y-z*z) + c*a*y*(y*y-z*z-x*x) +
  a*b*z*(z*z-x*x-y*y) + (a*a+b*b+c*c-1)*x*y*z

def L (a b c x y z : ℂ) : ℂ := c*(x-y) - (a-b+1)*z

def G (a b c x y z : ℂ) : ℂ :=
  (x+y+z)*L a b c x y z*L b c a y z x*L c a b z x y

def Ray (x y z i j k : ℂ) := ∃ t : ℂ, (x,y,z) = t • ((i,j,k) : Plane)

variable (a b c x y z : ℂ)

theorem cycle (i j k : ℂ) : Ray y z x i j k ↔ Ray x y z k i j := by
  simp only [Ray, Prod.smul_mk, Prod.mk.injEq]
  exact exists_congr fun t => by tauto

theorem rot : F b c a y z x = F a b c x y z := by unfold F; ring

theorem flat (h : (a+b+c-1)*(a+b+c+1) ≠ 0) :
    F a b c x y z = 0 ∧ x+y+z = 0 ↔
    Ray x y z 1 0 (-1) ∨ Ray x y z 0 1 (-1) ∨ Ray x y z 1 (-1) 0 := by
  constructor
  · rintro ⟨hf, hl⟩
    have hz : z = -x-y := by linear_combination hl
    subst z
    have e : x*y*(x+y)*((a+b+c-1)*(a+b+c+1)) = 0 := by
      unfold F at hf
      linear_combination -hf
    simp only [mul_eq_zero, h, or_false] at e
    rcases e with (ex | ey) | es
    · subst x
      exact .inr (.inl ⟨y, by simp [Prod.smul_mk]⟩)
    · subst y
      exact .inl ⟨x, by simp [Prod.smul_mk]⟩
    · have : y = -x := by linear_combination es
      subst y
      exact .inr (.inr ⟨x, by simp [Prod.smul_mk]⟩)
  · simp only [Ray, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    rintro (⟨t,rfl,rfl,rfl⟩ | ⟨t,rfl,rfl,rfl⟩ | ⟨t,rfl,rfl,rfl⟩) <;>
      unfold F <;> constructor <;> ring

theorem side (hc : c ≠ 0) (h : (a-b-c+1)*(a-b+c+1) ≠ 0) :
    F a b c x y z = 0 ∧ L a b c x y z = 0 ↔
    Ray x y z 1 1 0 ∨ Ray x y z (1+a) b c ∨ Ray x y z a (-1+b) c := by
  constructor
  · rintro ⟨hf, hl⟩
    unfold L at hl
    let t := z / c
    let u := y - t*b
    have hz : z = t*c := (div_mul_cancel₀ z hc).symm
    have hy : y = t*b+u := by unfold u; ring
    have hx : x = t*(a+1)+u := by
      apply mul_left_cancel₀ hc
      linear_combination hl + c*hy + (a-b+1)*hz
    rw [hx, hy, hz] at hf
    have e : c * (t*u*(t+u)) * ((a-b-c+1)*(a-b+c+1)) = 0 := by
      unfold F at hf
      linear_combination -hf
    have w := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h)).resolve_left hc
    simp only [mul_eq_zero] at w
    rw [hx, hy, hz]
    rcases w with (ht | hu) | hs
    · exact .inl ⟨u, by simp [ht, Prod.smul_mk]⟩
    · exact .inr (.inl ⟨t, by simp [hu, Prod.smul_mk, add_comm]⟩)
    · have he : u = -t := by linear_combination hs
      exact .inr (.inr ⟨t, by
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, he]
        exact ⟨by ring, by ring, trivial⟩⟩)
  · simp only [Ray, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    rintro (⟨t,rfl,rfl,rfl⟩ | ⟨t,rfl,rfl,rfl⟩ | ⟨t,rfl,rfl,rfl⟩) <;>
      unfold F L <;> constructor <;> ring

def Ok (a b c : ℂ) : Prop :=
  (a+b+c-1)*(a+b+c+1) ≠ 0 ∧ c ≠ 0 ∧ (a-b-c+1)*(a-b+c+1) ≠ 0 ∧
  a ≠ 0 ∧ (b-c-a+1)*(b-c+a+1) ≠ 0 ∧ b ≠ 0 ∧ (c-a-b+1)*(c-a+b+1) ≠ 0

theorem cone (h : Ok a b c) :
    (F a b c x y z = 0 ∧ G a b c x y z = 0) ↔
      ∃ p ∈ pts.map (proj a b c), ∃ t : ℂ, (x,y,z) = t • p := by
  obtain ⟨h₀,hc,h₁,ha,h₂,hb,h₃⟩ := h
  have e₂ := side b c a y z x ha h₂
  have e₃ := side c a b z x y hb h₃
  rw [rot a b c, cycle x y z, cycle x y z, cycle x y z] at e₂
  rw [rot b c a, rot a b c] at e₃
  simp only [cycle y z x, cycle x y z] at e₃
  simp only [G, mul_eq_zero, and_or_left, flat a b c x y z h₀,
    side a b c x y z hc h₁, e₂, e₃, pts, List.map_cons, List.map_nil,
    List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
    proj, mul_one, mul_zero, add_zero, zero_add, Ray, or_assoc]

open Form in
theorem forms : Form 3 (F a b c) ∧ Form 4 (G a b c) := by
  exact ⟨add (add (add
      (mul (mul (const _) Form.x) (sub (sub (mul Form.x Form.x) (mul Form.y Form.y)) (mul Form.z Form.z)))
      (mul (mul (const _) Form.y) (sub (sub (mul Form.y Form.y) (mul Form.z Form.z)) (mul Form.x Form.x))))
      (mul (mul (const _) Form.z) (sub (sub (mul Form.z Form.z) (mul Form.x Form.x)) (mul Form.y Form.y))))
      (mul (mul (mul (const _) Form.x) Form.y) Form.z),
      mul (mul (mul (add (add Form.x Form.y) Form.z)
        (sub (mul (const _) (sub Form.x Form.y)) (mul (const _) Form.z)))
        (sub (mul (const _) (sub Form.y Form.z)) (mul (const _) Form.x)))
        (sub (mul (const _) (sub Form.z Form.x)) (mul (const _) Form.y))⟩

theorem ok_basic : Basic Ok := by
  unfold Ok
  repeat' first | apply Basic.inter | apply Basic.nz | apply Poly.mul |
    apply Poly.sub | apply Poly.add | exact Poly.x | exact Poly.y | exact Poly.z |
    apply OMA.S_mo_89681.Projection.Poly.const

def val (k : ℂ) (p : Plane) := p.1 + k*p.2.1 + (5*k-3)*p.2.2

def sep (p q : Plane) : Prop := val 1 p * val 2 q - val 1 q * val 2 p ≠ 0

def Good (s : List Space) (a b c : ℂ) : Prop :=
  (∀ p ∈ s, val 2 (proj a b c p) ≠ 0) ∧
    s.Pairwise (fun p q => sep (proj a b c p) (proj a b c q))

theorem all_basic (s : List Space) (P : Space → ℂ → ℂ → ℂ → Prop)
    (h : ∀ p, Basic (P p)) : Basic (fun a b c => ∀ p ∈ s, P p a b c) := by
  induction s with
  | nil => simp only [List.not_mem_nil, false_implies, implies_true]; exact Basic.univ
  | cons p s ih =>
    simp only [List.forall_mem_cons]
    exact Basic.inter (h p) ih

theorem val_poly (k : ℂ) (p : Space) : Poly (fun a b c => val k (proj a b c p)) := by
  unfold val proj
  repeat' first | apply Poly.add | apply Poly.mul | exact Poly.x | exact Poly.y |
    exact Poly.z | apply OMA.S_mo_89681.Projection.Poly.const

theorem good_basic (s : List Space) : Basic (Good s) := by
  unfold Good
  refine Basic.inter (all_basic s (fun p a b c => val 2 (proj a b c p) ≠ 0)
    (fun p => Basic.nz (val_poly 2 p))) ?_
  induction s with
  | nil => simp; exact Basic.univ
  | cons p s ih =>
    simp only [List.pairwise_cons]
    refine Basic.inter (all_basic s (fun q a b c => sep (proj a b c p) (proj a b c q)) ?_) ih
    intro q
    exact Basic.nz (Poly.sub (Poly.mul (val_poly 1 p) (val_poly 2 q))
      (Poly.mul (val_poly 1 q) (val_poly 2 p)))

theorem good_pts : Good pts 2 4 8 := by
  norm_num [Good, pts, sep, val, proj, List.pairwise_cons, List.forall_mem_cons]

theorem projected {s : List Space} (h : Good s a b c) :
    Reduced (s.map (proj a b c)) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    intro e
    apply h.1 q hq
    rw [e]
    simp [val]
  · rw [List.pairwise_map]
    refine h.2.imp ?_
    intro p q hpq t e
    apply hpq
    rw [e]
    simp only [val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem reduced_pts : Reduced pts := by
  obtain ⟨h₁,h₂⟩ := projected 2 4 8 good_pts
  rw [List.pairwise_map] at h₂
  constructor
  · intro p hp e
    apply h₁ _ (List.mem_map_of_mem hp)
    rw [e]
    simp [proj]
  · refine h₂.imp ?_
    intro p q hpq t e
    apply hpq t
    rw [e]
    simp only [proj, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul,
      Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

theorem spans_pts : Spans pts := by
  intro r s t u h
  simp [pts] at h
  grind

theorem no_quad : ¬ Quadric pts := by
  rintro ⟨A,B,C,D,E,F',G',H,I,J,hn,h⟩
  apply hn
  simp [pts] at h
  grind

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89681.main) := by
  intro h
  apply no_quad
  apply h 3 4 pts (by decide) (by decide) rfl reduced_pts spans_pts
  refine ⟨_, Basic.inter ok_basic (good_basic pts),
    ⟨2, 4, 8, by norm_num [Ok], good_pts⟩, ?_⟩
  intro a b c habc
  exact ⟨by simp [pts], projected a b c habc.2, F a b c, G a b c,
    (forms a b c).1, (forms a b c).2, fun x y z => cone a b c x y z habc.1⟩
