import OMAStatements.S_mo_393569

namespace OMA.P

structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

theorem V3.ext {a b : V3} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

def cr (a b : V3) : V3 := ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩
def dt (a b : V3) : ℝ := a.x*b.x + a.y*b.y + a.z*b.z
def det3 (a b c : V3) : ℝ := dt a (cr b c)
def V0 : V3 := ⟨0, 0, 0⟩
def sm (c : ℝ) (a : V3) : V3 := ⟨c*a.x, c*a.y, c*a.z⟩
/-- conic parametrization -/
def W (s t : ℝ) : V3 := ⟨t^2 - s^2, 2*t*s, t^2 + s^2⟩
def Ws (s t : ℝ) : V3 := ⟨t^2, t*s, s^2⟩
def lin (U V Z : V3) (v : V3) : V3 :=
  ⟨v.x*U.x + v.y*V.x + v.z*Z.x, v.x*U.y + v.y*V.y + v.z*Z.y, v.x*U.z + v.y*V.z + v.z*Z.z⟩

def pas (x1 x2 x3 x4 x5 x6 : V3) : ℝ :=
  det3 (cr (cr x1 x2) (cr x4 x5)) (cr (cr x2 x3) (cr x5 x6)) (cr (cr x3 x4) (cr x6 x1))

theorem pascal_std (s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6 : ℝ) :
    pas (Ws s1 t1) (Ws s2 t2) (Ws s3 t3) (Ws s4 t4) (Ws s5 t5) (Ws s6 t6) = 0 := by
  simp only [pas, det3, dt, cr, Ws]
  ring


theorem V3.ext' {a b : V3} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := V3.ext h1 h2 h3

lemma cr_sm_sm (a b : ℝ) (u v : V3) : cr (sm a u) (sm b v) = sm (a*b) (cr u v) := by
  apply V3.ext <;> simp only [cr, sm] <;> ring
lemma det3_sm_sm_sm (a b c : ℝ) (u v w : V3) :
    det3 (sm a u) (sm b v) (sm c w) = a*b*c*det3 u v w := by
  simp only [det3, dt, cr, sm]; ring
lemma det3_sm_sm (a b : ℝ) (u v w : V3) :
    det3 (sm a u) (sm b v) w = a*b*det3 u v w := by
  simp only [det3, dt, cr, sm]; ring
lemma cr_lin (U V Z a b : V3) :
    cr (lin U V Z a) (lin U V Z b) = lin (cr V Z) (cr Z U) (cr U V) (cr a b) := by
  apply V3.ext <;> simp only [cr, lin] <;> ring
lemma cr_lin2 (U V Z a b : V3) :
    cr (lin (cr V Z) (cr Z U) (cr U V) a) (lin (cr V Z) (cr Z U) (cr U V) b)
      = sm (det3 U V Z) (lin U V Z (cr a b)) := by
  apply V3.ext <;> simp only [cr, lin, sm, det3, dt] <;> ring
lemma det3_lin (U V Z a b c : V3) :
    det3 (lin U V Z a) (lin U V Z b) (lin U V Z c) = det3 U V Z * det3 a b c := by
  simp only [det3, dt, cr, lin]; ring
lemma lin_sm (U V Z : V3) (c : ℝ) (a : V3) : lin U V Z (sm c a) = sm c (lin U V Z a) := by
  apply V3.ext <;> simp only [lin, sm] <;> ring
lemma cr_sm1 (a : ℝ) (u v : V3) : cr (sm a u) v = sm a (cr u v) := by
  apply V3.ext <;> simp only [cr, sm] <;> ring

theorem pascal_gen (U V Z : V3) (c1 c2 c3 c4 c5 c6 s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6 : ℝ) :
    pas (sm c1 (lin U V Z (Ws s1 t1))) (sm c2 (lin U V Z (Ws s2 t2))) (sm c3 (lin U V Z (Ws s3 t3)))
      (sm c4 (lin U V Z (Ws s4 t4))) (sm c5 (lin U V Z (Ws s5 t5))) (sm c6 (lin U V Z (Ws s6 t6))) = 0 := by
  have h := pascal_std s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6
  unfold pas at h ⊢
  simp only [cr_sm_sm, cr_lin, det3_sm_sm_sm, det3_lin, h]
  ring

lemma W_lin (U V Z : V3) (s t : ℝ) :
    lin U V Z (W s t) = lin ⟨U.x+Z.x, U.y+Z.y, U.z+Z.z⟩ ⟨2*V.x, 2*V.y, 2*V.z⟩
      ⟨Z.x-U.x, Z.y-U.y, Z.z-U.z⟩ (Ws s t) := by
  apply V3.ext <;> simp only [lin, W, Ws] <;> ring

theorem pascal_W (U V Z : V3) (c1 c2 c3 c4 c5 c6 s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6 : ℝ) :
    pas (sm c1 (lin U V Z (W s1 t1))) (sm c2 (lin U V Z (W s2 t2))) (sm c3 (lin U V Z (W s3 t3)))
      (sm c4 (lin U V Z (W s4 t4))) (sm c5 (lin U V Z (W s5 t5))) (sm c6 (lin U V Z (W s6 t6))) = 0 := by
  simp only [W_lin]; exact pascal_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma bc (a b u v : V3) : dt a u * dt b v - dt b u * dt a v = dt (cr a b) (cr u v) := by
  simp only [dt, cr]; ring

lemma ne_of_wit (a b u v : V3) (h : dt a u * dt b v - dt b u * dt a v ≠ 0) : cr a b ≠ V0 := by
  intro h0; rw [bc, h0] at h; simp [dt, V0] at h

lemma dt_self_pos (n : V3) (hn : n ≠ V0) : dt n n ≠ 0 := by
  intro h; apply hn
  simp only [dt] at h
  have hx : n.x = 0 := by nlinarith [sq_nonneg n.x, sq_nonneg n.y, sq_nonneg n.z]
  have hy : n.y = 0 := by nlinarith [sq_nonneg n.x, sq_nonneg n.y, sq_nonneg n.z]
  have hz : n.z = 0 := by nlinarith [sq_nonneg n.x, sq_nonneg n.y, sq_nonneg n.z]
  apply V3.ext <;> simp [hx, hy, hz, V0]

lemma key (a c x e : V3) (h1 : dt a x = 0) (h2 : dt c x = 0) (h3 : det3 e a c = 0)
    (hn : cr a c ≠ V0) : dt e x = 0 := by
  have hp := dt_self_pos _ hn
  have : dt e x * dt (cr a c) (cr a c) = 0 := by
    linear_combination (norm := (simp only [det3, dt, cr]; ring)) (dt (cr a c) x) * h3 + dt (cr e (cr a c)) a * h2 - dt (cr e (cr a c)) c * h1
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h hp


lemma crcr1 (a b c : V3) : cr (cr a b) (cr b c) = sm (det3 a b c) b := by
  apply V3.ext <;> simp only [cr, sm, det3, dt] <;> ring
lemma crcr2 (a b c : V3) : cr (cr a b) (cr c a) = sm (-det3 a b c) a := by
  apply V3.ext <;> simp only [cr, sm, det3, dt] <;> ring
lemma dt_cr_det3 (a b c : V3) : dt (cr a b) c = det3 a b c := by
  simp only [cr, det3, dt]; ring
lemma dt_cr_l (a b : V3) : dt a (cr a b) = 0 := by simp only [cr, dt]; ring
lemma dt_cr_r (a b : V3) : dt b (cr a b) = 0 := by simp only [cr, dt]; ring
lemma dt_cr_l' (a b : V3) : dt (cr a b) a = 0 := by simp only [cr, dt]; ring

theorem core (l1 l2 l3 l4 l5 l6 l7 l8 : V3)
    (hP : pas (cr l1 l2) (cr l2 l3) (cr l3 l4) (cr l7 l8) (cr l6 l7) (cr l5 l6) = 0)
    (hBa : pas l4 l2 l7 l8 l6 l3 = 0) (hBc : pas l1 l2 l4 l5 l6 l8 = 0)
    (n1 : det3 l1 l2 l3 ≠ 0) (n2 : det3 l7 l8 l6 ≠ 0) (n3 : det3 l2 l3 l4 ≠ 0)
    (n4 : det3 l6 l7 l5 ≠ 0) (n5 : det3 l3 l4 l7 ≠ 0) (n6 : det3 l8 l2 l7 ≠ 0)
    (n7 : det3 l2 l7 l3 ≠ 0) (n8 : det3 l6 l3 l2 ≠ 0) (n9 : det3 l5 l6 l2 ≠ 0)
    (n10 : det3 l1 l4 l2 ≠ 0) (n11 : det3 l4 l2 l6 ≠ 0) (n12 : det3 l8 l6 l4 ≠ 0) :
    det3 (cr (cr l8 l1) (cr l4 l5)) (cr (cr l1 l2) (cr l5 l6)) (cr (cr l3 l4) (cr l7 l8)) = 0 := by
  -- names
  have s1 : dt (cr (cr l2 l7) (cr l3 l6)) (cr (cr (cr l3 l4) (cr l7 l8)) (cr (cr l5 l6) (cr l1 l2))) = 0 := by
    unfold pas at hP
    rw [crcr1, crcr1, crcr2, crcr2, cr_sm_sm, cr_sm_sm, det3_sm_sm] at hP
    rw [dt_cr_det3]
    have hk : det3 l1 l2 l3 * -det3 l7 l8 l6 * (det3 l2 l3 l4 * -det3 l6 l7 l5) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero n1 (neg_ne_zero.2 n2)) (mul_ne_zero n3 (neg_ne_zero.2 n4))
    rcases mul_eq_zero.1 hP with h | h
    · exact absurd h hk
    · exact h
  have s2 : dt (cr (cr l3 l4) (cr l7 l8)) (cr (cr (cr l3 l4) (cr l7 l8)) (cr (cr l5 l6) (cr l1 l2))) = 0 :=
    dt_cr_l _ _
  have s3 : det3 (cr (cr l4 l2) (cr l8 l6)) (cr (cr l2 l7) (cr l3 l6)) (cr (cr l3 l4) (cr l7 l8)) = 0 := by
    unfold pas at hBa
    have e : ∀ E I a b c d e f : V3, det3 E (cr I (cr a b)) (cr (cr c d) (cr e f))
        = det3 E (cr I (cr b a)) (cr (cr e f) (cr c d)) := by
      intro E I a b c d e f; simp only [det3, dt, cr]; ring
    rw [e]; exact hBa
  have N1 : cr (cr (cr l2 l7) (cr l3 l6)) (cr (cr l3 l4) (cr l7 l8)) ≠ V0 := by
    apply ne_of_wit _ _ (cr l2 l7) (cr l3 l2)
    rw [dt_cr_l']
    have e1 : dt (cr (cr l3 l4) (cr l7 l8)) (cr l2 l7) = -(det3 l3 l4 l7 * det3 l8 l2 l7) := by
      simp only [det3, dt, cr]; ring
    have e2 : dt (cr (cr l2 l7) (cr l3 l6)) (cr l3 l2) = -(det3 l2 l7 l3 * det3 l6 l3 l2) := by
      simp only [det3, dt, cr]; ring
    rw [e1, e2]
    have := mul_ne_zero (mul_ne_zero n5 n6) (mul_ne_zero n7 n8)
    intro h; apply this; linear_combination -h
  have s4 := key _ _ _ _ s1 s2 s3 N1
  have s5 : det3 (cr (cr l4 l5) (cr l8 l1)) (cr (cr l5 l6) (cr l1 l2)) (cr (cr l4 l2) (cr l8 l6)) = 0 := by
    unfold pas at hBc
    have e : ∀ p r a b c d w : V3, det3 w (cr r p) (cr (cr b a) (cr d c))
        = - det3 (cr p r) (cr (cr a b) (cr c d)) w := by
      intro p r a b c d w; simp only [det3, dt, cr]; ring
    rw [e]; simp [hBc]
  have s6 : dt (cr (cr l5 l6) (cr l1 l2)) (cr (cr (cr l3 l4) (cr l7 l8)) (cr (cr l5 l6) (cr l1 l2))) = 0 :=
    dt_cr_r _ _
  have N2 : cr (cr (cr l5 l6) (cr l1 l2)) (cr (cr l4 l2) (cr l8 l6)) ≠ V0 := by
    apply ne_of_wit _ _ (cr l4 l2) (cr l6 l4)
    rw [dt_cr_l']
    have e1 : dt (cr (cr l5 l6) (cr l1 l2)) (cr l4 l2) = det3 l5 l6 l2 * det3 l1 l4 l2 := by
      simp only [det3, dt, cr]; ring
    have e2 : dt (cr (cr l4 l2) (cr l8 l6)) (cr l6 l4) = det3 l4 l2 l6 * det3 l8 l6 l4 := by
      simp only [det3, dt, cr]; ring
    rw [e1, e2]
    have := mul_ne_zero (mul_ne_zero n9 n10) (mul_ne_zero n11 n12)
    intro h; apply this; linear_combination h
  have s7 := key _ _ _ _ s6 s4 s5 N2
  have e : ∀ a b c d e f : V3, det3 (cr a b) (cr c d) (cr e f) = - dt (cr b a) (cr (cr e f) (cr d c)) := by
    intro a b c d e f; simp only [det3, dt, cr]; ring
  rw [e, s7]; ring

def Pt (x y : ℝ) : V3 := ⟨x, y, 1⟩
def Ln (x y : ℝ) : V3 := ⟨x, y, -1⟩

lemma sm_sm (a b : ℝ) (v : V3) : sm a (sm b v) = sm (a*b) v := by
  apply V3.ext <;> simp only [sm] <;> ring

lemma pt_rep (a b c d e f p q : ℝ) (h : p^2 + q^2 = 1) :
    ∃ k s t, Pt (a*p+b*q+e) (c*p+d*q+f) = sm k (lin ⟨a,c,0⟩ ⟨b,d,0⟩ ⟨e,f,1⟩ (W s t)) := by
  by_cases hp : p = -1
  · have hq : q = 0 := by subst hp; nlinarith [sq_nonneg q]
    subst hp hq
    refine ⟨1, 1, 0, ?_⟩
    apply V3.ext <;> simp only [Pt, sm, lin, W] <;> ring
  · have hp' : 1 + p ≠ 0 := fun h' => hp (by linarith)
    refine ⟨1/(2*(1+p)), q, 1+p, ?_⟩
    have hq2 : q^2 = 1 - p^2 := by linarith
    apply V3.ext <;> simp only [Pt, sm, lin, W] <;> field_simp <;> rw [hq2] <;> ring

lemma ln_rep (p q : ℝ) (h : p^2 + q^2 = 1) :
    ∃ k s t, Ln p q = sm k (lin ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,-1⟩ (W s t)) := by
  by_cases hp : p = -1
  · have hq : q = 0 := by subst hp; nlinarith [sq_nonneg q]
    subst hp hq
    refine ⟨1, 1, 0, ?_⟩
    apply V3.ext <;> simp only [Ln, sm, lin, W] <;> ring
  · have hp' : 1 + p ≠ 0 := fun h' => hp (by linarith)
    refine ⟨1/(2*(1+p)), q, 1+p, ?_⟩
    have hq2 : q^2 = 1 - p^2 := by linarith
    apply V3.ext <;> simp only [Ln, sm, lin, W] <;> field_simp <;> rw [hq2] <;> ring

lemma vtx (Bx By ux uy vx vy : ℝ) (h1 : Bx*ux + By*uy = 1) (h2 : Bx*vx + By*vy = 1) :
    cr (Ln ux uy) (Ln vx vy) = sm (ux*vy - uy*vx) (Pt Bx By) := by
  apply V3.ext <;> simp only [cr, Ln, sm, Pt]
  · linear_combination uy*h2 - vy*h1
  · linear_combination vx*h1 - ux*h2
  · ring

lemma circ3 (ax ay bx by_ cx cy : ℝ) (ha : ax^2+ay^2 = 1) (hb : bx^2+by_^2 = 1) (hc : cx^2+cy^2=1)
    (hcr : (bx-ax)*(cy-ay) - (by_-ay)*(cx-ax) = 0) :
    (ax = bx ∧ ay = by_) ∨ (cx = ax ∧ cy = ay) ∨ (cx = bx ∧ cy = by_) := by
  by_cases hab : ax = bx ∧ ay = by_
  · exact Or.inl hab
  right
  have hD : (bx-ax)^2 + (by_-ay)^2 ≠ 0 := by
    intro h0; apply hab
    constructor <;> nlinarith [sq_nonneg (bx-ax), sq_nonneg (by_-ay)]
  set D := (bx-ax)^2 + (by_-ay)^2 with hDdef
  set μ := (cx-ax)*(bx-ax) + (cy-ay)*(by_-ay) with hμ
  have ex : D*(cx-ax) = μ*(bx-ax) := by linear_combination (-(by_-ay))*hcr
  have ey : D*(cy-ay) = μ*(by_-ay) := by linear_combination ((bx-ax))*hcr
  have key : D * (μ*(μ - D)) = 0 := by
    have : D^2*(cx^2+cy^2) = D^2 := by rw [hc]; ring
    have hcx : D*cx = D*ax + μ*(bx-ax) := by linear_combination ex
    have hcy : D*cy = D*ay + μ*(by_-ay) := by linear_combination ey
    have e2 : (D*cx)^2 + (D*cy)^2 = D^2 := by linear_combination this
    rw [hcx, hcy] at e2
    linear_combination e2 - D^2*ha - (μ*D)*hb + (μ*D)*ha + (μ^2 - D*μ)*hDdef
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hD
  rcases mul_eq_zero.1 h with h | h
  · left
    rw [h] at ex ey
    constructor
    · have := mul_eq_zero.1 (show D*(cx-ax) = 0 by linarith)
      rcases this with h' | h'
      · exact absurd h' hD
      · linarith
    · have := mul_eq_zero.1 (show D*(cy-ay) = 0 by linarith)
      rcases this with h' | h'
      · exact absurd h' hD
      · linarith
  · right
    have hμD : μ = D := by linarith
    rw [hμD] at ex ey
    constructor
    · have := mul_eq_zero.1 (show D*(cx-bx) = 0 by linarith)
      rcases this with h' | h'
      · exact absurd h' hD
      · linarith
    · have := mul_eq_zero.1 (show D*(cy-by_) = 0 by linarith)
      rcases this with h' | h'
      · exact absurd h' hD
      · linarith

lemma det3_Ln (ax ay bx by_ cx cy : ℝ) : det3 (Ln ax ay) (Ln bx by_) (Ln cx cy)
    = -((bx-ax)*(cy-ay) - (by_-ay)*(cx-ax)) := by
  simp only [det3, dt, cr, Ln]; ring

lemma ne_add (k : ZMod 8) (a b : ZMod 8) (h : a ≠ b) : k + a ≠ k + b := by
  intro h'; exact h (add_left_cancel h')

theorem step (l : ZMod 8 → V3) (U V Z I1 I2 I3 : V3)
    (hv : ∀ i, ∃ c s t, cr (l i) (l (i+1)) = sm c (lin U V Z (W s t)))
    (hl : ∀ i, ∃ c s t, l i = sm c (lin I1 I2 I3 (W s t)))
    (hn : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (l i) (l j) (l k) ≠ 0) (k : ZMod 8) :
    det3 (cr (cr (l (k+7)) (l (k+0))) (cr (l (k+3)) (l (k+4))))
      (cr (cr (l (k+0)) (l (k+1))) (cr (l (k+4)) (l (k+5))))
      (cr (cr (l (k+2)) (l (k+3))) (cr (l (k+6)) (l (k+7)))) = 0 := by
  have N : ∀ a b c : ZMod 8, a ≠ b → b ≠ c → a ≠ c → det3 (l (k+a)) (l (k+b)) (l (k+c)) ≠ 0 :=
    fun a b c h1 h2 h3 => hn _ _ _ (ne_add k a b h1) (ne_add k b c h2) (ne_add k a c h3)
  apply core
  · obtain ⟨c1, s1, t1, e1⟩ := hv (k+0)
    obtain ⟨c2, s2, t2, e2⟩ := hv (k+1)
    obtain ⟨c3, s3, t3, e3⟩ := hv (k+2)
    obtain ⟨c4, s4, t4, e4⟩ := hv (k+6)
    obtain ⟨c5, s5, t5, e5⟩ := hv (k+5)
    obtain ⟨c6, s6, t6, e6⟩ := hv (k+4)
    rw [show k+0+1 = k+1 by ring] at e1
    rw [show k+1+1 = k+2 by ring] at e2
    rw [show k+2+1 = k+3 by ring] at e3
    rw [show k+6+1 = k+7 by ring] at e4
    rw [show k+5+1 = k+6 by ring] at e5
    rw [show k+4+1 = k+5 by ring] at e6
    rw [e1, e2, e3, e4, e5, e6]; exact pascal_W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨c1, s1, t1, e1⟩ := hl (k+3)
    obtain ⟨c2, s2, t2, e2⟩ := hl (k+1)
    obtain ⟨c3, s3, t3, e3⟩ := hl (k+6)
    obtain ⟨c4, s4, t4, e4⟩ := hl (k+7)
    obtain ⟨c5, s5, t5, e5⟩ := hl (k+5)
    obtain ⟨c6, s6, t6, e6⟩ := hl (k+2)
    rw [e1, e2, e3, e4, e5, e6]; exact pascal_W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · obtain ⟨c1, s1, t1, e1⟩ := hl (k+0)
    obtain ⟨c2, s2, t2, e2⟩ := hl (k+1)
    obtain ⟨c3, s3, t3, e3⟩ := hl (k+3)
    obtain ⟨c4, s4, t4, e4⟩ := hl (k+4)
    obtain ⟨c5, s5, t5, e5⟩ := hl (k+5)
    obtain ⟨c6, s6, t6, e6⟩ := hl (k+7)
    rw [e1, e2, e3, e4, e5, e6]; exact pascal_W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  all_goals exact N _ _ _ (by decide) (by decide) (by decide)

lemma chain {a b c : ℝ} (h1 : 0 < a*b) (h2 : 0 < b*c) : 0 < a*c := by
  by_contra hc; push_neg at hc
  nlinarith [mul_pos h1 h2, mul_self_nonneg b, mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg b)]

lemma rep (Bx By ux uy : ℝ) (hu : ux^2+uy^2=1) (h : Bx*ux+By*uy = 1) :
    Bx = ux - (ux*By - uy*Bx)*uy ∧ By = uy + (ux*By - uy*Bx)*ux := by
  constructor
  · linear_combination ux*h - Bx*hu
  · linear_combination uy*h - By*hu

lemma opp (Bx By ux uy vx vy : ℝ) (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (h1 : Bx*ux+By*uy = 1) (h2 : Bx*vx+By*vy = 1) (hne : ¬ (ux = vx ∧ uy = vy)) :
    (ux*By - uy*Bx) + (vx*By - vy*Bx) = 0 := by
  obtain ⟨a1, a2⟩ := rep Bx By ux uy hu h1
  obtain ⟨b1, b2⟩ := rep Bx By vx vy hv h2
  set α := ux*By - uy*Bx
  set β := vx*By - vy*Bx
  have e : (α - β)*(α + β) = 0 := by
    have q1 : Bx^2 + By^2 = 1 + α^2 := by
      have : (ux - α*uy)^2 + (uy + α*ux)^2 = (1+α^2)*(ux^2+uy^2) := by ring
      rw [← a1, ← a2, hu] at this; linarith
    have q2 : Bx^2 + By^2 = 1 + β^2 := by
      have : (vx - β*vy)^2 + (vy + β*vx)^2 = (1+β^2)*(vx^2+vy^2) := by ring
      rw [← b1, ← b2, hv] at this; linarith
    linear_combination q2 - q1
  rcases mul_eq_zero.1 e with h | h
  · exfalso; apply hne
    have hab : α = β := by linarith
    have ex : ux - vx = α*(uy - vy) := by linear_combination b1 - a1 + vy*hab
    have ey : uy - vy = -α*(ux - vx) := by linear_combination b2 - a2 - vx*hab
    have : (1+α^2)*(ux-vx) = 0 := by linear_combination ex + α*ey
    have hp : (1+α^2) ≠ 0 := by positivity
    have hx : ux - vx = 0 := by
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hp
      · exact h'
    constructor
    · linarith
    · have : uy - vy = 0 := by rw [ey, hx]; ring
      linarith
  · exact h

lemma unit_eq (Bx By ux uy : ℝ) (hu : ux^2+uy^2=1) (hB : Bx^2+By^2 = 1) (h : Bx*ux+By*uy = 1) :
    Bx = ux ∧ By = uy := by
  have : (Bx-ux)^2 + (By-uy)^2 = 0 := by linear_combination hB + hu - 2*h
  constructor <;> nlinarith [sq_nonneg (Bx-ux), sq_nonneg (By-uy)]

theorem no_escape (Bx By ux uy : ZMod 8 → ℝ) (y1 y2 : ℝ)
    (hu : ∀ i, ux i^2 + uy i^2 = 1)
    (h1 : ∀ i, Bx i * ux i + By i * uy i = 1) (h2 : ∀ i, Bx (i+1) * ux i + By (i+1) * uy i = 1)
    (hune : ∀ i, ¬ (ux i = ux (i+1) ∧ uy i = uy (i+1)))
    (hBne : ∀ i, ¬ (Bx i = Bx (i+1) ∧ By i = By (i+1)))
    (ht : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ux i = (1-t)*Bx i + t*Bx (i+1) ∧ uy i = (1-t)*By i + t*By (i+1))
    (hy : ∀ i, (Bx (i+4) * By (i+4+1) - By (i+4) * Bx (i+4+1)) *
        (1 - (y1*ux (i+4) + y2*uy (i+4))) = - (Bx i * By (i+1) - By i * Bx (i+1))) : False := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod 8 → ℝ, ∀ i, τ i = ux i * By (i+1) - uy i * Bx (i+1) := ⟨_, fun i => rfl⟩
  -- cross(u_{i+1}, B_{i+1}) = - τ i
  have hb : ∀ i, ux (i+1) * By (i+1) - uy (i+1) * Bx (i+1) = - τ i := by
    intro i
    have := opp (Bx (i+1)) (By (i+1)) (ux i) (uy i) (ux (i+1)) (uy (i+1)) (hu i) (hu (i+1))
      (h2 i) (h1 (i+1)) (hune i)
    rw [hτ]; linarith
  have hb' : ∀ i, ux i * By i - uy i * Bx i = - τ (i-1) := by
    intro i; have := hb (i-1); rw [show i - 1 + 1 = i by ring] at this; exact this
  -- consecutive τ same sign
  have hpos : ∀ i, 0 < τ (i-1) * τ i := by
    intro i
    obtain ⟨t, t0, t1, tx, ty⟩ := ht i
    have rel : (1-t)*τ (i-1) = t * τ i := by
      have e := hb' i
      rw [hτ i]
      linear_combination (1-t)*e + ux i * ty - uy i * tx
    have tne0 : t ≠ 0 := by
      intro h0; rw [h0] at tx ty
      have hBu : Bx i = ux i ∧ By i = uy i := ⟨by linarith, by linarith⟩
      apply hune (i-1)
      have := h2 (i-1); rw [show i - 1 + 1 = i by ring] at this ⊢
      have hB : Bx i ^2 + By i ^2 = 1 := by rw [hBu.1, hBu.2]; exact hu i
      obtain ⟨e1, e2⟩ := unit_eq _ _ _ _ (hu (i-1)) hB this
      constructor <;> linarith [hBu.1, hBu.2]
    have tne1 : t ≠ 1 := by
      intro h0; rw [h0] at tx ty
      have hBu : Bx (i+1) = ux i ∧ By (i+1) = uy i := ⟨by linarith, by linarith⟩
      apply hune i
      have hB : Bx (i+1) ^2 + By (i+1) ^2 = 1 := by rw [hBu.1, hBu.2]; exact hu i
      obtain ⟨e1, e2⟩ := unit_eq _ _ _ _ (hu (i+1)) hB (h1 (i+1))
      constructor <;> linarith [hBu.1, hBu.2]
    have tp : 0 < t := lt_of_le_of_ne t0 (Ne.symm tne0)
    have tq : 0 < 1 - t := by have := lt_of_le_of_ne t1 tne1; linarith
    have τne : τ i ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at rel
      have hz' : τ (i-1) = 0 := by
        rcases mul_eq_zero.1 rel with h | h
        · linarith
        · exact h
      apply hBne i
      obtain ⟨r1, r2⟩ := rep (Bx i) (By i) (ux i) (uy i) (hu i) (h1 i)
      obtain ⟨r3, r4⟩ := rep (Bx (i+1)) (By (i+1)) (ux i) (uy i) (hu i) (h2 i)
      have e1 := hb' i
      rw [hz'] at e1
      have e2 := hτ i
      rw [hz] at e2
      constructor
      · rw [r1, r3, show ux i * By i - uy i * Bx i = 0 by linarith,
          show ux i * By (i+1) - uy i * Bx (i+1) = 0 by linarith]
      · rw [r2, r4, show ux i * By i - uy i * Bx i = 0 by linarith,
          show ux i * By (i+1) - uy i * Bx (i+1) = 0 by linarith]
    have : (1-t) * (τ (i-1) * τ i) = t * τ i ^ 2 := by linear_combination τ i * rel
    have hsq : 0 < τ i ^ 2 := by positivity
    have : 0 < (1-t) * (τ (i-1) * τ i) := by rw [this]; positivity
    exact pos_of_mul_pos_right this tq.le
  have hp1 : ∀ i, 0 < τ i * τ (i+1) := by
    intro i; have := hpos (i+1); rwa [show i + 1 - 1 = i by ring] at this
  -- all same sign as τ 0
  have hs : ∀ i, 0 < τ 0 * τ i := by
    have q : ∀ a b : ZMod 8, b = a + 1 → 0 < τ a * τ b := fun a b h => h ▸ hp1 a
    have a1 := q 0 1 rfl
    have a2 := chain a1 (q 1 2 rfl)
    have a3 := chain a2 (q 2 3 rfl)
    have a4 := chain a3 (q 3 4 rfl)
    have a5 := chain a4 (q 4 5 rfl)
    have a6 := chain a5 (q 5 6 rfl)
    have a7 := chain a6 (q 6 7 rfl)
    have hsq : 0 < τ 0 * τ 0 := by
      have := hpos 0; have hz : τ 0 ≠ 0 := by intro h; rw [h] at this; simp at this
      exact mul_self_pos.2 hz
    intro i
    have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      revert i; decide
    rcases key with h|h|h|h|h|h|h|h <;> subst h <;> assumption
  set ε := τ 0
  -- κ_i = τ i + τ (i-1)
  have hκ : ∀ i, Bx i * By (i+1) - By i * Bx (i+1) = τ i + τ (i-1) := by
    intro i
    obtain ⟨r1, r2⟩ := rep (Bx i) (By i) (ux i) (uy i) (hu i) (h1 i)
    obtain ⟨r3, r4⟩ := rep (Bx (i+1)) (By (i+1)) (ux i) (uy i) (hu i) (h2 i)
    rw [hb' i] at r1 r2
    rw [← hτ i] at r3 r4
    rw [r1, r2, r3, r4]
    linear_combination (τ i + τ (i-1)) * hu i
  have hκp : ∀ i, 0 < ε * (Bx i * By (i+1) - By i * Bx (i+1)) := by
    intro i; rw [hκ, mul_add]; exact add_pos (hs i) (hs (i-1))
  have hyu : ∀ j, 1 < y1*ux j + y2*uy j := by
    intro j
    have e := hy (j-4)
    rw [show j - 4 + 4 = j by ring] at e
    have p1 := hκp j
    have p2 := hκp (j-4)
    have : ε * (Bx j * By (j+1) - By j * Bx (j+1)) * (1 - (y1*ux j + y2*uy j)) < 0 := by
      rw [mul_assoc, e]; linarith
    by_contra hc; push_neg at hc
    have : 0 ≤ ε * (Bx j * By (j+1) - By j * Bx (j+1)) * (1 - (y1*ux j + y2*uy j)) :=
      mul_nonneg p1.le (by linarith)
    linarith
  -- cross(u_i,u_{i+1}) * τ i = 1 - u_i·u_{i+1}
  have hcr : ∀ i, 0 < ε * (ux i * uy (i+1) - uy i * ux (i+1)) := by
    intro i
    obtain ⟨r3, r4⟩ := rep (Bx (i+1)) (By (i+1)) (ux i) (uy i) (hu i) (h2 i)
    rw [← hτ i] at r3 r4
    have e := h1 (i+1)
    rw [r3, r4] at e
    have hd : 0 < 1 - (ux i * ux (i+1) + uy i * uy (i+1)) := by
      have : 0 < (ux i - ux (i+1))^2 + (uy i - uy (i+1))^2 := by
        by_contra hc; push_neg at hc
        apply hune i
        constructor <;> nlinarith [sq_nonneg (ux i - ux (i+1)), sq_nonneg (uy i - uy (i+1))]
      nlinarith [hu i, hu (i+1)]
    have : 0 < τ i * (ux i * uy (i+1) - uy i * ux (i+1)) := by
      have : τ i * (ux i * uy (i+1) - uy i * ux (i+1)) = 1 - (ux i * ux (i+1) + uy i * uy (i+1)) := by
        linear_combination e
      rw [this]; exact hd
    exact chain (hs i) this
  -- telescoping
  obtain ⟨F, hF⟩ : ∃ F : ZMod 8 → ℝ, ∀ i, F i = (y1*uy i - y2*ux i)/(y1*ux i + y2*uy i) :=
    ⟨_, fun i => rfl⟩
  have hy0 : 0 < y1^2 + y2^2 := by
    by_contra hc; push_neg at hc
    have e1 : y1 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    have e2 : y2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    have := hyu 0; rw [e1, e2] at this; linarith
  have hFi : ∀ i, 0 < ε * (F (i+1) - F i) := by
    intro i
    have d1 := hyu i
    have d2 := hyu (i+1)
    have n1 : y1*ux i + y2*uy i ≠ 0 := by linarith
    have n2 : y1*ux (i+1) + y2*uy (i+1) ≠ 0 := by linarith
    have : F (i+1) - F i = (y1^2+y2^2) * (ux i * uy (i+1) - uy i * ux (i+1)) /
        ((y1*ux i + y2*uy i) * (y1*ux (i+1) + y2*uy (i+1))) := by
      rw [hF, hF, div_sub_div _ _ n2 n1, div_eq_div_iff (mul_ne_zero n2 n1) (mul_ne_zero n1 n2)]; ring
    rw [this, mul_div_assoc', ← mul_assoc, mul_comm ε, mul_assoc]
    apply div_pos (mul_pos hy0 (hcr i)) (mul_pos (by linarith) (by linarith))
  have f0 := hFi 0
  have f1 := hFi 1
  have f2 := hFi 2
  have f3 := hFi 3
  have f4 := hFi 4
  have f5 := hFi 5
  have f6 := hFi 6
  have f7 := hFi 7
  simp only [show (0:ZMod 8) + 1 = 1 from rfl, show (1:ZMod 8) + 1 = 2 from rfl,
    show (2:ZMod 8) + 1 = 3 from rfl, show (3:ZMod 8) + 1 = 4 from rfl,
    show (4:ZMod 8) + 1 = 5 from rfl, show (5:ZMod 8) + 1 = 6 from rfl,
    show (6:ZMod 8) + 1 = 7 from rfl, show (7:ZMod 8) + 1 = 0 from rfl] at f0 f1 f2 f3 f4 f5 f6 f7
  linarith

lemma col3 (x0 y0 x1 y1 x2 y2 ux uy : ℝ) (hu : ux^2+uy^2 = 1)
    (h0 : x0*ux + y0*uy = 1) (h1 : x1*ux + y1*uy = 1) (h2 : x2*ux + y2*uy = 1) :
    (x1-x0)*(y2-y0) - (y1-y0)*(x2-x0) = 0 := by
  linear_combination (-((x1-x0)*(y2-y0) - (y1-y0)*(x2-x0)))*hu
    + (ux*(y2-y0) - uy*(x2-x0))*(h1 - h0) - (ux*(y1-y0) - uy*(x1-x0))*(h2-h0)

lemma det_cancel (a b c d x y : ℝ) (hdet : a*d - b*c ≠ 0) (h1 : a*x + b*y = 0) (h2 : c*x+d*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · have : (a*d-b*c)*x = 0 := by linear_combination d*h1 - b*h2
    rcases mul_eq_zero.1 this with h|h
    · exact absurd h hdet
    · exact h
  · have : (a*d-b*c)*y = 0 := by linear_combination a*h2 - c*h1
    rcases mul_eq_zero.1 this with h|h
    · exact absurd h hdet
    · exact h

lemma mne (Bx By ux uy vx vy : ℝ) (hu : ux^2+uy^2=1) (hv : vx^2+vy^2=1)
    (h1 : Bx*ux+By*uy = 1) (h2 : Bx*vx+By*vy = 1) (hne : ¬ (ux = vx ∧ uy = vy)) :
    ux*vy - uy*vx ≠ 0 := by
  intro hc
  have e : (ux*vx+uy*vy)^2 = 1 := by
    linear_combination (ux^2+uy^2)*hv + hu - hc*(ux*vy - uy*vx)
  have : (ux*vx+uy*vy - 1)*(ux*vx+uy*vy+1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h|h
  · apply hne
    have : (ux-vx)^2 + (uy-vy)^2 = 0 := by linear_combination hu + hv - 2*h
    constructor <;> nlinarith [sq_nonneg (ux-vx), sq_nonneg (uy-vy)]
  · have : (ux+vx)^2 + (uy+vy)^2 = 0 := by linear_combination hu + hv + 2*h
    have ex : vx = -ux := by nlinarith [sq_nonneg (ux+vx), sq_nonneg (uy+vy)]
    have ey : vy = -uy := by nlinarith [sq_nonneg (ux+vx), sq_nonneg (uy+vy)]
    rw [ex, ey] at h2; linarith

lemma refl (px py qx qy dx dy : ℝ) (hp : px^2+py^2 = 1) (hq : qx^2+qy^2 = 1)
    (hne : ¬ (px = qx ∧ py = qy)) (hd : dx^2+dy^2 ≠ 0) (hc : dx*(qy-py) - dy*(qx-px) = 0) :
    qx = px - 2*(px*dx+py*dy)/(dx^2+dy^2)*dx ∧ qy = py - 2*(px*dx+py*dy)/(dx^2+dy^2)*dy := by
  set D := dx^2+dy^2 with hD
  set μ := (qx-px)*dx + (qy-py)*dy with hμ
  have ex : D*(qx-px) = μ*dx := by rw [hD, hμ]; linear_combination (-dy)*hc
  have ey : D*(qy-py) = μ*dy := by rw [hD, hμ]; linear_combination dx*hc
  have key : μ*(μ + 2*(px*dx+py*dy)) = 0 := by
    have : D*(D*(qx^2+qy^2)) = D*D := by rw [hq]; ring
    have hx : D*qx = D*px + μ*dx := by linear_combination ex
    have hy : D*qy = D*py + μ*dy := by linear_combination ey
    have e2 : (D*qx)^2 + (D*qy)^2 = D^2 := by linear_combination this
    rw [hx, hy] at e2
    have e3 : D*(μ*(μ + 2*(px*dx+py*dy))) = 0 := by
      linear_combination e2 - D^2*hp + μ^2*hD
    rcases mul_eq_zero.1 e3 with h|h
    · exact absurd h hd
    · exact h
  rcases mul_eq_zero.1 key with h|h
  · exfalso; apply hne
    rw [h, zero_mul] at ex ey
    constructor
    · rcases mul_eq_zero.1 ex with h'|h'
      · exact absurd h' hd
      · linarith
    · rcases mul_eq_zero.1 ey with h'|h'
      · exact absurd h' hd
      · linarith
  · have hm : μ = -2*(px*dx+py*dy) := by linarith
    rw [hm] at ex ey
    constructor
    · field_simp; linear_combination ex
    · field_simp; linear_combination ey

lemma side (Bx By Cx Cy ux uy x y : ℝ) (hu : ux^2+uy^2=1) (h1 : Bx*ux+By*uy = 1)
    (h2 : Cx*ux+Cy*uy = 1) :
    (Cx-Bx)*(y-By) - (Cy-By)*(x-Bx) = (Bx*Cy - By*Cx)*(1 - (x*ux+y*uy)) := by
  linear_combination (Cy*x - Cx*y)*h1 + (Bx*y - By*x)*h2

lemma sig (a b c d e f p1 p2 q1 q2 z1 z2 d1 d2 : ℝ) (hD : d1^2+d2^2 ≠ 0) :
    let R1 := fun x1 x2 : ℝ => x1 - 2*(x1*d1+x2*d2)/(d1^2+d2^2)*d1
    let R2 := fun x1 x2 : ℝ => x2 - 2*(x1*d1+x2*d2)/(d1^2+d2^2)*d2
    let H1 := fun x1 x2 : ℝ => a*x1+b*x2+e
    let H2 := fun x1 x2 : ℝ => c*x1+d*x2+f
    (H1 (R1 q1 q2) (R2 q1 q2) - H1 (R1 p1 p2) (R2 p1 p2)) *
        (H2 (R1 z1 z2) (R2 z1 z2) - H2 (R1 p1 p2) (R2 p1 p2))
      - (H2 (R1 q1 q2) (R2 q1 q2) - H2 (R1 p1 p2) (R2 p1 p2)) *
        (H1 (R1 z1 z2) (R2 z1 z2) - H1 (R1 p1 p2) (R2 p1 p2))
    = - ((H1 q1 q2 - H1 p1 p2) * (H2 z1 z2 - H2 p1 p2) - (H2 q1 q2 - H2 p1 p2) * (H1 z1 z2 - H1 p1 p2)) := by
  intro R1 R2 H1 H2
  simp only [R1, R2, H1, H2]
  field_simp
  ring

lemma dtN (x0 y0 x1 y1 x y : ℝ) :
    dt (cr (Pt x0 y0) (Pt x1 y1)) (Pt x y) = (x1-x0)*(y-y0) - (y1-y0)*(x-x0) := by
  simp only [dt, cr, Pt]; ring

lemma det3_swap (X a b Z : V3) : det3 X (cr a b) Z = - det3 Z X (cr b a) := by
  simp only [det3, dt, cr]; ring

lemma det3_cyc (X Y Z : V3) : det3 X Y Z = det3 Y Z X := by
  simp only [det3, dt, cr]; ring


lemma ncolB (Bx By px py : ZMod 8 → ℝ) (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0)
    (hp : ∀ i, px i^2+py i^2 = 1) (hBx : ∀ i, Bx i = a*px i + b*py i + e)
    (hBy : ∀ i, By i = c*px i + d*py i + f)
    (hinj : ∀ i j, Bx i = Bx j → By i = By j → i = j) (i j k : ZMod 8) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (Bx j - Bx i)*(By k - By i) - (By j - By i)*(Bx k - Bx i) ≠ 0 := by
  intro h
  have e : (Bx j - Bx i)*(By k - By i) - (By j - By i)*(Bx k - Bx i)
      = (a*d-b*c)*((px j - px i)*(py k - py i) - (py j - py i)*(px k - px i)) := by
    simp only [hBx, hBy]; ring
  rw [e] at h
  have h' := (mul_eq_zero.1 h).resolve_left hdet
  have hb : ∀ m n, px m = px n → py m = py n → m = n := fun m n h1 h2 =>
    hinj m n (by rw [hBx, hBx, h1, h2]) (by rw [hBy, hBy, h1, h2])
  rcases circ3 _ _ _ _ _ _ (hp i) (hp j) (hp k) h' with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact hij (hb _ _ h1 h2)
  · exact hik (hb _ _ h1 h2).symm
  · exact hjk (hb _ _ h1 h2).symm

lemma zfacts : (∀ x : ZMod 8, x ≠ x + 1) ∧ (∀ x : ZMod 8, x + 1 ≠ x + 1 + 1) ∧
    (∀ x : ZMod 8, x ≠ x + 1 + 1) := by decide

lemma uinj (Bx By ux uy : ZMod 8 → ℝ)
    (hncol : ∀ i j k : ZMod 8, i ≠ j → j ≠ k → i ≠ k →
      (Bx j - Bx i)*(By k - By i) - (By j - By i)*(Bx k - Bx i) ≠ 0)
    (hu : ∀ i, ux i^2+uy i^2 = 1)
    (h1 : ∀ i, Bx i * ux i + By i * uy i = 1) (h2 : ∀ i, Bx (i+1) * ux i + By (i+1) * uy i = 1)
    (i j : ZMod 8) (ex : ux i = ux j) (ey : uy i = uy j) : i = j := by
  by_contra hij
  have c1 := col3 (Bx i) (By i) (Bx (i+1)) (By (i+1)) (Bx j) (By j) _ _ (hu i) (h1 i) (h2 i)
    (by rw [ex, ey]; exact h1 j)
  by_cases hj : j = i + 1
  · subst hj
    have c2 := col3 (Bx i) (By i) (Bx (i+1)) (By (i+1)) (Bx (i+1+1)) (By (i+1+1)) _ _ (hu i) (h1 i) (h2 i)
      (by rw [ex, ey]; exact h2 (i+1))
    exact hncol i (i+1) (i+1+1) (zfacts.1 i) (zfacts.2.1 i) (zfacts.2.2 i) c2
  · exact hncol i (i+1) j (zfacts.1 i) (Ne.symm hj) hij c1

lemma zadd (k a b c : ZMod 8) (h : a + b = c) : k + a + b = k + c := by rw [add_assoc, h]
example (k : ZMod 8) : k + 4 + 7 = k + 3 := zadd _ _ _ _ (by decide)

theorem diag (l : ZMod 8 → V3) (U V Z I1 I2 I3 : V3)
    (hv : ∀ i, ∃ c s t, cr (l i) (l (i+1)) = sm c (lin U V Z (W s t)))
    (hl : ∀ i, ∃ c s t, l i = sm c (lin I1 I2 I3 (W s t)))
    (hn : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (l i) (l j) (l k) ≠ 0)
    (Bx By κ : ZMod 8 → ℝ) (hκ : ∀ j, κ j ≠ 0)
    (hV : ∀ j, cr (l (j+7)) (l j) = sm (κ j) (Pt (Bx j) (By j))) (k : ZMod 8) :
    det3 (cr (Pt (Bx k) (By k)) (Pt (Bx (k+4)) (By (k+4))))
      (cr (Pt (Bx (k+1)) (By (k+1))) (Pt (Bx (k+5)) (By (k+5))))
      (cr (Pt (Bx (k+3)) (By (k+3))) (Pt (Bx (k+7)) (By (k+7)))) = 0 := by
  have h := step l U V Z I1 I2 I3 hv hl hn k
  have e0 : cr (l (k+7)) (l (k+0)) = sm (κ k) (Pt (Bx k) (By k)) := by rw [add_zero]; exact hV k
  have e4 : cr (l (k+3)) (l (k+4)) = sm (κ (k+4)) (Pt (Bx (k+4)) (By (k+4))) := by
    rw [← hV (k+4), zadd k 4 7 3 (by decide)]
  have e1 : cr (l (k+0)) (l (k+1)) = sm (κ (k+1)) (Pt (Bx (k+1)) (By (k+1))) := by
    rw [← hV (k+1), zadd k 1 7 0 (by decide)]
  have e5 : cr (l (k+4)) (l (k+5)) = sm (κ (k+5)) (Pt (Bx (k+5)) (By (k+5))) := by
    rw [← hV (k+5), zadd k 5 7 4 (by decide)]
  have e3 : cr (l (k+2)) (l (k+3)) = sm (κ (k+3)) (Pt (Bx (k+3)) (By (k+3))) := by
    rw [← hV (k+3), zadd k 3 7 2 (by decide)]
  have e7 : cr (l (k+6)) (l (k+7)) = sm (κ (k+7)) (Pt (Bx (k+7)) (By (k+7))) := by
    rw [← hV (k+7), zadd k 7 7 6 (by decide)]
  rw [e0, e4, e1, e5, e3, e7, cr_sm_sm, cr_sm_sm, cr_sm_sm, det3_sm_sm_sm] at h
  have hk : κ k * κ (k+4) * (κ (k+1) * κ (k+5)) * (κ (k+3) * κ (k+7)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; exact ⟨⟨⟨hκ _, hκ _⟩, hκ _, hκ _⟩, hκ _, hκ _⟩
  exact (mul_eq_zero.1 h).resolve_left hk

lemma zfacts2 : (∀ x : ZMod 8, x ≠ x + 4) ∧ (∀ x : ZMod 8, x + 7 ≠ x) ∧ (∀ x : ZMod 8, x + 7 + 1 = x) := by
  decide

theorem escape (Bx By ux uy px py : ZMod 8 → ℝ) (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0)
    (hp : ∀ i, px i^2+py i^2 = 1) (hBx : ∀ i, Bx i = a*px i + b*py i + e)
    (hBy : ∀ i, By i = c*px i + d*py i + f)
    (hinj : ∀ i j, Bx i = Bx j → By i = By j → i = j)
    (hu : ∀ i, ux i^2+uy i^2 = 1)
    (h1 : ∀ i, Bx i * ux i + By i * uy i = 1) (h2 : ∀ i, Bx (i+1) * ux i + By (i+1) * uy i = 1)
    (ht : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ux i = (1-t)*Bx i + t*Bx (i+1) ∧ uy i = (1-t)*By i + t*By (i+1))
    (wx wy : ℝ) (hw : ¬(wx = 0 ∧ wy = 0))
    (hpar : ∀ i, (By i - By (i+4))*wx + (Bx (i+4) - Bx i)*wy = 0) : False := by
  have hncol := ncolB Bx By px py a b c d e f hdet hp hBx hBy hinj
  have hui := uinj Bx By ux uy hncol hu h1 h2
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = px 4 - px 0 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = py 4 - py 0 := ⟨_, rfl⟩
  have hpne : ∀ i, ¬(px i = px (i+4) ∧ py i = py (i+4)) := by
    rintro i ⟨q1, q2⟩
    exact zfacts2.1 i (hinj _ _ (by rw [hBx, hBx, q1, q2]) (by rw [hBy, hBy, q1, q2]))
  have hD : d1^2+d2^2 ≠ 0 := by
    intro h0
    have e1 : d1 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    have e2 : d2 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    apply hpne 0
    exact ⟨by rw [show (0:ZMod 8) + 4 = 4 from rfl]; linarith, by rw [show (0:ZMod 8) + 4 = 4 from rfl]; linarith⟩
  have hcross : ∀ i, d1*(py (i+4) - py i) - d2*(px (i+4) - px i) = 0 := by
    intro i
    have p0 := hpar 0
    have pi := hpar i
    rw [show (0:ZMod 8) + 4 = 4 from rfl] at p0
    have ewy : ((Bx (i+4) - Bx i)*(By 4 - By 0) - (By (i+4) - By i)*(Bx 4 - Bx 0))*wy = 0 := by
      linear_combination (By 4 - By 0)*pi - (By (i+4) - By i)*p0
    have ewx : ((Bx (i+4) - Bx i)*(By 4 - By 0) - (By (i+4) - By i)*(Bx 4 - Bx 0))*wx = 0 := by
      linear_combination (Bx 4 - Bx 0)*pi - (Bx (i+4) - Bx i)*p0
    have hc0 : (Bx (i+4) - Bx i)*(By 4 - By 0) - (By (i+4) - By i)*(Bx 4 - Bx 0) = 0 := by
      by_contra hne
      exact hw ⟨(mul_eq_zero.1 ewx).resolve_left hne, (mul_eq_zero.1 ewy).resolve_left hne⟩
    have : (a*d-b*c)*((px (i+4) - px i)*(py 4 - py 0) - (py (i+4) - py i)*(px 4 - px 0)) = 0 := by
      rw [← hc0]; simp only [hBx, hBy]; ring
    have := (mul_eq_zero.1 this).resolve_left hdet
    rw [hd1, hd2]; linear_combination -this
  have hR : ∀ i, px (i+4) = px i - 2*(px i*d1+py i*d2)/(d1^2+d2^2)*d1 ∧
      py (i+4) = py i - 2*(px i*d1+py i*d2)/(d1^2+d2^2)*d2 := fun i =>
    refl (px i) (py i) (px (i+4)) (py (i+4)) d1 d2 (hp i) (hp (i+4)) (hpne i) hD (hcross i)
  obtain ⟨z1, z2, he, hf⟩ : ∃ z1 z2 : ℝ, e = -(a*z1+b*z2) ∧ f = -(c*z1+d*z2) := by
    refine ⟨(b*f - d*e)/(a*d-b*c), (c*e - a*f)/(a*d-b*c), ?_, ?_⟩
    · rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (-e) * mul_inv_cancel₀ hdet
    · rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (-f) * mul_inv_cancel₀ hdet
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = a*(z1 - 2*(z1*d1+z2*d2)/(d1^2+d2^2)*d1)
      + b*(z2 - 2*(z1*d1+z2*d2)/(d1^2+d2^2)*d2) + e := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = c*(z1 - 2*(z1*d1+z2*d2)/(d1^2+d2^2)*d1)
      + d*(z2 - 2*(z1*d1+z2*d2)/(d1^2+d2^2)*d2) + f := ⟨_, rfl⟩
  have hy : ∀ i, (Bx (i+4) * By (i+4+1) - By (i+4) * Bx (i+4+1)) *
      (1 - (y1*ux (i+4) + y2*uy (i+4))) = - (Bx i * By (i+1) - By i * Bx (i+1)) := by
    intro i
    have hs := side (Bx (i+4)) (By (i+4)) (Bx (i+4+1)) (By (i+4+1)) (ux (i+4)) (uy (i+4)) y1 y2
      (hu _) (h1 _) (h2 _)
    rw [← hs]
    have hsg := sig a b c d e f (px i) (py i) (px (i+1)) (py (i+1)) z1 z2 d1 d2 hD
    dsimp only at hsg
    have r0 := hR i
    have r1 := hR (i+1)
    rw [show i+4+1 = i+1+4 by ring]
    rw [hBx (i+4), hBy (i+4), hBx (i+1+4), hBy (i+1+4), r0.1, r0.2, r1.1, r1.2, hBx i, hBy i,
      hBx (i+1), hBy (i+1), hy1, hy2]
    rw [he, hf] at hsg ⊢
    linear_combination hsg
  have hune : ∀ i, ¬ (ux i = ux (i+1) ∧ uy i = uy (i+1)) := fun i ⟨q1, q2⟩ =>
    zfacts.1 i (hui _ _ q1 q2)
  have hBne : ∀ i, ¬ (Bx i = Bx (i+1) ∧ By i = By (i+1)) := fun i ⟨q1, q2⟩ =>
    zfacts.1 i (hinj _ _ q1 q2)
  exact no_escape Bx By ux uy y1 y2 hu h1 h2 hune hBne ht hy

lemma cr_anti (a b : V3) : cr a b = sm (-1) (cr b a) := by
  apply V3.ext <;> simp only [cr, sm] <;> ring

lemma dt_sm2 (a w : V3) (c : ℝ) : dt a (sm c w) = c * dt a w := by simp only [dt, sm]; ring
lemma dt_sm1 (a w : V3) (c : ℝ) : dt (sm c a) w = c * dt a w := by simp only [dt, sm]; ring
lemma det3_sm3 (a b w : V3) (c : ℝ) : det3 a b (sm c w) = c * det3 a b w := by
  simp only [det3, dt, cr, sm]; ring

theorem final (N : ZMod 8 → V3) (hM : ∀ k, det3 (N k) (N (k+1)) (N (k+3)) = 0)
    (hN4 : ∀ j, N (j+4) = sm (-1) (N j)) : ∀ i, dt (N i) (cr (N 0) (N 1)) = 0 := by
  have q0 : dt (N 0) (cr (N 0) (N 1)) = 0 := dt_cr_l _ _
  have q1 : dt (N 1) (cr (N 0) (N 1)) = 0 := dt_cr_r _ _
  have q3 : dt (N 3) (cr (N 0) (N 1)) = 0 := by
    show det3 (N 3) (N 0) (N 1) = 0
    rw [det3_cyc]; exact hM 0
  have q2 : dt (N 2) (cr (N 0) (N 1)) = 0 := by
    have h := hM 1
    rw [show (1:ZMod 8) + 3 = 0 + 4 from rfl, hN4, det3_sm3] at h
    show det3 (N 2) (N 0) (N 1) = 0
    rw [det3_cyc, det3_cyc]
    have : det3 (N 1) (N 2) (N 0) = 0 := by
      have h' : det3 (N 1) (N (1+1)) (N 0) = 0 := by linarith
      exact h'
    exact this
  have sh : ∀ j, dt (N j) (cr (N 0) (N 1)) = 0 → dt (N (j+4)) (cr (N 0) (N 1)) = 0 := by
    intro j h; rw [hN4, dt_sm1, h, mul_zero]
  intro i
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 0 + 4 ∨ i = 1 + 4 ∨ i = 2 + 4 ∨ i = 3 + 4 := by
    revert i; decide
  rcases key with h|h|h|h|h|h|h|h <;> subst h
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact sh _ q0
  · exact sh _ q1
  · exact sh _ q2
  · exact sh _ q3

theorem coord_main (Bx By ux uy px py : ZMod 8 → ℝ) (a b c d e f : ℝ) (hdet : a*d-b*c ≠ 0)
    (hp : ∀ i, px i^2+py i^2 = 1) (hBx : ∀ i, Bx i = a*px i + b*py i + e)
    (hBy : ∀ i, By i = c*px i + d*py i + f)
    (hinj : ∀ i j, Bx i = Bx j → By i = By j → i = j)
    (hu : ∀ i, ux i^2+uy i^2 = 1)
    (h1 : ∀ i, Bx i * ux i + By i * uy i = 1) (h2 : ∀ i, Bx (i+1) * ux i + By (i+1) * uy i = 1)
    (ht : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ux i = (1-t)*Bx i + t*Bx (i+1) ∧ uy i = (1-t)*By i + t*By (i+1)) :
    ∃ O1 O2 : ℝ, ∀ i, (Bx (i+4) - Bx i)*(O2 - By i) - (By (i+4) - By i)*(O1 - Bx i) = 0 := by
  have hncol := ncolB Bx By px py a b c d e f hdet hp hBx hBy hinj
  have hui := uinj Bx By ux uy hncol hu h1 h2
  obtain ⟨l, hl0⟩ : ∃ l : ZMod 8 → V3, ∀ i, l i = Ln (ux i) (uy i) := ⟨_, fun _ => rfl⟩
  have hV : ∀ j, cr (l (j+7)) (l j) = sm (ux (j+7) * uy j - uy (j+7) * ux j) (Pt (Bx j) (By j)) := by
    intro j
    have h' := h2 (j+7); rw [zfacts2.2.2 j] at h'
    rw [hl0, hl0]
    exact vtx _ _ _ _ _ _ h' (h1 j)
  have hκ : ∀ j, ux (j+7) * uy j - uy (j+7) * ux j ≠ 0 := by
    intro j
    have h' := h2 (j+7); rw [zfacts2.2.2 j] at h'
    exact mne _ _ _ _ _ _ (hu _) (hu _) h' (h1 j) (fun ⟨q1,q2⟩ => zfacts2.2.1 j (hui _ _ q1 q2))
  have hv : ∀ i, ∃ c' s t, cr (l i) (l (i+1)) = sm c' (lin ⟨a,c,0⟩ ⟨b,d,0⟩ ⟨e,f,1⟩ (W s t)) := by
    intro i
    obtain ⟨k, s, t, hk⟩ := pt_rep a b c d e f (px (i+1)) (py (i+1)) (hp _)
    refine ⟨(ux i * uy (i+1) - uy i * ux (i+1)) * k, s, t, ?_⟩
    rw [hl0, hl0, vtx _ _ _ _ _ _ (h2 i) (h1 (i+1)), hBx, hBy, hk, sm_sm]
  have hl : ∀ i, ∃ c' s t, l i = sm c' (lin ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,-1⟩ (W s t)) := fun i => by
    rw [hl0]; exact ln_rep _ _ (hu i)
  have hn : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (l i) (l j) (l k) ≠ 0 := by
    intro i j k hij hjk hik h
    rw [hl0, hl0, hl0, det3_Ln] at h
    have h' : (ux j - ux i)*(uy k - uy i) - (uy j - uy i)*(ux k - ux i) = 0 := by linarith
    rcases circ3 _ _ _ _ _ _ (hu i) (hu j) (hu k) h' with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
    · exact hij (hui _ _ q1 q2)
    · exact hik (hui _ _ q1 q2).symm
    · exact hjk (hui _ _ q1 q2).symm
  have hM := diag l _ _ _ _ _ _ hv hl hn Bx By _ hκ hV
  obtain ⟨N, hN⟩ : ∃ N : ZMod 8 → V3, ∀ j, N j = cr (Pt (Bx j) (By j)) (Pt (Bx (j+4)) (By (j+4))) :=
    ⟨_, fun _ => rfl⟩
  have hM' : ∀ k, det3 (N k) (N (k+1)) (N (k+3)) = 0 := by
    intro k; rw [hN, hN, hN, zadd k 1 4 5 (by decide), zadd k 3 4 7 (by decide)]; exact hM k
  have hN4 : ∀ j, N (j+4) = sm (-1) (N j) := by
    intro j; rw [hN, hN, zadd j 4 4 0 (by decide), add_zero, cr_anti]
  have hF := final N hM' hN4
  obtain ⟨w, hw⟩ : ∃ w, w = cr (N 0) (N 1) := ⟨_, rfl⟩
  rw [← hw] at hF
  by_cases hz : w.z = 0
  · exfalso
    apply escape Bx By ux uy px py a b c d e f hdet hp hBx hBy hinj hu h1 h2 ht w.x w.y
    · rintro ⟨q1, q2⟩
      have hw0 : w = V0 := V3.ext q1 q2 hz
      have hne := ne_of_wit (N 0) (N 1) (Pt (Bx 1) (By 1)) (Pt (Bx 0) (By 0)) (by
        rw [hN, hN, dtN, dtN, dtN, dtN]
        have := mul_ne_zero (hncol 0 (0+4) 1 (by decide) (by decide) (by decide))
          (hncol 1 (1+4) 0 (by decide) (by decide) (by decide))
        intro h; apply this; linear_combination h)
      apply hne; rw [← hw]; exact hw0
    · intro i
      have := hF i
      rw [hN] at this
      simp only [dt, cr, Pt, hz] at this
      linear_combination this
  · refine ⟨w.x / w.z, w.y / w.z, fun i => ?_⟩
    rw [← dtN, ← hN]
    have : Pt (w.x/w.z) (w.y/w.z) = sm (1/w.z) w := by
      apply V3.ext <;> simp only [Pt, sm] <;> field_simp
    rw [this, dt_sm2, hF i, mul_zero]

end OMA.P

namespace OMA.Q
abbrev E := EuclideanSpace ℝ (Fin 2)

lemma lm_coord (p q : E) (r : ℝ) (k : Fin 2) :
    (AffineMap.lineMap p q r : E) k = p k + r * (q k - p k) := by
  rw [AffineMap.lineMap_apply]; simp; ring

lemma sph (x : E) : x ∈ Metric.sphere (0:E) 1 ↔ x 0^2 + x 1^2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  constructor
  · intro h1; rw [← h, h1]; norm_num
  · intro h1
    have h2 : ‖x‖^2 = 1 := by rw [h, h1]
    have := norm_nonneg x
    nlinarith

lemma cball (x : E) : x ∈ Metric.closedBall (0:E) 1 ↔ x 0^2 + x 1^2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  have := norm_nonneg x
  constructor
  · intro h1; rw [← h]; nlinarith
  · intro h1; nlinarith

lemma extE (x y : E) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k; fin_cases k
  · exact h0
  · exact h1

lemma mkE (u v : ℝ) : ∃ x : E, x 0 = u ∧ x 1 = v := ⟨!₂[u, v], by simp, by simp⟩

lemma coords (φ : E →ᵃ[ℝ] E) : ∃ a b c d e f : ℝ, ∀ x : E,
    φ x 0 = a*x 0 + b*x 1 + e ∧ φ x 1 = c*x 0 + d*x 1 + f := by
  refine ⟨φ.linear (EuclideanSpace.single 0 1) 0, φ.linear (EuclideanSpace.single 1 1) 0,
    φ.linear (EuclideanSpace.single 0 1) 1, φ.linear (EuclideanSpace.single 1 1) 1, φ 0 0, φ 0 1, ?_⟩
  intro x
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
    apply extE <;> simp
  have h := φ.linearMap_vsub x 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  have h' : φ x = φ.linear x + φ 0 := by rw [h]; abel
  rw [h']
  conv_lhs => rw [hx]
  conv => enter [2, 1]; rw [hx]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  simp
  constructor <;> ring
lemma coordsEq (φ : E ≃ᵃ[ℝ] E) : ∃ a b c d e f : ℝ, (∀ x : E,
    φ x 0 = a*x 0 + b*x 1 + e ∧ φ x 1 = c*x 0 + d*x 1 + f) ∧ a*d - b*c ≠ 0 := by
  obtain ⟨a,b,c,d,e,f,h⟩ := coords φ.toAffineMap
  obtain ⟨a',b',c',d',e',f',h'⟩ := coords φ.symm.toAffineMap
  refine ⟨a,b,c,d,e,f, fun x => h x, ?_⟩
  have key : ∀ x : E, x 0 = a*(a'*x 0 + b'*x 1 + e') + b*(c'*x 0 + d'*x 1 + f') + e ∧
      x 1 = c*(a'*x 0 + b'*x 1 + e') + d*(c'*x 0 + d'*x 1 + f') + f := by
    intro x
    have h1 := h (φ.symm x)
    have h2 := h' x
    simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.apply_symm_apply] at h1 h2
    rw [h2.1, h2.2] at h1
    exact h1
  obtain ⟨z, hz0, hz1⟩ := mkE 0 0
  obtain ⟨u, hu0, hu1⟩ := mkE 1 0
  obtain ⟨v, hv0, hv1⟩ := mkE 0 1
  have k0 := key z
  have k1 := key u
  have k2 := key v
  rw [hz0, hz1] at k0
  rw [hu0, hu1] at k1
  rw [hv0, hv1] at k2
  have m11 : a*a'+b*c' = 1 := by linear_combination -k1.1 + k0.1
  have m21 : c*a'+d*c' = 0 := by linear_combination -k1.2 + k0.2
  have m12 : a*b'+b*d' = 0 := by linear_combination -k2.1 + k0.1
  have m22 : c*b'+d*d' = 1 := by linear_combination -k2.2 + k0.2
  have : (a*d-b*c)*(a'*d'-b'*c') = (a*a'+b*c')*(c*b'+d*d') - (a*b'+b*d')*(c*a'+d*c') := by ring
  rw [m11, m22, m12, m21] at this
  intro hz; rw [hz] at this; norm_num at this

lemma tangent (X Y s : E) (hXY : X ≠ Y) (hs : s ∈ Metric.sphere (0:E) 1) (r : ℝ)
    (hr : AffineMap.lineMap X Y r = s)
    (huniq : ∀ y : E, y ∈ Metric.sphere (0:E) 1 → (∃ r' : ℝ, AffineMap.lineMap X Y r' = y) → y = s) :
    X 0 * s 0 + X 1 * s 1 = 1 ∧ Y 0 * s 0 + Y 1 * s 1 = 1 := by
  have hs0 : s 0 = X 0 + r*(Y 0 - X 0) := by rw [← hr, lm_coord]
  have hs1 : s 1 = X 1 + r*(Y 1 - X 1) := by rw [← hr, lm_coord]
  have hsn := (sph s).1 hs
  have hD : (Y 0 - X 0)^2 + (Y 1 - X 1)^2 ≠ 0 := by
    intro h0
    apply hXY
    apply extE <;> nlinarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ * ((Y 0 - X 0)^2 + (Y 1 - X 1)^2)
      = -2*(s 0 * (Y 0 - X 0) + s 1 * (Y 1 - X 1)) :=
    ⟨-2*(s 0 * (Y 0 - X 0) + s 1 * (Y 1 - X 1))/((Y 0 - X 0)^2 + (Y 1 - X 1)^2), by field_simp⟩
  have e0 : (AffineMap.lineMap X Y (r+ρ) : E) 0 = s 0 + ρ*(Y 0 - X 0) := by rw [lm_coord, hs0]; ring
  have e1 : (AffineMap.lineMap X Y (r+ρ) : E) 1 = s 1 + ρ*(Y 1 - X 1) := by rw [lm_coord, hs1]; ring
  have hsph : (AffineMap.lineMap X Y (r+ρ) : E) ∈ Metric.sphere (0:E) 1 := by
    rw [sph, e0, e1]
    linear_combination hsn + ρ * hρ
  have hy := huniq _ hsph ⟨r+ρ, rfl⟩
  have q0 : ρ*(Y 0 - X 0) = 0 := by
    have := congrArg (fun z : E => z 0) hy; simp only at this; rw [e0] at this; linarith
  have q1 : ρ*(Y 1 - X 1) = 0 := by
    have := congrArg (fun z : E => z 1) hy; simp only at this; rw [e1] at this; linarith
  have hσ : s 0 * (Y 0 - X 0) + s 1 * (Y 1 - X 1) = 0 := by
    linear_combination (1/2:ℝ) * hρ - ((Y 0 - X 0)/2) * q0 - ((Y 1 - X 1)/2) * q1
  constructor
  · have hx0 : X 0 = s 0 - r*(Y 0 - X 0) := by linarith
    have hx1 : X 1 = s 1 - r*(Y 1 - X 1) := by linarith
    rw [hx0, hx1]; linear_combination hsn - r * hσ
  · have hx0 : Y 0 = s 0 + (1-r)*(Y 0 - X 0) := by linarith
    have hx1 : Y 1 = s 1 + (1-r)*(Y 1 - X 1) := by linarith
    rw [hx0, hx1]; linear_combination hsn + (1-r) * hσ

lemma seg (p q : E) (hp : p ∈ Metric.sphere (0:E) 1) (hq : q ∈ Metric.sphere (0:E) 1) (hpq : p ≠ q)
    (r : ℝ) (hw : (AffineMap.lineMap p q r : E) ∈ Metric.closedBall (0:E) 1) : 0 ≤ r ∧ r ≤ 1 := by
  rw [cball, lm_coord, lm_coord] at hw
  rw [sph] at hp hq
  have hD : 0 < (q 0 - p 0)^2 + (q 1 - p 1)^2 := by
    rcases (eq_or_lt_of_le (add_nonneg (sq_nonneg (q 0 - p 0)) (sq_nonneg (q 1 - p 1)))) with h | h
    · exfalso; apply hpq
      apply extE <;> nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    · exact h
  have e : (p 0 + r * (q 0 - p 0)) ^ 2 + (p 1 + r * (q 1 - p 1)) ^ 2
      = 1 - r*(1-r)*((q 0 - p 0)^2 + (q 1 - p 1)^2) := by linear_combination (1-r)*hp + r*hq
  have key : r*(1-r)*((q 0 - p 0)^2 + (q 1 - p 1)^2) ≥ 0 := by linarith
  have : 0 ≤ r*(1-r) := by
    by_contra hc; push_neg at hc; nlinarith
  constructor <;> nlinarith

lemma online (X Y O : E) (hXY : X ≠ Y)
    (h : (Y 0 - X 0)*(O 1 - X 1) - (Y 1 - X 1)*(O 0 - X 0) = 0) :
    ∃ r : ℝ, AffineMap.lineMap X Y r = O := by
  have hD : (Y 0 - X 0)^2 + (Y 1 - X 1)^2 ≠ 0 := by
    intro h0
    apply hXY
    apply extE <;> nlinarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
  refine ⟨((O 0 - X 0)*(Y 0 - X 0) + (O 1 - X 1)*(Y 1 - X 1))/((Y 0 - X 0)^2 + (Y 1 - X 1)^2), ?_⟩
  apply extE <;> rw [lm_coord] <;> field_simp
  · linear_combination (Y 1 - X 1) * h
  · linear_combination -(Y 0 - X 0) * h

end OMA.Q

open OMA.P OMA.Q in
theorem OMA.solution : type_of% @OMA.S_mo_393569.main := by
  intro f g A hA hAs hconv htan
  obtain ⟨a, b, c, d, e, f', hψ, hdet⟩ := coordsEq (f.trans g.symm)
  have hp_mem : ∀ i, f.symm (A i) ∈ Metric.sphere (0:E) 1 := by
    intro i; obtain ⟨s, hs, hsA⟩ := hAs i; rw [← hsA, f.symm_apply_apply]; exact hs
  have hPψ : ∀ i, g.symm (A i) = (f.trans g.symm) (f.symm (A i)) := by
    intro i; simp [AffineEquiv.trans_apply]
  have hsub : convexHull ℝ (Set.range A) ⊆ f '' Metric.closedBall (0:E) 1 := by
    apply convexHull_min
    · rintro _ ⟨j, rfl⟩
      obtain ⟨s', hs', h'⟩ := hAs j
      exact ⟨s', Metric.sphere_subset_closedBall hs', h'⟩
    · exact Convex.affine_image f.toAffineMap (convex_closedBall 0 1)
  have htan' : ∀ i, ∃ s : E, s ∈ Metric.sphere (0:E) 1 ∧
      (g.symm (A i) 0 * s 0 + g.symm (A i) 1 * s 1 = 1 ∧
       g.symm (A (i+1)) 0 * s 0 + g.symm (A (i+1)) 1 * s 1 = 1) ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s 0 = (1-t) * g.symm (A i) 0 + t * g.symm (A (i+1)) 0 ∧
        s 1 = (1-t) * g.symm (A i) 1 + t * g.symm (A (i+1)) 1 := by
    intro i
    obtain ⟨q, ⟨hql, hqs⟩, huniq⟩ := htan i
    obtain ⟨s, hs, rfl⟩ := hqs
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hql
    have hr' : AffineMap.lineMap (g.symm (A i)) (g.symm (A (i+1))) r = s := by
      rw [← AffineEquiv.apply_lineMap, hr, g.symm_apply_apply]
    have hne : g.symm (A i) ≠ g.symm (A (i+1)) := fun h => zfacts.1 i (hA (g.symm.injective h))
    have hT := tangent _ _ s hne hs r hr' (by
      rintro y hy ⟨r', hr''⟩
      have := huniq (g y) ⟨by
        rw [← hr'', AffineEquiv.apply_lineMap, g.apply_symm_apply, g.apply_symm_apply]
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _, ⟨y, hy, rfl⟩⟩
      exact g.injective this)
    refine ⟨s, hs, hT, r, ?_⟩
    obtain ⟨w, hw, hfw⟩ := hsub (hconv ⟨s, hs, rfl⟩)
    have hw' : (AffineMap.lineMap (f.symm (A i)) (f.symm (A (i+1))) r : E)
        ∈ Metric.closedBall (0:E) 1 := by
      rw [← AffineEquiv.apply_lineMap, hr, ← hfw, f.symm_apply_apply]; exact hw
    have hne2 : f.symm (A i) ≠ f.symm (A (i+1)) := fun h => zfacts.1 i (hA (f.symm.injective h))
    obtain ⟨t0, t1⟩ := seg _ _ (hp_mem i) (hp_mem (i+1)) hne2 r hw'
    refine ⟨t0, t1, ?_, ?_⟩
    · rw [← hr', lm_coord]; ring
    · rw [← hr', lm_coord]; ring
  choose s hs hT ht using htan'
  obtain ⟨O1, O2, hO⟩ := coord_main (fun i => g.symm (A i) 0) (fun i => g.symm (A i) 1)
    (fun i => s i 0) (fun i => s i 1) (fun i => f.symm (A i) 0) (fun i => f.symm (A i) 1)
    a b c d e f' hdet (fun i => (sph _).1 (hp_mem i))
    (fun i => by simp only; rw [hPψ]; exact (hψ _).1)
    (fun i => by simp only; rw [hPψ]; exact (hψ _).2)
    (fun i j h0 h1 => hA (g.symm.injective (extE _ _ h0 h1)))
    (fun i => (sph _).1 (hs i)) (fun i => (hT i).1) (fun i => (hT i).2) ht
  obtain ⟨O', h0, h1⟩ := mkE O1 O2
  refine ⟨g O', fun i => ?_⟩
  have hne : g.symm (A i) ≠ g.symm (A (i+4)) := fun h => zfacts2.1 i (hA (g.symm.injective h))
  obtain ⟨r, hr⟩ := online _ _ O' hne (by rw [h0, h1]; exact hO i)
  rw [← hr, AffineEquiv.apply_lineMap, g.apply_symm_apply, g.apply_symm_apply]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
