import OMAStatements.S_mo_272271
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_272271

structure Frame (n m : Pt) (σ : ℝ) : Prop where
  nn : dot n n = 1
  mm : dot m m = 1
  nm : dot n m = -σ
  sq : σ = 1/2 ∨ σ = -1/2
  d1 : n.1^2 + m.1^2 + 2*σ*n.1*m.1 = 3/4
  d2 : n.2^2 + m.2^2 + 2*σ*n.2*m.2 = 3/4
  d3 : n.1*n.2 + m.1*m.2 + σ*(m.2*n.1+n.2*m.1) = 0

theorem Frame.swap {n m : Pt} {σ : ℝ} (F : Frame n m σ) : Frame m n σ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := F
  unfold dot at *
  refine ⟨b, a, ?_, d, ?_, ?_, ?_⟩ <;> (try unfold dot) <;> linarith

theorem Frame.s2 {n m : Pt} {σ : ℝ} (F : Frame n m σ) : σ^2 = 1/4 := by
  rcases F.sq with h | h <;> rw [h] <;> norm_num

def Reg (n m : Pt) (I J : Set ℝ) : Set Pt := {p | dot n p ∈ I ∧ dot m p ∈ J}

theorem Reg_swap (n m : Pt) (I J : Set ℝ) : Reg n m I J = Reg m n J I := by
  ext p; exact and_comm

noncomputable def pt (n m : Pt) (σ x y : ℝ) : Pt :=
  (4/3*((x+σ*y)*n.1+(y+σ*x)*m.1), 4/3*((x+σ*y)*n.2+(y+σ*x)*m.2))

theorem pt_n {n m : Pt} {σ : ℝ} (F : Frame n m σ) (x y : ℝ) : dot n (pt n m σ x y) = x := by
  have h1 := F.nn; have h3 := F.nm; have h4 := F.s2
  unfold dot at *; unfold pt
  linear_combination 4/3*(x+σ*y)*h1 + 4/3*(y+σ*x)*h3 - 4/3*x*h4

theorem pt_m {n m : Pt} {σ : ℝ} (F : Frame n m σ) (x y : ℝ) : dot m (pt n m σ x y) = y := by
  have h1 := F.mm; have h3 := F.nm; have h4 := F.s2
  unfold dot at *; unfold pt
  linear_combination 4/3*(y+σ*x)*h1 + 4/3*(x+σ*y)*h3 - 4/3*y*h4

theorem pt_eq {n m : Pt} {σ : ℝ} (F : Frame n m σ) (p : Pt) :
    p = pt n m σ (dot n p) (dot m p) := by
  have h1 := F.d1; have h2 := F.d2; have h3 := F.d3
  unfold dot pt
  ext
  · dsimp only
    linear_combination -4/3*p.1*h1 - 4/3*p.2*h3
  · dsimp only
    linear_combination -4/3*p.2*h2 - 4/3*p.1*h3

theorem dot_add (n p v : Pt) (t : ℝ) : dot n (p.1 + t*v.1, p.2+t*v.2) = dot n p + t * dot n v := by
  unfold dot; ring

theorem front {n : Pt} (hn : dot n n = 1) {R : Set Pt} {q : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hq : q ∈ R) (h : ∀ r ∈ R, s * dot n q ≤ s * dot n r) : q ∈ frontier R := by
  refine ⟨subset_closure hq, fun hi => ?_⟩
  have hc : Continuous (fun t : ℝ => ((q.1 + t*n.1, q.2 + t*n.2) : Pt)) := by fun_prop
  have ho := (isOpen_interior (s := R)).preimage hc
  have h0 : (0:ℝ) ∈ (fun t : ℝ => ((q.1 + t*n.1, q.2 + t*n.2) : Pt)) ⁻¹' interior R := by
    simpa using hi
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.1 ho 0 h0
  have hm : (-s*(ε/2)) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith
  have h2 := h _ (interior_subset (hb hm))
  rw [dot_add, hn] at h2
  rcases hs with h | h <;> rw [h] at h2 <;> linarith

def End (I : Set ℝ) (s a : ℝ) : Prop :=
  (s = 1 ∨ s = -1) ∧ (∀ x ∈ I, s*a ≤ s*x) ∧ ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ δ → a + s*t ∈ I

theorem corner {n m : Pt} {σ : ℝ} (F : Frame n m σ) {I J : Set ℝ} {s t a b : ℝ}
    (hI : End I s a) (hJ : End J t b) :
    IsCornerWith (Reg n m I J) (pt n m σ a b) (s*t*σ) := by
  obtain ⟨hs, hI1, δ₁, hδ₁, hI2⟩ := hI
  obtain ⟨ht, hJ1, δ₂, hδ₂, hJ2⟩ := hJ
  have hpn := pt_n F a b
  have hpm := pt_m F a b
  set p := pt n m σ a b
  have haI : a ∈ I := by simpa using hI2 0 le_rfl hδ₁.le
  have hbJ : b ∈ J := by simpa using hJ2 0 le_rfl hδ₂.le
  have s2 : s^2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have t2 : t^2 = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  obtain ⟨h, h0, h1, hh⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h^2 = 3/4 :=
    ⟨Real.sqrt (3/4), by positivity, Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩,
      Real.sq_sqrt (by norm_num)⟩
  have q1 := F.nn; have q2 := F.mm; have q3 := F.nm; have q4 := F.s2
  obtain ⟨e, he⟩ : ∃ e : Pt, e = (t*(4/3*h)*(m.1+σ*n.1), t*(4/3*h)*(m.2+σ*n.2)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Pt, f = (s*(4/3*h)*(n.1+σ*m.1), s*(4/3*h)*(n.2+σ*m.2)) := ⟨_, rfl⟩
  have ne : dot n e = 0 := by
    rw [he]; unfold dot at *
    linear_combination t*(4/3*h)*(q3 + σ*q1)
  have mf : dot m f = 0 := by
    rw [hf]; unfold dot at *
    linear_combination s*(4/3*h)*(q3 + σ*q2)
  have me : dot m e = t*h := by
    rw [he]; unfold dot at *
    linear_combination t*(4/3*h)*(q2 + σ*q3 - q4)
  have nf : dot n f = s*h := by
    rw [hf]; unfold dot at *
    linear_combination s*(4/3*h)*(q1 + σ*q3 - q4)
  have ee : dot e e = 1 := by
    have : dot e e = t*(4/3*h)*(dot m e + σ*dot n e) := by
      nth_rw 1 [he]; unfold dot; ring
    rw [this, me, ne]; linear_combination (4/3*h^2)*t2 + 4/3*hh
  have ff : dot f f = 1 := by
    have : dot f f = s*(4/3*h)*(dot n f + σ*dot m f) := by
      nth_rw 1 [hf]; unfold dot; ring
    rw [this, nf, mf]; linear_combination (4/3*h^2)*s2 + 4/3*hh
  have ef : dot e f = s*t*σ := by
    have : dot e f = t*(4/3*h)*(dot m f + σ*dot n f) := by
      nth_rw 1 [he]; unfold dot; ring
    rw [this, nf, mf]; linear_combination (4/3*s*t*σ)*hh
  have cc : (s*t*σ)^2 = 1/4 := by
    rw [mul_pow, mul_pow, s2, t2, q4]; norm_num
  refine ⟨⟨by rw [hpn]; exact haI, by rw [hpm]; exact hbJ⟩, ?_, e, f, ee, ff, ?_, ?_, ef,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  · intro v hv1 hv2
    have a1 : ∀ w : Pt, dot w (p.1+v.1, p.2+v.2) = dot w p + dot w v := by
      intro w; unfold dot; ring
    have a2 : ∀ w : Pt, dot w (p.1-v.1, p.2-v.2) = dot w p - dot w v := by
      intro w; unfold dot; ring
    obtain ⟨b1, b2⟩ := hv1
    obtain ⟨b3, b4⟩ := hv2
    rw [a1] at b1 b2
    rw [a2] at b3 b4
    rw [hpn] at b1 b3
    rw [hpm] at b2 b4
    have c1 := hI1 _ b1; have c2 := hI1 _ b3
    have c3 := hJ1 _ b2; have c4 := hJ1 _ b4
    have z1 : dot n v = 0 := by rcases hs with h | h <;> rw [h] at c1 c2 <;> linarith
    have z2 : dot m v = 0 := by rcases ht with h | h <;> rw [h] at c3 c4 <;> linarith
    rw [pt_eq F v, z1, z2]; simp [pt]
  · intro hc; rw [hc, ff] at ef; rw [← ef] at cc; norm_num at cc
  · intro hc
    have : dot e f = - dot f f := by rw [hc]; unfold dot; ring
    rw [this, ff] at ef; rw [← ef] at cc; norm_num at cc
  · intro τ h2 h3
    have l1 := le_trans h3 (min_le_left _ _)
    have l2 := le_trans h3 (min_le_right _ _)
    have k0 : 0 ≤ h*τ := by positivity
    have k1 : h*τ ≤ τ := by nlinarith
    have r1 : dot n (p.1+τ*e.1, p.2+τ*e.2) = a := by rw [dot_add, ne, hpn]; ring
    have r2 : dot m (p.1+τ*e.1, p.2+τ*e.2) = b + t*(h*τ) := by rw [dot_add, me, hpm]; ring
    have r3 : dot m (p.1+τ*f.1, p.2+τ*f.2) = b := by rw [dot_add, mf, hpm]; ring
    have r4 : dot n (p.1+τ*f.1, p.2+τ*f.2) = a + s*(h*τ) := by rw [dot_add, nf, hpn]; ring
    constructor
    · refine front q1 hs ⟨by rw [r1]; exact haI, by rw [r2]; exact hJ2 _ k0 (by linarith)⟩ ?_
      intro r hr; rw [r1]; exact hI1 _ hr.1
    · refine front q2 ht ⟨by rw [r4]; exact hI2 _ k0 (by linarith), by rw [r3]; exact hbJ⟩ ?_
      intro r hr; rw [r3]; exact hJ1 _ hr.2

def Mid (I : Set ℝ) (x : ℝ) : Prop := ∃ δ > 0, x - δ ∈ I ∧ x + δ ∈ I

theorem not_mid {n m : Pt} {σ : ℝ} (F : Frame n m σ) {I J : Set ℝ} {p : Pt}
    (h : IsCorner (Reg n m I J) p) : dot n p ∈ I ∧ dot m p ∈ J ∧ ¬ Mid I (dot n p) := by
  obtain ⟨c, h1, h2, -⟩ := h
  refine ⟨h1.1, h1.2, ?_⟩
  rintro ⟨δ, hd, h3, h4⟩
  have e1 := pt_n F δ 0
  have e2 := pt_m F δ 0
  have a1 : ∀ w v : Pt, dot w (p.1+v.1, p.2+v.2) = dot w p + dot w v := by
    intro w v; unfold dot; ring
  have a2 : ∀ w v : Pt, dot w (p.1-v.1, p.2-v.2) = dot w p - dot w v := by
    intro w v; unfold dot; ring
  have := h2 (pt n m σ δ 0)
    ⟨by rw [a1, e1]; exact h4, by rw [a1, e2, add_zero]; exact h1.2⟩
    ⟨by rw [a2, e1]; exact h3, by rw [a2, e2, sub_zero]; exact h1.2⟩
  rw [this] at e1
  simp [dot] at e1
  linarith

theorem not_mid' {n m : Pt} {σ : ℝ} (F : Frame n m σ) {I J : Set ℝ} {p : Pt}
    (h : IsCorner (Reg n m I J) p) : ¬ Mid J (dot m p) := by
  rw [Reg_swap] at h
  exact (not_mid F.swap h).2.2

def Unb (J : Set ℝ) : Prop := ∀ K : ℝ, ∃ y ∈ J, K < |y|

theorem comp_le {n : Pt} (h : dot n n = 1) : |n.1| ≤ 1 ∧ |n.2| ≤ 1 := by
  unfold dot at h
  constructor <;> apply abs_le_one_iff_mul_self_le_one.2 <;> nlinarith [mul_self_nonneg n.1, mul_self_nonneg n.2]

theorem unbdd {n m : Pt} {σ : ℝ} (F : Frame n m σ) {I J : Set ℝ} {x : ℝ} (hx : x ∈ I)
    (hJ : Unb J) : ¬ IsBoundedPt (Reg n m I J) := by
  rintro ⟨M, hM⟩
  obtain ⟨y, hy, hl⟩ := hJ (2*M)
  have e1 := pt_n F x y
  have e2 := pt_m F x y
  obtain ⟨h1, h2⟩ := hM (pt n m σ x y) ⟨by rw [e1]; exact hx, by rw [e2]; exact hy⟩
  obtain ⟨c1, c2⟩ := comp_le F.mm
  rw [← e2] at hl
  unfold dot at hl
  have := abs_add_le (m.1 * (pt n m σ x y).1) (m.2 * (pt n m σ x y).2)
  rw [abs_mul, abs_mul] at this
  nlinarith [abs_nonneg (pt n m σ x y).1, abs_nonneg (pt n m σ x y).2]

theorem bdd {n m : Pt} {σ : ℝ} (F : Frame n m σ) (a b c d : ℝ) :
    IsBoundedPt (Reg n m (Set.Icc a b) (Set.Icc c d)) := by
  obtain ⟨n1, n2⟩ := comp_le F.nn
  obtain ⟨m1, m2⟩ := comp_le F.mm
  have hσ : |σ| ≤ 1 := by rcases F.sq with h | h <;> rw [h, abs_le] <;> norm_num
  have key : ∀ x y u v X Y : ℝ, |x| ≤ X → |y| ≤ Y → |u| ≤ 1 → |v| ≤ 1 →
      |4/3*((x+σ*y)*u+(y+σ*x)*v)| ≤ 4*(X+Y) := by
    intro x y u v X Y hx hy hu hv
    have g1 : |x+σ*y| ≤ X+Y := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; nlinarith [abs_nonneg y]
    have g2 : |y+σ*x| ≤ X+Y := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; nlinarith [abs_nonneg x]
    have g3 := abs_add_le ((x+σ*y)*u) ((y+σ*x)*v)
    rw [abs_mul (x+σ*y), abs_mul (y+σ*x)] at g3
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4/3)]
    nlinarith [abs_nonneg (x+σ*y), abs_nonneg (y+σ*x)]
  refine ⟨4*((|a|+|b|)+(|c|+|d|)), ?_⟩
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have k : ∀ x a b : ℝ, a ≤ x → x ≤ b → |x| ≤ |a|+|b| := by
    intro x a b h1 h2
    rw [abs_le]; constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  rw [pt_eq F p]
  exact ⟨key _ _ _ _ _ _ (k _ _ _ h1 h2) (k _ _ _ h3 h4) n1 m1,
    key _ _ _ _ _ _ (k _ _ _ h1 h2) (k _ _ _ h3 h4) n2 m2⟩

/-- the only non-mid point -/
def Only (I : Set ℝ) (a : ℝ) : Prop := ∀ x ∈ I, ¬ Mid I x → x = a

theorem End.mem {I : Set ℝ} {s a : ℝ} (h : End I s a) : a ∈ I := by
  obtain ⟨-, -, δ, hd, h⟩ := h
  simpa using h 0 le_rfl hd.le

theorem sector {n m : Pt} {σ : ℝ} (F : Frame n m σ) {I J : Set ℝ} {s t a b : ℝ}
    (hI : End I s a) (hJ : End J t b) (oI : Only I a) (oJ : Only J b) (hu : Unb J) :
    IsSector60 (Reg n m I J) ∨ IsSector120 (Reg n m I J) := by
  have hc := corner F hI hJ
  have hiff : ∀ p, IsCorner (Reg n m I J) p ↔ p = pt n m σ a b := by
    intro p
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := not_mid F h
      rw [pt_eq F p, oI _ h1 h3, oJ _ h2 (not_mid' F h)]
    · rintro rfl; exact ⟨_, hc⟩
  have hv : s*t*σ = 1/2 ∨ s*t*σ = -1/2 := by
    rcases hI.1 with h | h <;> rcases hJ.1 with h' | h' <;> rcases F.sq with h'' | h'' <;>
      rw [h, h', h''] <;> norm_num
  rcases hv with h | h <;> rw [h] at hc
  · exact Or.inl ⟨unbdd F hI.mem hu, _, hiff, hc⟩
  · exact Or.inr ⟨unbdd F hI.mem hu, _, hiff, hc⟩

theorem icc_lo {a b : ℝ} (h : a < b) : End (Set.Icc a b) 1 a :=
  ⟨Or.inl rfl, fun x hx => by linarith [hx.1], b - a, by linarith,
    fun t h1 h2 => ⟨by linarith, by linarith⟩⟩
theorem icc_hi {a b : ℝ} (h : a < b) : End (Set.Icc a b) (-1) b :=
  ⟨Or.inr rfl, fun x hx => by linarith [hx.2], b - a, by linarith,
    fun t h1 h2 => ⟨by linarith, by linarith⟩⟩
theorem ici_lo (a : ℝ) : End (Set.Ici a) 1 a :=
  ⟨Or.inl rfl, fun x hx => by linarith [Set.mem_Ici.1 hx], 1, by norm_num,
    fun t h1 h2 => Set.mem_Ici.2 (by linarith)⟩
theorem iic_hi (a : ℝ) : End (Set.Iic a) (-1) a :=
  ⟨Or.inr rfl, fun x hx => by linarith [Set.mem_Iic.1 hx], 1, by norm_num,
    fun t h1 h2 => Set.mem_Iic.2 (by linarith)⟩
theorem ici_only (a : ℝ) : Only (Set.Ici a) a := by
  intro x hx h
  by_contra hne
  have : a < x := lt_of_le_of_ne hx (Ne.symm hne)
  exact h ⟨x - a, by linarith, Set.mem_Ici.2 (by linarith), Set.mem_Ici.2 (by linarith)⟩
theorem iic_only (a : ℝ) : Only (Set.Iic a) a := by
  intro x hx h
  by_contra hne
  have : x < a := lt_of_le_of_ne hx hne
  exact h ⟨a - x, by linarith, Set.mem_Iic.2 (by linarith), Set.mem_Iic.2 (by linarith)⟩
theorem icc_only {a b x : ℝ} (hx : x ∈ Set.Icc a b) (h : ¬ Mid (Set.Icc a b) x) :
    x = a ∨ x = b := by
  by_contra hne
  push Not at hne
  have h1 : a < x := lt_of_le_of_ne hx.1 (Ne.symm hne.1)
  have h2 : x < b := lt_of_le_of_ne hx.2 hne.2
  refine h ⟨min (x-a) (b-x), lt_min (by linarith) (by linarith), ?_, ?_⟩ <;>
    constructor <;> linarith [min_le_left (x-a) (b-x), min_le_right (x-a) (b-x),
      lt_min (show 0 < x-a by linarith) (show 0 < b-x by linarith)]
theorem ici_unb (a : ℝ) : Unb (Set.Ici a) := fun K =>
  ⟨|a|+|K|+1, Set.mem_Ici.2 (by linarith [le_abs_self a, abs_nonneg K]),
    lt_of_lt_of_le (by linarith [le_abs_self K, abs_nonneg a]) (le_abs_self _)⟩
theorem iic_unb (a : ℝ) : Unb (Set.Iic a) := fun K =>
  ⟨-(|a|+|K|+1), Set.mem_Iic.2 (by linarith [neg_abs_le a, abs_nonneg K]), by
    rw [abs_neg]
    exact lt_of_lt_of_le (by linarith [le_abs_self K, abs_nonneg a]) (le_abs_self _)⟩

theorem pt_ne {n m : Pt} {σ : ℝ} (F : Frame n m σ) {x y x' y' : ℝ} (h : x ≠ x' ∨ y ≠ y') :
    pt n m σ x y ≠ pt n m σ x' y' := by
  intro he
  have h1 := pt_n F x y
  have h2 := pt_m F x y
  rw [he, pt_n F] at h1
  rw [he, pt_m F] at h2
  rcases h with h | h
  · exact h h1.symm
  · exact h h2.symm

theorem half {n m : Pt} {σ : ℝ} (F : Frame n m σ) {J : Set ℝ} {t a b c : ℝ} (hab : a < b)
    (hJ : End J t c) (oJ : Only J c) (hu : Unb J) :
    IsHalfStrip (Reg n m (Set.Icc a b) J) := by
  have c1 := corner F (icc_lo hab) hJ
  have c2 := corner F (icc_hi hab) hJ
  have hiff : ∀ p, IsCorner (Reg n m (Set.Icc a b) J) p ↔
      p = pt n m σ a c ∨ p = pt n m σ b c := by
    intro p
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := not_mid F h
      have h4 := oJ _ h2 (not_mid' F h)
      rcases icc_only h1 h3 with h5 | h5
      · left; rw [pt_eq F p, h4, h5]
      · right; rw [pt_eq F p, h4, h5]
    · rintro (rfl | rfl)
      · exact ⟨_, c1⟩
      · exact ⟨_, c2⟩
  have hub := unbdd F (icc_lo hab).mem hu
  have hv : (1*t*σ = 1/2 ∧ -1*t*σ = -1/2) ∨ (1*t*σ = -1/2 ∧ -1*t*σ = 1/2) := by
    rcases hJ.1 with h' | h' <;> rcases F.sq with h'' | h'' <;>
      rw [h', h''] <;> norm_num
  rcases hv with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at c1 <;> rw [e2] at c2
  · exact ⟨hub, _, _, pt_ne F (Or.inl hab.ne), hiff, c1, c2⟩
  · exact ⟨hub, _, _, pt_ne F (Or.inl hab.ne'), fun p => (hiff p).trans or_comm, c2, c1⟩

theorem para {n m : Pt} {σ : ℝ} (F : Frame n m σ) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsParallelogram (Reg n m (Set.Icc a b) (Set.Icc c d)) := by
  have c1 := corner F (icc_lo hab) (icc_lo hcd)
  have c2 := corner F (icc_hi hab) (icc_hi hcd)
  have c3 := corner F (icc_lo hab) (icc_hi hcd)
  have c4 := corner F (icc_hi hab) (icc_lo hcd)
  have hiff : ∀ p, IsCorner (Reg n m (Set.Icc a b) (Set.Icc c d)) p ↔
      p = pt n m σ a c ∨ p = pt n m σ b d ∨ p = pt n m σ a d ∨ p = pt n m σ b c := by
    intro p
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := not_mid F h
      have h0 := pt_eq F p
      rcases icc_only h1 h3 with h5 | h5 <;> rcases icc_only h2 (not_mid' F h) with h4 | h4 <;>
        rw [h4, h5] at h0 <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, c1⟩
      · exact ⟨_, c2⟩
      · exact ⟨_, c3⟩
      · exact ⟨_, c4⟩
  have n1 := hab.ne
  have n2 := hcd.ne
  have n3 := hab.ne'
  have n4 := hcd.ne'
  refine ⟨bdd F a b c d, ?_⟩
  rcases F.sq with h | h
  · refine ⟨_, _, _, _, pt_ne F (Or.inl n1), pt_ne F (Or.inr n2), pt_ne F (Or.inl n1),
      pt_ne F (Or.inl n3), pt_ne F (Or.inr n4), pt_ne F (Or.inl n1), hiff, ?_, ?_, ?_, ?_⟩
    · convert c1 using 1; rw [h]; norm_num
    · convert c2 using 1; rw [h]; norm_num
    · convert c3 using 1; rw [h]; norm_num
    · convert c4 using 1; rw [h]; norm_num
  · refine ⟨pt n m σ a d, pt n m σ b c, pt n m σ a c, pt n m σ b d,
      pt_ne F (Or.inl n1), pt_ne F (Or.inr n4), pt_ne F (Or.inl n1),
      pt_ne F (Or.inl n3), pt_ne F (Or.inr n2), pt_ne F (Or.inl n1),
      fun p => (hiff p).trans (by tauto), ?_, ?_, ?_, ?_⟩
    · convert c3 using 1; rw [h]; norm_num
    · convert c4 using 1; rw [h]; norm_num
    · convert c1 using 1; rw [h]; norm_num
    · convert c2 using 1; rw [h]; norm_num

def Typ (I : Set ℝ) : Prop :=
  (∃ a b, a < b ∧ I = Set.Icc a b) ∨ (∃ a, I = Set.Ici a) ∨ (∃ a, I = Set.Iic a) ∨ I = Set.univ

theorem typ (L U : Set ℝ) {x y : ℝ} (hxy : x < y)
    (hx : x ∈ {z : ℝ | (∀ a ∈ L, a ≤ z) ∧ ∀ b ∈ U, z ≤ b})
    (hy : y ∈ {z : ℝ | (∀ a ∈ L, a ≤ z) ∧ ∀ b ∈ U, z ≤ b}) :
    Typ {z : ℝ | (∀ a ∈ L, a ≤ z) ∧ ∀ b ∈ U, z ≤ b} := by
  have hL : L.Nonempty → ∀ z, (∀ a ∈ L, a ≤ z) ↔ sSup L ≤ z := fun h z =>
    (csSup_le_iff ⟨x, hx.1⟩ h).symm
  have hU : U.Nonempty → ∀ z, (∀ b ∈ U, z ≤ b) ↔ z ≤ sInf U := fun h z =>
    (le_csInf_iff ⟨y, hy.2⟩ h).symm
  rcases L.eq_empty_or_nonempty with h1 | h1 <;> rcases U.eq_empty_or_nonempty with h2 | h2
  · right; right; right; ext z; simp [h1, h2]
  · right; right; left; refine ⟨sInf U, ?_⟩; ext z
    rw [Set.mem_setOf_eq, hU h2]; simp [h1]
  · right; left; refine ⟨sSup L, ?_⟩; ext z
    rw [Set.mem_setOf_eq, hL h1]; simp [h2]
  · left; refine ⟨sSup L, sInf U, ?_, ?_⟩
    · exact lt_of_le_of_lt ((hL h1 _).1 hx.1) (lt_of_lt_of_le hxy ((hU h2 _).1 hy.2))
    · ext z; rw [Set.mem_setOf_eq, hL h1, hU h2]; rfl

theorem flat {n m : Pt} {σ : ℝ} (F : Frame n m σ) {c : Fin 3} {j : Fin 3} (hj : j ≠ c)
    (hn : n = hexNormal j) {I : Set ℝ} (hI : Typ I) :
    IsStrip c (Reg n m I Set.univ) ∨ IsHalfPlane c (Reg n m I Set.univ) ∨
      Reg n m I Set.univ = Set.univ := by
  have nc : ∀ p, ¬ IsCorner (Reg n m I Set.univ) p := fun p h =>
    not_mid' F h ⟨1, one_pos, trivial, trivial⟩
  have uu : Unb Set.univ := fun K => ⟨|K|+1, trivial,
    lt_of_lt_of_le (by linarith [le_abs_self K]) (le_abs_self _)⟩
  have ub : ∀ x ∈ I, ¬ IsBoundedPt (Reg n m I Set.univ) := fun x hx => unbdd F hx uu
  subst hn
  rcases hI with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · left
    exact ⟨nc, ub a (icc_lo hab).mem, j, hj, a, b, hab, by ext p; simp [Reg]⟩
  · right; left
    exact ⟨nc, ub a (ici_lo a).mem, j, hj, a, Or.inl (by ext p; simp [Reg])⟩
  · right; left
    exact ⟨nc, ub a (iic_hi a).mem, j, hj, a, Or.inr (by ext p; simp [Reg])⟩
  · right; right; ext p; simp [Reg]

theorem shape {n m : Pt} {σ : ℝ} (F : Frame n m σ) {c j k : Fin 3} (hj : j ≠ c) (hk : k ≠ c)
    (hn : n = hexNormal j) (hm : m = hexNormal k) {I J : Set ℝ} (hI : Typ I) (hJ : Typ J)
    {R : Set Pt} (hR : R = Reg n m I J) :
    IsParallelogram R ∨ IsHalfStrip R ∨ IsSector60 R ∨ IsSector120 R ∨
      IsStrip c R ∨ IsHalfPlane c R ∨ R = Set.univ := by
  subst hR
  have hI' := hI
  have hJ' := hJ
  rcases hJ with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · rcases hI with ⟨d, e, hde, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | rfl
    · exact Or.inl (para F hde hab)
    · rw [Reg_swap]
      exact Or.inr (Or.inl (half F.swap hab (ici_lo d) (ici_only d) (ici_unb d)))
    · rw [Reg_swap]
      exact Or.inr (Or.inl (half F.swap hab (iic_hi d) (iic_only d) (iic_unb d)))
    · rw [Reg_swap]
      have := flat F.swap hk hm hJ'
      tauto
  · rcases hI with ⟨d, e, hde, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | rfl
    · exact Or.inr (Or.inl (half F hde (ici_lo a) (ici_only a) (ici_unb a)))
    · have := sector F (ici_lo d) (ici_lo a) (ici_only d) (ici_only a) (ici_unb a)
      tauto
    · have := sector F (iic_hi d) (ici_lo a) (iic_only d) (ici_only a) (ici_unb a)
      tauto
    · rw [Reg_swap]
      have := flat F.swap hk hm hJ'
      tauto
  · rcases hI with ⟨d, e, hde, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ | rfl
    · exact Or.inr (Or.inl (half F hde (iic_hi a) (iic_only a) (iic_unb a)))
    · have := sector F (ici_lo d) (iic_hi a) (ici_only d) (iic_only a) (iic_unb a)
      tauto
    · have := sector F (iic_hi d) (iic_hi a) (iic_only d) (iic_only a) (iic_unb a)
      tauto
    · rw [Reg_swap]
      have := flat F.swap hk hm hJ'
      tauto
  · have := flat F hj hn hI'
    tauto

theorem two_pts {n : Pt} (hn : dot n n = 1) {R : Set Pt} (h : HasNonemptyInt R) :
    ∃ p ∈ R, ∃ q ∈ R, dot n p < dot n q := by
  obtain ⟨p, ε, he, h⟩ := h
  obtain ⟨c1, c2⟩ := comp_le hn
  refine ⟨p, h p (by simpa using he) (by simpa using he),
    (p.1 + ε/2*n.1, p.2 + ε/2*n.2), h _ ?_ ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (by linarith : 0 < ε/2)]; nlinarith
  · simp only [add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (by linarith : 0 < ε/2)]; nlinarith
  · rw [dot_add, hn]; linarith

theorem fin_shape {σ : ℝ} {c j k : Fin 3} (F : Frame (hexNormal j) (hexNormal k) σ)
    (hj : j ≠ c) (hk : k ≠ c) (hall : ∀ i, i ≠ c → i = j ∨ i = k) {R : Set Pt}
    (h : IsHexRegion c R) (hR : HasNonemptyInt R) :
    IsParallelogram R ∨ IsHalfStrip R ∨ IsSector60 R ∨ IsSector120 R ∨
      IsStrip c R ∨ IsHalfPlane c R ∨ R = Set.univ := by
  obtain ⟨L, U, h⟩ := h
  have hr : R = Reg (hexNormal j) (hexNormal k)
      {z : ℝ | (∀ a ∈ L j, a ≤ z) ∧ ∀ b ∈ U j, z ≤ b}
      {z : ℝ | (∀ a ∈ L k, a ≤ z) ∧ ∀ b ∈ U k, z ≤ b} := by
    rw [h]; ext p
    constructor
    · intro hp; exact ⟨hp j hj, hp k hk⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases hall i hi with rfl | rfl
      · exact h1
      · exact h2
  obtain ⟨p, hp, q, hq, hpq⟩ := two_pts F.nn hR
  obtain ⟨p', hp', q', hq', hpq'⟩ := two_pts F.mm hR
  rw [hr] at hp hq hp' hq'
  exact shape F hj hk rfl rfl (typ _ _ hpq hp.1 hq.1) (typ _ _ hpq' hp'.2 hq'.2) hr

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem par_iff (i c : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsParallelDir (s * (hexDir i).1, s * (hexDir i).2) c ↔ i = c := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · rintro ⟨r, hr⟩
    rw [Prod.mk.injEq] at hr
    obtain ⟨h1, h2⟩ := hr
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have key : (hexDir i).1 * (hexDir c).2 = (hexDir i).2 * (hexDir c).1 := by
      apply mul_left_cancel₀ hs0
      linear_combination (hexDir c).2 * h1 - (hexDir c).1 * h2
    fin_cases i <;> fin_cases c <;> first
      | rfl
      | (exfalso; simp [hexDir] at key; done)
      | (exfalso; simp [hexDir] at key; apply h3; linarith)
  · rintro rfl; exact ⟨s, rfl⟩

theorem dir_dot (i j : Fin 3) (h : i ≠ j) :
    dot (hexDir i) (hexDir j) = 1/2 ∨ dot (hexDir i) (hexDir j) = -1/2 := by
  have := s3
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (left; simp [hexDir, dot]; done)
    | (right; simp [hexDir, dot]; done)
    | (left; simp [hexDir, dot]; linarith)
    | (right; simp [hexDir, dot]; linarith)

theorem part1 (u₁ u₂ : Pt) (i₁ i₂ : Fin 3)
    (h1 : u₁ = hexDir i₁ ∨ u₁ = (-(hexDir i₁).1, -(hexDir i₁).2))
    (h2 : u₂ = hexDir i₂ ∨ u₂ = (-(hexDir i₂).1, -(hexDir i₂).2))
    (n1 : u₁ ≠ u₂) (n2 : u₁ ≠ (-u₂.1, -u₂.2)) :
      (dot u₁ u₂ = 1 / 2 ∨ dot u₁ u₂ = -1 / 2) ∧
      ∃! c : Fin 3, ¬ IsParallelDir u₁ c ∧ ¬ IsParallelDir u₂ c := by
  have g : ∀ (u : Pt) (i : Fin 3), (u = hexDir i ∨ u = (-(hexDir i).1, -(hexDir i).2)) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u = (s * (hexDir i).1, s * (hexDir i).2) := by
    rintro u i (h | h)
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  obtain ⟨s, hs, e1⟩ := g _ _ h1
  obtain ⟨t, ht, e2⟩ := g _ _ h2
  have hne : i₁ ≠ i₂ := by
    rintro rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at n1 n2 <;> simp at n1 n2
  constructor
  · have : dot u₁ u₂ = s*t*dot (hexDir i₁) (hexDir i₂) := by
      rw [e1, e2]; unfold dot; ring
    rw [this]
    rcases dir_dot i₁ i₂ hne with h | h <;> rw [h] <;> rcases hs with h | h <;> rw [h] <;>
      rcases ht with h | h <;> rw [h] <;> norm_num
  · rw [e1, e2]
    simp only [par_iff _ _ _ hs, par_iff _ _ _ ht]
    clear * - hne
    revert i₁ i₂
    unfold ExistsUnique
    decide

end OMA_Helpers

open OMA.S_mo_272271 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272271.main := by
  refine ⟨part1, ?_⟩
  intro c R h hR
  have h3 := s3
  fin_cases c
  · have F : Frame (hexNormal 1) (hexNormal 2) (-1/2) := by
      constructor <;> simp only [dot, hexNormal, hexDir] <;> first | (norm_num; done) | nlinarith
    exact fin_shape F (by decide) (by decide) (by decide) h hR
  · have F : Frame (hexNormal 0) (hexNormal 2) (1/2) := by
      constructor <;> simp only [dot, hexNormal, hexDir] <;> first | (norm_num; done) | nlinarith
    exact fin_shape F (by decide) (by decide) (by decide) h hR
  · have F : Frame (hexNormal 0) (hexNormal 1) (-1/2) := by
      constructor <;> simp only [dot, hexNormal, hexDir] <;> first | (norm_num; done) | nlinarith
    exact fin_shape F (by decide) (by decide) (by decide) h hR
