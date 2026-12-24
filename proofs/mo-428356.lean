import OMAStatements.S_mo_428356
import Mathlib
namespace OMA_H_O
abbrev P3 := (ℝ × ℝ) × ℝ
noncomputable def v : Fin 3 → ℝ × ℝ :=
      fun k =>
        if k = 0 then (0, 1 / Real.sqrt 3)
        else if k = 1 then (-(1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))
        else ((1 / 2 : ℝ), -(1 / (2 * Real.sqrt 3)))
def e : Fin 3 → Set (ℝ × ℝ) := fun k => segment ℝ (v k) (v (k + 1))
def T : Set (ℝ × ℝ) :=
      {x : ℝ × ℝ |
        -x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        (Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3) ∧
        -(Real.sqrt 3 / 2) * x.1 + (1 / 2 : ℝ) * x.2 ≤ 1 / (2 * Real.sqrt 3)}
def faces : ℝ → List (Set P3) := fun H =>
      [ {p | p.1 ∈ T ∧ p.2 = 0},
        {p | p.1 ∈ T ∧ p.2 = H},
        {p | p.1 ∈ e 0 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H},
        {p | p.1 ∈ e 2 ∧ p.2 ∈ Set.Icc 0 H} ]
def onS (H : ℝ) (p : P3) : Prop := ∃ F ∈ faces H, p ∈ F
def valid (H : ℝ) (ch : List P3) : Prop :=
      ∀ i (hi : i + 1 < ch.length), ∃ F ∈ faces H, ch[i] ∈ F ∧ ch[i + 1] ∈ F
noncomputable def seg (p q : P3) : ℝ :=
      Real.sqrt ((q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 + (q.2 - p.2) ^ 2)
noncomputable def clen (ch : List P3) : ℝ :=
      ((ch.zip ch.tail).map fun pq => seg pq.1 pq.2).sum
noncomputable def dS (H : ℝ) (p q : P3) : ℝ :=
      sInf {L : ℝ | ∃ ch : List P3,
        ch.head? = some p ∧ ch.getLast? = some q ∧ valid H ch ∧ L = clen ch}

lemma rr : 1 / (2 * Real.sqrt 3) = Real.sqrt 3 / 6 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith
lemma rr2 : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith

def dir (c d : ℝ) : Prop := (c = 0 ∧ d = -1) ∨ (c = Real.sqrt 3 / 2 ∧ d = 1/2) ∨ (c = -(Real.sqrt 3 / 2) ∧ d = 1/2)
def box : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
def onE (x : ℝ × ℝ) : Prop := x ∈ box ∧ ∃ c d, dir c d ∧ c * x.1 + d * x.2 = Real.sqrt 3 / 6

lemma edge (k : Fin 3) (x : ℝ × ℝ) (hx : x ∈ e k) : onE x := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 3 := by positivity
  have h2 : Real.sqrt 3 < 2 := by nlinarith
  obtain ⟨t, u, ht, hu, htu, rfl⟩ := hx
  have hu' : u = 1 - t := by linarith
  subst hu'
  have m1 := mul_nonneg ht h0.le
  have m2 := mul_nonneg hu h0.le
  fin_cases k
  · refine ⟨?_, -(Real.sqrt 3 / 2), 1/2, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    · simp [v, box, -one_div, rr, rr2]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · simp [v, -one_div, rr, rr2]
      ring
  · refine ⟨?_, 0, -1, Or.inl ⟨rfl, rfl⟩, ?_⟩
    · simp [v, box, -one_div, rr, rr2]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · simp [v, -one_div, rr, rr2]
      ring
  · refine ⟨?_, (Real.sqrt 3 / 2), 1/2, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    · simp [v, box, -one_div, rr, rr2]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · simp [v, -one_div, rr, rr2]
      ring

lemma tri (p q r : P3) : seg p r ≤ seg p q + seg q r := by
  obtain ⟨⟨a, b⟩, c⟩ := p
  obtain ⟨⟨a', b'⟩, c'⟩ := q
  obtain ⟨⟨a2, b2⟩, c2⟩ := r
  simp only [seg]
  obtain ⟨u, hu⟩ : ∃ u, u = a' - a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ u, u = b' - b := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ u, u = c' - c := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u, u = a2 - a' := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ u, u = b2 - b' := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ u, u = c2 - c' := ⟨_, rfl⟩
  rw [show a2 - a = u + u' by linarith, show b2 - b = w + w' by linarith, show c2 - c = z + z' by linarith,
    ← hu, ← hw, ← hz, ← hu', ← hw', ← hz']
  have A : 0 ≤ u^2+w^2+z^2 := by positivity
  have B : 0 ≤ u'^2+w'^2+z'^2 := by positivity
  have k : u*u'+w*w'+z*z' ≤ √(u^2+w^2+z^2) * √(u'^2+w'^2+z'^2) := by
    rw [← Real.sqrt_mul A]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (u*w'-w*u'), sq_nonneg (u*z'-z*u'), sq_nonneg (w*z'-z*w')]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt A, Real.sq_sqrt B]

lemma seg_self (p : P3) : seg p p = 0 := by simp [seg]
lemma seg_nn (p q : P3) : 0 ≤ seg p q := Real.sqrt_nonneg _

lemma face (H : ℝ) (x y : P3) (h : ∃ F ∈ faces H, x ∈ F ∧ y ∈ F) :
    (x.2 = 0 ∧ y.2 = 0) ∨ (x.2 = H ∧ y.2 = H) ∨ (onE x.1 ∧ onE y.1) := by
  obtain ⟨F, hF, hx, hy⟩ := h
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hx.2, hy.2⟩
  · exact Or.inr (Or.inl ⟨hx.2, hy.2⟩)
  all_goals exact Or.inr (Or.inr ⟨edge _ _ hx.1, edge _ _ hy.1⟩)

def S (H : ℝ) (q x : P3) (l : ℝ) : Prop :=
  (x.2 = H ∧ seg x q ≤ l) ∨ (x.2 ≠ 0 ∧ ∃ b, onE b ∧ seg x (b, H) + seg (b, H) q ≤ l) ∨
  ∃ a b, onE a ∧ onE b ∧ seg x (a, 0) + seg (a, 0) (b, H) + seg (b, H) q ≤ l

lemma chain (H : ℝ) (hH : 0 < H) (q : P3) (hq : q.2 = H) : ∀ (ch : List P3) (x : P3),
    (x :: ch).getLast? = some q → valid H (x :: ch) → S H q x (clen (x :: ch)) := by
  intro ch
  induction ch with
  | nil =>
    intro x hx _
    simp at hx
    subst hx
    left
    simp [clen, seg_self, hq]
  | cons y t ih =>
    intro x hx hv
    have h1 := ih y (by simpa using hx) (fun i hi => hv (i+1) (by simpa using hi))
    have h2 := face H x y (hv 0 (by simp))
    have h3 : clen (x :: y :: t) = seg x y + clen (y :: t) := by simp [clen]
    rw [h3]
    generalize clen (y :: t) = l at *
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, b, hb, a2⟩ | ⟨a, b, ha, hb, a2⟩
    · simp only at a1
      subst a1
      by_cases hz : x2 = y2
      · left
        exact ⟨hz, by linarith [tri (x1, x2) (y1, y2) q]⟩
      · have h4 : onE x1 ∧ onE y1 := by
          rcases h2 with h | h | h
          · exact absurd h.2 hH.ne'
          · exact absurd h.1 hz
          · exact h
        by_cases h0 : x2 = 0
        · subst h0
          right; right
          exact ⟨x1, y1, h4.1, h4.2, by rw [seg_self]; linarith⟩
        · right; left
          exact ⟨h0, y1, h4.2, by linarith⟩
    · simp only at a1
      by_cases h0 : x2 = 0
      · subst h0
        have h4 : onE x1 := by
          rcases h2 with h | h | h
          · exact absurd h.2 a1
          · exact absurd h.1 hH.ne
          · exact h.1
        right; right
        exact ⟨x1, b, h4, hb, by rw [seg_self]; linarith [tri (x1, 0) (y1, y2) (b, H)]⟩
      · right; left
        exact ⟨h0, b, hb, by linarith [tri (x1, x2) (y1, y2) (b, H)]⟩
    · right; right
      exact ⟨a, b, ha, hb, by linarith [tri (x1, x2) (y1, y2) (a, 0)]⟩

lemma cs (c d u w : ℝ) (h : c^2 + d^2 = 1) : c*u+d*w ≤ √(u^2+w^2) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have : (c*u+d*w)^2 + (c*w-d*u)^2 = u^2+w^2 := by linear_combination (u^2+w^2)*h
  nlinarith [sq_nonneg (c*w-d*u)]
lemma cs' (c d u w : ℝ) (h : c^2 + d^2 = 1) (h' : √(u^2+w^2) ≤ c*u+d*w) : c*w-d*u = 0 := by
  have h2 := Real.sq_sqrt (show 0 ≤ u^2+w^2 by positivity)
  have h3 := Real.sqrt_nonneg (u^2+w^2)
  have : (c*u+d*w)^2 + (c*w-d*u)^2 = u^2+w^2 := by linear_combination (u^2+w^2)*h
  have : (c*w-d*u)^2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

noncomputable def G (H ε : ℝ) (a b : ℝ × ℝ) : ℝ :=
  seg ((ε,0),0) (a,0) + seg (a,0) (b,H) + seg (b,H) ((-ε,0),H)

lemma key (H ε c d c' d' : ℝ) (hH : 0 < H) (a b : ℝ × ℝ) (h : c^2+d^2=1) (h' : c'^2+d'^2=1)
    (hG : G H ε a b ≤ H + (c*(a.1-ε)+d*a.2) + (c'*(b.1+ε)+d'*b.2)) :
    a = b ∧ c*a.2-d*(a.1-ε) = 0 ∧ c'*b.2-d'*(b.1+ε) = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [G, seg] at hG ⊢
  rw [show (a1-ε)^2+(a2-0)^2+((0:ℝ)-0)^2 = (a1-ε)^2+a2^2 by ring,
    show (-ε-b1)^2+(0-b2)^2+(H-H)^2 = (b1+ε)^2+b2^2 by ring] at hG
  have k1 := cs c d (a1-ε) a2 h
  have k2 := cs c' d' (b1+ε) b2 h'
  have A : 0 ≤ (b1-a1)^2+(b2-a2)^2+(H-0)^2 := by positivity
  have k3 : H ≤ √((b1-a1)^2+(b2-a2)^2+(H-0)^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)])
  have k4 : √((b1-a1)^2+(b2-a2)^2+(H-0)^2) = H := by linarith
  have k5 := Real.sq_sqrt A
  rw [k4] at k5
  have e1 : b1 - a1 = 0 := by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)]
  have e2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)]
  refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), cs' _ _ _ _ h (by linarith), cs' _ _ _ _ h' (by linarith)⟩

lemma dir1 {c d : ℝ} (h : dir c d) : c^2+d^2=1 ∧ d ≠ 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num
  · constructor
    · nlinarith
    · norm_num
  · constructor
    · nlinarith
    · norm_num

lemma cont (H ε : ℝ) : Continuous fun x : (ℝ×ℝ)×(ℝ×ℝ) => G H ε x.1 x.2 := by
  unfold G seg
  fun_prop

lemma cpt (H ε c d c' d' m : ℝ)
    (h : ∀ a b : ℝ × ℝ, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m < G H ε a b) :
    ∃ δ > 0, ∀ a ∈ box, ∀ b ∈ box, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m + δ ≤ G H ε a b := by
  let K : Set ((ℝ×ℝ)×(ℝ×ℝ)) := (box ×ˢ box) ∩ {x | c*x.1.1+d*x.1.2 = √3/6 ∧ c'*x.2.1+d'*x.2.2 = √3/6}
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := (hb.prod hb).inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun a ha b hb h1 h2 => ?_⟩
    have : (a, b) ∈ K := ⟨⟨ha, hb⟩, h1, h2⟩
    rw [h0] at this
    exact this.elim
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn h0 (cont H ε).continuousOn
    refine ⟨G H ε x.1 x.2 - m, by linarith [h x.1 x.2 hx.2.1 hx.2.2], fun a ha b hb h1 h2 => ?_⟩
    have : G H ε x.1 x.2 ≤ G H ε a b := hm (show (a, b) ∈ K from ⟨⟨ha, hb⟩, h1, h2⟩)
    linarith

lemma cpt3 (Q : ℝ → ℝ → ℝ → ℝ → Prop) (H ε m : ℝ)
    (h : ∀ c d c' d', dir c d → dir c' d' → Q c d c' d' → ∀ a b : ℝ × ℝ, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m < G H ε a b) :
    ∃ δ > 0, ∀ c d c' d', dir c d → dir c' d' → Q c d c' d' → ∀ a ∈ box, ∀ b ∈ box, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m + δ ≤ G H ε a b := by
  classical
  have h1 : ∀ c d c' d', ∃ δ > 0, dir c d → dir c' d' → Q c d c' d' → ∀ a ∈ box, ∀ b ∈ box, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m + δ ≤ G H ε a b := by
    intro c d c' d'
    by_cases hh : dir c d ∧ dir c' d' ∧ Q c d c' d'
    · obtain ⟨δ, h0, h2⟩ := cpt H ε c d c' d' m (h c d c' d' hh.1 hh.2.1 hh.2.2)
      exact ⟨δ, h0, fun _ _ _ => h2⟩
    · exact ⟨1, one_pos, fun a b c => absurd ⟨a, b, c⟩ hh⟩
  choose D hD0 hD using h1
  let s : Finset (ℝ × ℝ) := {(0,-1), (√3/2,1/2), (-(√3/2),1/2)}
  have hs : ∀ c d, dir c d → (c, d) ∈ s := by
    rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [s]
  have hne : (s ×ˢ s).Nonempty := ⟨((0,-1),(0,-1)), by simp [s]⟩
  obtain ⟨x, _, hm⟩ := (s ×ˢ s).exists_min_image (fun x => D x.1.1 x.1.2 x.2.1 x.2.2) hne
  refine ⟨D x.1.1 x.1.2 x.2.1 x.2.2, hD0 _ _ _ _, fun c d c' d' h1 h2 h3 a ha b hb h4 h5 => ?_⟩
  have := hm ((c,d),(c',d')) (Finset.mem_product.2 ⟨hs _ _ h1, hs _ _ h2⟩)
  have := hD c d c' d' h1 h2 h3 a ha b hb h4 h5
  simp only at *
  linarith

lemma gap (H : ℝ) (hH : 0 < H) : ∃ ε, 0 < ε ∧ ε ≤ 1/4 ∧ ∃ δ > 0, ∀ a b, onE a → onE b →
    H + √3/3 + δ ≤ G H ε a b := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  obtain ⟨δ, hδ, h1⟩ := cpt3 (fun c d c' d' => ¬ (c = c' ∧ d = d')) H 0 (H + √3/3) (by
    intro c d c' d' hd hd' hne a b ha hb
    by_contra hc
    obtain ⟨rfl, e1, e2⟩ := key H 0 c d c' d' hH a b (dir1 hd).1 (dir1 hd').1 (by linarith)
    have u1 := (dir1 hd).1
    have u2 := (dir1 hd').1
    have x1 : a.1 = c * (√3/6) := by linear_combination -a.1*u1 + c*ha - d*e1
    have x2 : a.2 = d * (√3/6) := by linear_combination -a.2*u1 + d*ha + c*e1
    have y1 : a.1 = c' * (√3/6) := by linear_combination -a.1*u2 + c'*hb - d'*e2
    have y2 : a.2 = d' * (√3/6) := by linear_combination -a.2*u2 + d'*hb + c'*e2
    have hp : √3/6 ≠ 0 := by positivity
    exact hne ⟨mul_right_cancel₀ hp (x1.symm.trans y1), mul_right_cancel₀ hp (x2.symm.trans y2)⟩)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ/4) (1/4) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [hε]; positivity
  have e1 : ε ≤ δ/4 := by rw [hε]; exact min_le_left _ _
  have e2 : ε ≤ 1/4 := by rw [hε]; exact min_le_right _ _
  obtain ⟨δ', hδ', h2⟩ := cpt3 (fun c d c' d' => (c = c' ∧ d = d')) H ε (H + √3/3) (by
    rintro c d c' d' hd hd' ⟨rfl, rfl⟩ a b ha hb
    by_contra hc
    obtain ⟨rfl, e1, e2⟩ := key H ε c d c d hH a b (dir1 hd).1 (dir1 hd').1 (by linarith)
    have : d * ε = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact (dir1 hd).2 h
    · exact e0.ne' h)
  refine ⟨ε, e0, e2, min (δ/2) δ', by positivity, ?_⟩
  rintro a b ⟨ha, c, d, hd, ha'⟩ ⟨hb, c', d', hd', hb'⟩
  by_cases hs : c = c' ∧ d = d'
  · linarith [h2 c d c' d' hd hd' hs a ha b hb ha' hb', min_le_right (δ/2) δ']
  · have q := h1 c d c' d' hd hd' hs a ha b hb ha' hb'
    have t1 := tri ((0,0),0) ((ε,0),0) (a,0)
    have t2 := tri (b,H) ((-ε,0),H) ((-0,0),H)
    have t3 : seg ((0,0),0) ((ε,0),0) = ε := by simp [seg, Real.sqrt_sq e0.le]
    have t4 : seg ((-ε,0),H) ((-0,0),H) = ε := by simp [seg, Real.sqrt_sq e0.le]
    rw [t3] at t1
    rw [t4] at t2
    have fin : ∀ A B C A' C' : ℝ, H + √3/3 + δ ≤ A + B + C → A ≤ ε + A' → C ≤ C' + ε →
        H + √3/3 + min (δ/2) δ' ≤ A' + B + C' := by
      intro A B C A' C' x1 x2 x3
      have x4 := min_le_left (δ/2) δ'
      linarith
    exact fin _ _ _ _ _ q t1 t2

lemma memT (ε : ℝ) (h : |ε| ≤ 1/4) : ((ε, 0) : ℝ×ℝ) ∈ T := by
  have h0 : 0 < √3 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [T, Set.mem_setOf_eq, rr]
  refine ⟨by linarith, by nlinarith, by nlinarith⟩
lemma memT' : ((0, -(√3/6)) : ℝ×ℝ) ∈ T := by
  have h0 : 0 < √3 := by positivity
  simp only [T, Set.mem_setOf_eq, rr]
  refine ⟨by linarith, by linarith, by linarith⟩
lemma memE : ((0, -(√3/6)) : ℝ×ℝ) ∈ e 1 := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  have h2 : (1 + 1 : Fin 3) = 2 := rfl
  rw [h2]
  simp only [v, rr]
  ext
  · simp
  · simp; ring

lemma ex (H ε : ℝ) (hH : 0 < H) (h : |ε| ≤ 1/4) :
    valid H [((ε,0),0), ((0,-(√3/6)),0), ((0,-(√3/6)),H), ((-ε,0),H)] := by
  intro i hi
  have hi' : i < 3 := by
    simp only [List.length_cons, List.length_nil] at hi
    omega
  interval_cases i
  · exact ⟨{p | p.1 ∈ T ∧ p.2 = 0}, by simp [faces], ⟨memT ε h, rfl⟩, ⟨memT', rfl⟩⟩
  · exact ⟨{p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H}, by simp [faces], ⟨memE, le_refl _, hH.le⟩, ⟨memE, hH.le, le_refl _⟩⟩
  · exact ⟨{p | p.1 ∈ T ∧ p.2 = H}, by simp [faces], ⟨memT', rfl⟩, ⟨memT (-ε) (by rwa [abs_neg]), rfl⟩⟩
end OMA_H_O
open OMA_H_O in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428356.main) := by
  intro hm
  have hm' : ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ p q : P3, onS H p → onS H q →
      dS H p q ≤ dS H ((0, 0), 0) ((0, 0), H) := hm
  obtain ⟨H, hH, h⟩ := hm'
  obtain ⟨ε, e0, e1, δ, hδ, hg⟩ := gap H hH
  have ha : |ε| ≤ 1/4 := by rwa [abs_of_pos e0]
  have h1 := h H le_rfl ((ε,0),0) ((-ε,0),H)
    ⟨{p | p.1 ∈ T ∧ p.2 = 0}, by simp [faces], memT ε ha, rfl⟩
    ⟨{p | p.1 ∈ T ∧ p.2 = H}, by simp [faces], memT (-ε) (by rwa [abs_neg]), rfl⟩
  have h2 : H + √3/3 + δ ≤ dS H ((ε,0),0) ((-ε,0),H) := by
    refine le_csInf ⟨_, _, rfl, rfl, ex H ε hH ha, rfl⟩ ?_
    rintro L ⟨ch, hh, hl, hv, rfl⟩
    cases ch with
    | nil => simp at hh
    | cons x t =>
      simp at hh
      subst hh
      rcases chain H hH _ rfl t _ hl hv with ⟨a1, _⟩ | ⟨a1, _⟩ | ⟨a, b, ha, hb, hc⟩
      · exact absurd a1 hH.ne
      · exact absurd rfl a1
      · exact (hg a b ha hb).trans hc
  have h3 : dS H ((0,0),0) ((0,0),H) ≤ H + √3/3 := by
    refine csInf_le ⟨0, ?_⟩ ⟨[((0,0),0), ((0,-(√3/6)),0), ((0,-(√3/6)),H), ((0,0),H)], rfl, rfl, ?_, ?_⟩
    · rintro L ⟨ch, _, _, _, rfl⟩
      refine List.sum_nonneg ?_
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact seg_nn _ _
    · have := ex H 0 hH (by norm_num)
      rwa [neg_zero] at this
    · have p6 : (0:ℝ) ≤ √3/6 := by positivity
      have s1 : seg ((0,0),0) ((0,-(√3/6)),0) = √3/6 := by
        rw [seg, show ((0:ℝ)-0)^2+(-(√3/6)-0)^2+((0:ℝ)-0)^2 = (√3/6)^2 by ring, Real.sqrt_sq p6]
      have s2 : seg ((0,-(√3/6)),0) ((0,-(√3/6)),H) = H := by
        simp [seg, Real.sqrt_sq hH.le]
      have s3 : seg ((0,-(√3/6)),H) ((0,0),H) = √3/6 := by
        rw [seg, show ((0:ℝ)-0)^2+(0-(-(√3/6)))^2+(H-H)^2 = (√3/6)^2 by ring, Real.sqrt_sq p6]
      simp only [clen, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s1, s2, s3]
      ring
  linarith
