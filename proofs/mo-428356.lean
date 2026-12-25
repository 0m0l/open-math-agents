import OMAStatements.S_mo_428356
import Mathlib
namespace OMA_H_O
abbrev P3 := (ℝ × ℝ) × ℝ
noncomputable def v : Fin 3 → ℝ × ℝ :=
  fun k => if k = 0 then (0, 1 / √3) else if k = 1 then (-(1 / 2), -(1 / (2 * √3)))
    else (1 / 2, -(1 / (2 * √3)))
def e : Fin 3 → Set (ℝ × ℝ) := fun k => segment ℝ (v k) (v (k + 1))
def T : Set (ℝ × ℝ) :=
  {x | -x.2 ≤ 1 / (2 * √3) ∧ √3 / 2 * x.1 + 1 / 2 * x.2 ≤ 1 / (2 * √3) ∧
    -(√3 / 2) * x.1 + 1 / 2 * x.2 ≤ 1 / (2 * √3)}
def faces (H : ℝ) : List (Set P3) :=
  [{p | p.1 ∈ T ∧ p.2 = 0}, {p | p.1 ∈ T ∧ p.2 = H}, {p | p.1 ∈ e 0 ∧ p.2 ∈ Set.Icc 0 H},
    {p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H}, {p | p.1 ∈ e 2 ∧ p.2 ∈ Set.Icc 0 H}]
def valid (H : ℝ) (ch : List P3) : Prop :=
  ∀ i (hi : i + 1 < ch.length), ∃ F ∈ faces H, ch[i] ∈ F ∧ ch[i + 1] ∈ F
noncomputable def seg (p q : P3) : ℝ := √((q.1.1 - p.1.1) ^ 2 + (q.1.2 - p.1.2) ^ 2 + (q.2 - p.2) ^ 2)
noncomputable def clen (ch : List P3) : ℝ := ((ch.zip ch.tail).map fun pq => seg pq.1 pq.2).sum
noncomputable def dS (H : ℝ) (p q : P3) : ℝ :=
  sInf {L : ℝ | ∃ ch : List P3, ch.head? = some p ∧ ch.getLast? = some q ∧ valid H ch ∧ L = clen ch}

lemma rr2 : 1 / √3 = √3 / 3 := Real.sqrt_div_self'.symm
lemma rr : 1 / (2 * √3) = √3 / 6 := by rw [mul_comm, ← div_div, rr2]; ring

def dir (c d : ℝ) : Prop := (c = 0 ∧ d = -1) ∨ (c = √3 / 2 ∧ d = 1/2) ∨ (c = -(√3 / 2) ∧ d = 1/2)
def box : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
def onE (x : ℝ × ℝ) : Prop := x ∈ box ∧ ∃ c d, dir c d ∧ c * x.1 + d * x.2 = √3 / 6

lemma edge (k : Fin 3) (x : ℝ × ℝ) (hx : x ∈ e k) : onE x := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √3 := by positivity
  have h2 : √3 < 2 := by nlinarith
  obtain ⟨t, u, ht, hu, htu, rfl⟩ := hx
  obtain rfl : u = 1 - t := by linarith
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ![-(√3 / 2), 0, √3 / 2] k, ![1 / 2, -1, 1 / 2] k, ?_, ?_⟩ <;>
    fin_cases k <;> simp [v, dir, -one_div, rr, rr2] <;>
    nlinarith [mul_nonneg ht h0.le, mul_nonneg hu h0.le]

lemma tri (p q r : P3) : seg p r ≤ seg p q + seg q r := by
  have h (p q : P3) : seg p q = dist !₂[q.1.1, q.1.2, q.2] !₂[p.1.1, p.1.2, p.2] := by
    simp [seg, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  rw [h, h, h, add_comm]
  exact dist_triangle _ _ _

lemma seg_self (p : P3) : seg p p = 0 := by simp [seg]
lemma sg {a b c a' b' c' x : ℝ} (hx : 0 ≤ x) (h : (a' - a) ^ 2 + (b' - b) ^ 2 + (c' - c) ^ 2 = x ^ 2) :
    seg ((a, b), c) ((a', b'), c') = x := by rw [seg, h, Real.sqrt_sq hx]

lemma face (H : ℝ) (x y : P3) (h : ∃ F ∈ faces H, x ∈ F ∧ y ∈ F) :
    (x.2 = 0 ∧ y.2 = 0) ∨ (x.2 = H ∧ y.2 = H) ∨ (onE x.1 ∧ onE y.1) := by
  obtain ⟨F, hF, hx, hy⟩ := h
  simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨hx.2, hy.2⟩
  · exact .inr (.inl ⟨hx.2, hy.2⟩)
  all_goals exact .inr (.inr ⟨edge _ _ hx.1, edge _ _ hy.1⟩)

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
    exact .inl ⟨hq, by simp [clen, seg_self]⟩
  | cons y t ih =>
    intro x hx hv
    have h1 := ih y (by simpa using hx) (fun i hi => hv (i+1) (by simpa using hi))
    have h2 := face H x y (hv 0 (by simp))
    rw [show clen (x :: y :: t) = seg x y + clen (y :: t) by simp [clen]]
    generalize clen (y :: t) = l at *
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, b, hb, a2⟩ | ⟨a, b, ha, hb, a2⟩
    · simp only at a1
      subst a1
      by_cases hz : x2 = y2
      · exact .inl ⟨hz, by linarith [tri (x1, x2) (y1, y2) q]⟩
      have h4 := (h2.resolve_left fun h => hH.ne' h.2).resolve_left fun h => hz h.1
      by_cases h0 : x2 = 0
      · subst h0
        exact .inr (.inr ⟨x1, y1, h4.1, h4.2, by rw [seg_self]; linarith⟩)
      exact .inr (.inl ⟨h0, y1, h4.2, by linarith⟩)
    · simp only at a1
      by_cases h0 : x2 = 0
      · subst h0
        exact .inr (.inr ⟨x1, b, ((h2.resolve_left fun h => a1 h.2).resolve_left fun h => hH.ne h.1).1,
          hb, by rw [seg_self]; linarith [tri (x1, 0) (y1, y2) (b, H)]⟩)
      exact .inr (.inl ⟨h0, b, hb, by linarith [tri (x1, x2) (y1, y2) (b, H)]⟩)
    · exact .inr (.inr ⟨a, b, ha, hb, by linarith [tri (x1, x2) (y1, y2) (a, 0)]⟩)

lemma cs (c d u w : ℝ) (h : c^2 + d^2 = 1) : c*u+d*w ≤ √(u^2+w^2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have : (c*u+d*w)^2 + (c*w-d*u)^2 = u^2+w^2 := by linear_combination (u^2+w^2)*h
  nlinarith [sq_nonneg (c*w-d*u)]
lemma cs' (c d u w : ℝ) (h : c^2 + d^2 = 1) (h' : √(u^2+w^2) ≤ c*u+d*w) : c*w-d*u = 0 := by
  have h2 := Real.sq_sqrt (show 0 ≤ u^2+w^2 by positivity)
  have h3 := Real.sqrt_nonneg (u^2+w^2)
  have : (c*u+d*w)^2 + (c*w-d*u)^2 = u^2+w^2 := by linear_combination (u^2+w^2)*h
  have : (c*w-d*u)^2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

noncomputable def G (H ε : ℝ) (a b : ℝ × ℝ) : ℝ :=
  seg ((ε,0),0) (a,0) + seg (a,0) (b,H) + seg (b,H) ((-ε,0),H)

lemma key (H ε c d c' d' : ℝ) (a b : ℝ × ℝ) (h : c^2+d^2=1) (h' : c'^2+d'^2=1)
    (hG : G H ε a b ≤ H + (c*(a.1-ε)+d*a.2) + (c'*(b.1+ε)+d'*b.2)) :
    a = b ∧ c*a.2-d*(a.1-ε) = 0 ∧ c'*b.2-d'*(b.1+ε) = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [G, seg] at hG ⊢
  rw [show (a1-ε)^2+(a2-0)^2+((0:ℝ)-0)^2 = (a1-ε)^2+a2^2 by ring,
    show (-ε-b1)^2+(0-b2)^2+(H-H)^2 = (b1+ε)^2+b2^2 by ring] at hG
  have k1 := cs c d (a1-ε) a2 h
  have k2 := cs c' d' (b1+ε) b2 h'
  have k3 : H ≤ √((b1-a1)^2+(b2-a2)^2+(H-0)^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)])
  have k4 := (Real.sqrt_le_iff.1 (show √((b1-a1)^2+(b2-a2)^2+(H-0)^2) ≤ H by linarith)).2
  have e1 : b1 - a1 = 0 := by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)]
  have e2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b1-a1), sq_nonneg (b2-a2)]
  refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), cs' _ _ _ _ h (by linarith), cs' _ _ _ _ h' (by linarith)⟩

lemma dir1 {c d : ℝ} (h : dir c d) : c^2+d^2=1 ∧ d ≠ 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by nlinarith, by norm_num⟩

lemma cont (H ε : ℝ) : Continuous fun x : (ℝ×ℝ)×(ℝ×ℝ) => G H ε x.1 x.2 := by
  unfold G seg
  fun_prop

lemma cpt (P : Prop) (H ε c d c' d' m : ℝ)
    (h : P → ∀ a b : ℝ × ℝ, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m < G H ε a b) :
    ∃ δ > 0, P → ∀ a ∈ box, ∀ b ∈ box, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m + δ ≤ G H ε a b := by
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact ((box ×ˢ box) ∩
      {x : (ℝ×ℝ)×(ℝ×ℝ) | P ∧ c*x.1.1+d*x.1.2 = √3/6 ∧ c'*x.2.1+d'*x.2.2 = √3/6}) :=
    (hb.prod hb).inter_right (isClosed_const.inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))))
  obtain ⟨t, h1, h2⟩ := hK.exists_forall_le' (cont H ε).continuousOn
    fun x hx => h hx.2.1 x.1 x.2 hx.2.2.1 hx.2.2.2
  exact ⟨t - m, by linarith, fun hP a ha b hb h3 h4 => by
    linarith [(h2 (a, b) ⟨⟨ha, hb⟩, hP, h3, h4⟩ : t ≤ G H ε a b)]⟩

lemma cpt3 (Q : ℝ → ℝ → ℝ → ℝ → Prop) (H ε m : ℝ)
    (h : ∀ c d c' d', dir c d → dir c' d' → Q c d c' d' → ∀ a b : ℝ × ℝ, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m < G H ε a b) :
    ∃ δ > 0, ∀ c d c' d', dir c d → dir c' d' → Q c d c' d' → ∀ a ∈ box, ∀ b ∈ box, c*a.1+d*a.2 = √3/6 → c'*b.1+d'*b.2 = √3/6 → m + δ ≤ G H ε a b := by
  classical
  choose D hD0 hD using fun c d c' d' =>
    cpt (dir c d ∧ dir c' d' ∧ Q c d c' d') H ε c d c' d' m fun hh => h c d c' d' hh.1 hh.2.1 hh.2.2
  let s : Finset (ℝ × ℝ) := {(0,-1), (√3/2,1/2), (-(√3/2),1/2)}
  have hs : ∀ c d, dir c d → (c, d) ∈ s := by
    rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [s]
  obtain ⟨x, _, hm⟩ := (s ×ˢ s).exists_min_image (fun x => D x.1.1 x.1.2 x.2.1 x.2.2)
    ⟨((0,-1),(0,-1)), by simp [s]⟩
  refine ⟨D x.1.1 x.1.2 x.2.1 x.2.2, hD0 _ _ _ _, fun c d c' d' h1 h2 h3 a ha b hb h4 h5 => ?_⟩
  have := hm ((c,d),(c',d')) (Finset.mem_product.2 ⟨hs _ _ h1, hs _ _ h2⟩)
  have := hD c d c' d' ⟨h1, h2, h3⟩ a ha b hb h4 h5
  simp only at *
  linarith

lemma gap (H : ℝ) (hH : 0 < H) : ∃ ε, 0 < ε ∧ ε ≤ 1/4 ∧ ∃ δ > 0, ∀ a b, onE a → onE b →
    H + √3/3 + δ ≤ G H ε a b := by
  obtain ⟨δ, hδ, h1⟩ := cpt3 (fun c d c' d' => ¬ (c = c' ∧ d = d')) H 0 (H + √3/3) (by
    intro c d c' d' hd hd' hne a b ha hb
    by_contra hc
    have u1 := (dir1 hd).1
    have u2 := (dir1 hd').1
    obtain ⟨rfl, e1, e2⟩ := key H 0 c d c' d' a b u1 u2 (by linarith)
    have hp : √3/6 ≠ 0 := by positivity
    exact hne ⟨mul_right_cancel₀ hp (by linear_combination a.1*u1 - c*ha + d*e1 - a.1*u2 + c'*hb - d'*e2),
      mul_right_cancel₀ hp (by linear_combination a.2*u1 - d*ha - c*e1 - a.2*u2 + d'*hb + c'*e2)⟩)
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε > 0, ε ≤ δ/4 ∧ ε ≤ 1/4 :=
    ⟨min (δ/4) (1/4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ', hδ', h2⟩ := cpt3 (fun c d c' d' => (c = c' ∧ d = d')) H ε (H + √3/3) (by
    rintro c d c' d' hd - ⟨rfl, rfl⟩ a b ha hb
    by_contra hc
    obtain ⟨rfl, e1, e2⟩ := key H ε c d c d a b (dir1 hd).1 (dir1 hd).1 (by linarith)
    exact mul_ne_zero (dir1 hd).2 e0.ne' (by linarith))
  refine ⟨ε, e0, e2, min (δ/2) δ', by positivity, ?_⟩
  rintro a b ⟨ha, c, d, hd, ha'⟩ ⟨hb, c', d', hd', hb'⟩
  by_cases hs : c = c' ∧ d = d'
  · linarith [h2 c d c' d' hd hd' hs a ha b hb ha' hb', min_le_right (δ/2) δ']
  · have := h1 c d c' d' hd hd' hs a ha b hb ha' hb'
    have t3 : seg ((0,0),0) ((ε,0),0) = ε := sg e0.le (by ring)
    have t4 : seg ((-ε,0),H) ((0,0),H) = ε := sg e0.le (by ring)
    simp only [G, neg_zero] at this ⊢
    linarith [tri ((0,0),0) ((ε,0),0) (a,0), tri (b,H) ((-ε,0),H) ((0,0),H), min_le_left (δ/2) δ']

lemma memT (ε : ℝ) (h : |ε| ≤ 1/4) : ((ε, 0) : ℝ×ℝ) ∈ T ∧ ((0, -(√3/6)) : ℝ×ℝ) ∈ T := by
  have h0 : 0 < √3 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [T, Set.mem_setOf_eq, rr]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> nlinarith
lemma memE : ((0, -(√3/6)) : ℝ×ℝ) ∈ e 1 := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show (1 + 1 : Fin 3) = 2 from rfl]
  simp only [v, rr]
  ext <;> simp; ring

lemma ex (H ε : ℝ) (hH : 0 < H) (h : |ε| ≤ 1/4) :
    valid H [((ε,0),0), ((0,-(√3/6)),0), ((0,-(√3/6)),H), ((-ε,0),H)] := by
  intro i hi
  rcases i with _ | _ | _ | i
  · exact ⟨_, List.mem_cons_self, ⟨(memT ε h).1, rfl⟩, (memT ε h).2, rfl⟩
  · exact ⟨{p | p.1 ∈ e 1 ∧ p.2 ∈ Set.Icc 0 H}, by simp [faces], ⟨memE, le_rfl, hH.le⟩, memE, hH.le, le_rfl⟩
  · exact ⟨{p | p.1 ∈ T ∧ p.2 = H}, by simp [faces], ⟨(memT ε h).2, rfl⟩, (memT (-ε) (by rwa [abs_neg])).1, rfl⟩
  · simp at hi; omega
end OMA_H_O
open OMA_H_O in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428356.main) := by
  rintro ⟨H, hH, h⟩
  obtain ⟨ε, e0, e1, δ, hδ, hg⟩ := gap H hH
  have ha : |ε| ≤ 1/4 := by rwa [abs_of_pos e0]
  have h1 := h H le_rfl ((ε,0),0) ((-ε,0),H) ⟨_, List.mem_cons_self, (memT ε ha).1, rfl⟩
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (memT (-ε) (by rwa [abs_neg])).1, rfl⟩
  have h2 : H + √3/3 + δ ≤ dS H ((ε,0),0) ((-ε,0),H) := by
    refine le_csInf ⟨_, _, rfl, rfl, ex H ε hH ha, rfl⟩ ?_
    rintro L ⟨_ | ⟨x, t⟩, ⟨⟩, hl, hv, rfl⟩
    rcases chain H hH _ rfl t _ hl hv with ⟨a1, _⟩ | ⟨a1, _⟩ | ⟨a, b, ha, hb, hc⟩
    exacts [absurd a1 hH.ne, absurd rfl a1, (hg a b ha hb).trans hc]
  have h3 : dS H ((0,0),0) ((0,0),H) ≤ H + √3/3 := by
    have p6 : (0:ℝ) ≤ √3/6 := by positivity
    refine csInf_le ⟨0, ?_⟩ ⟨[((0,0),0), ((0,-(√3/6)),0), ((0,-(√3/6)),H), ((0,0),H)], rfl, rfl,
      by simpa using ex H 0 hH (by norm_num), ?_⟩
    · rintro L ⟨ch, -, -, -, rfl⟩
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact Real.sqrt_nonneg _
    · have s1 : seg ((0,0),0) ((0,-(√3/6)),0) = √3/6 := sg p6 (by ring)
      have s2 : seg ((0,-(√3/6)),0) ((0,-(√3/6)),H) = H := sg hH.le (by ring)
      have s3 : seg ((0,-(√3/6)),H) ((0,0),H) = √3/6 := sg p6 (by ring)
      show _ = seg _ _ + (seg _ _ + (seg _ _ + 0))
      rw [s1, s2, s3]
      ring
  linarith [(h2.trans h1).trans h3]
