import OMAStatements.S_mo_361573

-- Credit: @NotAnonymous33

/-!
# Escaping the opposite-corner net

Source: Joseph O'Rourke, https://mathoverflow.net/questions/361573, Q2 and Q3.

Work relative to the cube. Slide the junctions from opposite vertices to the
midpoints of their vertical edges. For the bottom route, move a bend across
the near bottom edge while two other bends travel along the bottom and the
opposite face. At the end all the strands lie on or outside the vertical walls,
and we can lift the whole net vertically without obstruction. Equivalently,
keep the suspension fixed and let the cube come down through the net.

The two additional middle strings bow outwards to take up the spare length.
They have disjoint interiors from the original four throughout. This lets
the same motion serve every choice of the initial geodesics.
-/

namespace Wire
open OMA.S_mo_361573

-- The parameter s runs from 0 to 1 during the slide. The material parameter is u.
noncomputable def low (s u : ℝ) : Point :=
  (min u 1, (max 0 (u-s) + max 0 (u-(2-s))) / 2,
   max 0 (s-u) / 2 + max 0 (u-1) - max 0 (u-(2-s)) / 2)

noncomputable def high (s u : ℝ) : Point := turn (low s (2-u))

noncomputable def bow (s : ℝ) := Real.sqrt (s*(2-s))/2
noncomputable def tent (u : ℝ) := max 0 (min u (1-u))

noncomputable def mid (s u : ℝ) : Point :=
  (min u 1 + bow s * tent (2-u), max 0 (u-1) - bow s * tent u,
    (s+(1-s)*u)/2)

noncomputable def route (j : Fin 3) (s u : ℝ) : Point :=
  if j = 0 then low s u else if j = 1 then mid s u else high s u

def side (b : Bool) (p : Point) := if b then reflectXY p else p

noncomputable def net (i : Strand) (t u : ℝ) : Point :=
  above (side i.1 (route i.2 (min t 1) u)) (max 0 (t-1))

set_option maxHeartbeats 900000 in
theorem net_cont (i : Strand) : Continuous (fun z : ℝ × ℝ => net i z.1 z.2) := by
  have L : Continuous (fun z : ℝ × ℝ => low z.1 z.2) := by unfold low; fun_prop
  have H : Continuous (fun z : ℝ × ℝ => high z.1 z.2) := by
    unfold high turn low
    fun_prop
  have M : Continuous (fun z : ℝ × ℝ => mid z.1 z.2) := by
    unfold mid bow tent
    fun_prop
  have R : Continuous (fun z : ℝ × ℝ => route i.2 z.1 z.2) := by
    unfold route
    split_ifs
    · exact L
    · exact M
    · exact H
  have C : Continuous (fun z : ℝ × ℝ => route i.2 (min z.1 1) z.2) :=
    R.comp (show Continuous (fun z : ℝ × ℝ => (min z.1 1,z.2)) by fun_prop)
  unfold net above side reflectXY
  split_ifs <;> fun_prop

set_option maxHeartbeats 900000 in
theorem lowA {s u : ℝ} (hs : s ≤ 1) (h : u ≤ s) :
    low s u = (u,0,(s-u)/2) := by
  simp only [low, min_eq_left (show u ≤ 1 by linarith),
    max_eq_left (show u-s ≤ 0 by linarith), max_eq_left (show u-(2-s) ≤ 0 by linarith),
    max_eq_right (show 0 ≤ s-u by linarith), max_eq_left (show u-1 ≤ 0 by linarith)]
  simp

set_option maxHeartbeats 900000 in
theorem lowB {s u : ℝ} (h : s ≤ u) (k : u ≤ 1) :
    low s u = (u,(u-s)/2,0) := by
  simp [low, min_eq_left k, max_eq_right (show 0 ≤ u-s by linarith),
    max_eq_left (show u-(2-s) ≤ 0 by linarith), max_eq_left (show s-u ≤ 0 by linarith),
    max_eq_left (show u-1 ≤ 0 by linarith)]

set_option maxHeartbeats 900000 in
theorem lowC {s u : ℝ} (h : 1 ≤ u) (k : u ≤ 2-s) :
    low s u = (1,(u-s)/2,u-1) := by
  simp [low, min_eq_right h, max_eq_right (show 0 ≤ u-s by linarith),
    max_eq_left (show u-(2-s) ≤ 0 by linarith), max_eq_left (show s-u ≤ 0 by linarith),
    max_eq_right (show 0 ≤ u-1 by linarith)]

set_option maxHeartbeats 900000 in
theorem lowD {s u : ℝ} (hs : s ≤ 1) (h : 2-s ≤ u) :
    low s u = (1,u-1,(u-s)/2) := by
  simp only [low, min_eq_right (show 1 ≤ u by linarith), max_eq_right (show 0 ≤ u-s by linarith),
    max_eq_right (show 0 ≤ u-(2-s) by linarith), max_eq_left (show s-u ≤ 0 by linarith),
    max_eq_right (show 0 ≤ u-1 by linarith), Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

-- Verify constant speed on each straight piece, including when two bends coincide.
set_option maxHeartbeats 900000 in
lemma square_bow {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    bow s ^ 2 = s*(2-s)/4 := by
  have h := mul_nonneg hs.1 (show 0 ≤ 2-s by linarith [hs.2])
  rw [bow, div_pow, Real.sq_sqrt h]
  ring

set_option maxHeartbeats 900000 in
theorem length_low {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : inelastic (low s) := by
  classical
  refine ⟨{s,1,2-s}, ?_⟩
  intro u v _ h _ c
  rcases (c s (by simp)).symm with h₁|h₁
  · rw [lowA hs.2 (h.trans h₁), lowA hs.2 h₁]
    unfold distSq
    dsimp
    ring
  rcases (c 1 (by simp)).symm with h₂|h₂
  · rw [lowB h₁ (h.trans h₂), lowB (h₁.trans h) h₂]
    unfold distSq
    dsimp
    ring
  rcases (c (2-s) (by simp)).symm with h₃|h₃
  · rw [lowC h₂ (h.trans h₃), lowC (h₂.trans h) h₃]
    unfold distSq
    dsimp
    ring
  rw [lowD hs.2 h₃, lowD hs.2 (h₃.trans h)]
  unfold distSq
  dsimp
  ring

set_option maxHeartbeats 900000 in
theorem length_high {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : inelastic (high s) := by
  classical
  obtain ⟨b,h⟩ := length_low hs
  refine ⟨b.image (fun x => 2-x), ?_⟩
  intro u v hu huv hv c
  have m := h (2-v) (2-u) (by linarith) (by linarith) (by linarith) (by
    intro x hx
    rcases c (2-x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩) with l|l
    · right; linarith
    · left; linarith)
  unfold high turn
  simp only [distSq] at m ⊢
  linarith

set_option maxHeartbeats 900000 in
lemma midL (s : ℝ) {u : ℝ} (h : 0 ≤ u) (k : u ≤ 1) :
    mid s u = (u, -(bow s * min u (1-u)), (s+(1-s)*u)/2) := by
  have hz : tent (2-u) = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have he : tent u = min u (1-u) := max_eq_right (le_min h (by linarith))
  simp [mid, hz, he, min_eq_left k, max_eq_left (show u-1 ≤ 0 by linarith)]

set_option maxHeartbeats 900000 in
lemma midR (s : ℝ) {u : ℝ} (h : 1 ≤ u) (k : u ≤ 2) :
    mid s u = (1 + bow s * min (2-u) (u-1), u-1, (s+(1-s)*u)/2) := by
  have hz : tent u = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have he : tent (2-u) = min (2-u) (u-1) := by
    unfold tent
    rw [show 1-(2-u)=u-1 by ring, max_eq_right (le_min (by linarith) (by linarith))]
  simp [mid, hz, he, min_eq_right h, max_eq_right (show 0 ≤ u-1 by linarith)]

set_option maxHeartbeats 900000 in
lemma mid_sq {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    (u-v)^2 + (bow s * (u-v))^2 + ((1-s)*(u-v)/2)^2 = 5/4 * (u-v)^2 := by
  rw [mul_pow (bow s), square_bow hs]
  ring

set_option maxHeartbeats 900000 in
theorem length_mid {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : inelastic (mid s) := by
  classical
  refine ⟨{1/2,1,3/2}, ?_⟩
  intro u v hu h hv c
  rcases (c 1 (by simp)).symm with h₁|h₁
  · rw [midL s hu (h.trans h₁), midL s (hu.trans h) h₁]
    rcases c (1/2) (by simp) with t|t
    · rw [min_eq_right (show 1-u ≤ u by linarith), min_eq_right (show 1-v ≤ v by linarith)]
      simp only [distSq]
      linarith [mid_sq hs u v]
    · rw [min_eq_left (show u ≤ 1-u by linarith), min_eq_left (show v ≤ 1-v by linarith)]
      simp only [distSq]
      linarith [mid_sq hs u v]
  rw [midR s h₁ (h.trans hv), midR s (h₁.trans h) hv]
  rcases c (3/2) (by simp) with t|t
  · rw [min_eq_left (show 2-u ≤ u-1 by linarith), min_eq_left (show 2-v ≤ v-1 by linarith)]
    simp only [distSq]
    linarith [mid_sq hs u v]
  · rw [min_eq_right (show u-1 ≤ 2-u by linarith), min_eq_right (show v-1 ≤ 2-v by linarith)]
    simp only [distSq]
    linarith [mid_sq hs u v]

-- An inclined plane separates the bottom and top strings. Its equation is gap = 0.
def clear (s : ℝ) (p : Point) : Prop :=
  (p.2.1 ≤ 0 ∨ 1 ≤ p.1 ∨ (s < 1 ∧ (p.2.2 = 0 ∨ p.2.2 = 1))) ∧
    0 ≤ p.2.2 ∧ p.2.2 ≤ 1

def gap (s : ℝ) (p : Point) := s + (1-s)*(p.1 + p.2.1) - 2*p.2.2

set_option maxHeartbeats 900000 in
lemma clear_low {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    clear s (low s u) := by
  obtain ⟨h₀,h₁⟩ := hs
  obtain ⟨k₀,k₂⟩ := hu
  rcases le_or_gt u s with h|h
  · rw [lowA h₁ h]
    exact ⟨.inl le_rfl, by dsimp; linarith, by dsimp; linarith⟩
  rcases le_or_gt u 1 with k|k
  · rw [lowB h.le k]
    exact ⟨.inr (.inr ⟨h.trans_le k, .inl rfl⟩), le_rfl, zero_le_one⟩
  rcases le_or_gt u (2-s) with l|l
  · rw [lowC k.le l]
    exact ⟨.inr (.inl le_rfl), by dsimp; linarith, by dsimp; linarith⟩
  rw [lowD h₁ l.le]
  exact ⟨.inr (.inl le_rfl), by dsimp; linarith, by dsimp; linarith⟩

set_option maxHeartbeats 900000 in
lemma low_gap {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 2) :
    (low s u).2.1 < (low s u).1 ∧ 0 ≤ (low s u).2.1 ∧
    (low s u).1 ≤ 1 ∧ 0 < gap s (low s u) := by
  obtain ⟨h₀,h₁⟩ := hs
  obtain ⟨k₀,k₂⟩ := hu
  suffices e : (low s u).2.1 < (low s u).1 ∧ 0 ≤ (low s u).2.1 ∧
      (low s u).1 ≤ 1 ∧ u ≤ (low s u).1 + (low s u).2.1 ∧
      2*(low s u).2.2 < s + (1-s)*u by
    obtain ⟨a,b,c,d,e⟩ := e
    refine ⟨a,b,c,?_⟩
    unfold gap
    linarith [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr h₁)]
  rcases le_or_gt u s with h|h
  · rw [lowA h₁ h]
    dsimp
    exact ⟨k₀, le_rfl, h.trans h₁, by linarith, by nlinarith⟩
  rcases le_or_gt u 1 with k|k
  · rw [lowB h.le k]
    dsimp
    exact ⟨by linarith, by linarith, k, by linarith, by nlinarith⟩
  rcases le_or_gt u (2-s) with l|l
  · rw [lowC k.le l]
    dsimp
    refine ⟨by linarith, by linarith, le_rfl, by linarith, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ 2-s-u by linarith) (show 0 ≤ u-1 by linarith),
      sq_pos_of_pos (show 0 < 2-u by linarith)]
  rw [lowD h₁ l.le]
  dsimp
  exact ⟨by linarith, by linarith, le_rfl, by linarith,
    by nlinarith [mul_pos (show 0 < s by linarith) (show 0 < 2-u by linarith)]⟩

set_option maxHeartbeats 900000 in
lemma clear_high {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    clear s (high s u) := by
  obtain ⟨h,k⟩ := hu
  obtain ⟨a,b,c⟩ := clear_low (u:=2-u) hs ⟨by linarith, by linarith⟩
  unfold high turn clear
  dsimp
  refine ⟨?_, by linarith, by linarith⟩
  rcases a with h|h|⟨h,r|r⟩
  · exact .inr (.inl (by linarith))
  · exact .inl (by linarith)
  · exact .inr (.inr ⟨h, .inr (by linarith)⟩)
  · exact .inr (.inr ⟨h, .inl (by linarith)⟩)

set_option maxHeartbeats 900000 in
lemma high_gap {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 2) :
    (high s u).2.1 < (high s u).1 ∧ 0 ≤ (high s u).2.1 ∧
    (high s u).1 ≤ 1 ∧ gap s (high s u) < 0 := by
  obtain ⟨h,k⟩ := hu
  obtain ⟨a,b,c,d⟩ := low_gap (u:=2-u) hs ⟨by linarith, by linarith⟩
  simp only [gap, high, turn] at d ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- The middle string bows outside the walls except where it lies on the separating plane.
set_option maxHeartbeats 900000 in
lemma clear_mid {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    clear s (mid s u) := by
  obtain ⟨h,k⟩ := hu
  have hb : 0 ≤ bow s := by unfold bow; positivity
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hs.2)
  rcases le_total u 1 with m|m
  · rw [midL s h m]
    exact ⟨.inl (neg_nonpos.mpr (mul_nonneg hb (le_min h (by linarith)))),
      by dsimp; linarith [hs.1], by dsimp; linarith [hs.1]⟩
  rw [midR s m k]
  exact ⟨.inr (.inl (le_add_of_nonneg_right (mul_nonneg hb (le_min (by linarith) (by linarith))))),
    by dsimp; linarith [hs.1], by dsimp; linarith [hs.1]⟩

set_option maxHeartbeats 900000 in
lemma mid_gap {s u : ℝ} (_hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 2) :
    (mid s u).2.1 < (mid s u).1 ∧
    (0 ≤ (mid s u).2.1 → (mid s u).1 ≤ 1 → gap s (mid s u) = 0) := by
  obtain ⟨h,k⟩ := hu
  have hb : 0 ≤ bow s := by unfold bow; positivity
  rcases le_total u 1 with m|m
  · rw [midL s h.le m]
    have z := mul_nonneg hb (le_min h.le (show 0 ≤ 1-u by linarith))
    simp only [gap]
    exact ⟨by linarith, fun hy _ => by rw [show -(bow s * min u (1-u)) = 0 by linarith]; ring⟩
  rw [midR s m k.le]
  have z := mul_nonneg hb (le_min (show 0 ≤ 2-u by linarith) (show 0 ≤ u-1 by linarith))
  simp only [gap]
  exact ⟨by linarith, fun _ hx => by rw [show 1 + bow s * min (2-u) (u-1) = 1 by linarith]; ring⟩

set_option maxHeartbeats 900000 in
lemma low_ne {s u v : ℝ} (hs : s ≤ 1) (h : u < v) : low s u ≠ low s v := by
  intro e
  have f := congrArg Prod.fst e
  have g := congrArg (fun p : Point => p.2.1) e
  simp only [low] at f g
  rcases lt_or_ge u 1 with k|k
  · rw [min_eq_left k.le] at f
    exact (lt_min h k).ne f
  rw [max_eq_right (show 0 ≤ u-s by linarith), max_eq_right (show 0 ≤ v-s by linarith)] at g
  linarith [max_le_max (le_refl (0:ℝ)) (show u-(2-s) ≤ v-(2-s) by linarith)]

set_option maxHeartbeats 900000 in
lemma mid_ne {s u v : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 2) (hv : v ∈ Set.Ioo (0:ℝ) 2)
    (h : u < v) : mid s u ≠ mid s v := by
  intro e
  rcases lt_or_ge u 1 with k|k
  · rw [midL s hu.1.le k.le] at e
    have f := congrArg Prod.fst e
    rcases le_total v 1 with l|l
    · rw [midL s hv.1.le l] at f
      exact h.ne f
    rw [midR s l hv.2.le] at f
    have hb : 0 ≤ bow s := by unfold bow; positivity
    dsimp at f
    exact k.not_ge (f.symm ▸ (show 1 ≤ 1 + bow s * min (2-v) (v-1) from
      le_add_of_nonneg_right (mul_nonneg hb (le_min (by linarith [hv.2]) (by linarith)))))
  rw [midR s k hu.2.le, midR s (k.trans h.le) hv.2.le] at e
  have g := congrArg (fun p : Point => p.2.1) e
  dsimp at g
  linarith

set_option maxHeartbeats 900000 in
lemma route_ne {s u v : ℝ} (j : Fin 3) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Ioo (0:ℝ) 2) (hv : v ∈ Set.Ioo (0:ℝ) 2) (h : u < v) :
    route j s u ≠ route j s v := by
  unfold route
  split_ifs
  · exact low_ne hs.2 h
  · exact mid_ne hu hv h
  intro e
  apply low_ne hs.2 (show 2-v < 2-u by linarith)
  simp only [high, turn, Prod.mk.injEq] at e
  ext <;> linarith [e.1,e.2.1,e.2.2]

noncomputable def tag (s : ℝ) (p : Point) : Fin 3 :=
  if p.2.1 < 0 ∨ 1 < p.1 then 1 else
    if 0 < gap s p then 0 else if gap s p < 0 then 2 else 1

set_option maxHeartbeats 900000 in
lemma read_tag {s u : ℝ} (j : Fin 3) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Ioo (0:ℝ) 2) :
    (route j s u).2.1 < (route j s u).1 ∧ tag s (route j s u) = j := by
  fin_cases j
  · obtain ⟨a,b,c,d⟩ := low_gap hs hu
    change _ ∧ tag s (low s u) = 0
    exact ⟨a, by simp [tag,not_lt.mpr b,not_lt.mpr c,d]⟩
  · obtain ⟨a,b⟩ := mid_gap hs hu
    change _ ∧ tag s (mid s u) = 1
    refine ⟨a, ?_⟩
    unfold tag
    split
    · rfl
    next h =>
      rw [b (le_of_not_gt (fun e => h (.inl e))) (le_of_not_gt (fun e => h (.inr e)))]
      simp
  obtain ⟨a,b,c,d⟩ := high_gap hs hu
  change _ ∧ tag s (high s u) = 2
  exact ⟨a, by simp [tag,not_lt.mpr b,not_lt.mpr c,d,not_lt.mpr d.le]⟩

-- Check both junctions, the initial net, clearance of the solid and unbounded escape.
set_option maxHeartbeats 900000 in
lemma initial_low {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 2) : low 0 u = bottom u := by
  unfold bottom
  split
  next h => rw [lowB hu.1 h,sub_zero]
  next h => rw [lowC (le_of_not_ge h) (show u ≤ 2-0 by simpa using hu.2),sub_zero]

set_option maxHeartbeats 900000 in
theorem at_start (i : Strand) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    net i 0 u = initial i u := by
  have h : min (0:ℝ) 1 = 0 := min_eq_left zero_le_one
  have k : max (0:ℝ) (0-1) = 0 := by norm_num
  have er : route i.2 0 u =
      (if i.2 = 0 then bottom u
       else if i.2 = 1 then (if u ≤ 1 then (u, 0, u/2) else (1, u-1, u/2))
       else turn (bottom (2-u))) := by
    unfold route
    split_ifs with h₀ h₁ h₂
    · exact initial_low hu
    · rw [midL 0 hu.1 h₂]
      simp [bow]
    · rw [midR 0 (le_of_not_ge h₂) hu.2]
      simp [bow]
    · unfold high
      rw [initial_low (u:=2-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  simp only [net,h,k,er,above,add_zero,initial,side]

set_option maxHeartbeats 900000 in
lemma ends (i : Strand) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    side i.1 (route i.2 s 0) = (0,0,s/2) ∧
    side i.1 (route i.2 s 2) = (1,1,1-s/2) := by
  have l := lowA hs.2 hs.1
  have r := lowD hs.2 (show 2-s ≤ 2 by linarith [hs.1])
  have m : mid s 0 = (0,0,s/2) := by norm_num [mid,tent]
  have n : mid s 2 = (1,1,1-s/2) := by norm_num [mid,tent]; ring
  have f : low s 0 = (0,0,s/2) := by simpa using l
  have g : low s 2 = (1,1,1-s/2) := by rw [r]; norm_num; ring
  have a : high s 0 = (0,0,s/2) := by simp [high,g,turn]
  have b : high s 2 = (1,1,1-s/2) := by simp [high,f,turn]
  unfold route
  split_ifs <;> simp only [f,g,m,n,a,b] <;> cases i.1 <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 900000 in
lemma carry (b : Bool) (r : ℝ) (f : ℝ → Point) (hf : inelastic f) :
    inelastic (fun u => above (side b (f u)) r) := by
  obtain ⟨B,h⟩ := hf
  refine ⟨B, fun u v a d e c => ?_⟩
  rw [← h u v a d e c]
  cases b <;> simp [above,side,reflectXY,distSq]
  ring

set_option maxHeartbeats 900000 in
lemma len (i : Strand) {t : ℝ} (ht : 0 ≤ t) : inelastic (net i t) := by
  have h : min t 1 ∈ Set.Icc (0:ℝ) 1 := ⟨le_min ht zero_le_one,min_le_right _ _⟩
  apply carry i.1 (max 0 (t-1)) (route i.2 (min t 1))
  unfold route
  split_ifs
  · exact length_low h
  · exact length_mid h
  · exact length_high h

set_option maxHeartbeats 900000 in
lemma route_clear (j : Fin 3) {s u : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 2) : clear s (route j s u) := by
  unfold route
  split_ifs
  · exact clear_low hs hu
  · exact clear_mid hs hu
  · exact clear_high hs hu

set_option maxHeartbeats 900000 in
lemma no_cut (i : Strand) {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    exterior (net i t u) := by
  have h : min t 1 ∈ Set.Icc (0:ℝ) 1 := ⟨le_min ht zero_le_one,min_le_right _ _⟩
  obtain ⟨a,_⟩ := route_clear i.2 h hu
  have q : ∀ p : Point, p.2.1 ≤ 0 ∨ 1 ≤ p.1 ∨ (min t 1 < 1 ∧ (p.2.2 = 0 ∨ p.2.2 = 1)) →
      exterior (above (side i.1 p) (max 0 (t-1))) := by
    intro p k
    rcases k with l|l|⟨m,l⟩
    · cases i.1 <;> simp [side,exterior,above,reflectXY,l]
    · cases i.1 <;> simp [side,exterior,above,reflectXY,l]
    have ht' : t < 1 := lt_of_not_ge (fun e => m.not_ge (le_min e le_rfl))
    have r : max 0 (t-1) = 0 := max_eq_left (by linarith)
    rcases l with l|l <;> cases i.1 <;> simp [side,exterior,above,reflectXY,l,r]
  exact q _ a

set_option maxHeartbeats 900000 in
lemma escape (h : ℝ) : ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 2,
    h < (net i t u).2.2 := by
  refine ⟨max 0 (h+2), le_max_left _ _, ?_⟩
  intro t ht i u hu
  have h₀ := le_trans (le_max_left _ _) ht
  have h₁ := le_trans (le_max_right _ _) ht
  have a := (route_clear i.2 (s:=min t 1) ⟨le_min h₀ zero_le_one,min_le_right _ _⟩ hu).2.1
  unfold net
  cases i.1 <;> simp only [above,side,reflectXY,Bool.false_eq_true,if_false,if_true] <;>
    linarith [le_max_right (0:ℝ) (t-1)]

-- The diagonal plane x = y separates reflected routes and contains the suspension.
set_option maxHeartbeats 900000 in
lemma unside {b c : Bool} {p q : Point} {r : ℝ} (hp : p.2.1 < p.1) (hq : q.2.1 < q.1)
    (h : above (side b p) r = above (side c q) r) : b = c ∧ p = q := by
  cases b <;> cases c <;> simp [above,side,reflectXY] at h ⊢
  · exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · linarith [h.1,h.2.1]
  · linarith [h.1,h.2.1]
  · exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

set_option maxHeartbeats 900000 in
lemma separate {i j : Strand} {u v t : ℝ} (ht : 0 ≤ t) (hu : u ∈ Set.Ioo (0:ℝ) 2)
    (hv : v ∈ Set.Ioo (0:ℝ) 2) (e : net i t u = net j t v) :
    i = j ∧ u = v := by
  have hs : min t 1 ∈ Set.Icc (0:ℝ) 1 := ⟨le_min ht zero_le_one,min_le_right _ _⟩
  obtain ⟨a,b⟩ := read_tag i.2 hs hu
  obtain ⟨c,d⟩ := read_tag j.2 hs hv
  obtain ⟨g,h⟩ := unside a c e
  have l : i.2 = j.2 := b.symm.trans ((congrArg (tag (min t 1)) h).trans d)
  have hij := Prod.ext g l
  subst j
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy u v with k|k|k
  · exact False.elim (route_ne i.2 hs hu hv k h)
  · exact k
  · exact False.elim (route_ne i.2 hs hv hu k h.symm)

set_option maxHeartbeats 900000 in
lemma off_diagonal (i : Strand) {u t : ℝ} (ht : 0 ≤ t) (hu : u ∈ Set.Ioo (0:ℝ) 2)
    (x z : ℝ) : net i t u ≠ (x,x,z) := by
  have hs : min t 1 ∈ Set.Icc (0:ℝ) 1 := ⟨le_min ht zero_le_one,min_le_right _ _⟩
  have a := (read_tag i.2 hs hu).1
  unfold net
  intro h
  cases e : i.1 <;> simp [e,above,side,reflectXY] at h <;> linarith [h.1,h.2.1]

set_option maxHeartbeats 900000 in
theorem good (t : ℝ) (ht : 0 ≤ t) : valid (fun i => net i t) := by
  let s := min t 1
  let r := max 0 (t-1)
  have hs : s ∈ Set.Icc (0:ℝ) 1 := ⟨le_min ht zero_le_one,min_le_right _ _⟩
  have start (i : Strand) : net i t 0 = (0,0,s/2+r) := by
    unfold net
    rw [(ends i hs).1]
    rfl
  have last (i : Strand) : net i t 2 = (1,1,1-s/2+r) := by
    unfold net
    rw [(ends i hs).2]
    rfl
  refine ⟨(0,0,s/2+r), (1,1,1-s/2+r), by simp,
    fun i => ⟨start i,last i,len i ht⟩,fun i _ hu => no_cut i ht hu, ?_, ?_⟩
  · intro h hh
    refine ⟨.inr (.inl le_rfl), ?_⟩
    intro i u hu
    change net i t u ≠ above (1,1,1-s/2+r) h
    obtain ⟨a,b⟩ := hu
    rcases a.eq_or_lt with e|e
    · subst u
      rw [start]
      simp [above]
    rcases b.eq_or_lt with f|f
    · subst u
      rw [last]
      simp [above,hh.ne']
    exact off_diagonal i ht ⟨e,f⟩ _ _
  intro i u hu
  exact ⟨off_diagonal i ht hu _ _, off_diagonal i ht hu _ _, fun _ _ hv h => separate ht hu hv h⟩

end Wire

theorem OMA.solution : type_of% @OMA.S_mo_361573.main := by
  exact ⟨Wire.net, Wire.net_cont, Wire.at_start, Wire.good, Wire.escape⟩
