import OMAReductions.R_oeis_a342843_R1

/-!
Attainment for the fixed containers in reduction receipt #19727 of A342843.
Both polygons contain the same equilateral triangle. A small square in that
triangle provides an initial packing for every disk count. Writing a disk as
the image of the fixed unit disk makes the containment constraints closed.
-/

open OMA.S_oeis_a342843 Set Real

private noncomputable def tri : Fin 3 → Point :=
  ![(1, 0), (-(1/2), Real.sqrt 3 / 2), (-(1/2), -(Real.sqrt 3 / 2))]

private lemma triangle_in (m : ℕ) (hm : m = 3 ∨ m = 6) (i : Fin 3) :
    tri i ∈ container m := by
  have plus : (Real.cos (Real.pi + Real.pi / 3), Real.sin (Real.pi + Real.pi / 3)) =
      tri 2 := by
    simp [tri, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have minus : (Real.cos (Real.pi - Real.pi / 3), Real.sin (Real.pi - Real.pi / 3)) =
      tri 1 := by
    simp [tri, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  rcases hm with rfl | rfl
  all_goals
    rw [container, if_neg (by decide)]
    apply subset_convexHull ℝ _
  · refine ⟨i, ?_⟩
    fin_cases i
    · norm_num [vertex, tri]
    · refine Eq.trans ?_ minus
      unfold vertex
      apply congrArg (fun θ : ℝ => (cos θ, sin θ))
      norm_num
      ring
    · refine Eq.trans ?_ plus
      unfold vertex
      apply congrArg (fun θ : ℝ => (cos θ, sin θ))
      norm_num
      ring
  · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
    fin_cases i
    · norm_num [vertex, tri]
    · refine Eq.trans ?_ minus
      unfold vertex
      apply congrArg (fun θ : ℝ => (cos θ, sin θ))
      norm_num
      ring
    · refine Eq.trans ?_ plus
      unfold vertex
      apply congrArg (fun θ : ℝ => (cos θ, sin θ))
      norm_num
      ring

private lemma square_in {m : ℕ} (hm : m = 3 ∨ m = 6) (x y : ℝ)
    (hx : |x| ≤ 1/8) (hy : |y| ≤ 1/8) : (x,y) ∈ container m := by
  have hm0 : m ≠ 0 := by omega
  have hc : Convex ℝ (container m) := by simp [container, hm0, convex_convexHull]
  have hz := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs : |Real.sqrt 3| ≤ 2 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith
  have hys : |y * Real.sqrt 3| ≤ 1/4 := by
    rw [abs_mul]
    calc
      _ ≤ (1/8:ℝ)*2 := mul_le_mul hy hs (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hys
  let w : Fin 3 → ℝ := ![(1+2*x)/3, (1-x+y*Real.sqrt 3)/3, (1-x-y*Real.sqrt 3)/3]
  have h := hc.sum_mem (t := Finset.univ) (w := w) (z := tri)
    (by intro i _; fin_cases i <;> simp [w] <;> linarith)
    (by simp [Fin.sum_univ_three, w]; ring) (fun i _ => triangle_in m hm i)
  convert h using 1
  ext <;> simp [Fin.sum_univ_three, w, tri] <;>
    nlinarith [congrArg (fun a : ℝ => y*a) hz]

private lemma initial (n m : ℕ) (hm : m = 3 ∨ m = 6) :
    ∃ r, ∃ c : Fin n → Point, IsPacking m r c := by
  let r : ℝ := 1 / (64 * ((n:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hscale : 64*((n:ℝ)+1)*r = 1 := by dsimp [r]; field_simp
  let c (i : Fin n) : Point := (3*r*i.val,0)
  refine ⟨r,c,hr,?_,?_⟩
  · intro i p hp
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hx := mul_le_mul_of_nonneg_left hi hr.le
    have h0 := mul_nonneg hr.le (Nat.cast_nonneg i.val (α := ℝ))
    have h1 := mul_nonneg hr.le (Nat.cast_nonneg n (α := ℝ))
    change (p.1-3*r*i.val)^2+(p.2-0)^2 ≤ r^2 at hp
    have hdx := abs_le_of_sq_le_sq' (show (p.1-3*r*i.val)^2 ≤ r^2 by nlinarith [sq_nonneg p.2]) hr.le
    have hdy := abs_le_of_sq_le_sq' (show p.2^2 ≤ r^2 by nlinarith [sq_nonneg (p.1-3*r*i.val)]) hr.le
    exact square_in hm _ _ (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  · intro i j hij
    have sep {a b : Fin n} (h : a < b) : 2*r ≤ 3*r*b.val - 3*r*a.val := by
      have h' : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from h)
      nlinarith [mul_le_mul_of_nonneg_left h' hr.le]
    change 4*r^2 ≤ (3*r*i.val-3*r*j.val)^2+(0-0)^2
    rcases lt_or_gt_of_ne hij with h | h
    · nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*r) ((by linarith [sep h]) : 0 ≤ 3*r*j.val-3*r*i.val) |>.2 (sep h)]
    · nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*r) ((by linarith [sep h]) : 0 ≤ 3*r*i.val-3*r*j.val) |>.2 (sep h)]

private abbrev UnitDisk := {u : Point // u.1^2 + u.2^2 ≤ 1}
private abbrev Config (n : ℕ) := ℝ × (Fin n → Point)

private def moved {n : ℕ} (z : Config n) (i : Fin n) (u : UnitDisk) : Point :=
  ((z.2 i).1 + z.1*u.val.1, (z.2 i).2 + z.1*u.val.2)

private def feasible (m n : ℕ) : Set (Config n) :=
  {z | 0 ≤ z.1 ∧ (∀ i u, moved z i u ∈ container m) ∧
    ∀ i j : Fin n, i ≠ j → 4*z.1^2 ≤ distSq (z.2 i) (z.2 j)}

private lemma closed_all {X : Type*} [TopologicalSpace X] {ι : Sort*} {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by ext; simp
  rw [e]
  exact isClosed_iInter h

private lemma closed_feasible {m n : ℕ} (hc : IsClosed (container m)) :
    IsClosed (feasible m n) := by
  unfold feasible
  apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
  apply IsClosed.inter
  · apply closed_all; intro i
    apply closed_all; intro u
    apply hc.preimage (f := fun z : Config n => moved z i u)
    unfold moved
    fun_prop
  · apply closed_all; intro i
    apply closed_all; intro j
    apply closed_all; intro _
    unfold distSq
    exact isClosed_le (by fun_prop) (by fun_prop)

private lemma pack_mem {n m : ℕ} {r : ℝ} {c : Fin n → Point} (h : IsPacking m r c) :
    (r,c) ∈ feasible m n := by
  refine ⟨h.1.le, ?_, h.2.2⟩
  intro i u
  apply h.2.1 i
  change ((c i).1+r*u.val.1-(c i).1)^2+((c i).2+r*u.val.2-(c i).2)^2 ≤ r^2
  nlinarith [mul_le_mul_of_nonneg_left u.property (sq_nonneg r)]

private lemma pack_of_mem {n m : ℕ} {z : Config n} (h : z ∈ feasible m n) (hr : 0 < z.1) :
    IsPacking m z.1 z.2 := by
  refine ⟨hr, ?_, h.2.2⟩
  intro i p hp
  let u : UnitDisk := ⟨((p.1-(z.2 i).1)/z.1,(p.2-(z.2 i).2)/z.1), by
    change ((p.1-_)/z.1)^2+((p.2-_)/z.1)^2 ≤ 1
    rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hr)]
    exact hp⟩
  have he : moved z i u = p := by
    ext <;> dsimp [moved,u] <;> field_simp <;> ring
  exact he ▸ h.2.1 i u

theorem OMA.solution : OMA.R_oeis_a342843_R1.H1 := by
  intro n hn m hm
  have hm0 : m ≠ 0 := by omega
  have K : IsCompact (container m) := by
    simpa [container, hm0] using (finite_range (vertex m)).isCompact_convexHull (𝕜 := ℝ)
  have Kx := K.image (continuous_fst : Continuous (Prod.fst : Point → ℝ))
  obtain ⟨L,hL⟩ := Kx.bddBelow
  obtain ⟨U,hU⟩ := Kx.bddAbove
  let box : Set (Config n) := Icc 0 (U-L) ×ˢ Set.univ.pi (fun _ => container m)
  have hbox : IsCompact box :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => K)
  have inside (z : Config n) (hz : z ∈ feasible m n) : z ∈ box := by
    have centers (i : Fin n) : z.2 i ∈ container m := by
      simpa [moved] using hz.2.1 i (⟨(0,0), by norm_num⟩ : UnitDisk)
    let i : Fin n := ⟨0,hn⟩
    have h₀ := hL (mem_image_of_mem Prod.fst (centers i))
    have h₁ := hU (mem_image_of_mem Prod.fst (hz.2.1 i (⟨(1,0), by norm_num⟩ : UnitDisk)))
    change _ ≤ (z.2 i).1 at h₀
    change (z.2 i).1 + z.1*1 ≤ _ at h₁
    exact ⟨⟨hz.1,by linarith⟩,fun i _ => centers i⟩
  have compact := hbox.of_isClosed_subset (closed_feasible K.isClosed) inside
  obtain ⟨r,c,hc⟩ := initial n m hm
  have start := pack_mem hc
  obtain ⟨z,hz,hmx⟩ := compact.exists_isMaxOn ⟨(r,c),start⟩ continuous_fst.continuousOn
  have maximal := isMaxOn_iff.mp hmx
  have hr := hc.1.trans_le (maximal (r,c) start)
  refine ⟨z.1,z.2,pack_of_mem hz hr,?_⟩
  intro s b hb
  have hsr : s ≤ z.1 := maximal (s,b) (pack_mem hb)
  have harea : 0 ≤ containerArea m := by
    rw [containerArea, if_neg hm0]
    have hm3 : 3 ≤ m := by omega
    have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm3
    apply mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 Real.pi_pos.le, Real.pi_pos]
  unfold density
  gcongr
  exact hb.1.le
