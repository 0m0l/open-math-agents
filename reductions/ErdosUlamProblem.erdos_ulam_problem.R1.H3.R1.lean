import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R1

-- Reduction ErdosUlamProblem.erdos_ulam_problem.R1.H3.R1 of step ErdosUlamProblem.erdos_ulam_problem.R1.H3
-- Credit: @Ethant35

/-!
Finite integral patterns and the escape of two focal denominators.

Use the quadratic form x²+k y². Mark two points O=(0,0), E=(1,0).
For finitely many prescribed rectangles, clearing denominators turns the
problem into integer square equations on a homothetic grid. No coherence
of the grids as more rectangles are added is assumed. We solve all finite
patterns lying on one conic x²+k y²=x+a y by a simultaneous perturbation
of the circle and its chord parameters. In the coordinates (x,√k y)
these conics are precisely the circles through O and E.

A separate height question concerns just one marked rectangle and two
distances. Both distances may vary with the configuration, and the other
points have no height restrictions at all. Subtracting the two circle
equations bounds the possible marked points by a finite set. Filtering on
finite lists of tests then freezes one representative without losing any
finite extension, and countable recursion builds a dense clique.

The converse finite necessity and an exact boxwise height criterion are
proved separately below. The latter uses an ultrafilter on finite tests.
-/
namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1_H3_R1

open Filter Topology

/-- Finite integral patterns at one fixed k. We remove every test that can
be met on one rational conic through the two foci, including single boxes. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ∀ s : Finset ((ℚ × ℚ) × (ℚ × ℚ)), 2 ≤ s.card →
      ¬ (∃ a : ℚ, ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p : ℚ × ℚ, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 ∧
          p.1^2+(k:ℚ)*p.2^2=p.1+a*p.2) →
      ∃ D : ℕ, 0 < D ∧ ∃ P : Finset (ℤ × ℤ), (0,0) ∈ P ∧ ((D:ℤ),0) ∈ P ∧
        (∀ p ∈ P, ∀ q ∈ P, ∃ r : ℤ, (p.1-q.1)^2+(k:ℤ)*(p.2-q.2)^2=r^2) ∧
        ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
          ∃ p ∈ P, b.1.1*D < p.1 ∧ (p.1:ℚ) < b.1.2*D ∧
            b.2.1*D < p.2 ∧ (p.2:ℚ) < b.2.2*D

/-- Local height question. For a frozen finite base F, if arbitrary finite
box tests can be met, then in one marked box we can bound a common
denominator of just the two focal distances, uniformly in the other tests. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : Finset (ℚ × ℚ), (0,0) ∈ F → (1,0) ∈ F →
    let C := fun (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (U : Finset (ℚ × ℚ)) =>
      F ⊆ U ∧ (∀ p ∈ U, ∀ q ∈ U, ∃ r : ℚ,
        (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=r^2) ∧
      ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2
    (∀ s, ∃ U, C s U) →
    ∀ l r t u : ℚ, l < r → t < u →
      ∃ D : ℕ, 0 < D ∧ ∀ s, ∃ U, C s U ∧
        ∃ p ∈ U, l < p.1 ∧ p.1 < r ∧ t < p.2 ∧ p.2 < u ∧
          ∃ a b : ℤ, (D:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(a:ℚ)^2 ∧
            (D:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(b:ℚ)^2

section

/-- Two prescribed focal radii give at most a reflected pair. -/
private lemma two_circles (k D : ℕ) (hk : 0 < k) (hd : 0 < D) (a b : ℤ) :
    {p : ℚ × ℚ | (D:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(a:ℚ)^2 ∧
      (D:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(b:ℚ)^2}.Finite := by
  let S := {p : ℚ × ℚ | (D:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(a:ℚ)^2 ∧
      (D:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(b:ℚ)^2}
  change S.Finite
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h]; exact Set.finite_empty
  refine (Set.Finite.insert p (Set.finite_singleton (p.1,-p.2))).subset ?_
  rintro q ⟨h₁,h₂⟩
  obtain ⟨h₃,h₄⟩ := hp
  have hD : (D:ℚ)^2 ≠ 0 := by positivity
  have hK : (k:ℚ) ≠ 0 := by positivity
  have e₁ := mul_left_cancel₀ hD (h₁.trans h₃.symm)
  have e₂ := mul_left_cancel₀ hD (h₂.trans h₄.symm)
  have ex : q.1 = p.1 := by linarith
  rw [ex] at e₁
  have ey := mul_left_cancel₀ hK (add_left_cancel e₁)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with ey | ey
  · exact Or.inl (Prod.ext ex ey)
  · exact Or.inr (Prod.ext ex ey)

private lemma box_sq {l r x : ℚ} (hl : l < x) (hr : x < r) : x^2 ≤ l^2+r^2 := by
  rcases le_total x 0 with h|h
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg l]

private lemma bound_int (c : ℚ) (a : ℤ) (ha : (a:ℚ)^2 ≤ c) :
    a ∈ Set.Icc (-⌊c+1⌋) ⌊c+1⌋ := by
  constructor
  · rw [neg_le]; apply Int.le_floor.mpr
    push_cast
    nlinarith [sq_nonneg ((a:ℚ)+1)]
  · apply Int.le_floor.mpr
    nlinarith [sq_nonneg ((a:ℚ)-1)]

/-- The common denominator by itself suffices in a bounded box. -/
private lemma bounded_foci (k D : ℕ) (hk : 0 < k) (hd : 0 < D) (l r t u : ℚ) :
    {p : ℚ × ℚ | l < p.1 ∧ p.1 < r ∧ t < p.2 ∧ p.2 < u ∧
      ∃ a b : ℤ, (D:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(a:ℚ)^2 ∧
        (D:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(b:ℚ)^2}.Finite := by
  let c := (D:ℚ)^2*(l^2+r^2+(k:ℚ)*(t^2+u^2))
  let e := (D:ℚ)^2*((l-1)^2+(r-1)^2+(k:ℚ)*(t^2+u^2))
  have ha := Set.finite_Icc (-⌊c+1⌋) ⌊c+1⌋
  have hb := Set.finite_Icc (-⌊e+1⌋) ⌊e+1⌋
  refine (ha.biUnion (fun a _ => hb.biUnion (fun b _ => two_circles k D hk hd a b))).subset ?_
  rintro p ⟨hl,hr,ht,hu,a,b,h₁,h₂⟩
  have hy := mul_le_mul_of_nonneg_left (box_sq ht hu) (Nat.cast_nonneg (α := ℚ) k)
  have hA : (a:ℚ)^2 ≤ c := by
    rw [← h₁]
    exact mul_le_mul_of_nonneg_left (add_le_add (box_sq hl hr) hy) (sq_nonneg _)
  have hB : (b:ℚ)^2 ≤ e := by
    rw [← h₂]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (box_sq (sub_lt_sub_right hl 1) (sub_lt_sub_right hr 1)) hy) (sq_nonneg _)
  exact Set.mem_biUnion (bound_int _ _ hA) (Set.mem_biUnion (bound_int _ _ hB) ⟨h₁,h₂⟩)

/-- The marked point can be made independent of the entire finite test.
Frequent occurrence is taken on finite families ordered by inclusion. -/
private lemma freeze (h : H2) (k : ℕ) (hk : 0 < k)
    (F : Finset (ℚ × ℚ)) (ho : (0,0) ∈ F) (he : (1,0) ∈ F) :
    let C := (fun (k : ℕ) (F : Finset (ℚ × ℚ))
      (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (U : Finset (ℚ × ℚ)) =>
    F ⊆ U ∧ (∀ p ∈ U, ∀ q ∈ U, ∃ r : ℚ,
      (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=r^2) ∧
    ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2)
    (∀ s, ∃ U, C k F s U) →
      ∀ l r t u : ℚ, l < r → t < u →
        ∃ p : ℚ × ℚ, (l < p.1 ∧ p.1 < r ∧ t < p.2 ∧ p.2 < u) ∧
          ∀ s, ∃ U, C k (insert p F) s U := by
  intro C hF l r t u hl ht
  obtain ⟨D,hd,hD⟩ := h k hk F ho he hF l r t u hl ht
  let A := {p : ℚ × ℚ | l < p.1 ∧ p.1 < r ∧ t < p.2 ∧ p.2 < u ∧
      ∃ a b : ℤ, (D:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(a:ℚ)^2 ∧
        (D:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(b:ℚ)^2}
  have ha : A.Finite := bounded_foci k D hk hd l r t u
  have hfreq : ∃ᶠ s in atTop, ∃ p ∈ A, ∃ U, C k (insert p F) s U := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro s
    obtain ⟨U,⟨hs,hq,hc⟩,p,hp,hbox⟩ := hD s
    exact ⟨p,hbox,U,Finset.insert_subset_iff.mpr ⟨hp,hs⟩,hq,hc⟩
  obtain ⟨p,hp,hps⟩ := ha.frequently_exists.mp hfreq
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩,?_⟩
  intro s
  obtain ⟨s',⟨U,hsub,hq,hcov⟩,hss⟩ := (hps.and_eventually (eventually_ge_atTop s)).exists
  exact ⟨U,hsub,hq,fun b hb => hcov b (hss hb)⟩

/-- Algebraic conversion for a square norm. The square root can have either
sign, and the zero-denominator case is horizontal. -/
private lemma square_param (k : ℕ) (hk : 0 < k) (x y d : ℚ)
    (h : x^2+(k:ℚ)*y^2=d^2) :
    ∃ c a b : ℚ, x=c*(a^2-(k:ℚ)*b^2) ∧ y=2*c*a*b := by
  by_cases he : d+x=0
  · have hne : (k:ℚ) ≠ 0 := by positivity
    have hd : d = -x := by linarith
    rw [hd,neg_sq] at h
    have : y = 0 := by
      have he' : (k:ℚ)*y^2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he').resolve_left hne)
    exact ⟨x,1,0,by ring,by rw [this]; ring⟩
  · refine ⟨1/(2*(d+x)),d+x,y,?_,?_⟩
    · field_simp
      nlinarith
    · field_simp

/-- Grow a chain of finite bases by enumerating all rational rectangles.
An empty test on a later base certifies the distance between earlier sites. -/
private lemma grow (h : H2) (k : ℕ) (hk : 0 < k) :
    let C := (fun (k : ℕ) (F : Finset (ℚ × ℚ))
      (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (U : Finset (ℚ × ℚ)) =>
    F ⊆ U ∧ (∀ p ∈ U, ∀ q ∈ U, ∃ r : ℚ,
      (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=r^2) ∧
    ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2)
    (∀ s, ∃ U, C k {(0,0),(1,0)} s U) →
      OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H3 := by
  intro C hstart
  obtain ⟨b,hb⟩ := exists_surjective_nat ((ℚ × ℚ) × (ℚ × ℚ))
  let G := {F : Finset (ℚ × ℚ) // (0,0) ∈ F ∧ (1,0) ∈ F ∧ ∀ s, ∃ U, C k F s U}
  let base : G := ⟨{(0,0),(1,0)},by simp,by simp,hstart⟩
  have step (n : ℕ) (F : G) : ∃ F' : G, F.1 ⊆ F'.1 ∧
      ((b n).1.1 < (b n).1.2 → (b n).2.1 < (b n).2.2 →
        ∃ p ∈ F'.1, (b n).1.1 < p.1 ∧ p.1 < (b n).1.2 ∧
          (b n).2.1 < p.2 ∧ p.2 < (b n).2.2) := by
    by_cases hv : (b n).1.1 < (b n).1.2 ∧ (b n).2.1 < (b n).2.2
    · obtain ⟨p,hp,he⟩ := freeze h k hk F.1 F.2.1 F.2.2.1 F.2.2.2 _ _ _ _ hv.1 hv.2
      have hs : F.1 ⊆ insert p F.1 := Finset.subset_insert _ _
      exact ⟨⟨insert p F.1,hs F.2.1,hs F.2.2.1,he⟩,hs,
        fun _ _ => ⟨p,Finset.mem_insert_self _ _,hp⟩⟩
    · exact ⟨F,Finset.Subset.refl _,fun h₁ h₂ => (hv ⟨h₁,h₂⟩).elim⟩
  choose nextBase hsub hhit using step
  let chain : ℕ → G := Nat.rec base nextBase
  have mono : Monotone (fun n => (chain n).1) :=
    monotone_nat_of_le_succ (fun n => hsub n (chain n))
  refine ⟨k,{p | ∃ n, p ∈ (chain n).1},hk,?_,?_⟩
  · intro l r t u hl ht
    obtain ⟨n,hn⟩ := hb ((l,r),(t,u))
    have hh := hhit n (chain n)
    rw [hn] at hh
    obtain ⟨p,hp,hbox⟩ := hh hl ht
    exact ⟨p,⟨n+1,hp⟩,hbox⟩
  · rintro p ⟨n,hp⟩ q ⟨m,hq⟩
    obtain ⟨U,hs,hd,_⟩ := (chain (max n m)).2.2.2 ∅
    obtain ⟨z,hz⟩ := hd p (hs (mono (le_max_left n m) hp))
      q (hs (mono (le_max_right n m) hq))
    exact square_param k hk _ _ z hz

/-- Scale a finite integral pattern back to the two fixed foci. -/
private lemma grid_to_base (k : ℕ) (s : Finset ((ℚ × ℚ) × (ℚ × ℚ)))
    (D : ℕ) (hd : 0 < D) (P : Finset (ℤ × ℤ))
    (ho : (0,0) ∈ P) (he : ((D:ℤ),0) ∈ P)
    (hs : ∀ p ∈ P, ∀ q ∈ P, ∃ r : ℤ, (p.1-q.1)^2+(k:ℤ)*(p.2-q.2)^2=r^2)
    (hb : ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      ∃ p ∈ P, b.1.1*D < p.1 ∧ (p.1:ℚ) < b.1.2*D ∧
        b.2.1*D < p.2 ∧ (p.2:ℚ) < b.2.2*D) :
    ∃ U, (fun (k : ℕ) (F : Finset (ℚ × ℚ))
      (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (U : Finset (ℚ × ℚ)) =>
    F ⊆ U ∧ (∀ p ∈ U, ∀ q ∈ U, ∃ r : ℚ,
      (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=r^2) ∧
    ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2) k {(0,0),(1,0)} s U := by
  let f : ℤ × ℤ → ℚ × ℚ := fun p => ((p.1:ℚ)/D,(p.2:ℚ)/D)
  have hD : (0:ℚ) < D := by exact_mod_cast hd
  refine ⟨P.image f,Finset.insert_subset_iff.mpr ⟨?_,Finset.singleton_subset_iff.mpr ?_⟩,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨(0,0),ho,by simp [f]⟩
  · exact Finset.mem_image.mpr ⟨((D:ℤ),0),he,by simp [f,ne_of_gt hD]⟩
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨z,hz⟩ := hs a ha b hb
    have hh : ((a.1:ℚ)-b.1)^2+(k:ℚ)*((a.2:ℚ)-b.2)^2=(z:ℚ)^2 := by exact_mod_cast hz
    refine ⟨(z:ℚ)/D,?_⟩
    dsimp only [f]
    rw [← sub_div,← sub_div,div_pow,div_pow,div_pow,← mul_div_assoc,← add_div,hh]
  · intro b h hl ht
    obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := hb b h hl ht
    exact ⟨f p,Finset.mem_image_of_mem _ hp,(lt_div_iff₀ hD).mpr h₁,(div_lt_iff₀ hD).mpr h₂,
      (lt_div_iff₀ hD).mpr h₃,(div_lt_iff₀ hD).mpr h₄⟩

private lemma dense_pick {X ι : Type} [TopologicalSpace X] {f : ι → X}
    (hf : DenseRange f) {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ i, f i ∈ s := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hs
  obtain ⟨i,hi⟩ := hf.exists_mem_open ho ⟨x,hx⟩
  exact ⟨i,hU hi⟩

/-- Rational slopes with square slope²+k are dense. Use the two factors
of a difference of squares as the parameter and its reciprocal times k. -/
private lemma slope_dense (k : ℕ) (hk : 0 < k) :
    DenseRange (fun a : {u : ℚ // ∃ z : ℚ, u^2+(k:ℚ)=z^2} => (a.1:ℝ)) := by
  intro x
  apply mem_closure_iff.mpr
  intro S ho hx
  let q := x + Real.sqrt (x^2+(k:ℝ))
  have hK : (0:ℝ) < k := by positivity
  have hs : (q-x)^2=x^2+(k:ℝ) := by
    unfold q
    rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
  have hq : q ≠ 0 := by
    intro e
    rw [e] at hs
    nlinarith
  let f := fun t : ℝ => (t-(k:ℝ)/t)/2
  have hc : ContinuousAt f q := by unfold f; fun_prop
  have hqf : f q=x := by
    unfold f
    field_simp
    nlinarith
  have hmem : f ⁻¹' S ∈ 𝓝 q := hc.preimage_mem_nhds (ho.mem_nhds (by rwa [hqf]))
  have hn : {t : ℝ | t ≠ 0} ∈ 𝓝 q := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hq
  obtain ⟨u,hu,hu'⟩ := dense_pick (Rat.denseRange_cast (𝕜 := ℝ)) (inter_mem hmem hn)
  have hne : u ≠ (0:ℚ) := by
    intro e
    apply hu'
    rw [e,Rat.cast_zero]
  let a : ℚ := (u-(k:ℚ)/u)/2
  have ha : ∃ z : ℚ, a^2+(k:ℚ)=z^2 := by
    refine ⟨(u+(k:ℚ)/u)/2,?_⟩
    unfold a
    field_simp
    ring
  exact ⟨f (u:ℝ),hu,⟨⟨a,ha⟩,by dsimp [a,f]; push_cast; rfl⟩⟩

private lemma slope_dense_rat (k : ℕ) (hk : 0 < k) :
    DenseRange (fun a : {v : ℚ // ∃ z : ℚ, v^2+(k:ℚ)=z^2} => a.1) := by
  intro x
  apply mem_closure_iff.mpr
  intro S ho hx
  obtain ⟨l,r,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have h : (l:ℝ)<r := by exact_mod_cast hx.1.trans hx.2
  obtain ⟨v,hv⟩ := (slope_dense k hk).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr h)
  refine ⟨v.1,hs ⟨?_,?_⟩,⟨v,rfl⟩⟩
  · exact_mod_cast hv.1
  · exact_mod_cast hv.2

/-- A rational point on x²+k y²=x+h y gives a hit for every nearby
circle parameter a. Only the slope needs to be approximated here. -/
private lemma move_site (k : ℕ) (hk : 0 < k) (h l r t u : ℚ)
    (p : ℚ × ℚ) (h₁ : l < p.1) (h₂ : p.1 < r) (h₃ : t < p.2) (h₄ : p.2 < u)
    (hp : p.1^2+(k:ℚ)*p.2^2=p.1+h*p.2) :
    let P := (fun a v : ℚ => (v*((v+a)/(v^2+(k:ℚ))), (v+a)/(v^2+(k:ℚ))))
    let S := (fun a : ℚ => {p : ℚ × ℚ | p=(0,0) ∨ p=(1,0) ∨
      ∃ v : ℚ, (∃ z : ℚ, v^2+(k:ℚ)=z^2) ∧ p=P a v})
    ∀ᶠ a in 𝓝 h, ∃ q ∈ S a, l < q.1 ∧ q.1 < r ∧ t < q.2 ∧ q.2 < u := by
  intro P S
  by_cases hy : p.2=0
  · rw [hy] at hp
    have hxy : p.1*(p.1-1)=0 := by linarith
    apply Eventually.of_forall
    intro a
    refine ⟨p,?_,h₁,h₂,h₃,h₄⟩
    rcases mul_eq_zero.mp hxy with e|e
    · exact Or.inl (Prod.ext e hy)
    · exact Or.inr (Or.inl (Prod.ext (sub_eq_zero.mp e) hy))
  let v := p.1/p.2
  have hk' : (0:ℚ) < k := by positivity
  have ev : (v+h)/(v^2+(k:ℚ))=p.2 := by
    apply (div_eq_iff (by positivity : v^2+(k:ℚ) ≠ 0)).mpr
    unfold v
    field_simp
    linarith
  have ep : P h v=p := by
    dsimp only [P]
    rw [ev,show v*p.2=p.1 by exact div_mul_cancel₀ _ hy]
  let f : ℚ × ℚ → ℚ × ℚ := fun z => P z.1 z.2
  have hc : ContinuousAt f (h,v) := by
    have hn : (h,v).2^2+(k:ℚ) ≠ 0 := by positivity
    unfold f P
    fun_prop
  have he : f ⁻¹' (Set.Ioo l r ×ˢ Set.Ioo t u) ∈ 𝓝 (h,v) := by
    apply hc.preimage_mem_nhds
    apply (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    change P h v ∈ _
    rw [ep]
    exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨w,hw⟩ := dense_pick (slope_dense_rat k hk) hB
  filter_upwards [hA] with a ha
  have hh : f (a,w.1) ∈ Set.Ioo l r ×ˢ Set.Ioo t u := hsub ⟨ha,hw⟩
  exact ⟨P a w.1,Or.inr (Or.inr ⟨w.1,w.2,rfl⟩),hh.1.1,hh.1.2,hh.2.1,hh.2.2⟩

/-- The squared chord factors into three square norms and a square
difference of slopes. The endpoint (1,0) is the missing parameter at infinity. -/
private lemma chords (k : ℕ) (hk : 0 < k) (a d : ℚ) (hd : a^2+(k:ℚ)=d^2) :
    let P := (fun a v : ℚ => (v*((v+a)/(v^2+(k:ℚ))), (v+a)/(v^2+(k:ℚ))))
    let S := (fun a : ℚ => {p : ℚ × ℚ | p=(0,0) ∨ p=(1,0) ∨
      ∃ v : ℚ, (∃ z : ℚ, v^2+(k:ℚ)=z^2) ∧ p=P a v})
    ∀ p ∈ S a, ∀ q ∈ S a, ∃ z : ℚ, (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=z^2 := by
  intro P S
  have desc (p : ℚ × ℚ) (hp : p ∈ S a) :
      p=(1,0) ∨ ∃ v z : ℚ, v^2+(k:ℚ)=z^2 ∧ p=P a v := by
    rcases hp with rfl|rfl|⟨v,⟨z,hz⟩,hv⟩
    · exact Or.inr ⟨-a,d,by rw [neg_sq,hd],by simp [P]⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v,z,hz,hv⟩
  have hk' : (0:ℚ) < k := by positivity
  have endpt (v z : ℚ) (hz : v^2+(k:ℚ)=z^2) :
      ((P a v).1-1)^2+(k:ℚ)*((P a v).2-0)^2=(d/z)^2 := by
    dsimp only [P]
    rw [div_pow d z,← hd,← hz]
    have h : v^2+(k:ℚ) ≠ 0 := by positivity
    field_simp
    ring
  intro p hp q hq
  rcases desc p hp with rfl|⟨v,z,hz,rfl⟩ <;>
    rcases desc q hq with rfl|⟨w,r,hr,rfl⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨d/r,by dsimp only; rw [← endpt w r hr]; ring⟩
  · exact ⟨d/z,endpt v z hz⟩
  · refine ⟨d*(v-w)/(z*r),?_⟩
    dsimp only [P]
    rw [div_pow,mul_pow d (v-w),mul_pow z r,← hd,← hz,← hr]
    have hv : v^2+(k:ℚ) ≠ 0 := by positivity
    have hw : w^2+(k:ℚ) ≠ 0 := by positivity
    field_simp
    ring

/-- Finite intersection of the parameter neighborhoods, followed by
a single dense choice, settles all the boxes at once. -/
private lemma pencil_tests (k : ℕ) (hk : 0 < k)
    (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (h : (∃ a : ℚ, ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p : ℚ × ℚ, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 ∧
          p.1^2+(k:ℚ)*p.2^2=p.1+a*p.2)) :
    ∃ U, (fun (k : ℕ) (F : Finset (ℚ × ℚ))
      (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) (U : Finset (ℚ × ℚ)) =>
    F ⊆ U ∧ (∀ p ∈ U, ∀ q ∈ U, ∃ r : ℚ,
      (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=r^2) ∧
    ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2) k {(0,0),(1,0)} s U := by
  obtain ⟨a,ha⟩ := h
  let P := (fun a v : ℚ => (v*((v+a)/(v^2+(k:ℚ))), (v+a)/(v^2+(k:ℚ))))
  let S := (fun a : ℚ => {p : ℚ × ℚ | p=(0,0) ∨ p=(1,0) ∨
      ∃ v : ℚ, (∃ z : ℚ, v^2+(k:ℚ)=z^2) ∧ p=P a v})
  have hv : ∀ᶠ c in 𝓝 a, ∀ b ∈ s, ∃ p ∈ S c,
      (b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2) := by
    apply (eventually_all_finset s).mpr
    intro b hb
    by_cases hvalid : b.1.1 < b.1.2 ∧ b.2.1 < b.2.2
    · obtain ⟨p,h₁,h₂,h₃,h₄,hp⟩ := ha b hb hvalid.1 hvalid.2
      filter_upwards [move_site k hk a _ _ _ _ p h₁ h₂ h₃ h₄ hp] with c hc
      obtain ⟨q,hq,hbox⟩ := hc
      exact ⟨q,hq,fun _ _ => hbox⟩
    · exact Eventually.of_forall (fun c => ⟨(0,0),Or.inl rfl,
        fun h₁ h₂ => (hvalid ⟨h₁,h₂⟩).elim⟩)
  obtain ⟨c,hc⟩ := dense_pick (slope_dense_rat k hk) hv
  obtain ⟨d,hd⟩ := c.2
  change ∀ b ∈ s, ∃ p ∈ S c.1, _ at hc
  choose! f hf hbox using hc
  let U := insert ((0,0) : ℚ × ℚ) (insert (1,0) (s.image f))
  have hU (p : ℚ × ℚ) (hp : p ∈ U) : p ∈ S c.1 := by
    simp only [U,Finset.mem_insert,Finset.mem_image] at hp
    rcases hp with rfl|rfl|⟨b,hb,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact hf b hb
  refine ⟨U,?_,fun p hp q hq => chords k hk c.1 d hd p (hU p hp) q (hU q hq),?_⟩
  · simp [U]
  · intro b hb h₁ h₂
    exact ⟨f b,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hb)),hbox b hb h₁ h₂⟩

private lemma singleton_pencil (k : ℕ) (s : Finset ((ℚ × ℚ) × (ℚ × ℚ)))
    (hs : s.card ≤ 1) : (∃ a : ℚ, ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p : ℚ × ℚ, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 ∧
          p.1^2+(k:ℚ)*p.2^2=p.1+a*p.2) := by
  by_cases hv : ∃ b ∈ s, b.1.1 < b.1.2 ∧ b.2.1 < b.2.2
  · obtain ⟨b,hb,h₁,h₂⟩ := hv
    obtain ⟨x,hx,hx'⟩ := exists_between h₁
    obtain ⟨y,hy,hy',hn⟩ : ∃ y : ℚ, b.2.1 < y ∧ y < b.2.2 ∧ y ≠ 0 := by
      obtain ⟨v,ha,hc⟩ := exists_between h₂
      by_cases e : v = 0
      · obtain ⟨z,hz,hz'⟩ := exists_between hc
        exact ⟨z,ha.trans hz,hz',by linarith⟩
      exact ⟨v,ha,hc,e⟩
    refine ⟨(x^2+(k:ℚ)*y^2-x)/y,?_⟩
    intro c hc _ _
    rw [Finset.card_le_one.mp hs c hc b hb]
    exact ⟨(x,y),hx,hx',hy,hy',by dsimp only; rw [div_mul_cancel₀ _ hn]; ring⟩
  · exact ⟨0,fun b hb h₁ h₂ => (hv ⟨b,hb,h₁,h₂⟩).elim⟩

/-- The finite requirement is necessary. First normalize two points using
division in the quadratic extension, written entirely in rational coordinates.
The scaling factor is a rational distance between the chosen points. -/
private lemma normalize_pair (h : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H3) :
    ∃ (k : ℕ) (S : Set (ℚ × ℚ)), 0 < k ∧ (0,0) ∈ S ∧ (1,0) ∈ S ∧ Dense S ∧
      ∀ p ∈ S, ∀ q ∈ S, ∃ z : ℚ, (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=z^2 := by
  obtain ⟨k,T,hk,hb,hp⟩ := h
  have hT : Dense T := by
    rintro ⟨x,y⟩
    apply mem_closure_iff.mpr
    intro V ho hx
    obtain ⟨U,hU,W,hW,hs⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hx)
    obtain ⟨l,r,hx,hsx⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨t,u,hy,hsy⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
    obtain ⟨p,ht,hl,hr,ha,hb'⟩ := hb l r t u (hx.1.trans hx.2) (hy.1.trans hy.2)
    exact ⟨p,hs ⟨hsx ⟨hl,hr⟩,hsy ⟨ha,hb'⟩⟩,ht⟩
  have hs (p : ℚ × ℚ) (h₁ : p ∈ T) (q : ℚ × ℚ) (h₂ : q ∈ T) :
      ∃ z : ℚ, (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=z^2 := by
    obtain ⟨c,a,b,hx,hy⟩ := hp p h₁ q h₂
    exact ⟨c*(a^2+(k:ℚ)*b^2),by rw [hx,hy]; ring⟩
  obtain ⟨p,hp,_,hpr,_⟩ := hb 0 1 0 1 (by decide) (by decide)
  obtain ⟨q,hq,hql,_⟩ := hb 1 2 0 1 (by decide) (by decide)
  let a := q.1-p.1
  let b := q.2-p.2
  let N := a^2+(k:ℚ)*b^2
  have ha : 0 < a := sub_pos.mpr (hpr.trans hql)
  have hn : N ≠ 0 := by unfold N; positivity
  obtain ⟨d,hd⟩ := hs q hq p hp
  change N=d^2 at hd
  let f : ℚ × ℚ → ℚ × ℚ := fun x =>
    ((a*(x.1-p.1)+(k:ℚ)*b*(x.2-p.2))/N,(a*(x.2-p.2)-b*(x.1-p.1))/N)
  have hf : Function.Surjective f := by
    rintro ⟨x,y⟩
    refine ⟨(p.1+a*x-k*b*y,p.2+b*x+a*y),Prod.ext ?_ ?_⟩ <;>
      dsimp only [f] <;> apply (div_eq_iff hn).mpr <;> unfold N <;> ring
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨k,f '' T,hk,⟨p,hp,by simp [f]⟩,⟨q,hq,?_⟩,hf.denseRange.dense_image hc hT,?_⟩
  · change ((a*a+(k:ℚ)*b*b)/N,(a*b-b*a)/N) = ((1:ℚ),(0:ℚ))
    rw [show a*a+(k:ℚ)*b*b=N by unfold N; ring,div_self hn,mul_comm b a,sub_self,zero_div]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := hs x hx y hy
    refine ⟨z/d,?_⟩
    dsimp only [f]
    rw [div_pow z d,← hd,← hz]
    field_simp
    unfold N
    ring

/-- Include both distances and coordinates in the common denominator. This yields integer square roots directly. -/
private lemma common (A : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ A, ∃ z : ℤ, (z:ℚ) = D*a := by
  refine ⟨∏ a ∈ A, a.den,Finset.prod_pos (fun a _ => a.den_pos),?_⟩
  intro a ha
  obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem Rat.den ha
  refine ⟨(m:ℤ)*a.num,?_⟩
  rw [hm]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

private lemma pick_site (S : Set (ℚ × ℚ)) (ho : (0,0) ∈ S)
    (hd : Dense S) (b : (ℚ × ℚ) × (ℚ × ℚ)) :
    ∃ p ∈ S, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
      b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 := by
  by_cases h : b.1.1 < b.1.2 ∧ b.2.1 < b.2.2
  · obtain ⟨p,hp,h₁,h₂⟩ := hd.exists_mem_open (isOpen_Ioo.prod isOpen_Ioo)
      ((Set.nonempty_Ioo.mpr h.1).prod (Set.nonempty_Ioo.mpr h.2))
    exact ⟨p,hp,fun _ _ => ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩⟩
  · exact ⟨(0,0),ho,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩

private lemma take_sites (S : Set (ℚ × ℚ)) (ho : (0,0) ∈ S) (he : (1,0) ∈ S)
    (hd : Dense S) (s : Finset ((ℚ × ℚ) × (ℚ × ℚ))) :
    ∃ U : Finset (ℚ × ℚ), (0,0) ∈ U ∧ (1,0) ∈ U ∧ (↑U : Set (ℚ × ℚ)) ⊆ S ∧
      ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 := by
  choose p hp hbox using pick_site S ho hd
  refine ⟨insert (0,0) (insert (1,0) (s.image p)),by simp,by simp,?_,?_⟩
  · intro q hq
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_image] at hq
    rcases hq with rfl|rfl|⟨b,_,rfl⟩
    · exact ho
    · exact he
    · exact hp b
  · intro b hb hl ht
    exact ⟨p b,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hb)),hbox b hl ht⟩

/-- Any solution of the original step gives every one of the requested
finite integral patterns. Thus a finite obstruction at each k refutes it. -/
theorem finite_necessary (h : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H3) : H1 := by
  obtain ⟨k,S,hk,ho,he,hd,hq⟩ := normalize_pair h
  refine ⟨k,hk,?_⟩
  intro s _ _
  obtain ⟨U,hO,hE,hU,hb⟩ := take_sites S ho he hd s
  have sq (p : ℚ × ℚ) (hp : p ∈ U) (q : ℚ × ℚ) (hq' : q ∈ U) :=
    hq p (hU hp) q (hU hq')
  choose! z hz using sq
  let A := (U.image Prod.fst ∪ U.image Prod.snd) ∪
    (U ×ˢ U).image (fun t => z t.1 t.2)
  obtain ⟨D,hD,hA⟩ := common A
  have coord (p : ℚ × ℚ) (hp : p ∈ U) :
      ∃ x : ℤ × ℤ, (x.1:ℚ)=D*p.1 ∧ (x.2:ℚ)=D*p.2 := by
    obtain ⟨a,ha⟩ := hA p.1 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hp)))
    obtain ⟨b,hb'⟩ := hA p.2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hp)))
    exact ⟨(a,b),ha,hb'⟩
  choose! f hf using coord
  have hD' : (0:ℚ) < D := by exact_mod_cast hD
  refine ⟨D,hD,U.image f,?_,?_,?_,?_⟩
  · have hh := hf (0,0) hO
    simp only [mul_zero,Int.cast_eq_zero] at hh
    exact Finset.mem_image.mpr ⟨_,hO,Prod.ext hh.1 hh.2⟩
  · have hh := hf (1,0) hE
    refine Finset.mem_image.mpr ⟨_,hE,Prod.ext ?_ ?_⟩
    · have hx : ((f (1,0)).1:ℚ) = D := by simpa using hh.1
      exact_mod_cast hx
    · simpa using hh.2
  · intro v hv w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r,hr⟩ := hA (z p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq'⟩,rfl⟩))
    have hh : (((f p).1:ℚ)-(f q).1)^2+(k:ℚ)*(((f p).2:ℚ)-(f q).2)^2=(r:ℚ)^2 := by
      rw [(hf p hp).1,(hf p hp).2,(hf q hq').1,(hf q hq').2,hr,mul_pow (D:ℚ) (z p q),
        ← hz p hp q hq']
      ring
    exact ⟨r,by exact_mod_cast hh⟩
  · intro b h' hl ht
    obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := hb b h' hl ht
    refine ⟨f p,Finset.mem_image_of_mem _ hp,?_⟩
    rw [(hf p hp).1,(hf p hp).2,mul_comm (D:ℚ) p.1,mul_comm (D:ℚ) p.2]
    exact ⟨mul_lt_mul_of_pos_right h₁ hD',mul_lt_mul_of_pos_right h₂ hD',
      mul_lt_mul_of_pos_right h₃ hD',mul_lt_mul_of_pos_right h₄ hD'⟩

/-- An exact finite criterion, included to distinguish the original
question from the sufficient local height principle H2. A single denominator
per box has to work simultaneously on every finite test. The representatives
and the rest of the configuration can change from test to test. -/
theorem focal_criterion :
    OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H3 ↔
    ∃ (k : ℕ) (D : ((ℚ × ℚ) × (ℚ × ℚ)) → ℕ), 0 < k ∧ (∀ b, 0 < D b) ∧
      ∀ s : Finset ((ℚ × ℚ) × (ℚ × ℚ)), ∃ U : Finset (ℚ × ℚ),
        (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℚ, (p.1-q.1)^2+(k:ℚ)*(p.2-q.2)^2=z^2) ∧
        ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
          ∃ p ∈ U, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 ∧
            ∃ m n : ℤ, (D b:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(m:ℚ)^2 ∧
              (D b:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(n:ℚ)^2 := by
  constructor
  · intro h
    obtain ⟨k,S,hk,ho,he,hd,hq⟩ := normalize_pair h
    choose p hp hbox using pick_site S ho hd
    have focal (b : (ℚ × ℚ) × (ℚ × ℚ)) :
        ∃ d : ℕ, 0 < d ∧ ∃ m n : ℤ,
          (d:ℚ)^2*((p b).1^2+(k:ℚ)*(p b).2^2)=(m:ℚ)^2 ∧
          (d:ℚ)^2*(((p b).1-1)^2+(k:ℚ)*(p b).2^2)=(n:ℚ)^2 := by
      obtain ⟨r,hr⟩ := hq (p b) (hp b) _ ho
      obtain ⟨t,ht⟩ := hq (p b) (hp b) _ he
      simp only [sub_zero] at hr ht
      obtain ⟨d,hd',hc⟩ := common {r,t}
      obtain ⟨m,hm⟩ := hc r (by simp)
      obtain ⟨n,hn⟩ := hc t (by simp)
      exact ⟨d,hd',m,n,by rw [hr,hm,mul_pow],by rw [ht,hn,mul_pow]⟩
    choose D hD hd' using focal
    refine ⟨k,D,hk,hD,fun s => ⟨s.image p,?_,?_⟩⟩
    · intro q hq' r hr
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq'
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hr
      exact hq _ (hp b) _ (hp c)
    · intro b hb hl ht
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hbox b hl ht
      exact ⟨p b,Finset.mem_image_of_mem _ hb,h₁,h₂,h₃,h₄,hd' b⟩
  · rintro ⟨k,D,hk,hD,h⟩
    choose U hq hb using h
    obtain ⟨f,hf⟩ := Ultrafilter.exists_le
      (atTop : Filter (Finset ((ℚ × ℚ) × (ℚ × ℚ))))
    let T := {p : ℚ × ℚ | ∀ᶠ s in f, p ∈ U s}
    refine ⟨k,T,hk,?_,?_⟩
    · intro l r t u hl ht
      let b := ((l,r),(t,u))
      let A := {p : ℚ × ℚ | l < p.1 ∧ p.1 < r ∧ t < p.2 ∧ p.2 < u ∧
        ∃ m n : ℤ, (D b:ℚ)^2*(p.1^2+(k:ℚ)*p.2^2)=(m:ℚ)^2 ∧
          (D b:ℚ)^2*((p.1-1)^2+(k:ℚ)*p.2^2)=(n:ℚ)^2}
      have hA : A.Finite := bounded_foci k (D b) hk (hD b) l r t u
      have he : ∀ᶠ s in f, ∃ p ∈ A, p ∈ U s := by
        apply Eventually.filter_mono hf
        filter_upwards [eventually_ge_atTop ({b} : Finset ((ℚ × ℚ) × (ℚ × ℚ)))] with s hs
        obtain ⟨p,hp,hb'⟩ := hb s b (hs (Finset.mem_singleton_self b)) hl ht
        exact ⟨p,hb',hp⟩
      obtain ⟨p,hp,hp'⟩ := hA.frequently_exists.mp he.frequently
      exact ⟨p,hp'.eventually,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
    · intro p hp q hq'
      change ∀ᶠ s in f, p ∈ U s at hp
      change ∀ᶠ s in f, q ∈ U s at hq'
      obtain ⟨s,h₁,h₂⟩ := (hp.and hq').exists
      obtain ⟨z,hz⟩ := hq s p h₁ q h₂
      exact square_param k hk _ _ z hz

end

theorem main : H1 → H2 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H3 := by
  rintro ⟨k,hk,h⟩ h₂
  apply grow h₂ k hk
  intro s
  by_cases hc : (∃ a : ℚ, ∀ b ∈ s, b.1.1 < b.1.2 → b.2.1 < b.2.2 →
        ∃ p : ℚ × ℚ, b.1.1 < p.1 ∧ p.1 < b.1.2 ∧ b.2.1 < p.2 ∧ p.2 < b.2.2 ∧
          p.1^2+(k:ℚ)*p.2^2=p.1+a*p.2)
  · exact pencil_tests k hk s hc
  · have hs : 2 ≤ s.card := by
      by_contra! hl
      exact hc (singleton_pencil k s (by omega))
    obtain ⟨D,hD,P,ho,he,hq,hb⟩ := h s hs hc
    exact grid_to_base k s D hD P ho he hq hb

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1_H3_R1
