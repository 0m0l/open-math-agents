import OMAStatements.S_mo_310068

/-!
# The orbit framing from just the involution
Source: https://mathoverflow.net/questions/310068/circle-actions-on-simply-connected-spin-manifolds
Credit: @Cameron-Lyons

Take an invariant metric. Effectiveness makes a principal orbit free:
the principal stabilizer in this abelian action fixes a dense set.
Use its positive unit tangent as first vector. A choice of initial
normal basis gives F by transport, and all choices are homotopic.
Normalize the second normal basis at the start by a constant rotation,
which leaves its class unchanged. Pulling its vectors back by the
action gives exactly the loop d of adapted frames in the statement.
Free nullhomotopy and based nullhomotopy coincide for such a loop
(one can multiply by a time-dependent constant to fix the basepoint).

The spin double cover has sheet switch multiplication by -1. Its
total space P is connected, since both the base and Spin(n) are.
In the fiber the preimage K of the adapted frames is a translate of
Spin(n-1), simply connected for n ≥ 4. These facts give SpinCover and
Adapted. With the Lie tangent framing the induced spin normal framing
is the one for which tangent followed by the normal frame lifts closed.
Indeed it is the projection of a spin frame along the circle, after
fixing the tangent. Compare P. Konstantis, Lemma 3.1,
https://link.springer.com/article/10.1007/s12188-020-00228-6 .
There are just two classes, since π₁ SO(n-1) has order two. For
the framing inducing the bounding spin structure on the orbit the
test reverses: a boundary tangent and radial pair turns once in a disk.

Here is one practical test that needs no fixed point. Take any
oriented frame and any path to its image under the derivative of the
half-turn τ. Lift this path to the spin cover and then lift its τ-image
starting at the new endpoint. Agreement in the Lie convention holds
exactly when the second path ends where the first began. In particular
the answer is common to all principal orbits and only uses τ. If τ
acts freely on the manifold, the equivalent evenLift test just says
M/⟨τ⟩ is spin. An involutive lift commutes with the spin group by
connectedness and covering uniqueness, so the quotient gives a spin
bundle. Conversely pull one back, using uniqueness on simply connected M.

If τ fixes y, its negative tangent eigenspace has even dimension 2r,
the codimension of the fixed component. Split it into r orthogonal
two-planes. In the spin fiber at y take the lifts of their half-turns.
These are products of two perpendicular unit Clifford vectors, hence
square to -1 and commute for disjoint planes. Their product covers the
derivative in a frame diagonalizing it. This gives the data j, z and l
in fixedPointTest, with j identifying the whole spin fiber by right
multiplication from a chosen spin frame. Thus the test is r even, or
codimension divisible by four. Compare Atiyah and Bott, A Lefschetz
fixed point formula for elliptic complexes II, pp. 487–488,
https://webhomes.maths.ed.ac.uk/~v1ranick/papers/abott2.pdf#page=38 .

The arguments below work directly with the covering maps and the
action on frames. In particular no group action on the spin bundle
or comparison of framings is assumed.
-/

namespace OMA.S_mo_310068

open Function Set Topology
open scoped Classical unitInterval

noncomputable section

/-! ## Lift one circuit through the covering -/

section

variable {P E : Type} [TopologicalSpace P] [TopologicalSpace E] {π : P → E}
  {s : P → P} {R : ℝ → E → E}

/-- A lift of the full orbit motion, starting at the identity. -/
structure Circuit (π : P → E) (R : ℝ → E → E) where
  go : C(I × P, P)
  start : ∀ x, go (0,x) = x
  over : ∀ t x, π (go (t,x)) = R (2 * (t : ℝ)) (π x)

lemma circuit_exists (C : SpinCover π s) (M : Motion R) : Nonempty (Circuit π R) := by
  let H : C(I × P, E) := ⟨fun a => R (2 * (a.1 : ℝ)) (π a.2), by
    have hπ := C.cov.continuous
    exact M.cont.comp (show Continuous (fun a : I × P => (2 * (a.1 : ℝ), π a.2)) by fun_prop)⟩
  have h0 : ∀ x, H (0,x) = π (ContinuousMap.id P x) := by
    intro x
    change R (2 * ((0 : I) : ℝ)) (π x) = π x
    simp [M.start]
  exact ⟨C.cov.liftHomotopy H (ContinuousMap.id P) h0, C.cov.liftHomotopy_zero _ _ _,
    fun t x => congrFun (C.cov.liftHomotopy_lifts H (ContinuousMap.id P) h0) (t,x)⟩

lemma circuit_switch (C : SpinCover π s) (L : Circuit π R) (t : I) (x : P) :
    L.go (t,s x) = s (L.go (t,x)) := by
  refine congrFun (C.cov.eq_of_comp_eq
    (g₁ := fun u : I => L.go (u,s x)) (g₂ := fun u : I => s (L.go (u,x)))
    (by fun_prop) (C.cont.comp (by fun_prop)) ?_ 0 ?_) t
  · funext u
    simp only [comp_apply, C.over, L.over]
  · simp only [L.start]

end

/-! ## The two halves give the square of a single lift -/

section

variable {P E : Type} [TopologicalSpace P] [TopologicalSpace E] {π : P → E}
  {s : P → P} {R : ℝ → E → E}

def early (t : I) : I :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1,t.2.2]⟩

def late (t : I) : I :=
  ⟨((t : ℝ)+1) / 2, by constructor <;> linarith [t.2.1,t.2.2]⟩

def half (L : Circuit π R) (x : P) := L.go (early 1,x)

omit [TopologicalSpace E] in
lemma half_over (L : Circuit π R) (x : P) : π (half L x) = R 1 (π x) := by
  unfold half
  rw [L.over, show (2:ℝ) * (early 1 : ℝ) = 1 by norm_num [early]]

omit [TopologicalSpace E] in
lemma half_cont (L : Circuit π R) : Continuous (half L) := by
  unfold half
  fun_prop

lemma half_square (C : SpinCover π s) (M : Motion R) (L : Circuit π R) (x : P) :
    half L (half L x) = L.go (1,x) := by
  have he : Continuous early := by unfold early; fun_prop
  have hl : Continuous late := by unfold late; fun_prop
  have pathEq : (fun t : I => L.go (early t, half L x)) =
      fun t : I => L.go (late t, x) := by
    apply C.cov.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · rw [show early 0 = 0 by ext; norm_num [early], L.start,
        show late 0 = early 1 by ext; norm_num [early, late]]
      rfl
    · funext t
      simp only [comp_apply,L.over,half_over]
      rw [show (2:ℝ) * (late t : ℝ) = 2 * (early t : ℝ) + 1 by
        simp only [late,early]; ring, M.add]
  have h := congrFun pathEq 1
  rw [show late 1 = 1 by ext; norm_num [late]] at h
  exact h

end

/-! ## An endpoint comparison on any connected parameter space -/

section

variable {P E : Type} [TopologicalSpace P] [TopologicalSpace E] {π : P → E}
  {s : P → P} {R : ℝ → E → E}

/-- The same identity applies to a pair of arcs, a global lift, or a
single spin fiber. The two possible choices on a connected domain
differ by a switch which cancels on the second step. -/
lemma two_steps (C : SpinCover π s) (M : Motion R) (L : Circuit π R)
    {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → P} (hf : Continuous f) (hg : Continuous g)
    (hover : ∀ t, π (g t) = R 1 (π (f t))) (a b : A) (h : g a = f b) :
    g b = L.go (1,f a) := by
  have eq (t) : π (g t) = π (half L (f t)) := (hover t).trans (half_over L _).symm
  rw [← half_square C M]
  rcases C.fiber _ _ (eq a) with ha | ha
  · have h' : g = half L ∘ f :=
      C.cov.eq_of_comp_eq hg ((half_cont L).comp hf) (funext eq) a ha
    rw [← ha, h]
    exact congrFun h' b
  · have h' : g = s ∘ half L ∘ f :=
      C.cov.eq_of_comp_eq hg (C.cont.comp ((half_cont L).comp hf))
        (funext fun t => (eq t).trans (C.over _).symm) a ha
    have hb : g b = s (half L (f b)) := congrFun h' b
    have hs (u) : half L (s u) = s (half L u) := circuit_switch C L _ _
    rw [hb, ← h, ha, hs, C.flip]

lemma end_over (M : Motion R) (L : Circuit π R) (u : P) : π (L.go (1,u)) = π u := by
  rw [L.over]
  simp [M.period]

variable [ConnectedSpace P]

lemma even_iff (C : SpinCover π s) (M : Motion R) (L : Circuit π R) (x : P) :
    evenLift π (R 1) ↔ L.go (1,x) = x := by
  constructor
  · rintro ⟨T,hT,hπ,hI⟩
    have h := two_steps C M L continuous_id hT hπ x (T x) rfl
    exact h.symm.trans (hI x)
  · intro h
    have hid : (fun u => L.go (1,u)) = id :=
      C.cov.eq_of_comp_eq (by fun_prop) continuous_id (funext (end_over M L)) x h
    refine ⟨half L, half_cont L, half_over L, fun u => ?_⟩
    exact (half_square C M L u).trans (congrFun hid u)

end

/-! ## Detecting nullhomotopy in the adapted frames -/

section

variable {K H : Type} [TopologicalSpace K] [TopologicalSpace H]
  [SimplyConnectedSpace K] {q : K → H} {k : K}

lemma null_iff (cov : IsCoveringMap q) (d : Path (q k) (q k)) (D : C(I,K))
    (hD : q ∘ D = d) (h0 : D 0 = k) :
    d.Homotopic (Path.refl (q k)) ↔ D 1 = k := by
  constructor
  · intro h
    have e := cov.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := d.toContinuousMap) (γ₁ := ContinuousMap.const I (q k)) h k d.source rfl
    rw [← (cov.eq_liftPath_iff' d.source).mpr ⟨hD,h0⟩] at e
    exact e.trans (DFunLike.congr_fun (cov.liftPath_const (e := k) rfl) 1)
  · intro h1
    let p : Path k k := ⟨D,h0,h1⟩
    have hm := (SimplyConnectedSpace.paths_homotopic p (Path.refl k)).map ⟨q,cov.continuous⟩
    have e : p.map cov.continuous = d := Path.ext hD
    rw [e] at hm
    exact hm

lemma nontrivial_twist (cov : IsCoveringMap q) (other : ∃ l, q l = q k ∧ l ≠ k) :
    ∃ d : Path (q k) (q k), ¬ d.Homotopic (Path.refl (q k)) := by
  obtain ⟨l,hl,hne⟩ := other
  let p := PathConnectedSpace.somePath k l
  let d : Path (q k) (q k) := (p.map cov.continuous).cast rfl hl.symm
  refine ⟨d, ?_⟩
  rw [null_iff cov d p.toContinuousMap rfl p.source]
  exact fun h => hne (p.target.symm.trans h)

end

/-! ## Lifting the normal framing and reading its endpoint -/

section

variable {P E : Type} [TopologicalSpace P] [TopologicalSpace E] {π : P → E}
  {s : P → P} {R : ℝ → E → E}
variable {K H : Type} [TopologicalSpace K] [TopologicalSpace H]
  {q : K → H} {i : K → P} {b : H → E} {k : K}

lemma lifting_test (C : SpinCover π s) (A : Adapted π q i b) (L : Circuit π R)
    (d : Path (q k) (q k)) (D : C(I,K)) (hD : q ∘ D = d) (h0 : D 0 = k) :
    closes π R i b k d ↔ L.go (1,i (D 1)) = i k := by
  let U : C(I,P) := ⟨fun t => L.go (t,i (D t)), by
    have hi := A.cont
    fun_prop⟩
  have u0 : U 0 = i k := (L.start _).trans (congrArg i h0)
  have hu (t) : π (U t) = R (2 * (t : ℝ)) (b (d t)) := by
    have ht : q (D t) = d t := congrFun hD t
    change π (L.go _) = _
    rw [L.over, A.square, ht]
  constructor
  · rintro ⟨V,v0,v1,hV⟩
    have e : (U : I → P) = V := C.cov.eq_of_comp_eq U.continuous V.continuous
      (funext fun t => (hu t).trans (hV t).symm) 0 (u0.trans v0.symm)
    exact (congrFun e 1).trans v1
  · exact fun h => ⟨U,u0,h,hu⟩

variable [ConnectedSpace P]

lemma end_test (C : SpinCover π s) (M : Motion R) (L : Circuit π R)
    (u v : P) (he : π u = π v) :
    L.go (1,u) = v ↔ (u = v ↔ evenLift π (R 1)) := by
  rw [even_iff C M L u]
  rcases C.fiber _ _ he.symm with rfl | rfl
  · simp
  · rcases C.fiber _ _ (end_over M L u) with h | h
    · simp [h, (C.free u).symm]
    · simp [h, C.free u, (C.free u).symm]

lemma compare_twist [SimplyConnectedSpace K] (C : SpinCover π s) (A : Adapted π q i b)
    (M : Motion R) (L : Circuit π R) (d : Path (q k) (q k)) :
    closes π R i b k d ↔ (d.Homotopic (Path.refl (q k)) ↔ evenLift π (R 1)) := by
  obtain ⟨D,hD,h0⟩ := A.cov.exists_path_lifts d.toContinuousMap k d.source
  have eq : π (i (D 1)) = π (i k) := by
    rw [A.square,A.square]
    exact congrArg b ((congrFun hD 1).trans d.target)
  rw [lifting_test C A L d D hD h0, end_test C M L _ _ eq, A.incl.eq_iff,
    null_iff A.cov d D hD h0]

end

/-! ## The two conventions and the two-arc calculation -/

theorem comparison_result : compareFramings := by
  intro P E K H _ _ _ _ _ _ π s q i b k R C A M
  obtain ⟨L⟩ := circuit_exists C M
  have cmp := compare_twist (k := k) C A M L
  have h0 := Path.Homotopic.refl (Path.refl (q k))
  obtain ⟨d,hd⟩ := nontrivial_twist A.cov (A.other k)
  have h : closes π R i b k (Path.refl (q k)) ↔ evenLift π (R 1) := by
    rw [cmp]
    tauto
  have h' : closes π R i b k d ↔ ¬ evenLift π (R 1) := by rw [cmp]; tauto
  refine ⟨?_,?_,cmp,?_,?_⟩
  · by_cases he : evenLift π (R 1)
    · exact ⟨_,h.mpr he⟩
    · exact ⟨_,h'.mpr he⟩
  · by_cases he : evenLift π (R 1)
    · exact ⟨_, fun hc => h'.mp hc he⟩
    · exact ⟨_, fun hc => he (h.mp hc)⟩
  · intro U hu
    have ct : Continuous (R 1) := M.cont.comp (continuous_const.prodMk continuous_id)
    let V : C(I,E) := ⟨R 1 ∘ π ∘ U, ct.comp (C.cov.continuous.comp U.continuous)⟩
    obtain ⟨B,hB,hB0⟩ := C.cov.exists_path_lifts V (U 1) hu.symm
    exact ⟨B,hB0,fun t => congrFun hB t⟩
  · rintro U V ⟨h0,hV⟩
    rw [two_steps C M L U.continuous V.continuous hV 0 1 h0, even_iff C M L]

/-! ## A fixed point of the half-turn -/

section

variable {J : Type} [Group J]

lemma blocks_square (z : J) (l : List J) (hc : l.Pairwise Commute)
    (hs : ∀ u ∈ l, u^2 = z) : l.prod^2 = z^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨comm,rest⟩ := List.pairwise_cons.mp hc
    rw [List.prod_cons, (Commute.list_prod_right l a comm).mul_pow, hs a (by simp),
      ih rest (fun u hu => hs u (by simp [hu])), List.length_cons, pow_succ']

lemma sign_power (z : J) (hz : z^2 = 1) (hn : z ≠ 1) (n : ℕ) :
    z^n = 1 ↔ Even n := by
  have dbl (k : ℕ) : z^(2*k) = 1 := by rw [pow_mul, hz, one_pow]
  constructor
  · intro h
    rcases Nat.even_or_odd n with he | ⟨m,hm⟩
    · exact he
    · rw [hm, pow_succ, dbl, one_mul] at h
      exact (hn h).elim
  · rintro ⟨m,rfl⟩
    rw [← two_mul, dbl]

theorem fixed_result : fixedPointTest := by
  intro P E G _ _ _ _ _ _ _ π s R C M j z l hj hin hsign hc hs hact
  obtain ⟨L⟩ := circuit_exists C M
  have hsign₁ : j z = s (j 1) := by simpa using hsign 1
  have hz : z^2 = 1 := by
    apply hin
    rw [sq, hsign, hsign₁, C.flip]
  have hn : z ≠ 1 := fun e => C.free (j 1) (hsign₁.symm.trans (congrArg j e))
  have h := two_steps C M L hj (g := fun x => j (l.prod*x)) (by fun_prop)
    hact 1 (l.prod*1) rfl
  rw [mul_one, ← sq] at h
  rw [even_iff C M L (j 1), ← h, hin.eq_iff, blocks_square z l hc hs, sign_power z hz hn]

end

end

end OMA.S_mo_310068

open OMA.S_mo_310068

theorem OMA.solution : type_of% @OMA.S_mo_310068.main :=
  ⟨comparison_result, fixed_result⟩
