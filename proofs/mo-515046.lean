import OMAStatements.S_mo_515046

open OMA.S_mo_515046

/-!
# A non-Euclidean contractible open 7-manifold whose Cech fundamental group at infinity is trivial

Source: https://mathoverflow.net/questions/515046 (Sumanta)
Credit: @asieke

The original construction and Lean argument were developed with Claude Opus 5.6.
Codex adapted the continuity and groupoid arguments for the project checker
and checked the embedding and empty-intersection properties of the witness.

Construction. Let `W` be a planar region (a square with two closed-off slabs removed), whose fundamental group
is free on `a, b`, and let `f` be a self-map of the plane sending `W` into itself and acting on the fundamental
group by `a ↦ b⁻¹a⁻¹ba`, `b ↦ bab⁻¹a⁻¹`. The Henon-type homeomorphism `H(u,v,s) = (f u + v/100, u, s/100)` of
`ℝ² × ℝ² × ℝ³` maps the box `N = W × B × B'` into itself, and `K = ⋂ Hⁱ(N)` is a continuum with the shape of the
inverse limit of the free groups under this substitution (compare the classical Case-Chamberlin curve).
The manifold is `V = S⁷ \ K`.

* `V` is contractible: `H⁻¹` is null-homotopic on the complement of `N`, because the substitution consists
  of commutators and commutators can be undone after one suspension (`null_hom`); telescope (`contractible_of_tel`).
* The neighbourhoods `Hⁱ(N) \ K` of the end have free fundamental group, with bonding map the substitution.
  It multiplies reduced word length by 4, so the inverse limit is trivial (`trivial_limit`).
* The substitution is injective, so loops arbitrarily far out stay essential near the end, whereas
  the complement of a ball in `ℝ⁷` is simply connected (`not_euclidean`).

Existing results used: only Mathlib (covering-space monodromy, Sard-type dimension bound, smooth approximation,
one-point compactification of a vector space as a sphere, and free groups).
-/

namespace CC
open Set Topology unitInterval

/-- Telescoping contraction. -/
theorem contractible_of_tel {V : Type} [TopologicalSpace V] [NormalSpace V] (O : V)
    (A : ℕ → Set V) (ho : ∀ i, IsOpen (A i)) (hcl : ∀ i, closure (A i) ⊆ A (i+1))
    (hU : ∀ x, ∃ i, x ∈ A i) (c : ℕ → V × I → V)
    (hc : ∀ j, ContinuousOn (c j) (A j ×ˢ univ)) (h0 : ∀ j x, c j (x,0) = x)
    (h1 : ∀ j, ∀ x ∈ A j, c j (x,1) = O) (hO : ∀ j t, c j (O,t) = O)
    (hm : ∀ j, ∀ x ∈ A j, ∀ t, c j (x,t) ∈ A (j+1)) : ContractibleSpace V := by
  classical
  have hsub : ∀ i, A i ⊆ A (i+1) := fun i => subset_closure.trans (hcl i)
  have hmono : Monotone A := monotone_nat_of_le_succ hsub
  have hρ : ∀ i : ℕ, ∃ ρ : C(V, ℝ), EqOn ρ 0 ((A (i+1))ᶜ ∪ ⋃ k ∈ {k | k + 2 ≤ i}, closure (A k)) ∧
      EqOn ρ 1 (closure (A i) \ ⋃ k ∈ {k | k < i}, A k) ∧ ∀ x, ρ x ∈ Icc (0:ℝ) 1 := by
    intro i
    apply exists_continuous_zero_one_of_isClosed
    · refine (ho _).isClosed_compl.union ?_
      refine Set.Finite.isClosed_biUnion ?_ fun _ _ => isClosed_closure
      exact (Set.finite_le_nat i).subset fun k hk => by simp at hk ⊢; omega
    · exact isClosed_closure.sdiff (isOpen_biUnion fun k _ => ho k)
    · rw [Set.disjoint_left]
      rintro x (hx | hx) ⟨h2, h3⟩
      · exact hx (hcl i h2)
      · simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hx h3
        obtain ⟨k, hk, hx⟩ := hx
        exact h3 ⟨k+1, by omega, hcl k hx⟩
  choose r hr0 hr1 hrI using hρ
  let ρ : ℕ → V → I := fun i x => ⟨r i x, hrI i x⟩
  have ρc : ∀ i, Continuous (ρ i) := fun i => (r i).continuous.subtype_mk _
  have ρa : ∀ i x, x ∉ A (i+1) → ρ i x = 0 := fun i x hx => Subtype.ext (hr0 i (Or.inl hx))
  have ρb : ∀ i k x, k + 2 ≤ i → x ∈ A k → ρ i x = 0 := fun i k x hk hx =>
    Subtype.ext (hr0 i (Or.inr (by
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨k, hk, subset_closure hx⟩)))
  let M : ℕ → V × I → V := fun n => Nat.rec (fun p => p.1)
    (fun n f p => c (n+2) (f p, ρ n p.1 * p.2)) n
  have M0 : ∀ p, M 0 p = p.1 := fun _ => rfl
  have MS : ∀ n p, M (n+1) p = c (n+2) (M n p, ρ n p.1 * p.2) := fun _ _ => rfl
  have MZ : ∀ n p, p.1 ∉ A n → M n p = p.1 := by
    intro n p
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [MS, ih (fun h' => h (hsub n h')), ρa n _ h, zero_mul, h0]
  have MI : ∀ n p, p.1 ∈ A (n+2) → M n p ∈ A (n+2) := by
    intro n p
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro h
      by_cases h' : p.1 ∈ A (n+2)
      · rw [MS]; exact hm _ _ (ih h') _
      · rw [MZ (n+1) p (fun q => h' (hsub _ q))]; exact h
  have MC : ∀ n, Continuous (M n) := by
    intro n
    induction n with
    | zero => exact continuous_fst
    | succ n ih =>
      rw [continuous_iff_continuousAt]
      rintro p
      by_cases h : p.1 ∈ A (n+2)
      · have h2 : ContinuousAt (c (n+2)) (M n p, ρ n p.1 * p.2) :=
          (hc (n+2)).continuousAt (((ho _).prod isOpen_univ).mem_nhds ⟨MI n p h, trivial⟩)
        exact ContinuousAt.comp (f := fun p : V × I => (M n p, ρ n p.1 * p.2)) h2
          (ih.prodMk (((ρc n).comp continuous_fst).mul continuous_snd)).continuousAt
      · have h3 : p.1 ∈ (closure (A (n+1)))ᶜ := fun q => h (hcl _ q)
        have h4 : ∀ᶠ q in 𝓝 p, q.1 ∈ (closure (A (n+1)))ᶜ :=
          continuous_fst.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds h3)
        refine (ih.continuousAt).congr (h4.mono fun q hq => ?_)
        rw [MS, ρa n q.1 (fun h => hq (subset_closure h)), zero_mul, h0]
  have Mst : ∀ k n p, p.1 ∈ A k → k + 2 ≤ n → M n p = M (k+2) p := by
    intro k n p hp hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [MS, ρb n k _ hn hp, zero_mul, h0, ih]
  let idx : V → ℕ := fun x => Nat.find (hU x)
  have hidx : ∀ x, x ∈ A (idx x) := fun x => Nat.find_spec (hU x)
  let D : V × I → V := fun p => M (idx p.1 + 2) p
  have Dk : ∀ k p, p.1 ∈ A k → D p = M (k+2) p := fun k p hp =>
    (Mst _ (k+2) p (hidx p.1) (by have := Nat.find_min' (hU p.1) hp; simp only [idx]; omega)).symm
  have DC : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro p
    refine ((MC (idx p.1 + 2)).continuousAt).congr ?_
    have : ∀ᶠ q in 𝓝 p, q.1 ∈ A (idx p.1) :=
      continuous_fst.continuousAt.eventually ((ho _).mem_nhds (hidx _))
    exact this.mono fun q hq => (Dk _ q hq).symm
  have Dz : ∀ x, D (x,0) = x := by
    intro x
    have : ∀ n, M n (x,0) = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [MS, ih, mul_zero, h0]
    exact this (idx x + 2)
  have D1 : ∀ x, D (x,1) = O := by
    intro x
    have e : ρ (idx x) x = 1 := Subtype.ext (hr1 _ ⟨subset_closure (hidx x), by
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
      exact fun k hk => Nat.find_min (hU x) hk⟩)
    change M (idx x + 2) (x,1) = O
    rw [MS, MS, e, one_mul, h1 _ _ (MI _ _ (hmono (by omega) (hidx x))), hO]
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨O, ⟨⟨⟨fun p => D (p.2, p.1), DC.comp continuous_swap⟩, Dz, D1⟩⟩⟩

/-! ### Algebra: the substitution a ↦ b⁻¹a⁻¹ba, b ↦ bab⁻¹a⁻¹ -/

abbrev F2 := FreeGroup Bool
def ga : F2 := FreeGroup.of true
def gb : F2 := FreeGroup.of false

def phi : F2 →* F2 := FreeGroup.lift fun i =>
  if i then gb⁻¹ * ga⁻¹ * gb * ga else gb * ga * gb⁻¹ * ga⁻¹

def blk : Bool × Bool → List (Bool × Bool)
  | (true, true) => [(false,false),(true,false),(false,true),(true,true)]
  | (true, false) => [(true,false),(false,false),(true,true),(false,true)]
  | (false, true) => [(false,true),(true,true),(false,false),(true,false)]
  | (false, false) => [(true,true),(false,true),(true,false),(false,false)]

theorem phi_mk (L : List (Bool × Bool)) : phi (FreeGroup.mk L) = FreeGroup.mk (L.flatMap blk) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x L ih =>
    have : FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L := by simp
    rw [this, map_mul, ih, List.flatMap_cons, ← FreeGroup.mul_mk]
    congr 1
    rcases x with ⟨_|_, _|_⟩ <;>
      simp [phi, blk, ga, gb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

theorem blk_red (L : List (Bool × Bool)) (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.flatMap blk) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases L with
    | nil => rcases x with ⟨_|_, _|_⟩ <;> simp [blk, FreeGroup.IsReduced]
    | cons y L =>
      rw [FreeGroup.isReduced_cons_cons] at h
      have := ih h.2
      rw [List.flatMap_cons] at this ⊢
      rcases x with ⟨_|_, _|_⟩ <;> rcases y with ⟨_|_, _|_⟩ <;>
        simp_all [blk, FreeGroup.IsReduced]

theorem phi_norm (w : F2) : (phi w).norm = 4 * w.norm := by
  have h1 : phi w = FreeGroup.mk (w.toWord.flatMap blk) := by rw [← phi_mk, FreeGroup.mk_toWord]
  have h2 := (blk_red _ (FreeGroup.isReduced_toWord (x := w))).reduce_eq
  rw [h1, FreeGroup.norm, FreeGroup.toWord_mk, h2, List.length_flatMap, FreeGroup.norm]
  have : ∀ L : List (Bool × Bool), (L.map fun a => (blk a).length).sum = 4 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      have hb : (blk x).length = 4 := by rcases x with ⟨_|_, _|_⟩ <;> rfl
      rw [List.map_cons, List.sum_cons, hb, ih, List.length_cons]; ring
  exact this _

theorem phi_iter_norm (n : ℕ) (w : F2) : (phi^[n] w).norm = 4^n * w.norm := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', phi_norm, ih]; ring

theorem phi_limit (g : ℕ → F2) (h : ∀ i, phi (g (i+1)) = g i) (i : ℕ) : g i = 1 := by
  have key : ∀ n i, g i = phi^[n] (g (i+n)) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', ← h i, ih (i+1), show i+1+n = i+(n+1) by ring]
  by_contra hne
  let n := (g i).norm
  have h1 : (g i).norm = 4^n * (g (i+n)).norm := by
    conv_lhs => rw [key n i]
    exact phi_iter_norm _ _
  have h2 : (g (i+n)).norm ≠ 0 := by
    intro h0; rw [h0] at h1; exact hne (FreeGroup.norm_eq_zero.1 (by simpa using h1))
  have h3 : n < 4^n := Nat.lt_pow_self (by norm_num)
  have : 4^n * 1 ≤ 4^n * (g (i+n)).norm := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 h2)
  omega

theorem phi_iter_ne (n : ℕ) : phi^[n] ga ≠ 1 := by
  intro h
  have := phi_iter_norm n ga
  rw [h] at this
  simp [ga] at this
  exact absurd this.symm (pow_ne_zero _ (by norm_num))

/-! ### Explicit geometry -/

abbrev P := ℝ × ℝ
abbrev E := P × P × (ℝ × ℝ × ℝ)

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)

theorem cl_cont : Continuous cl := by unfold cl; fun_prop
theorem cl0 {x : ℝ} (h : x ≤ 0) : cl x = 0 := by
  unfold cl; rw [max_eq_left]; exact (min_le_right _ _).trans h
theorem cl1 {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by unfold cl; rw [min_eq_left h]; norm_num
theorem clm {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : cl x = x := by
  unfold cl; rw [min_eq_right h', max_eq_right h]
theorem cl_nn (x : ℝ) : 0 ≤ cl x := le_max_left _ _
theorem cl_le (x : ℝ) : cl x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

/-- rectangular loop through the upper gap -/
noncomputable def al (t : ℝ) : P :=
  (3 * (cl (4*t-1) - cl (4*t-3)), 5 * (cl (4*t) - cl (4*t-2)))
noncomputable def be (t : ℝ) : P := ((al t).1, -(al t).2)
noncomputable def al' (t : ℝ) : P := al (1-t)
noncomputable def be' (t : ℝ) : P := be (1-t)

theorem al_cont : Continuous al := by unfold al; have := cl_cont; fun_prop
theorem be_cont : Continuous be := al_cont.fst.prodMk al_cont.snd.neg
theorem al'_cont : Continuous al' := by unfold al'; have := al_cont; fun_prop
theorem be'_cont : Continuous be' := by unfold be'; have := be_cont; fun_prop

def Core : Set P := {p | (p.1 = 0 ∨ p.1 = 3 ∨ p.2 = 0 ∨ p.2 = 5 ∨ p.2 = -5) ∧
  0 ≤ p.1 ∧ p.1 ≤ 3 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5}

theorem al_core (t : ℝ) : al t ∈ Core := by
  have a1 := cl_nn (4*t-1); have a2 := cl_nn (4*t-3); have a3 := cl_nn (4*t); have a4 := cl_nn (4*t-2)
  have b1 := cl_le (4*t-1); have b2 := cl_le (4*t-3); have b3 := cl_le (4*t); have b4 := cl_le (4*t-2)
  refine ⟨?_, ?_⟩
  · simp only [al]
    rcases le_total (4*t) 1 with h | h
    · left; rw [cl0 (by linarith : 4*t-1 ≤ 0), cl0 (by linarith : 4*t-3 ≤ 0)]; ring
    rcases le_total (4*t) 2 with h' | h'
    · right; right; right; left; rw [cl1 h, cl0 (by linarith : 4*t-2 ≤ 0)]; ring
    rcases le_total (4*t) 3 with h2 | h2
    · right; left; rw [cl1 (by linarith : 1 ≤ 4*t-1), cl0 (by linarith : 4*t-3 ≤ 0)]; ring
    · right; right; left; rw [cl1 h, cl1 (by linarith : 1 ≤ 4*t-2)]; ring
  · have m1 : cl (4*t-3) ≤ cl (4*t-1) := by unfold cl; gcongr; norm_num
    have m2 : cl (4*t-2) ≤ cl (4*t) := by unfold cl; gcongr; linarith
    simp only [al]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem neg_core {p : P} (h : p ∈ Core) : (p.1, -p.2) ∈ Core := by
  obtain ⟨h, h1, h2, h3, h4⟩ := h
  refine ⟨?_, h1, h2, by simp only; linarith, by simp only; linarith⟩
  rcases h with h | h | h | h | h <;> simp [h]

theorem core0 : (0 : P) ∈ Core := by simp [Core]
theorem be_core (t : ℝ) : be t ∈ Core := neg_core (al_core t)
theorem al'_core (t : ℝ) : al' t ∈ Core := al_core _
theorem be'_core (t : ℝ) : be' t ∈ Core := be_core _
theorem al_0 {t : ℝ} (h : t ≤ 0) : al t = 0 := by
  simp only [al]; rw [cl0, cl0, cl0, cl0] <;> first | (simp; done) | linarith
theorem al_1 {t : ℝ} (h : 1 ≤ t) : al t = 0 := by
  simp only [al]; rw [cl1, cl1, cl1, cl1] <;> first | simp | linarith
theorem be_0 {t : ℝ} (h : t ≤ 0) : be t = 0 := by simp [be, al_0 h]
theorem be_1 {t : ℝ} (h : 1 ≤ t) : be t = 0 := by simp [be, al_1 h]
theorem al'_0 {t : ℝ} (h : t ≤ 0) : al' t = 0 := al_1 (by linarith)
theorem al'_1 {t : ℝ} (h : 1 ≤ t) : al' t = 0 := al_0 (by linarith)
theorem be'_0 {t : ℝ} (h : t ≤ 0) : be' t = 0 := be_1 (by linarith)
theorem be'_1 {t : ℝ} (h : 1 ≤ t) : be' t = 0 := be_0 (by linarith)

/-- A loop in the core vanishing at 0 and 1. -/
structure Lp (a : ℝ → P) : Prop where
  c : Continuous a
  m : ∀ t, a t ∈ Core
  z : a 0 = 0
  o : a 1 = 0

theorem lal : Lp al := ⟨al_cont, al_core, al_0 le_rfl, al_1 le_rfl⟩
theorem lbe : Lp be := ⟨be_cont, be_core, be_0 le_rfl, be_1 le_rfl⟩
theorem lal' : Lp al' := ⟨al'_cont, al'_core, al'_0 le_rfl, al'_1 le_rfl⟩
theorem lbe' : Lp be' := ⟨be'_cont, be'_core, be'_0 le_rfl, be'_1 le_rfl⟩

noncomputable def pa (θ : ℝ) : ℝ := cl θ - cl (θ-4)
noncomputable def pb (θ : ℝ) : ℝ := cl (θ-2) - cl (θ-6)
noncomputable def ze (θ : ℝ) : ℝ := (1 - 2*(cl (θ-1) - cl (θ-3) + cl (θ-5)))/5
theorem pa_cont : Continuous pa := by unfold pa; have := cl_cont; fun_prop
theorem pb_cont : Continuous pb := by unfold pb; have := cl_cont; fun_prop
theorem ze_cont : Continuous ze := by unfold ze; have := cl_cont; fun_prop

/-- the commutator path of a and b, on [0,8] -/
noncomputable def cm (a b : ℝ → P) (θ : ℝ) : P := a (pa θ) + b (pb θ)

/-- at each time either both rest, or a moves with ze = 1/5, or b moves with ze = -1/5 -/
theorem phase (θ : ℝ) : ((pa θ = 0 ∨ pa θ = 1) ∧ (pb θ = 0 ∨ pb θ = 1)) ∨
    ((pb θ = 0 ∨ pb θ = 1) ∧ ze θ = 1/5) ∨ ((pa θ = 0 ∨ pa θ = 1) ∧ ze θ = -1/5) := by
  unfold pa pb ze
  rcases le_total θ 0 with h | h
  · left; rw [cl0 h, cl0 (by linarith : θ-4 ≤ 0), cl0 (by linarith : θ-2 ≤ 0), cl0 (by linarith : θ-6 ≤ 0)]; norm_num
  rcases le_total θ 1 with h1 | h1
  · right; left; rw [cl0 (by linarith : θ-2 ≤ 0), cl0 (by linarith : θ-6 ≤ 0), cl0 (by linarith : θ-1 ≤ 0), cl0 (by linarith : θ-3 ≤ 0), cl0 (by linarith : θ-5 ≤ 0)]; norm_num
  rcases le_total θ 2 with h2 | h2
  · left; rw [cl1 h1, cl0 (by linarith : θ-4 ≤ 0), cl0 (by linarith : θ-2 ≤ 0), cl0 (by linarith : θ-6 ≤ 0)]; norm_num
  rcases le_total θ 3 with h3 | h3
  · right; right; rw [cl1 h1, cl0 (by linarith : θ-4 ≤ 0), cl1 (by linarith : 1 ≤ θ-1), cl0 (by linarith : θ-3 ≤ 0), cl0 (by linarith : θ-5 ≤ 0)]; norm_num
  rcases le_total θ 4 with h4 | h4
  · left; rw [cl1 h1, cl0 (by linarith : θ-4 ≤ 0), cl1 (by linarith : 1 ≤ θ-2), cl0 (by linarith : θ-6 ≤ 0)]; norm_num
  rcases le_total θ 5 with h5 | h5
  · right; left; rw [cl1 (by linarith : 1 ≤ θ-2), cl0 (by linarith : θ-6 ≤ 0), cl1 (by linarith : 1 ≤ θ-1), cl1 (by linarith : 1 ≤ θ-3), cl0 (by linarith : θ-5 ≤ 0)]; norm_num
  rcases le_total θ 6 with h6 | h6
  · left; rw [cl1 h1, cl1 (by linarith : 1 ≤ θ-4), cl1 (by linarith : 1 ≤ θ-2), cl0 (by linarith : θ-6 ≤ 0)]; norm_num
  rcases le_total θ 7 with h7 | h7
  · right; right; rw [cl1 h1, cl1 (by linarith : 1 ≤ θ-4), cl1 (by linarith : 1 ≤ θ-1), cl1 (by linarith : 1 ≤ θ-3), cl1 (by linarith : 1 ≤ θ-5)]; norm_num
  · left; rw [cl1 h1, cl1 (by linarith : 1 ≤ θ-4), cl1 (by linarith : 1 ≤ θ-2), cl1 (by linarith : 1 ≤ θ-6)]; norm_num

theorem Lp.r {a} (h : Lp a) {x : ℝ} (hx : x = 0 ∨ x = 1) : a x = 0 := by
  rcases hx with rfl | rfl; exacts [h.z, h.o]

theorem cm_core {a b} (ha : Lp a) (hb : Lp b) (θ : ℝ) : cm a b θ ∈ Core := by
  unfold cm
  rcases phase θ with ⟨h, h'⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [ha.r h, hb.r h']; simpa using core0
  · rw [hb.r h, add_zero]; exact ha.m _
  · rw [ha.r h, zero_add]; exact hb.m _

noncomputable def bu (x : ℝ) : ℝ := cl (2 - 20*|x|)
theorem bu_cont : Continuous bu := by unfold bu; have := cl_cont; fun_prop
theorem bu1 {x : ℝ} (h : |x| ≤ 1/100) : bu x = 1 := cl1 (by linarith)
theorem bu0 {x : ℝ} (h : 1/10 ≤ |x|) : bu x = 0 := cl0 (by linarith)
noncomputable def gs (s : ℝ) : ℝ := max (-1/5) (min (1/5) (2*s))
theorem gs_cont : Continuous gs := by unfold gs; fun_prop

theorem bu_cases (s : ℝ) : (bu (s-1/5) = 0 ∧ bu (s+1/5) = 0) ∨
    (bu (s+1/5) = 0 ∧ gs s = 1/5) ∨ (bu (s-1/5) = 0 ∧ gs s = -1/5) := by
  rcases le_total s (-1/10) with h | h
  · right; right; refine ⟨bu0 (by rw [abs_of_neg] <;> linarith), ?_⟩
    unfold gs; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rcases le_total (1/10) s with h' | h'
  · right; left; refine ⟨bu0 (by rw [abs_of_pos] <;> linarith), ?_⟩
    unfold gs; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · left; exact ⟨bu0 (by rw [abs_of_neg] <;> linarith), bu0 (by rw [abs_of_pos] <;> linarith)⟩

/-- Data of a moving point (X,h), depending on homotopy time, loop time and height. -/
structure Dt (X : ℝ → ℝ → ℝ → P) (h : ℝ → ℝ → ℝ → ℝ) : Prop where
  cX : Continuous fun p : ℝ × ℝ × ℝ => X p.1 p.2.1 p.2.2
  ch : Continuous fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2
  good : ∀ r θ s, |s - h r θ s| ≤ 1/100 → X r θ s ∈ Core
  e0 : ∀ r s, X r 0 s = 0
  e1 : ∀ r s, X r 8 s = 0
  hb : ∀ r θ s, 0 ≤ r → r ≤ 1 → |h r θ s| ≤ 1/5
  xb : ∀ r θ s, 0 ≤ r → r ≤ 1 → ‖X r θ s‖ ≤ 10

theorem core_norm {p : P} (h : p ∈ Core) : ‖p‖ ≤ 5 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := h
  rw [Prod.norm_def]
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
theorem sm_le {c : ℝ} {p : P} {B : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (h : ‖p‖ ≤ B) : ‖c • p‖ ≤ B := by
  rw [norm_smul, Real.norm_of_nonneg h0]; nlinarith [norm_nonneg p]
theorem bu_nn (x) : 0 ≤ bu x := cl_nn _
theorem bu_le (x) : bu x ≤ 1 := cl_le _
theorem two_le {p q : P} (h : p ∈ Core) (h' : q ∈ Core) (x y : ℝ) : ‖bu x • p + bu y • q‖ ≤ 10 :=
  (norm_add_le _ _).trans (by
    linarith [sm_le (bu_nn x) (bu_le x) (core_norm h), sm_le (bu_nn y) (bu_le y) (core_norm h')])
theorem ze_b (θ : ℝ) : |ze θ| ≤ 1/5 := by
  have m1 : cl (θ-3) ≤ cl (θ-1) := by unfold cl; gcongr; norm_num
  have m2 : cl (θ-5) ≤ cl (θ-3) := by unfold cl; gcongr; norm_num
  have := cl_nn (θ-5); have := cl_le (θ-1); have := cl_le (θ-5); have := cl_nn (θ-1)
  unfold ze; rw [abs_le]; constructor <;> linarith
theorem gs_b (s : ℝ) : |gs s| ≤ 1/5 := by
  unfold gs; rw [abs_le]
  exact ⟨by linarith [le_max_left (-1/5) (min (1/5) (2*s))], max_le (by norm_num) (min_le_left _ _)⟩
theorem cv_b {x y r : ℝ} (hx : |x| ≤ 1/5) (hy : |y| ≤ 1/5) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    |(1-r) * x + r * y| ≤ 1/5 := by
  rw [abs_le] at *; constructor <;> nlinarith

theorem pa00 : pa 0 = 0 := by unfold pa; rw [cl0 le_rfl, cl0 (by norm_num)]; ring
theorem pb00 : pb 0 = 0 := by unfold pb; rw [cl0 (by norm_num), cl0 (by norm_num)]; ring
theorem pa8 : pa 8 = 0 := by unfold pa; rw [cl1 (by norm_num), cl1 (by norm_num)]; ring
theorem pb8 : pb 8 = 0 := by unfold pb; rw [cl1 (by norm_num), cl1 (by norm_num)]; ring

variable {a b : ℝ → P}

noncomputable def X1 (a b : ℝ → P) (r θ s : ℝ) : P := ((1-r) + r * bu (s - r * ze θ)) • cm a b θ
noncomputable def h1 (r θ _s : ℝ) : ℝ := r * ze θ
theorem D1 (ha : Lp a) (hb : Lp b) : Dt (X1 a b) h1 := by
  have := ha.c; have := hb.c
  refine ⟨by unfold X1 cm; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, by unfold h1; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro r θ s h; unfold h1 at h; unfold X1; rw [bu1 h]
    simpa using cm_core ha hb θ
  · intro r s; simp [X1, cm, pa00, pb00, ha.z, hb.z]
  · intro r s; simp [X1, cm, pa8, pb8, ha.z, hb.z]
  · intro r θ s h0 h1'; simpa [h1] using cv_b (x := 0) (by norm_num) (ze_b θ) h0 h1'
  · intro r θ s h0 h1
    have := bu_nn (s - r * ze θ); have := bu_le (s - r * ze θ)
    exact (sm_le (by nlinarith) (by nlinarith) (core_norm (cm_core ha hb θ))).trans (by norm_num)

noncomputable def X2 (a b : ℝ → P) (_r θ s : ℝ) : P :=
  bu (s-1/5) • a (pa θ) + bu (s+1/5) • b (pb θ)
noncomputable def h2 (r θ s : ℝ) : ℝ := (1-r) * ze θ + r * gs s
theorem D2 (ha : Lp a) (hb : Lp b) : Dt (X2 a b) h2 := by
  have := ha.c; have := hb.c
  refine ⟨by unfold X2; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, by unfold h2; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro r θ s h; unfold h2 at h; unfold X2
    rcases phase θ with ⟨h1, h1'⟩ | ⟨h1, z⟩ | ⟨h1, z⟩
    · rw [ha.r h1, hb.r h1']; simpa using core0
    · rw [hb.r h1, smul_zero, add_zero]
      rcases bu_cases s with ⟨h3, _⟩ | ⟨_, h3⟩ | ⟨h3, _⟩
      · rw [h3, zero_smul]; exact core0
      · rw [z, h3, show s - ((1-r)*(1/5) + r*(1/5)) = s - 1/5 by ring] at h
        rw [bu1 h, one_smul]; exact ha.m _
      · rw [h3, zero_smul]; exact core0
    · rw [ha.r h1, smul_zero, zero_add]
      rcases bu_cases s with ⟨_, h3⟩ | ⟨h3, _⟩ | ⟨_, h3⟩
      · rw [h3, zero_smul]; exact core0
      · rw [h3, zero_smul]; exact core0
      · rw [z, h3, show s - ((1-r)*(-1/5) + r*(-1/5)) = s + 1/5 by ring] at h
        rw [bu1 h, one_smul]; exact hb.m _
  · intro r s; simp [X2, pa00, pb00, ha.z, hb.z]
  · intro r s; simp [X2, pa8, pb8, ha.z, hb.z]
  · intro r θ s h0 h1'; exact cv_b (ze_b θ) (gs_b s) h0 h1'
  · intro r θ s _ _; exact two_le (ha.m _) (hb.m _) _ _

noncomputable def X3 (a b : ℝ → P) (r θ s : ℝ) : P :=
  bu (s-1/5) • a ((1-r) * pa θ) + bu (s+1/5) • b ((1-r) * pb θ)
noncomputable def h3 (_r _θ s : ℝ) : ℝ := gs s
theorem D3 (ha : Lp a) (hb : Lp b) : Dt (X3 a b) h3 := by
  have := ha.c; have := hb.c
  refine ⟨by unfold X3; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, by unfold h3; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro r θ s h; unfold h3 at h; unfold X3
    rcases bu_cases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simpa using core0
    · rw [h2] at h; rw [h1, bu1 h]; simpa using ha.m _
    · rw [h2, show s - -1/5 = s + 1/5 by ring] at h; rw [h1, bu1 h]; simpa using hb.m _
  · intro r s; simp [X3, pa00, pb00, ha.z, hb.z]
  · intro r s; simp [X3, pa8, pb8, ha.z, hb.z]
  · intro r θ s h0 h1'; exact gs_b s
  · intro r θ s _ _; exact two_le (ha.m _) (hb.m _) _ _

noncomputable def X4 (_r _θ _s : ℝ) : P := 0
noncomputable def h4 (r _θ s : ℝ) : ℝ := (1-r) * gs s
theorem D4 : Dt X4 h4 :=
  ⟨by unfold X4; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, by unfold h4; have := bu_cont; have := pa_cont; have := pb_cont; have := ze_cont; have := gs_cont; fun_prop, fun _ _ _ _ => core0, fun _ _ => rfl, fun _ _ => rfl,
    fun r θ s h0 h1 => by simpa [h4] using cv_b (y := 0) (gs_b s) (by norm_num) h0 h1,
    fun _ _ _ _ _ => by simp [X4]⟩

theorem j12X (ha : Lp a) (hb : Lp b) (θ s) : X1 a b 1 θ s = X2 a b 0 θ s := by
  unfold X1 X2 cm
  rcases phase θ with ⟨h, h'⟩ | ⟨h, z⟩ | ⟨h, z⟩
  · rw [ha.r h, hb.r h']; simp
  · rw [hb.r h, z]; simp
  · rw [ha.r h, z]; simp [neg_div]
theorem j12h (θ s) : h1 1 θ s = h2 0 θ s := by simp [h1, h2]
theorem j23X (θ s) : X2 a b 1 θ s = X3 a b 0 θ s := by simp [X2, X3]
theorem j23h (θ s) : h2 1 θ s = h3 0 θ s := by simp [h2, h3]
theorem j34X (ha : Lp a) (hb : Lp b) (θ s) : X3 a b 1 θ s = X4 0 θ s := by simp [X3, X4, ha.z, hb.z]
theorem j34h (θ s) : h3 1 θ s = h4 0 θ s := by simp [h3, h4]

/-! ### The planar region and the self-map -/

def Wc : Set P := {p | |p.1| ≤ 10 ∧ |p.2| ≤ 10 ∧ (p.1 ≤ 1 ∨ 2 ≤ p.1 ∨ |p.2| ≤ 1 ∨ 2 ≤ |p.2|)}
def W : Set P := {p | |p.1| < 10 ∧ |p.2| < 10 ∧ (p.1 < 1 ∨ 2 < p.1 ∨ |p.2| < 1 ∨ 2 < |p.2|)}

theorem W_open : IsOpen W := by
  have c1 : Continuous fun p : P => |p.1| := continuous_fst.abs
  have c2 : Continuous fun p : P => |p.2| := continuous_snd.abs
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt c2 continuous_const).inter
    ((isOpen_lt continuous_fst continuous_const).union ((isOpen_lt continuous_const continuous_fst).union
    ((isOpen_lt c2 continuous_const).union (isOpen_lt continuous_const c2)))))
theorem Wc_closed : IsClosed Wc := by
  have c1 : Continuous fun p : P => |p.1| := continuous_fst.abs
  have c2 : Continuous fun p : P => |p.2| := continuous_snd.abs
  exact (isClosed_le c1 continuous_const).inter ((isClosed_le c2 continuous_const).inter
    ((isClosed_le continuous_fst continuous_const).union ((isClosed_le continuous_const continuous_fst).union
    ((isClosed_le c2 continuous_const).union (isClosed_le continuous_const c2)))))
theorem W_sub : W ⊆ Wc := by
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h1.le, h2.le, h3.imp le_of_lt (Or.imp le_of_lt (Or.imp le_of_lt le_of_lt))⟩

theorem near_core {p q : P} (h : q ∈ Core) (hp : |p.1 - q.1| ≤ 11/100) (hp' : |p.2 - q.2| ≤ 11/100) :
    p ∈ W := by
  obtain ⟨h, h1, h2, h3, h4⟩ := h
  rw [abs_le] at hp hp'
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases h with h | h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; exact abs_lt.2 ⟨by linarith, by linarith⟩
  · right; right; right; exact lt_abs.2 (Or.inl (by linarith))
  · right; right; right; exact lt_abs.2 (Or.inr (by linarith))

/-- glue data for the two generators -/
noncomputable def gl {M : Type} [AddCommGroup M] [Module ℝ M] (f g : ℝ → M) (v : P) : M :=
  cl (v.2-1) • f (8 * cl (v.1-1)) + cl (-v.2-1) • g (8 * cl (v.1-1))

theorem gl_core {f g : ℝ → P} (f0 : f 0 = 0) (f8 : f 8 = 0) (g0 : g 0 = 0) (g8 : g 8 = 0) {v : P}
    (hv : v ∈ Wc) : (gl f g v = 0) ∨ (2 ≤ v.2 ∧ gl f g v = f (8 * cl (v.1-1))) ∨
      (v.2 ≤ -2 ∧ gl f g v = g (8 * cl (v.1-1))) := by
  obtain ⟨_, _, h⟩ := hv
  unfold gl
  rcases h with h | h | h | h
  · left; rw [cl0 (by linarith : v.1-1 ≤ 0)]; simp [f0, g0]
  · left; rw [cl1 (by linarith : 1 ≤ v.1-1)]; simp [f8, g8]
  · left; rw [abs_le] at h; rw [cl0 (by linarith : v.2-1 ≤ 0), cl0 (by linarith : -v.2-1 ≤ 0)]; simp
  · rcases le_abs.1 h with h | h
    · right; left; refine ⟨h, ?_⟩; rw [cl1 (by linarith : 1 ≤ v.2-1), cl0 (by linarith : -v.2-1 ≤ 0)]; simp
    · right; right; refine ⟨by linarith, ?_⟩; rw [cl0 (by linarith : v.2-1 ≤ 0), cl1 (by linarith : 1 ≤ -v.2-1)]; simp

theorem gl_h {f g : ℝ → ℝ} {v : P} (h : 2 ≤ v.2) : gl f g v = f (8 * cl (v.1-1)) := by
  unfold gl; rw [cl1 (by linarith : 1 ≤ v.2-1), cl0 (by linarith : -v.2-1 ≤ 0)]; simp
theorem gl_h' {f g : ℝ → ℝ} {v : P} (h : v.2 ≤ -2) : gl f g v = g (8 * cl (v.1-1)) := by
  unfold gl; rw [cl0 (by linarith : v.2-1 ≤ 0), cl1 (by linarith : 1 ≤ -v.2-1)]; simp

noncomputable def f (v : P) : P := gl (cm al be) (cm al' be') v
theorem f_cont : Continuous f := by unfold f gl cm; have := cl_cont; have := al_cont; have := be_cont; have := al'_cont; have := be'_cont; have := pa_cont; have := pb_cont; fun_prop

theorem cm_0 (ha : Lp a) (hb : Lp b) : cm a b 0 = 0 := by simp [cm, pa00, pb00, ha.z, hb.z]
theorem cm_8 (ha : Lp a) (hb : Lp b) : cm a b 8 = 0 := by simp [cm, pa8, pb8, ha.z, hb.z]

theorem f_core {v : P} (hv : v ∈ Wc) : f v ∈ Core := by
  rcases gl_core (cm_0 lal lbe) (cm_8 lal lbe) (cm_0 lal' lbe') (cm_8 lal' lbe') hv with
    h | ⟨_, h⟩ | ⟨_, h⟩ <;> unfold f <;> rw [h]
  exacts [core0, cm_core lal lbe _, cm_core lal' lbe' _]

theorem f0 : f 0 = 0 := by
  unfold f gl; rw [cl0 (show (0:P).2-1 ≤ 0 by norm_num), cl0 (show -(0:P).2-1 ≤ 0 by norm_num)]; simp

/-! ### Null-homotopy of the inverse shift on the complement -/

def Nc : Set E := {q | q.1 ∈ Wc ∧ (|q.2.1.1| ≤ 11 ∧ |q.2.1.2| ≤ 11) ∧
  (|q.2.2.1| ≤ 1 ∧ |q.2.2.2.1| ≤ 1 ∧ |q.2.2.2.2| ≤ 1)}

noncomputable def GG (X : ℝ → ℝ → ℝ → P) (X' : ℝ → ℝ → ℝ → P) (h h' : ℝ → ℝ → ℝ → ℝ) (r : ℝ) (q : E) : E :=
  (q.2.1, (100:ℝ) • (q.1 - gl (fun θ => X r θ q.2.2.1) (fun θ => X' r θ q.2.2.1) q.2.1),
    (100 * (q.2.2.1 - gl (fun θ => h r θ q.2.2.1) (fun θ => h' r θ q.2.2.1) q.2.1),
      100 * q.2.2.2.1, 100 * q.2.2.2.2))

theorem GG_cont {X X' h h'} (D : Dt X h) (D' : Dt X' h') :
    Continuous fun p : ℝ × E => GG X X' h h' p.1 p.2 := by
  have a1 := D.cX; have a2 := D.ch; have a3 := D'.cX; have a4 := D'.ch
  have k : Continuous fun p : ℝ × E => (p.1, 8 * cl (p.2.2.1.1-1), p.2.2.2.1) := by have := cl_cont; fun_prop
  have b1 := a1.comp k; have b2 := a2.comp k; have b3 := a3.comp k; have b4 := a4.comp k
  simp only [Function.comp_def] at b1 b2 b3 b4
  unfold GG gl
  have := cl_cont; fun_prop

theorem GG_avoid {X X' h h'} (D : Dt X h) (D' : Dt X' h') (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (q : E) (hq : q ∉ Nc) :
    GG X X' h h' r q ∉ Nc := by
  rintro ⟨hv, ⟨hu1, hu2⟩, hs, hs2, hs3⟩
  apply hq
  simp only [GG, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, Prod.fst_sub, Prod.snd_sub,
    abs_of_pos (show (0:ℝ) < 100 by norm_num)] at hv hu1 hu2 hs hs2 hs3
  have hhb : |gl (fun θ => h r θ q.2.2.1) (fun θ => h' r θ q.2.2.1) q.2.1| ≤ 2/5 := by
    unfold gl
    have e1 := D.hb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1
    have e2 := D'.hb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1
    have := cl_nn (q.2.1.2-1); have := cl_le (q.2.1.2-1)
    have := cl_nn (-q.2.1.2-1); have := cl_le (-q.2.1.2-1)
    simp only [smul_eq_mul]
    rw [abs_le] at *; constructor <;> nlinarith
  have hs' : |q.2.2.1 - gl (fun θ => h r θ q.2.2.1) (fun θ => h' r θ q.2.2.1) q.2.1| ≤ 1/100 := by
    linarith
  have hc : gl (fun θ => X r θ q.2.2.1) (fun θ => X' r θ q.2.2.1) q.2.1 ∈ Core := by
    rcases gl_core (f := fun θ => X r θ q.2.2.1) (g := fun θ => X' r θ q.2.2.1)
      (D.e0 _ _) (D.e1 _ _) (D'.e0 _ _) (D'.e1 _ _) hv with e | ⟨h2, e⟩ | ⟨h2, e⟩
    · rw [e]; exact core0
    · rw [e]; rw [gl_h h2] at hs'; exact D.good _ _ _ hs'
    · rw [e]; rw [gl_h' h2] at hs'; exact D'.good _ _ _ hs'
  refine ⟨W_sub (near_core hc (by linarith) (by linarith)), ⟨by linarith [hv.1], by linarith [hv.2.1]⟩,
    ?_, by linarith, by linarith⟩
  rw [abs_le] at *; constructor <;> linarith

theorem GG_norm {X X' h h'} (D : Dt X h) (D' : Dt X' h') (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (q : E) :
    ‖q‖ ≤ ‖GG X X' h h' r q‖ + 21 := by
  have c1 := cl_nn (q.2.1.2-1); have c2 := cl_le (q.2.1.2-1)
  have c3 := cl_nn (-q.2.1.2-1); have c4 := cl_le (-q.2.1.2-1)
  have hx : ‖gl (fun θ => X r θ q.2.2.1) (fun θ => X' r θ q.2.2.1) q.2.1‖ ≤ 20 := by
    unfold gl
    refine (norm_add_le _ _).trans ?_
    linarith [sm_le c1 c2 (D.xb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1),
      sm_le c3 c4 (D'.xb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1)]
  have hhb : |gl (fun θ => h r θ q.2.2.1) (fun θ => h' r θ q.2.2.1) q.2.1| ≤ 2/5 := by
    unfold gl
    have e1 := D.hb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1
    have e2 := D'.hb r (8 * cl (q.2.1.1-1)) q.2.2.1 r0 r1
    simp only [smul_eq_mul]
    rw [abs_le] at *; constructor <;> nlinarith
  set x := gl (fun θ => X r θ q.2.2.1) (fun θ => X' r θ q.2.2.1) q.2.1 with hxd
  set y := gl (fun θ => h r θ q.2.2.1) (fun θ => h' r θ q.2.2.1) q.2.1 with hyd
  set g := GG X X' h h' r q with hg
  have n0 := norm_nonneg g
  have n1 : ‖q.2.1‖ ≤ ‖g‖ := norm_fst_le g
  have n2 : ‖(100:ℝ) • (q.1 - x)‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
  have n3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
  have n4 : |100 * (q.2.2.1 - y)| ≤ ‖g‖ := (norm_fst_le g.2.2).trans n3
  have n5 : |100 * q.2.2.2.1| ≤ ‖g‖ := (norm_fst_le g.2.2.2).trans ((norm_snd_le g.2.2).trans n3)
  have n6 : |100 * q.2.2.2.2| ≤ ‖g‖ := (norm_snd_le g.2.2.2).trans ((norm_snd_le g.2.2).trans n3)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at n2
  have m2 : ‖q.1‖ ≤ ‖q.1 - x‖ + ‖x‖ := by simpa using norm_add_le (q.1 - x) x
  have m2' := norm_nonneg (q.1 - x)
  rw [Prod.norm_def, Prod.norm_def (x := q.2), Prod.norm_def (x := q.2.2), Prod.norm_def (x := q.2.2.2)]
  refine max_le (by linarith) (max_le (by linarith) (max_le ?_ (max_le ?_ ?_))) <;>
    rw [Real.norm_eq_abs] <;> rw [abs_le] at * <;> constructor <;> linarith

/-! ### One-point compactification -/

abbrev OE := OnePoint E

theorem Nc_closed : IsClosed Nc := by
  have k1 : Continuous fun q : E => |q.2.1.1| := by fun_prop
  have k2 : Continuous fun q : E => |q.2.1.2| := by fun_prop
  have k3 : Continuous fun q : E => |q.2.2.1| := by fun_prop
  have k4 : Continuous fun q : E => |q.2.2.2.1| := by fun_prop
  have k5 : Continuous fun q : E => |q.2.2.2.2| := by fun_prop
  exact (Wc_closed.preimage continuous_fst).inter
    (((isClosed_le k1 continuous_const).inter (isClosed_le k2 continuous_const)).inter
    ((isClosed_le k3 continuous_const).inter ((isClosed_le k4 continuous_const).inter
      (isClosed_le k5 continuous_const))))

theorem Nc_norm {q : E} (h : q ∈ Nc) : ‖q‖ ≤ 11 := by
  obtain ⟨⟨h1, h2, _⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := h
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem Nc_compact : IsCompact Nc :=
  (isCompact_closedBall (0:E) 11).of_isClosed_subset Nc_closed fun q h => by
    simpa using Nc_norm h

def V0 : Set OE := ((↑) '' Nc)ᶜ
theorem V0_open : IsOpen V0 := OnePoint.isOpen_compl_image_coe.2 ⟨Nc_closed, Nc_compact⟩
theorem V0_inf : (OnePoint.infty : OE) ∈ V0 := by rintro ⟨q, _, h⟩; exact OnePoint.coe_ne_infty q h
theorem V0_coe {q : E} : (q : OE) ∈ V0 ↔ q ∉ Nc := by simp [V0]

theorem tend_inf {α : Type*} {l : Filter α} {G : α → OE}
    (h : ∀ M : ℝ, ∀ᶠ a in l, ∀ q : E, G a = q → M < ‖q‖) : Filter.Tendsto G l (𝓝 OnePoint.infty) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro s ⟨_, hs⟩
  obtain ⟨M, hM⟩ := hs.isBounded.exists_norm_le
  refine (h M).mono fun a ha => ?_
  induction hG : G a using OnePoint.rec with
  | infty => right; rfl
  | coe q => left; exact ⟨q, fun hq => absurd (hM q hq) (not_le.2 (ha q hG)), rfl⟩

theorem ev_inf (M : ℝ) : ∀ᶠ x : OE in 𝓝 OnePoint.infty, ∀ q : E, x = q → M < ‖q‖ := by
  have : IsOpen (((↑) '' Metric.closedBall (0:E) M : Set OE)ᶜ) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  filter_upwards [this.mem_nhds (by rintro ⟨q, _, h⟩; exact OnePoint.coe_ne_infty q h)] with x hx q hq
  by_contra h
  exact hx ⟨q, by simpa using h, hq.symm⟩

theorem ev_inf' {α : Type*} [TopologicalSpace α] {g : α → OE} {a : α} (hg : ContinuousAt g a)
    (h : g a = OnePoint.infty) (M : ℝ) : ∀ᶠ p in 𝓝 a, ∀ q : E, g p = q → M < ‖q‖ := by
  unfold ContinuousAt at hg; rw [h] at hg
  exact hg.eventually (ev_inf M)

theorem op_cont (F : ℝ → E → E) (hF : Continuous fun p : ℝ × E => F p.1 p.2) (C : ℝ)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → ∀ q, ‖q‖ ≤ ‖F r q‖ + C) :
    Continuous fun p : I × OE => (OnePoint.map (F p.1) p.2 : OE) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r, x⟩
  induction x using OnePoint.rec with
  | coe q =>
    have e : IsOpenEmbedding (Prod.map id (↑) : I × E → I × OE) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (e.continuousAt_iff (x := (r,q))).1 ?_
    have : Continuous fun p : I × E => ((F p.1 p.2 : E) : OE) :=
      OnePoint.continuous_coe.comp (hF.comp (by fun_prop : Continuous fun p : I × E => ((p.1:ℝ), p.2)))
    exact this.continuousAt
  | infty =>
    refine tend_inf fun M => ?_
    have : ∀ᶠ p : I × OE in 𝓝 (r, OnePoint.infty), ∀ q : E, p.2 = q → M + C < ‖q‖ :=
      ev_inf' (g := fun p : I × OE => p.2) continuous_snd.continuousAt rfl (M + C)
    refine this.mono ?_
    rintro ⟨r', x⟩ hx q hq
    induction x using OnePoint.rec with
    | infty => simp at hq
    | coe y =>
      simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at hq
      have := hx y rfl; have := h r' r'.2.1 r'.2.2 y
      rw [hq] at this; linarith

abbrev VV := (V0 : Set OE)
def vinf : VV := ⟨OnePoint.infty, V0_inf⟩

theorem GG_V0 {X X' h h'} (D : Dt X h) (D' : Dt X' h') (r : I) (x : VV) :
    (OnePoint.map (GG X X' h h' r) x.1 : OE) ∈ V0 := by
  obtain ⟨x, hx⟩ := x
  induction x using OnePoint.rec with
  | infty => exact V0_inf
  | coe q => exact V0_coe.2 (GG_avoid D D' r r.2.1 r.2.2 q (V0_coe.1 hx))

theorem GM_cont {X X' h h'} (D : Dt X h) (D' : Dt X' h') :
    Continuous fun p : I × VV => (⟨OnePoint.map (GG X X' h h' p.1) p.2.1, GG_V0 D D' p.1 p.2⟩ : VV) :=
  ((op_cont _ (GG_cont D D') 21 (fun r h0 h1 => GG_norm D D' r h0 h1)).comp
    (by fun_prop : Continuous fun p : I × VV => (p.1, p.2.1))).subtype_mk _

noncomputable def GM {X X' h h'} (D : Dt X h) (D' : Dt X' h') (r : I) : C(VV, VV) :=
  ⟨fun x => ⟨OnePoint.map (GG X X' h h' r) x.1, GG_V0 D D' r x⟩,
    (GM_cont D D').comp (by fun_prop : Continuous fun x : VV => (r, x))⟩

theorem GM_hom {X X' h h'} (D : Dt X h) (D' : Dt X' h') :
    (GM D D' 0).HomotopicRel (GM D D' 1) {vinf} :=
  ⟨⟨⟨⟨_, GM_cont D D'⟩, fun _ => rfl, fun _ => rfl⟩, fun t x hx => by
    rw [mem_singleton_iff] at hx; subst hx; rfl⟩⟩

theorem GM_eq {X X' h h'} {Y Y' k k'} (D : Dt X h) (D' : Dt X' h') (F : Dt Y k) (F' : Dt Y' k')
    (e1 : ∀ θ s, X 1 θ s = Y 0 θ s) (e2 : ∀ θ s, X' 1 θ s = Y' 0 θ s)
    (e3 : ∀ θ s, h 1 θ s = k 0 θ s) (e4 : ∀ θ s, h' 1 θ s = k' 0 θ s) : GM D D' 1 = GM F F' 0 := by
  ext x
  change (OnePoint.map (GG X X' h h' (1:ℝ)) x.1 : OE) = OnePoint.map (GG Y Y' k k' (0:ℝ)) x.1
  congr 1
  funext q
  simp only [GG, e1, e2, e3, e4]

noncomputable def J (q : E) : E := (q.2.1, (100:ℝ) • q.1, (100:ℝ) • q.2.2)
theorem J_norm (q : E) : ‖q‖ ≤ ‖J q‖ := by
  have n1 : ‖q.2.1‖ ≤ ‖J q‖ := norm_fst_le (J q)
  have n2 : ‖(100:ℝ) • q.1‖ ≤ ‖J q‖ := (norm_fst_le (J q).2).trans (norm_snd_le (J q))
  have n3 : ‖(100:ℝ) • q.2.2‖ ≤ ‖J q‖ := (norm_snd_le (J q).2).trans (norm_snd_le (J q))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at n2 n3
  have := norm_nonneg q.1; have := norm_nonneg q.2.2
  rw [Prod.norm_def, Prod.norm_def (x := q.2)]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))
theorem J_cont : Continuous J := by unfold J; fun_prop

theorem GM_last (x : VV) : (GM D4 D4 1 x).1 = OnePoint.map J x.1 := by
  change (OnePoint.map (GG X4 X4 h4 h4 (1:ℝ)) x.1 : OE) = _
  congr 1
  funext q
  simp [GG, J, gl, X4, h4, Prod.smul_def]

open Classical in
noncomputable def KK (p : I × VV) : OE :=
  if (p.1 : ℝ) < 1 then OnePoint.map (fun q => (1 - (p.1:ℝ))⁻¹ • J q) p.2.1 else OnePoint.infty

theorem zero_Nc : (0 : E) ∈ Nc := by simp [Nc, Wc]

theorem KK_V0 (p : I × VV) : KK p ∈ V0 := by
  obtain ⟨r, x, hx⟩ := p
  unfold KK
  split_ifs with h
  · induction x using OnePoint.rec with
    | infty => exact V0_inf
    | coe q =>
      refine V0_coe.2 fun hN => V0_coe.1 hx ?_
      have h1 : 1 ≤ (1 - (r:ℝ))⁻¹ := (one_le_inv₀ (by have : (r:ℝ) < 1 := h; linarith)).2 (by linarith [r.2.1])
      set m := (1 - (r:ℝ))⁻¹
      have hm : ∀ y : ℝ, |y| ≤ |m * y| := fun y => by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)]; nlinarith [abs_nonneg y]
      obtain ⟨⟨a1, a2, _⟩, ⟨a3, a4⟩, a5, a6, a7⟩ := hN
      simp only [J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 a2 a3 a4 a5 a6 a7
      have b1 := (hm _).trans a1; have b2 := (hm _).trans a2; have b3 := (hm _).trans a3
      have b4 := (hm _).trans a4; have b5 := (hm _).trans a5; have b6 := (hm _).trans a6
      have b7 := (hm _).trans a7
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 100)] at b3 b4 b5 b6 b7
      exact ⟨W_sub (near_core core0 (by simp; linarith) (by simp; linarith)),
        ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · exact V0_inf

theorem KK_cont : Continuous KK := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r, x, hx⟩
  by_cases hr : (r:ℝ) < 1
  · have h1 : ∀ᶠ p : I × VV in 𝓝 (r, ⟨x, hx⟩), ((p.1:ℝ)) < 1 :=
      (by fun_prop : Continuous fun p : I × VV => (p.1:ℝ)).continuousAt.eventually (Iio_mem_nhds hr)
    induction x using OnePoint.rec with
    | coe q =>
      have e : IsOpenEmbedding (Prod.map id (↑) : I × E → I × OE) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      let L : I × OE → OE := fun p => OnePoint.map (fun q => (1 - (p.1:ℝ))⁻¹ • J q) p.2
      have hL : ContinuousAt L (r, (q:OE)) := by
        refine (e.continuousAt_iff (x := (r,q))).1 ?_
        have : ContinuousAt (fun p : I × E => (1 - (p.1:ℝ))⁻¹ • J p.2) (r,q) := by
          have hc : Continuous fun p : I × E => 1 - (p.1:ℝ) := by fun_prop
          refine ContinuousAt.smul (hc.continuousAt.inv₀ (by change 1 - (r:ℝ) ≠ 0; linarith)) ?_
          exact (J_cont.comp continuous_snd).continuousAt
        exact OnePoint.continuous_coe.continuousAt.comp this
      have hL' : ContinuousAt (fun p : I × VV => L (p.1, p.2.1)) (r, ⟨(q:OE), hx⟩) :=
by
        have hc : Continuous fun p : I × VV => (p.1, p.2.1) := by fun_prop
        exact ContinuousAt.comp (g := L) (f := fun p : I × VV => (p.1, p.2.1)) (x := (r, ⟨(q:OE), hx⟩)) hL hc.continuousAt
      exact hL'.congr (h1.mono fun p hp => by simp only [KK, if_pos hp, L])
    | infty =>
      have : KK (r, ⟨OnePoint.infty, hx⟩) = OnePoint.infty := by simp [KK]
      unfold ContinuousAt; rw [this]
      refine tend_inf fun M => ?_
      have h2 : ∀ᶠ p : I × VV in 𝓝 (r, ⟨OnePoint.infty, hx⟩), ∀ q : E, p.2.1 = q → M < ‖q‖ :=
        ev_inf' (g := fun p : I × VV => p.2.1) (by fun_prop : Continuous fun p : I × VV => p.2.1).continuousAt rfl M
      filter_upwards [h1, h2] with p hp hp2 q hq
      obtain ⟨r', y, hy⟩ := p
      rw [KK, if_pos hp] at hq
      induction y using OnePoint.rec with
      | infty => simp at hq
      | coe y =>
        simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at hq
        have a := hp2 y rfl; have b := J_norm y
        have h1 : 1 ≤ (1 - (r':ℝ))⁻¹ := (one_le_inv₀ (by have : (r':ℝ) < 1 := hp; linarith)).2 (by linarith [r'.2.1])
        rw [← hq, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [norm_nonneg (J y)]
  · have : KK (r, ⟨x, hx⟩) = OnePoint.infty := by simp only [KK, if_neg hr]
    unfold ContinuousAt; rw [this]
    refine tend_inf fun M => ?_
    -- a positive lower bound for the norm near x
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : I × VV in 𝓝 (r, ⟨x, hx⟩), ∀ q : E, p.2.1 = q → d < ‖q‖ := by
      have hc : Continuous fun p : I × VV => p.2.1 := by fun_prop
      induction x using OnePoint.rec with
      | infty => exact ⟨1, one_pos, ev_inf' (g := fun p : I × VV => p.2.1) hc.continuousAt rfl 1⟩
      | coe q =>
        have hq : 0 < ‖q‖ := norm_pos_iff.2 fun h => V0_coe.1 hx (h ▸ zero_Nc)
        refine ⟨‖q‖/2, by linarith, hc.continuousAt.eventually (p := fun y : OE => ∀ q' : E, y = q' → ‖q‖/2 < ‖q'‖) ?_⟩
        have o : IsOpen ((↑) '' {q' : E | ‖q‖/2 < ‖q'‖} : Set OE) :=
          OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const continuous_norm)
        refine Filter.mem_of_superset (o.mem_nhds ⟨q, by change ‖q‖/2 < ‖q‖; linarith, rfl⟩) ?_
        rintro _ ⟨y, hy, rfl⟩ q' h
        rw [← OnePoint.coe_injective h]; exact hy
    have hr1 : (r:ℝ) = 1 := le_antisymm r.2.2 (not_lt.1 hr)
    have h3 : ∀ᶠ p : I × VV in 𝓝 (r, ⟨x, hx⟩), (1 - (p.1:ℝ)) * (|M|+1) < d := by
      refine (by fun_prop : Continuous fun p : I × VV => (1 - (p.1:ℝ)) * (|M|+1)).continuousAt.eventually
        (Iio_mem_nhds ?_)
      simp [hr1, hd]
    filter_upwards [hd', h3] with p hp hp3 q hq
    obtain ⟨r', y, hy⟩ := p
    unfold KK at hq
    split_ifs at hq with h
    · induction y using OnePoint.rec with
      | infty => simp at hq
      | coe y =>
        simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at hq
        have a := hp y rfl; have b := J_norm y
        have h0 : 0 < 1 - (r':ℝ) := by have : (r':ℝ) < 1 := h; linarith
        rw [← hq, norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le, inv_mul_eq_div, lt_div_iff₀ h0]
        simp only at hp3
        nlinarith [le_abs_self M]
    · exact absurd hq.symm (OnePoint.coe_ne_infty q)

noncomputable def JM : C(VV, VV) := ⟨fun x => ⟨KK (0,x), KK_V0 _⟩, (KK_cont.comp (by fun_prop)).subtype_mk _⟩

theorem JM_eq : GM D4 D4 1 = JM := by
  ext x; rw [GM_last]; simp [JM, KK]

theorem JM_hom : JM.HomotopicRel (ContinuousMap.const _ vinf) {vinf} :=
  ⟨⟨⟨⟨fun p => ⟨KK p, KK_V0 p⟩, KK_cont.subtype_mk _⟩, fun _ => rfl, fun x => by
    apply Subtype.ext; simp [KK, vinf]⟩, fun t x hx => by
    rw [mem_singleton_iff] at hx; subst hx; apply Subtype.ext; simp [KK, JM, vinf]⟩⟩

noncomputable def Gi (q : E) : E := (q.2.1, (100:ℝ) • (q.1 - f q.2.1), (100:ℝ) • q.2.2)

theorem GM_first (x : VV) : (GM (D1 lal lbe) (D1 lal' lbe') 0 x).1 = OnePoint.map Gi x.1 := by
  change (OnePoint.map (GG _ _ h1 h1 (0:ℝ)) x.1 : OE) = _
  congr 1
  funext q
  simp [GG, Gi, f, gl, X1, h1, Prod.smul_def]

/-- the null-homotopy, relative to infinity, of the inverse shift on the outer region -/
theorem null_hom : ∃ C : OE × I → OE, ContinuousOn C (V0 ×ˢ univ) ∧
    (∀ x ∈ V0, C (x,0) = OnePoint.map Gi x) ∧ (∀ x ∈ V0, C (x,1) = OnePoint.infty) ∧
    (∀ t, C (OnePoint.infty,t) = OnePoint.infty) ∧ ∀ x ∈ V0, ∀ t, C (x,t) ∈ V0 := by
  classical
  have H := GM_hom (D1 lal lbe) (D1 lal' lbe')
  rw [GM_eq _ _ (D2 lal lbe) (D2 lal' lbe') (j12X lal lbe) (j12X lal' lbe') j12h j12h] at H
  have H2 := GM_hom (D2 lal lbe) (D2 lal' lbe')
  rw [GM_eq _ _ (D3 lal lbe) (D3 lal' lbe') j23X j23X j23h j23h] at H2
  have H3 := GM_hom (D3 lal lbe) (D3 lal' lbe')
  rw [GM_eq _ _ D4 D4 (j34X lal lbe) (j34X lal' lbe') j34h j34h] at H3
  have H4 := GM_hom D4 D4
  rw [JM_eq] at H4
  obtain ⟨K⟩ := (((H.trans H2).trans H3).trans H4).trans JM_hom
  refine ⟨fun p => if h : p.1 ∈ V0 then (K (p.2, ⟨p.1, h⟩)).1 else p.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : (V0 ×ˢ (univ : Set I) : Set (OE × I)) => (K (p.1.2, ⟨p.1.1, p.2.1⟩)).1 := by
      fun_prop
    convert this using 2 with p
    simp only [domRestrict_apply]; rw [dif_pos p.2.1]
  · intro x hx; simp only [dif_pos hx]; rw [K.apply_zero]; exact GM_first ⟨x, hx⟩
  · intro x hx; simp only [dif_pos hx]; rw [K.apply_one]; rfl
  · intro t; simp only [dif_pos V0_inf]
    have := K.eq_fst t (x := vinf) rfl
    exact (congrArg Subtype.val this).trans (by rw [GM_first]; rfl)
  · intro x hx t; simp only [dif_pos hx]; exact Subtype.property _

/-! ### The manifold -/

noncomputable def Hf (q : E) : E := (f q.1 + (1/100:ℝ) • q.2.1, q.1, (1/100:ℝ) • q.2.2)
theorem Hf_cont : Continuous Hf := by unfold Hf; have := f_cont; fun_prop
theorem Gi_cont : Continuous Gi := by unfold Gi; have := f_cont; fun_prop

noncomputable def Hh : E ≃ₜ E where
  toFun := Hf
  invFun := Gi
  left_inv q := by simp [Hf, Gi, smul_smul]
  right_inv q := by simp [Hf, Gi, smul_smul]
  continuous_toFun := Hf_cont
  continuous_invFun := Gi_cont

noncomputable def T : OE ≃ₜ OE := Hh.onePointCongr
theorem T_symm (x : OE) : T.symm x = OnePoint.map Gi x := rfl
theorem T_coe (q : E) : T (q : OE) = (Hf q : E) := rfl
theorem T_symm_coe (q : E) : T.symm (q : OE) = (Gi q : E) := rfl

noncomputable def τ : ℕ → (OE ≃ₜ OE)
  | 0 => Homeomorph.refl _
  | n+1 => T.trans (τ n)
theorem τ_succ (n x) : τ (n+1) x = τ n (T x) := rfl
theorem τ_symm_succ (n x) : (τ (n+1)).symm x = T.symm ((τ n).symm x) := rfl

def No : Set E := {q | q.1 ∈ W ∧ (|q.2.1.1| < 11 ∧ |q.2.1.2| < 11) ∧
  (|q.2.2.1| < 1 ∧ |q.2.2.2.1| < 1 ∧ |q.2.2.2.2| < 1)}
theorem No_open : IsOpen No := by
  have k1 : Continuous fun q : E => |q.2.1.1| := by fun_prop
  have k2 : Continuous fun q : E => |q.2.1.2| := by fun_prop
  have k3 : Continuous fun q : E => |q.2.2.1| := by fun_prop
  have k4 : Continuous fun q : E => |q.2.2.2.1| := by fun_prop
  have k5 : Continuous fun q : E => |q.2.2.2.2| := by fun_prop
  exact (W_open.preimage continuous_fst).inter
    (((isOpen_lt k1 continuous_const).inter (isOpen_lt k2 continuous_const)).inter
    ((isOpen_lt k3 continuous_const).inter ((isOpen_lt k4 continuous_const).inter
      (isOpen_lt k5 continuous_const))))
theorem No_sub : No ⊆ Nc := fun _ ⟨h, ⟨h1, h2⟩, h3, h4, h5⟩ =>
  ⟨W_sub h, ⟨h1.le, h2.le⟩, h3.le, h4.le, h5.le⟩

theorem near1 {x y : P} (hx : x ∈ Core) (h1 : |y.1| ≤ 11) (h2 : |y.2| ≤ 11) :
    x + (1/100:ℝ) • y ∈ W := by
  refine near_core hx ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, add_sub_cancel_left, abs_mul] <;> rw [abs_of_pos (by norm_num)] <;> linarith

theorem Hf_Nc {q : E} (h : q ∈ Nc) : Hf q ∈ No := by
  obtain ⟨h, ⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨near1 (f_core h) h1 h2, ⟨lt_of_le_of_lt h.1 (by norm_num), lt_of_le_of_lt h.2.1 (by norm_num)⟩, ?_, ?_, ?_⟩ <;>
  · simp only [Hf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by norm_num)]; linarith

def NN : Set OE := (↑) '' No
theorem NN_open : IsOpen NN := OnePoint.isOpen_image_coe.2 No_open
theorem NN_V0 {x : OE} (h : x ∈ NN) : x ∉ V0 := fun h' => by
  obtain ⟨q, hq, rfl⟩ := h; exact V0_coe.1 h' (No_sub hq)
theorem step {x : OE} (h : T.symm x ∉ V0) : x ∈ NN := by
  simp only [V0, mem_compl_iff, not_not] at h
  obtain ⟨q, hq, h⟩ := h
  refine ⟨Hf q, Hf_Nc hq, ?_⟩
  rw [← T_coe, h, T.apply_symm_apply]
theorem step' {x : OE} (h : x ∈ V0) : T.symm x ∈ V0 := by
  by_contra h'; exact NN_V0 (step h') h

def V : Set OE := {x | ∃ i, (τ i).symm x ∈ V0}
theorem V_open : IsOpen V := by
  have : V = ⋃ i, (τ i).symm ⁻¹' V0 := by ext; simp [V]
  rw [this]; exact isOpen_iUnion fun i => V0_open.preimage (τ i).symm.continuous
theorem τ_inf (i) : τ i OnePoint.infty = OnePoint.infty := by
  induction i with
  | zero => rfl
  | succ i ih => rw [τ_succ]; exact ih
theorem τ_symm_inf (i) : (τ i).symm OnePoint.infty = OnePoint.infty := by
  rw [Homeomorph.symm_apply_eq, τ_inf]

theorem finE : Module.finrank ℝ E = 7 := by simp [E, P]
noncomputable def sph : OE ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 :=
  onePointEquivSphereOfFinrankEq (by rw [finE]; rfl)
noncomputable def emb (x : V) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 := sph x.1
theorem emb_open : IsOpenEmbedding emb := sph.isOpenEmbedding.comp V_open.isOpenEmbedding_subtypeVal

theorem charted_of_openEmb {X S H : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace H]
    [ChartedSpace H S] (e : X → S) (he : IsOpenEmbedding e) : Nonempty (ChartedSpace H X) := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨⟨∅, fun x => h.elim x, fun x => h.elim x, fun x => h.elim x⟩⟩
  · exact ⟨{ atlas := range fun x => (he.toOpenPartialHomeomorph e).trans (chartAt H (e x))
             chartAt := fun x => (he.toOpenPartialHomeomorph e).trans (chartAt H (e x))
             mem_chart_source := fun x => by simp
             chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

theorem V_charted : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 7)) V) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 7 + 1) := ⟨by simp⟩
  exact charted_of_openEmb emb emb_open

instance : T2Space V := emb_open.isEmbedding.t2Space
instance : SecondCountableTopology V := emb_open.isEmbedding.secondCountableTopology
instance : NormalSpace V := by
  have := emb_open.isEmbedding.metrizableSpace
  infer_instance
instance : LocallyCompactSpace V := V_open.isOpenEmbedding_subtypeVal.locallyCompactSpace

def AA (i : ℕ) : Set V := {x | (τ i).symm x.1 ∈ V0}
theorem AA_open (i) : IsOpen (AA i) := V0_open.preimage ((τ i).symm.continuous.comp continuous_subtype_val)
theorem AA_cl (i) : closure (AA i) ⊆ AA (i+1) := by
  have hc : IsClosed {x : V | (τ i).symm x.1 ∉ NN} :=
    (NN_open.preimage ((τ i).symm.continuous.comp continuous_subtype_val)).isClosed_compl
  intro x hx
  have h1 := (closure_minimal (s := AA i) (fun y hy h => NN_V0 h hy) hc) hx
  change (τ (i+1)).symm x.1 ∈ V0
  rw [τ_symm_succ]
  by_contra h; exact h1 (step h)
theorem AA_mono : Monotone AA := monotone_nat_of_le_succ fun i => subset_closure.trans (AA_cl i)

instance V_contr : ContractibleSpace V := by
  classical
  obtain ⟨C, hC, C0, C1, Ci, Cm⟩ := null_hom
  have hinf : OnePoint.infty ∈ V := ⟨0, V0_inf⟩
  have mem : ∀ j, ∀ x : V, x ∈ AA j → ∀ t, (τ (j+1)).symm (τ (j+1) (C ((τ j).symm x.1, t))) ∈ V0 := by
    intro j x hx t; rw [Homeomorph.symm_apply_apply]; exact Cm _ hx _
  refine contractible_of_tel (⟨OnePoint.infty, hinf⟩ : V) AA AA_open AA_cl (fun x => x.2)
    (fun j p => if h : p.1 ∈ AA j then ⟨τ (j+1) (C ((τ j).symm p.1.1, p.2)), ⟨j+1, mem j p.1 h p.2⟩⟩ else p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : ContinuousOn (fun p : V × I => τ (j+1) (C ((τ j).symm p.1.1, p.2))) (AA j ×ˢ univ) := by
      refine (τ (j+1)).continuous.comp_continuousOn (hC.comp (t := V0 ×ˢ univ) ?_ ?_)
      · exact (((τ j).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd).continuousOn
      · intro p hp; exact ⟨hp.1, trivial⟩
    rw [continuousOn_iff_continuous_domRestrict] at h1
    rw [continuous_induced_rng]
    convert h1 using 1
    funext p
    simp only [Function.comp, domRestrict_apply]
    rw [dif_pos p.2.1]
  · intro j x
    by_cases h : x ∈ AA j
    · simp only [dif_pos h]; apply Subtype.ext
      change τ (j+1) (C ((τ j).symm x.1, 0)) = x.1
      rw [C0 _ h, ← T_symm, τ_succ, T.apply_symm_apply, Homeomorph.apply_symm_apply]
    · simp only [dif_neg h]
  · intro j x h
    simp only [dif_pos h]; apply Subtype.ext
    change τ (j+1) (C ((τ j).symm x.1, 1)) = OnePoint.infty
    rw [C1 _ h, τ_inf]
  · intro j t
    split_ifs with h
    · apply Subtype.ext
      change τ (j+1) (C ((τ j).symm OnePoint.infty, t)) = OnePoint.infty
      rw [τ_symm_inf, Ci, τ_inf]
    · rfl
  · intro j x h t
    simp only [dif_pos h]; exact mem j x h t

/-! ### Neighbourhoods of the end and the ray -/

def UU (i : ℕ) : Set V := {x | (τ i).symm x.1 ∈ NN}
theorem UU_open (i) : IsOpen (UU i) := NN_open.preimage ((τ i).symm.continuous.comp continuous_subtype_val)

theorem UU_mono (i) : UU (i+1) ⊆ UU i := by
  intro x hx
  by_contra h
  have : (τ i).symm x.1 ∈ V0 ∨ (τ i).symm x.1 ∉ V0 := em _
  exact h (step fun h' => NN_V0 hx h')

theorem UU_compl (i) : IsCompact (UU i)ᶜ := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have : (Subtype.val '' (UU i)ᶜ : Set OE) = ((τ i).symm ⁻¹' NN)ᶜ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      have hV : x ∈ V := ⟨i+1, by rw [τ_symm_succ]; by_contra h; exact hx (step h)⟩
      exact ⟨⟨x, hV⟩, hx, rfl⟩
  rw [this]
  exact (NN_open.preimage (τ i).symm.continuous).isClosed_compl.isCompact

theorem UU_cof (K : Set V) (hK : IsCompact K) : ∃ i, Disjoint K (UU i) := by
  obtain ⟨i, hi⟩ := hK.elim_directed_cover AA AA_open (fun x _ => mem_iUnion.2 x.2)
    (AA_mono.directed_le)
  exact ⟨i, Set.disjoint_left.2 fun x hx h => NN_V0 h (hi hx)⟩

theorem Gi_s (q : E) : (Gi q).2.2 = (100:ℝ) • q.2.2 := rfl
theorem τ_s (i : ℕ) (q : E) : ∃ q' : E, (τ i).symm (q:OE) = q' ∧ q'.2.2 = (100:ℝ)^i • q.2.2 := by
  induction i with
  | zero => exact ⟨q, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨q', h, h'⟩ := ih
    exact ⟨Gi q', by rw [τ_symm_succ, h, T_symm_coe], by rw [Gi_s, h', smul_smul, pow_succ, mul_comm]⟩

theorem V_of_s {q : E} (h : q.2.2 ≠ 0) : (q:OE) ∈ V := by
  have hp : 0 < ‖q.2.2‖ := norm_pos_iff.2 h
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1/‖q.2.2‖) (by norm_num : (1:ℝ) < 100)
  obtain ⟨q', h1, h2⟩ := τ_s i q
  refine ⟨i, ?_⟩
  rw [h1, V0_coe]
  rintro ⟨_, _, h3, h4, h5⟩
  have : ‖q'.2.2‖ ≤ 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs]; exact max_le h3 (max_le h4 h5)
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)] at this
  rw [div_lt_iff₀ hp] at hi
  linarith

noncomputable def ax (s : ℝ) : E := (0, 0, (s, 0, 0))
theorem Gi_ax (s) : Gi (ax s) = ax (100*s) := by
  simp [Gi, ax, f0]
theorem τ_ax (i : ℕ) (s) : (τ i).symm (ax s : OE) = ax (100^i * s) := by
  induction i with
  | zero => simp; rfl
  | succ i ih => rw [τ_symm_succ, ih, T_symm_coe, Gi_ax]; congr 2; ring
theorem ax_V {s : ℝ} (h : s ≠ 0) : (ax s : OE) ∈ V := V_of_s (by simp [ax, h])
theorem ax_No {s : ℝ} : ax s ∈ No ↔ |s| < 1 := by
  simp only [No, ax, mem_ofPred_eq, W]; norm_num
theorem ax_UU {s : ℝ} (h : s ≠ 0) (i) : (⟨ax s, ax_V h⟩ : V) ∈ UU i ↔ |100^i * s| < 1 := by
  change (τ i).symm (ax s : OE) ∈ NN ↔ _
  rw [τ_ax, NN, OnePoint.coe_injective.mem_set_image, ax_No]

theorem UU_ss (i) : UU (i+1) ⊂ UU i := by
  refine ⟨UU_mono i, fun h => ?_⟩
  have hs : ((100:ℝ)^i)⁻¹ * (1/2) ≠ 0 := by positivity
  have h1 := h ((ax_UU hs i).2 (by rw [← mul_assoc, mul_inv_cancel₀ (by positivity)]; norm_num [abs_of_pos]))
  rw [ax_UU hs, pow_succ, mul_comm (100^i) (100:ℝ), mul_assoc, ← mul_assoc (100^i), mul_inv_cancel₀ (by positivity)] at h1
  norm_num [abs_of_pos] at h1

noncomputable def rs (t : ℝ) : ℝ := Real.exp (-(Real.log 100) * t) / 2
theorem rs_pos (t) : 0 < rs t := by unfold rs; positivity
theorem rs_nat (i : ℕ) (t : ℝ) : 100^i * rs (i + t) = rs t := by
  unfold rs
  rw [mul_add, Real.exp_add, show -(Real.log 100) * (i:ℝ) = -((i:ℝ) * Real.log 100) by ring, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
  field_simp
theorem rs_lt {t : ℝ} (h : 0 ≤ t) : rs t < 1 := by
  unfold rs
  have : Real.exp (-(Real.log 100) * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 100); nlinarith)
  linarith
theorem rs_cont : Continuous rs := by unfold rs; fun_prop

open scoped NNReal
noncomputable def ry : C(ℝ≥0, V) :=
  ⟨fun t => ⟨ax (rs t), ax_V (rs_pos _).ne'⟩, by
    refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
    have := rs_cont; unfold ax; fun_prop⟩

theorem ry_tail (i : ℕ) (t : ℝ≥0) (h : (i:ℝ≥0) ≤ t) : ry t ∈ UU i := by
  refine (ax_UU (rs_pos _).ne' i).2 ?_
  have h' : (i:ℝ) ≤ t := by exact_mod_cast h
  have := rs_nat i ((t:ℝ) - i)
  rw [add_sub_cancel] at this
  rw [this, abs_of_pos (rs_pos _)]; exact rs_lt (by linarith)

theorem ry_proper : IsProperMap ry := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨ry.continuous, ?_⟩
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨i, hi⟩ := UU_cof K hK
  have : ∀ᶠ t : ℝ≥0 in Filter.cocompact ℝ≥0, t ∈ (Icc 0 (i:ℝ≥0))ᶜ := isCompact_Icc.compl_mem_cocompact
  refine this.mono fun t ht hK' => ?_
  have : (i:ℝ≥0) ≤ t := by
    by_contra h; exact ht ⟨bot_le, (not_le.1 h).le⟩
  exact Set.disjoint_left.1 hi hK' (ry_tail i t this)

instance : NoncompactSpace V := by
  refine ⟨fun h => ?_⟩
  obtain ⟨i, hi⟩ := UU_cof univ h
  exact Set.disjoint_left.1 hi (mem_univ _) (ry_tail i i le_rfl)

/-! ### Loops in punctured spaces of dimension at least three -/

theorem mkHom {X : Type*} [TopologicalSpace X] {x y : X} (p q : Path x y) (H : I × I → X)
    (hH : Continuous H) (h0 : ∀ t, H (0,t) = p t) (h1 : ∀ t, H (1,t) = q t)
    (hx : ∀ r, H (r,0) = x) (hy : ∀ r, H (r,1) = y) : p.Homotopic q :=
  ⟨⟨⟨⟨H, hH⟩, h0, h1⟩, fun r t ht => by
    rcases ht with rfl | ht
    · exact (hx r).trans p.source.symm
    · rw [mem_singleton_iff] at ht; subst ht; exact (hy r).trans p.target.symm⟩⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem approx_loop (h3 : 2 < Module.finrank ℝ F) (s : ℝ → F) (hs : Continuous s) (x : F)
    (h0 : s 0 = x) (h1 : s 1 = x) (hx : x ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℝ → F, ContDiff ℝ 1 g ∧ g 0 = x ∧ g 1 = x ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖g t - s t‖ < δ) ∧
      ∀ t ∈ Icc (0:ℝ) 1, g t ≠ 0 := by
  obtain ⟨g0, hg0, hg1, _⟩ := hs.exists_contDiff_approx 1 (ε := fun _ => δ/4) continuous_const
    (fun _ => by linarith)
  let g1 : ℝ → F := fun t => g0 t + (1-t) • (x - g0 0) + t • (x - g0 1)
  have g1c : ContDiff ℝ 1 g1 := by
    have : ContDiff ℝ 1 g0 := hg0
    fun_prop
  have hD : Dense (range fun p : ℝ × ℝ => p.1 • g1 p.2)ᶜ := by
    apply ContDiff.dense_compl_range_of_finrank_lt_finrank
    · fun_prop
    · simpa using h3
  obtain ⟨w, hw, hw'⟩ := hD.exists_dist_lt (0:F) (by linarith : 0 < δ/4)
  have hw2 : ‖w‖ < δ/4 := by simpa [dist_eq_norm] using hw'
  have d : ∀ t, ‖g0 t - s t‖ < δ/4 := fun t => by simpa [dist_eq_norm] using hg1 t
  refine ⟨fun t => g1 t + (t*(1-t)) • w, by fun_prop, by simp [g1], by simp [g1], ?_, ?_⟩
  · rintro t ⟨t0, t1⟩
    have e : g1 t + (t*(1-t)) • w - s t = (g0 t - s t) + (1-t) • (s 0 - g0 0) + t • (s 1 - g0 1)
        + (t*(1-t)) • w := by simp only [g1, h0, h1]; abel
    have n1 : ‖(1-t) • (s 0 - g0 0)‖ ≤ (1-t) * (δ/4) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (d 0).le (by linarith)
    have n2 : ‖t • (s 1 - g0 1)‖ ≤ t * (δ/4) := by
      rw [norm_smul, Real.norm_of_nonneg t0, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (d 1).le t0
    have n3 : ‖(t*(1-t)) • w‖ ≤ 1 * (δ/4) := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith)]
      exact mul_le_mul (by nlinarith) hw2.le (norm_nonneg _) (by norm_num)
    rw [e]
    have := norm_add_le ((g0 t - s t) + (1-t) • (s 0 - g0 0) + t • (s 1 - g0 1)) ((t*(1-t)) • w)
    have := norm_add_le ((g0 t - s t) + (1-t) • (s 0 - g0 0)) (t • (s 1 - g0 1))
    have := norm_add_le (g0 t - s t) ((1-t) • (s 0 - g0 0))
    linarith [d t]
  · rintro t ⟨t0, t1⟩ h
    rcases t0.eq_or_lt with rfl | t0
    · apply hx; simpa [g1] using h
    rcases t1.eq_or_lt with rfl | t1
    · apply hx; simpa [g1] using h
    apply hw
    have hp : t*(1-t) ≠ 0 := by have : 0 < t*(1-t) := mul_pos t0 (by linarith); exact this.ne'
    refine ⟨(-(t*(1-t))⁻¹, t), ?_⟩
    have : g1 t = -((t*(1-t)) • w) := eq_neg_of_add_eq_zero_left h
    simp only [this, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hp, neg_smul, one_smul, neg_neg]

theorem loops_punct (h3 : 2 < Module.finrank ℝ F) {x : {y : F // y ≠ 0}} (γ : Path x x) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨t0, _, ht0⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I))
    (f := fun t => ‖(γ t).1‖) (by fun_prop)
  set δ := ‖(γ t0).1‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (γ t0).2
  have hm : ∀ t, δ ≤ ‖(γ t).1‖ := fun t => ht0 (mem_univ t)
  let s : ℝ → F := fun t => (γ (projIcc 0 1 zero_le_one t)).1
  have hs : Continuous s := by
    have := continuous_projIcc (h := zero_le_one (α := ℝ)); fun_prop
  have sI : ∀ t : I, s t = (γ t).1 := fun t => by simp [s]
  obtain ⟨g, gc, g0, g1, gd, gn⟩ := approx_loop h3 s hs x.1 (by simpa using sI 0) (by simpa using sI 1)
    x.2 δ hδ0
  have gcc := gc.continuous
  let g' : Path x x := ⟨⟨fun t => ⟨g t, gn t t.2⟩, by fun_prop⟩, Subtype.ext g0, Subtype.ext g1⟩
  have nz : ∀ p : I × I, (1-(p.1:ℝ)) • (γ p.2).1 + (p.1:ℝ) • g p.2 ≠ 0 := by
    intro p h
    have e0 : (γ p.2).1 + (p.1:ℝ) • (g p.2 - s p.2) = 0 := by
      refine Eq.trans ?_ h; rw [sI]; module
    have e := eq_neg_of_add_eq_zero_left e0
    have h1 := hm p.2
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg p.1.2.1] at h1
    have h2 := gd p.2 p.2.2
    nlinarith [p.1.2.1, p.1.2.2, norm_nonneg (g p.2 - s p.2)]
  have H1 : γ.Homotopic g' := by
    refine mkHom _ _ (fun p => ⟨(1-(p.1:ℝ)) • (γ p.2).1 + (p.1:ℝ) • g p.2, nz p⟩)
      (Continuous.subtype_mk (by fun_prop) _) ?_ ?_ ?_ ?_
    · intro t; simp
    · intro t; apply Subtype.ext; simp [g']
    · intro r; apply Subtype.ext; simp [g0, sub_smul]
    · intro r; apply Subtype.ext; simp [g1, sub_smul]
  refine H1.trans ?_
  have hD : Dense (range fun p : ℝ × ℝ => p.1 • g p.2)ᶜ := by
    apply ContDiff.dense_compl_range_of_finrank_lt_finrank
    · fun_prop
    · simpa using h3
  obtain ⟨w, hw⟩ := hD.nonempty
  let S : Set F := {z | ∀ c : ℝ, 0 ≤ c → z ≠ c • w}
  have hw0 : w ≠ 0 := fun h => hw ⟨(0,0), by simp [h]⟩
  have hSs : StarConvex ℝ (-w) S := by
    intro z hz a b ha hb hab c hc h
    rcases hb.eq_or_lt with rfl | hb
    · have : a = 1 := by linarith
      subst this
      have : (c+1) • w = 0 := by rw [add_smul, one_smul, ← h]; simp
      rcases smul_eq_zero.1 this with h | h
      · linarith
      · exact hw0 h
    · apply hz (b⁻¹ * (a + c)) (by positivity)
      have : b • z = (a+c) • w := by rw [add_smul, ← h]; simp
      rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have gS : ∀ t : I, g t ∈ S := by
    intro t c hc h
    rcases hc.eq_or_lt with rfl | hc
    · exact gn t t.2 (by simpa using h)
    · exact hw ⟨(c⁻¹, t), by simp only [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  have S0 : ∀ z ∈ S, z ≠ 0 := fun z hz h => hz 0 le_rfl (by simp [h])
  have : ContractibleSpace S := hSs.contractibleSpace ⟨_, gS 0⟩
  let xS : S := ⟨x.1, by have := gS 0; simpa [g0] using this⟩
  let p : Path xS xS := ⟨⟨fun t => ⟨g t, gS t⟩, by fun_prop⟩, Subtype.ext g0, Subtype.ext g1⟩
  let j : C(S, {y : F // y ≠ 0}) := ⟨fun z => ⟨z.1, S0 z.1 z.2⟩, by fun_prop⟩
  exact (SimplyConnectedSpace.paths_homotopic p (Path.refl xS)).map j

theorem loops_ext (h3 : 2 < Module.finrank ℝ F) (M : ℝ) (hM : 0 ≤ M) {x : {y : F // M < ‖y‖}}
    (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  obtain ⟨t0, _, ht0⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I))
    (f := fun t => ‖(γ t).1‖) (by fun_prop)
  set m := ‖(γ t0).1‖ with hδ
  have hm0 : M < m := (γ t0).2
  have hm : ∀ t, m ≤ ‖(γ t).1‖ := fun t => ht0 (mem_univ t)
  let i : C({y : F // M < ‖y‖}, {y : F // y ≠ 0}) :=
    ⟨fun y => ⟨y.1, norm_pos_iff.1 (hM.trans_lt y.2)⟩, by fun_prop⟩
  have ex : ∀ y : F, y ≠ 0 → M < ‖(max 1 (m/‖y‖)) • y‖ := fun y hy => by
    have : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    refine hm0.trans_le ?_
    calc m = m/‖y‖ * ‖y‖ := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  let ρ : C({y : F // y ≠ 0}, {y : F // M < ‖y‖}) :=
    ⟨fun y => ⟨(max 1 (m/‖y.1‖)) • y.1, ex y.1 y.2⟩, by
      refine Continuous.subtype_mk (Continuous.smul (continuous_const.max
        (continuous_const.div (by fun_prop) fun y => (norm_pos_iff.2 y.2).ne')) (by fun_prop)) _⟩
  have fixγ : ∀ t, ρ (i (γ t)) = γ t := by
    intro t; apply Subtype.ext
    change (max 1 (m/‖(γ t).1‖)) • (γ t).1 = _
    have : 0 < ‖(γ t).1‖ := hM.trans_lt (γ t).2
    rw [max_eq_left ((div_le_one this).2 (hm t)), one_smul]
  obtain ⟨K⟩ := loops_punct h3 (γ.map i.continuous)
  have fx : ρ (i x) = x := by have := fixγ 0; simpa using this
  refine mkHom _ _ (fun p => ρ (K p)) (by fun_prop) ?_ ?_ ?_ ?_
  · intro t; rw [K.apply_zero]; exact fixγ t
  · intro t; rw [K.apply_one]; exact fx
  · intro r; rw [K.source]; exact fx
  · intro r; rw [K.target]; exact fx
end

/-! ### The fundamental group of the planar region W is free on two generators -/

open CategoryTheory

abbrev WW := (W : Set P)
abbrev pt (x : WW) : FundamentalGroupoid WW := ⟨x⟩

theorem zW : (0 : P) ∈ W := by simp [W]
def w0 : WW := ⟨0, zW⟩
def Sl : Set WW := {x | x.1.1 < 2}
def Sr : Set WW := {x | 1 < x.1.1}
theorem Sl_open : IsOpen Sl := isOpen_lt (by fun_prop) continuous_const
theorem Sr_open : IsOpen Sr := isOpen_lt continuous_const (by fun_prop)
theorem w0l : w0 ∈ Sl := by simp [Sl, w0]
theorem S_cov (x : WW) : x ∈ Sl ∨ x ∈ Sr := by
  rcases lt_or_ge x.1.1 2 with h | h
  · exact Or.inl h
  · right; change 1 < x.1.1; linarith

theorem abs_cv {x r : ℝ} (hx : |x| < 10) (r0 : 0 ≤ r) (r1 : r ≤ 1) : |(1-r)*x| < 10 ∧ (|(1-r)*x| ≤ |x|) := by
  have : |(1-r)*x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg x]
  exact ⟨this.trans_lt hx, this⟩

instance Sl_contr : ContractibleSpace Sl := by
  rw [contractible_iff_id_nullhomotopic]
  have key : ∀ p : I × Sl, ((1 - cl (2*p.1)) * p.2.1.1.1, (1 - cl (2*p.1-1)) * p.2.1.1.2) ∈ W ∧
      (1 - cl (2*p.1)) * p.2.1.1.1 < 2 := by
    rintro ⟨r, ⟨⟨x, y⟩, hx, hy, h⟩, h2⟩
    change x < 2 at h2
    simp only at hx hy h ⊢
    have c0 := cl_nn (2*r); have c1 := cl_le (2*r)
    have d0 := cl_nn (2*r-1); have d1 := cl_le (2*r-1)
    obtain ⟨a1, a2⟩ := abs_cv hx c0 c1
    obtain ⟨b1, b2⟩ := abs_cv hy d0 d1
    have hlt : ∀ m : ℝ, 0 < m → x < m → (1 - cl (2*r)) * x < m := fun m hm hxm => by
      rcases le_total 0 x with h | h <;> nlinarith
    refine ⟨⟨a1, b1, ?_⟩, hlt 2 (by norm_num) h2⟩
    rcases h with h | h | h | h
    · left; exact hlt 1 one_pos h
    · linarith
    · right; right; left; exact b2.trans_lt h
    · rcases le_total (r:ℝ) (1/2) with h' | h'
      · right; right; right; simp only [cl0 (by linarith : 2*(r:ℝ)-1 ≤ 0)]; simpa using h
      · left; simp only [cl1 (by linarith : 1 ≤ 2*(r:ℝ))]; simp
  refine ⟨⟨w0, w0l⟩, ⟨⟨⟨fun p => ⟨⟨_, (key p).1⟩, (key p).2⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact Continuous.subtype_mk (Continuous.subtype_mk (by have := cl_cont; fun_prop) _) _
  · intro x; apply Subtype.ext; apply Subtype.ext
    simp [cl0 (le_refl (0:ℝ)), cl0 (by norm_num : (-1:ℝ) ≤ 0)]
  · intro x; apply Subtype.ext; apply Subtype.ext
    simp [cl1 (by norm_num : (1:ℝ) ≤ 2), cl1 (by norm_num : (1:ℝ) ≤ 2-1), w0]

instance Sr_contr : ContractibleSpace Sr := by
  rw [contractible_iff_id_nullhomotopic]
  have key : ∀ p : I × Sr, (p.2.1.1.1 + cl (2*p.1) * (5 - p.2.1.1.1), (1 - cl (2*p.1-1)) * p.2.1.1.2) ∈ W ∧
      1 < p.2.1.1.1 + cl (2*p.1) * (5 - p.2.1.1.1) := by
    rintro ⟨r, ⟨⟨x, y⟩, hx, hy, h⟩, h2⟩
    change 1 < x at h2
    simp only at hx hy h ⊢
    have c0 := cl_nn (2*r); have c1 := cl_le (2*r)
    have d0 := cl_nn (2*r-1); have d1 := cl_le (2*r-1)
    obtain ⟨b1, b2⟩ := abs_cv hy d0 d1
    have hgt : ∀ m : ℝ, m < 5 → m < x → m < x + cl (2*r) * (5-x) := fun m hm hxm => by
      rcases le_total x 5 with h | h <;> nlinarith
    rw [abs_lt] at hx
    refine ⟨⟨abs_lt.2 ⟨by linarith [hgt 1 (by norm_num) h2], ?_⟩, b1, ?_⟩, hgt 1 (by norm_num) h2⟩
    · simp only; rcases le_total x 5 with h | h <;> nlinarith
    rcases h with h | h | h | h
    · linarith
    · right; left; exact hgt 2 (by norm_num) h
    · right; right; left; exact b2.trans_lt h
    · rcases le_total (r:ℝ) (1/2) with h' | h'
      · right; right; right; simp only [cl0 (by linarith : 2*(r:ℝ)-1 ≤ 0)]; simpa using h
      · right; left; simp only [cl1 (by linarith : 1 ≤ 2*(r:ℝ))]; norm_num
  refine ⟨⟨⟨(5,0), by norm_num [W, abs_of_pos]⟩, by norm_num [Sr]⟩, ⟨⟨⟨fun p => ⟨⟨_, (key p).1⟩, (key p).2⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact Continuous.subtype_mk (Continuous.subtype_mk (by have := cl_cont; fun_prop) _) _
  · intro x; apply Subtype.ext; apply Subtype.ext
    simp [cl0 (le_refl (0:ℝ)), cl0 (by norm_num : (-1:ℝ) ≤ 0)]
  · intro x; apply Subtype.ext; apply Subtype.ext
    simp [cl1 (by norm_num : (1:ℝ) ≤ 2), cl1 (by norm_num : (1:ℝ) ≤ 2-1)]

instance : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]

/-- the image of the unique class of paths from x to y in a simply connected space -/
noncomputable def un (g : C(Y, X)) (x y : Y) : (⟨g x⟩ : FundamentalGroupoid X) ⟶ ⟨g y⟩ :=
  Path.Homotopic.Quotient.map (.mk (PathConnectedSpace.somePath x y)) g
theorem un_of (g : C(Y, X)) (x y : Y) (q : Path.Homotopic.Quotient x y) :
    un g x y = Path.Homotopic.Quotient.map q g := by
  unfold un; congr 1; exact Subsingleton.elim _ _
theorem un_trans (g : C(Y, X)) (x y z : Y) : un g x y ≫ un g y z = un g x z := by
  rw [un_of g x z ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)).trans
    (.mk (PathConnectedSpace.somePath y z)))]
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ g.continuous).symm
theorem un_refl (g : C(Y, X)) (x : Y) : un g x x = 𝟙 _ := by
  rw [un_of g x x (.refl x)]
  exact (FundamentalGroupoid.map g).map_id ⟨x⟩
end

section
variable (S : Set WW) [ContractibleSpace S]
def inS : C(S, WW) := ⟨Subtype.val, continuous_subtype_val⟩
noncomputable def us (x y : S) : pt x.1 ⟶ pt y.1 := un (inS S) x y
variable {S}
theorem us_path {x y : S} (γ : Path x.1 y.1) (h : ∀ t, γ t ∈ S) :
    us S x y = (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient x.1 y.1) := by
  let γ' : Path x y := ⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  exact (un_of (inS S) x y (.mk γ')).trans rfl
theorem us_trans (x y z : S) : us S x y ≫ us S y z = us S x z := un_trans _ _ _ _
theorem us_refl (x : S) : us S x x = 𝟙 _ := un_refl _ _
end


noncomputable def ul (x y : WW) (hx : x ∈ Sl) (hy : y ∈ Sl) : pt x ⟶ pt y := us Sl ⟨x,hx⟩ ⟨y,hy⟩
noncomputable def ur (x y : WW) (hx : x ∈ Sr) (hy : y ∈ Sr) : pt x ⟶ pt y := us Sr ⟨x,hx⟩ ⟨y,hy⟩
theorem ul_t (x y z hx hy hz) : ul x y hx hy ≫ ul y z hy hz = ul x z hx hz := us_trans _ _ _
@[simp] theorem ul_t_assoc (x y z hx hy hz) {w : FundamentalGroupoid WW} (g : pt z ⟶ w) :
    ul x y hx hy ≫ ul y z hy hz ≫ g = ul x z hx hz ≫ g := by
  rw [← Category.assoc, ul_t]
theorem ur_t (x y z hx hy hz) : ur x y hx hy ≫ ur y z hy hz = ur x z hx hz := us_trans _ _ _
@[simp] theorem ur_t_assoc (x y z hx hy hz) {w : FundamentalGroupoid WW} (g : pt z ⟶ w) :
    ur x y hx hy ≫ ur y z hy hz ≫ g = ur x z hx hz ≫ g := by
  rw [← Category.assoc, ur_t]
@[simp] theorem ul_r (x hx hx') : ul x x hx hx' = 𝟙 _ := us_refl _
@[simp] theorem ur_r (x hx hx') : ur x x hx hx' = 𝟙 _ := us_refl _

/-- the gap containing a point with 1 < x < 2 -/
def sameGap (x y : WW) : Prop := (|x.1.2| < 1 ∧ |y.1.2| < 1) ∨ (2 < x.1.2 ∧ 2 < y.1.2) ∨ (x.1.2 < -2 ∧ y.1.2 < -2)

theorem ulr {x y : WW} (hx : x ∈ Sl) (hx' : x ∈ Sr) (hy : y ∈ Sl) (hy' : y ∈ Sr) (h : sameGap x y) :
    ul x y hx hy = ur x y hx' hy' := by
  obtain ⟨⟨x1, x2⟩, ax1, ax2, ax3⟩ := x
  obtain ⟨⟨y1, y2⟩, ay1, ay2, ay3⟩ := y
  change x1 < 2 at hx; change 1 < x1 at hx'; change y1 < 2 at hy; change 1 < y1 at hy'
  simp only [sameGap] at h ax1 ax2 ay1 ay2
  rw [abs_lt] at ax2 ay2
  have cv : ∀ (t : I) (a b lo hi : ℝ), lo < a → a < hi → lo < b → b < hi →
      lo < (1-(t:ℝ))*a + t*b ∧ (1-(t:ℝ))*a + t*b < hi := by
    intro t a b lo hi h1 h2 h3 h4
    have t0 := t.2.1; have t1 := t.2.2
    rcases t1.eq_or_lt with e | t1
    · rw [e]; simp; exact ⟨h3, h4⟩
    · constructor <;> nlinarith
  have mem : ∀ t : I, ((1-(t:ℝ))*x1 + t*y1, (1-(t:ℝ))*x2 + t*y2) ∈ W := by
    intro t
    obtain ⟨c1, c2⟩ := cv t x1 y1 1 2 hx' hx hy' hy
    obtain ⟨c3, c4⟩ := cv t x2 y2 (-10) 10 ax2.1 ax2.2 ay2.1 ay2.2
    refine ⟨abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩, abs_lt.2 ⟨c3, c4⟩, ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [abs_lt] at h h'
      right; right; left; exact abs_lt.2 (cv t x2 y2 (-1) 1 h.1 h.2 h'.1 h'.2)
    · right; right; right; exact lt_abs.2 (Or.inl (cv t x2 y2 2 10 h ax2.2 h' ay2.2).1)
    · right; right; right; exact lt_abs.2 (Or.inr (by
        have := (cv t x2 y2 (-10) (-2) ax2.1 h ay2.1 h').2; simp only; linarith))
  let γ : Path (⟨(x1,x2), ax1, abs_lt.2 ax2, ax3⟩ : WW) ⟨(y1,y2), ay1, abs_lt.2 ay2, ay3⟩ :=
    ⟨⟨fun t => ⟨_, mem t⟩, Continuous.subtype_mk (by fun_prop) _⟩, by apply Subtype.ext; simp,
      by apply Subtype.ext; simp⟩
  have e1 := us_path (S := Sl) (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) γ (fun t => (cv t x1 y1 1 2 hx' hx hy' hy).2)
  have e2 := us_path (S := Sr) (x := ⟨_, hx'⟩) (y := ⟨_, hy'⟩) γ (fun t => (cv t x1 y1 1 2 hx' hx hy' hy).1)
  exact e1.trans e2.symm

noncomputable def x0 : WW := ⟨(3/2,0), by norm_num [W, abs_of_pos]⟩
noncomputable def x1 : WW := ⟨(3/2,5), by norm_num [W, abs_of_pos]⟩
noncomputable def x2 : WW := ⟨(3/2,-5), by norm_num [W, abs_of_pos]⟩
theorem x0l : x0 ∈ Sl := by norm_num [Sl, x0]
theorem x0r : x0 ∈ Sr := by norm_num [Sr, x0]
theorem x1l : x1 ∈ Sl := by norm_num [Sl, x1]
theorem x1r : x1 ∈ Sr := by norm_num [Sr, x1]
theorem x2l : x2 ∈ Sl := by norm_num [Sl, x2]
theorem x2r : x2 ∈ Sr := by norm_num [Sr, x2]

abbrev GW := FundamentalGroup WW w0
/-- the loop through the gap of x and back through the middle gap -/
noncomputable def lpx (x : WW) (hl : x ∈ Sl) (hr : x ∈ Sr) : GW :=
  (ul w0 x w0l hl ≫ ur x x0 hr x0r ≫ ul x0 w0 x0l w0l : pt w0 ⟶ pt w0)
noncomputable def lA : GW := lpx x1 x1l x1r
noncomputable def lB : GW := lpx x2 x2l x2r
noncomputable def ell : F2 →* GW := FreeGroup.lift fun i => if i then lA else lB

theorem lpx_gap {x y : WW} (hl hr hl' hr') (h : sameGap x y) : lpx x hl hr = lpx y hl' hr' := by
  have h2 : ul w0 x w0l hl = ul w0 y w0l hl' ≫ ur y x hr' hr := by
    rw [← ulr hl' hr' hl hr (by unfold sameGap at *; tauto), ul_t]
  unfold lpx
  rw [h2, Category.assoc, ur_t_assoc]

theorem lpx_x0 : lpx x0 x0l x0r = 1 := by
  unfold lpx; rw [ur_r, Category.id_comp, ul_t, ul_r]; rfl

theorem gaps {x : WW} (hl : x ∈ Sl) (hr : x ∈ Sr) : |x.1.2| < 1 ∨ 2 < x.1.2 ∨ x.1.2 < -2 := by
  change x.1.1 < 2 at hl; change 1 < x.1.1 at hr
  rcases x.2.2.2 with h | h | h | h
  · linarith
  · linarith
  · exact Or.inl h
  · rcases lt_abs.1 h with h | h
    · exact Or.inr (Or.inl h)
    · right; right; linarith

theorem ell_a : ell ga = lA := by simp [ell, ga]
theorem ell_b : ell gb = lB := by simp [ell, gb]

theorem lpx_mem (x hl hr) : lpx x hl hr ∈ ell.range := by
  rcases gaps hl hr with h | h | h
  · rw [lpx_gap hl hr x0l x0r (Or.inl ⟨h, by norm_num [x0]⟩), lpx_x0]; exact one_mem _
  · rw [lpx_gap hl hr x1l x1r (Or.inr (Or.inl ⟨h, by norm_num [x1]⟩))]; exact ⟨ga, ell_a⟩
  · rw [lpx_gap hl hr x2l x2r (Or.inr (Or.inr ⟨h, by norm_num [x2]⟩))]; exact ⟨gb, ell_b⟩

/-! #### Generation -/

theorem un_seg {X : Type} [TopologicalSpace X] (g : C(I, X)) (a b : I) (hab : a ≤ b) :
    ∃ γ : Path (g a) (g b), un g a b = (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient _ _) ∧
      ∀ t, ∃ s ∈ Icc a b, γ t = g s := by
  have h0 : ∀ t : I, (a:ℝ) ≤ (1-(t:ℝ))*a + t*b ∧ (1-(t:ℝ))*a + t*b ≤ b := fun t => by
    have h : (a:ℝ) ≤ b := hab
    have := t.2.1; have := t.2.2; constructor <;> nlinarith
  let p : Path a b := ⟨⟨fun t => ⟨(1-(t:ℝ))*a + t*b, a.2.1.trans (h0 t).1, (h0 t).2.trans b.2.2⟩,
    by fun_prop⟩, by apply Subtype.ext; simp, by apply Subtype.ext; simp⟩
  exact ⟨p.map g.continuous, un_of g a b (.mk p), fun t => ⟨p t, ⟨(h0 t).1, (h0 t).2⟩, rfl⟩⟩

theorem cast_ul {a b : WW} (q : Path.Homotopic.Quotient a b) (ha : a = w0) (hb : b = w0) :
    ∃ ha' hb', (ul w0 a w0l ha' ≫ (q : pt a ⟶ pt b) ≫ ul b w0 hb' w0l : pt w0 ⟶ pt w0) = q.cast ha.symm hb.symm := by
  subst ha
  subst hb
  refine ⟨w0l, w0l, ?_⟩
  rw [ul_r, Category.id_comp, Category.comp_id, Path.Homotopic.Quotient.cast_rfl_rfl]

theorem ell_surj (p : GW) : p ∈ ell.range := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have g0 : γ 0 = w0 := γ.source
  have g1 : γ 1 = w0 := γ.target
  let g : C(I, WW) := γ.toContinuousMap
  have g0l : g 0 ∈ Sl := by change γ 0 ∈ Sl; rw [g0]; exact w0l
  obtain ⟨t, t0, tm, ⟨N, hN⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun b : Bool => γ ⁻¹' (if b then Sr else Sl))
    (by intro b; cases b
        · exact Sl_open.preimage γ.continuous
        · exact Sr_open.preimage γ.continuous)
    (by intro s _; rcases S_cov (γ s) with h | h
        · exact mem_iUnion.2 ⟨false, h⟩
        · exact mem_iUnion.2 ⟨true, h⟩)
  let q : ∀ s : I, pt w0 ⟶ pt (g s) := fun s => ul w0 (g 0) w0l g0l ≫ un g 0 s
  have qs : ∀ a b, q b = q a ≫ un g a b := fun a b => by
    simp only [q, Category.assoc]; rw [un_trans]
  have inv : ∀ n, (∃ h : g (t n) ∈ Sl, (q (t n) ≫ ul (g (t n)) w0 h w0l : GW) ∈ ell.range) ∨
      (∃ h : g (t n) ∈ Sr, (q (t n) ≫ ur (g (t n)) x0 h x0r ≫ ul x0 w0 x0l w0l : GW) ∈ ell.range) := by
    intro n
    induction n with
    | zero =>
      left; rw [t0]; refine ⟨g0l, ?_⟩
      have : (q 0 ≫ ul (g 0) w0 g0l w0l : GW) = 1 := by
        simp only [q]; rw [un_refl, Category.comp_id, ul_t, ul_r]; rfl
      rw [this]; exact one_mem _
    | succ n ih =>
      -- both forms at t n when it lies in the overlap
      have sw1 : ∀ (h : g (t n) ∈ Sl) (h' : g (t n) ∈ Sr),
          @Eq GW (q (t n) ≫ ur (g (t n)) x0 h' x0r ≫ ul x0 w0 x0l w0l)
            (lpx _ h h' * (show GW from q (t n) ≫ ul (g (t n)) w0 h w0l)) := by
        intro h h'
        change _ = (q (t n) ≫ ul (g (t n)) w0 h w0l) ≫ (ul w0 _ w0l h ≫ ur _ x0 h' x0r ≫ ul x0 w0 x0l w0l)
        simp only [Category.assoc]; rw [ul_t_assoc, ul_r, Category.id_comp]
      obtain ⟨γ', e, hγ'⟩ := un_seg g (t n) (t (n+1)) (tm (Nat.le_succ n))
      obtain ⟨b, hb⟩ := hc n
      have h1 : t n ∈ Icc (t n) (t (n+1)) := ⟨le_rfl, tm (Nat.le_succ n)⟩
      have h2 : t (n+1) ∈ Icc (t n) (t (n+1)) := ⟨tm (Nat.le_succ n), le_rfl⟩
      cases b with
      | false =>
        have k1 : g (t n) ∈ Sl := hb h1
        have k2 : g (t (n+1)) ∈ Sl := hb h2
        have e' : un g (t n) (t (n+1)) = ul _ _ k1 k2 := by
          rw [e]; refine (us_path (S := Sl) (x := ⟨_, k1⟩) (y := ⟨_, k2⟩) γ' fun s => ?_).symm
          obtain ⟨u, hu, hu'⟩ := hγ' s; rw [hu']; exact hb hu
        have : (q (t n) ≫ ul (g (t n)) w0 k1 w0l : GW) ∈ ell.range := by
          rcases ih with ⟨_, h⟩ | ⟨h', h⟩
          · exact h
          · rw [sw1 k1 h'] at h; exact (Subgroup.mul_mem_cancel_left _ (lpx_mem _ _ _)).1 h
        left; refine ⟨k2, ?_⟩
        rw [qs (t n) (t (n+1)), e', Category.assoc, ul_t]; exact this
      | true =>
        have k1 : g (t n) ∈ Sr := hb h1
        have k2 : g (t (n+1)) ∈ Sr := hb h2
        have e' : un g (t n) (t (n+1)) = ur _ _ k1 k2 := by
          rw [e]; refine (us_path (S := Sr) (x := ⟨_, k1⟩) (y := ⟨_, k2⟩) γ' fun s => ?_).symm
          obtain ⟨u, hu, hu'⟩ := hγ' s; rw [hu']; exact hb hu
        have : (q (t n) ≫ ur (g (t n)) x0 k1 x0r ≫ ul x0 w0 x0l w0l : GW) ∈ ell.range := by
          rcases ih with ⟨h', h⟩ | ⟨_, h⟩
          · rw [sw1 h' k1]; exact mul_mem (lpx_mem _ _ _) h
          · exact h
        right; refine ⟨k2, ?_⟩
        rw [qs (t n) (t (n+1)), e', Category.assoc, ur_t_assoc]; exact this
  have fin := inv N
  rw [hN N le_rfl] at fin
  rcases fin with ⟨h, h'⟩ | ⟨h, _⟩
  · obtain ⟨_, _, e⟩ := cast_ul (un g 0 1) g0 g1
    have e2 : (q 1 ≫ ul (g 1) w0 h w0l : pt w0 ⟶ pt w0) = Path.Homotopic.Quotient.mk γ := by
      simp only [q, Category.assoc]
      refine e.trans ?_
      let p : Path (0:I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
      rw [un_of g 0 1 (.mk p)]; rfl
    rw [e2] at h'; exact h'
  · exfalso
    have : (1:ℝ) < (γ 1).1.1 := h
    rw [g1] at this; norm_num [w0] at this

/-! #### Detection by a covering space -/

local instance : TopologicalSpace F2 := ⊥
local instance : DiscreteTopology F2 := ⟨rfl⟩

open Classical in
noncomputable def cc (x : WW) : F2 := if 1 < x.1.2 then ga else if x.1.2 < -1 then gb else 1

theorem cc_cont : ContinuousOn cc (Sl ∩ Sr) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hy : Continuous fun y : WW => y.1.2 := by fun_prop
  rcases gaps hx.1 hx.2 with h | h | h
  · refine (continuousAt_const (y := (1:F2))).congr ?_
    rw [abs_lt] at h
    filter_upwards [hy.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)] with y hy
    rw [cc, if_neg (not_lt.2 hy.2.le), if_neg (not_lt.2 hy.1.le)]
  · refine (continuousAt_const (y := ga)).congr ?_
    filter_upwards [hy.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
    have : 2 < y.1.2 := hy
    rw [cc, if_pos (by linarith)]
  · refine (continuousAt_const (y := gb)).congr ?_
    filter_upwards [hy.continuousAt.eventually (Iio_mem_nhds h)] with y hy
    have : y.1.2 < -2 := hy
    rw [cc, if_neg (by linarith), if_pos (by linarith)]

def bS (b : Bool) : Set WW := if b then Sr else Sl
noncomputable def chg : Bool → Bool → WW → F2 → F2
  | false, true, x, v => cc x * v
  | true, false, x, v => (cc x)⁻¹ * v
  | false, false, _, v => v
  | true, true, _, v => v

open Classical in
noncomputable def ZZ : FiberBundleCore Bool WW F2 where
  baseSet := bS
  isOpen_baseSet b := by cases b; exacts [Sl_open, Sr_open]
  indexAt x := if x ∈ Sl then false else true
  mem_baseSet_at x := by
    split_ifs with h
    · exact h
    · exact (S_cov x).resolve_left h
  coordChange := chg
  coordChange_self i x _ v := by cases i <;> rfl
  continuousOn_coordChange i j := by
    have hm : Continuous fun p : F2 × F2 => p.1 * p.2 := continuous_of_discreteTopology
    have hm' : Continuous fun p : F2 × F2 => p.1⁻¹ * p.2 := continuous_of_discreteTopology
    have hc : ContinuousOn (fun p : WW × F2 => (cc p.1, p.2)) ((Sl ∩ Sr) ×ˢ univ) :=
      (cc_cont.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
    cases i <;> cases j
    · exact continuousOn_snd
    · exact hm.comp_continuousOn hc
    · refine hm'.comp_continuousOn (hc.mono ?_)
      rintro p ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, h1⟩, trivial⟩
    · exact continuousOn_snd
  coordChange_comp i j k x _ v := by cases i <;> cases j <;> cases k <;> simp [chg]

theorem ZZ_cov : IsCoveringMap ZZ.proj := FiberBundle.isCoveringMap (F := F2) (E := ZZ.Fiber)

noncomputable def sec (b : Bool) (v : F2) : C(bS b, ZZ.TotalSpace) :=
  ⟨fun x => ⟨x.1, chg b (ZZ.indexAt x.1) x.1 v⟩, by
    have h := (ZZ.localTriv b).toOpenPartialHomeomorph.continuousOn_symm
    have h2 : ContinuousOn (fun x : WW => (ZZ.localTriv b).toOpenPartialHomeomorph.symm (x, v)) (bS b) := by
      refine h.comp (by fun_prop) fun x hx => ?_
      rw [(ZZ.localTriv b).target_eq]; exact ⟨hx, trivial⟩
    rw [continuousOn_iff_continuous_domRestrict] at h2
    exact h2⟩

instance (b : Bool) : ContractibleSpace (bS b) := by cases b; exacts [Sl_contr, Sr_contr]

theorem mon_us (b : Bool) (v : F2) (x y : bS b) :
    ZZ_cov.monodromy (us (bS b) x y : Path.Homotopic.Quotient x.1 y.1) ⟨sec b v x, rfl⟩ = ⟨sec b v y, rfl⟩ := by
  have := ZZ_cov.monodromy_map
    (Path.Homotopic.Quotient.map (.mk (PathConnectedSpace.somePath x y)) (sec b v))
  rw [← Path.Homotopic.Quotient.map_comp] at this
  exact this

theorem sec_sw (v : F2) (x : WW) (hl : x ∈ Sl) (hr : x ∈ Sr) :
    sec false v ⟨x, hl⟩ = sec true (cc x * v) ⟨x, hr⟩ := by
  have : ∀ c : Bool, chg false c x v = chg true c x (cc x * v) := by
    intro c; cases c <;> simp [chg]
  change (⟨x, chg false (ZZ.indexAt x) x v⟩ : ZZ.TotalSpace) = ⟨x, chg true (ZZ.indexAt x) x (cc x * v)⟩
  rw [this]

noncomputable def ee (v : F2) : ZZ.proj ⁻¹' {w0} := ⟨sec false v ⟨w0, w0l⟩, rfl⟩

theorem mon_lpx (x : WW) (hl : x ∈ Sl) (hr : x ∈ Sr) (v : F2) :
    ZZ_cov.monodromyPerm w0 (lpx x hl hr) (ee v) = ee (cc x * v) := by
  have c0 : cc x0 = 1 := by unfold cc x0; norm_num
  change ZZ_cov.monodromy (Path.Homotopic.Quotient.trans (ul w0 x w0l hl)
    (Path.Homotopic.Quotient.trans (ur x x0 hr x0r) (ul x0 w0 x0l w0l))) (ee v) = _
  rw [ZZ_cov.monodromy_trans_apply, ZZ_cov.monodromy_trans_apply]
  have e1 := mon_us false v ⟨w0, w0l⟩ ⟨x, hl⟩
  have e2 := mon_us true (cc x * v) ⟨x, hr⟩ ⟨x0, x0r⟩
  have e3 := mon_us false (cc x * v) ⟨x0, x0l⟩ ⟨w0, w0l⟩
  have e4 : (⟨sec false v ⟨x, hl⟩, rfl⟩ : ZZ.proj ⁻¹' {x}) = ⟨sec true (cc x * v) ⟨x, hr⟩, rfl⟩ :=
    Subtype.ext (sec_sw v x hl hr)
  have e5 : (⟨sec true (cc x * v) ⟨x0, x0r⟩, rfl⟩ : ZZ.proj ⁻¹' {x0}) = ⟨sec false (cc x * v) ⟨x0, x0l⟩, rfl⟩ :=
    Subtype.ext (((sec_sw (cc x * v) x0 x0l x0r).trans (by rw [c0, one_mul])).symm)
  have e1' : ZZ_cov.monodromy (ul w0 x w0l hl) (ee v) = ⟨sec false v ⟨x, hl⟩, rfl⟩ := e1
  rw [e1', e4]
  have e2' : ZZ_cov.monodromy (ur x x0 hr x0r) ⟨sec true (cc x * v) ⟨x, hr⟩, rfl⟩ =
    ⟨sec true (cc x * v) ⟨x0, x0r⟩, rfl⟩ := e2
  rw [e2', e5]; exact e3

theorem ee_inj {v w : F2} (h : ee v = ee w) : v = w := by
  have h1 := congrArg Subtype.val h
  have h2 : ZZ.indexAt w0 = false := if_pos w0l
  have h3 : (⟨w0, chg false (ZZ.indexAt w0) w0 v⟩ : ZZ.TotalSpace) = ⟨w0, chg false (ZZ.indexAt w0) w0 w⟩ := h1
  rw [h2] at h3
  have := Bundle.TotalSpace.mk_inj.1 h3
  exact this

theorem mon_ell (w v : F2) : ZZ_cov.monodromyPerm w0 (ell w) (ee v) = ee (w * v) := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => rw [map_one, map_one, one_mul]; rfl
  | of i =>
    cases i
    · change ZZ_cov.monodromyPerm w0 (ell gb) (ee v) = ee (gb * v)
      rw [ell_b, lB, mon_lpx]; congr 2; unfold cc x2; norm_num
    · change ZZ_cov.monodromyPerm w0 (ell ga) (ee v) = ee (ga * v)
      rw [ell_a, lA, mon_lpx]; congr 2; unfold cc x1; norm_num
  | inv_of i h =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, h]; congr 1; group
  | mul a b ha hb => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]

theorem ell_inj : Function.Injective ell := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have := mon_ell w 1
  rw [hw, map_one, mul_one] at this
  exact (ee_inj this).symm

noncomputable def ellE : F2 ≃* GW := MulEquiv.ofBijective ell ⟨ell_inj, fun p => ell_surj p⟩

/-! ### Loops of the planar region coming from the explicit paths -/

theorem core_W {p : P} (h : p ∈ Core) : p ∈ W := near_core h (by simp; norm_num) (by simp; norm_num)
noncomputable def LW {a : ℝ → P} (h : Lp a) : C(ℝ, WW) := ⟨fun t => ⟨a t, core_W (h.m t)⟩, by have := h.c; fun_prop⟩
theorem LW0 {a} (h : Lp a) : LW h 0 = w0 := Subtype.ext h.z
theorem LW1 {a} (h : Lp a) : LW h 1 = w0 := Subtype.ext h.o

noncomputable def lq (g : C(ℝ, WW)) (s t : ℝ) (hs : g s = w0) (ht : g t = w0) : GW :=
  Path.Homotopic.Quotient.cast (un g s t) hs.symm ht.symm

theorem lq_mk (g : C(ℝ, WW)) (s t : ℝ) (hs ht) (p : Path s t) (γ : Path w0 w0) (h : ∀ r, γ r = g (p r)) :
    lq g s t hs ht = (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient w0 w0) := by
  unfold lq; rw [un_of g s t (.mk p)]
  change Path.Homotopic.Quotient.mk ((p.map g.continuous).cast hs.symm ht.symm) = _
  congr 1; apply Path.ext; funext r; exact (h r).symm

theorem cast_comp {a b c : WW} (q : pt a ⟶ pt b) (q' : pt b ⟶ pt c) (ha : a = w0) (hb : b = w0) (hc : c = w0) :
    @Eq GW ((show GW from Path.Homotopic.Quotient.cast q' hb.symm hc.symm) *
      (show GW from Path.Homotopic.Quotient.cast q ha.symm hb.symm))
      (Path.Homotopic.Quotient.cast (q ≫ q') ha.symm hc.symm) := by
  subst ha; subst hb; subst hc
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

theorem lq_trans (g : C(ℝ, WW)) (s t u : ℝ) (hs ht hu) :
    lq g t u ht hu * lq g s t hs ht = lq g s u hs hu := by
  unfold lq; rw [← un_trans g s t u]; exact cast_comp _ _ hs ht hu
theorem lq_refl (g : C(ℝ, WW)) (s : ℝ) (hs hs') : lq g s s hs hs' = 1 := by
  rw [lq_mk g s s hs hs' (Path.refl s) (Path.refl w0) (fun r => hs.symm)]; rfl
theorem lq_inv (g : C(ℝ, WW)) (s t : ℝ) (hs ht) : lq g t s ht hs = (lq g s t hs ht)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, lq_trans, lq_refl]

def lin (s t : ℝ) : Path s t := ⟨⟨fun r => (1-(r:ℝ))*s + r*t, by fun_prop⟩, by simp, by simp⟩
theorem lin_mem {s t : ℝ} (h : s ≤ t) (r : I) : s ≤ lin s t r ∧ lin s t r ≤ t := by
  change s ≤ (1-(r:ℝ))*s + r*t ∧ (1-(r:ℝ))*s + r*t ≤ t
  have := r.2.1; have := r.2.2; constructor <;> nlinarith

theorem lq_comp (g g' : C(ℝ, WW)) (θ : ℝ → ℝ) (hθ : Continuous θ) (s t : ℝ) (h : s ≤ t)
    (e : ∀ r, s ≤ r → r ≤ t → g' r = g (θ r)) (hs ht hs' ht') :
    lq g' s t hs ht = lq g (θ s) (θ t) hs' ht' := by
  let γ : Path w0 w0 := ((lin s t).map g'.continuous).cast hs.symm ht.symm
  rw [lq_mk g' s t hs ht (lin s t) γ (fun _ => rfl),
    lq_mk g (θ s) (θ t) hs' ht' ((lin s t).map hθ) γ (fun r => e _ (lin_mem h r).1 (lin_mem h r).2)]

theorem un_l (g : C(ℝ, WW)) (s t : ℝ) (h : s ≤ t) (hm : ∀ r, s ≤ r → r ≤ t → g r ∈ Sl) :
    un g s t = ul (g s) (g t) (hm s le_rfl h) (hm t h le_rfl) := by
  rw [un_of g s t (.mk (lin s t))]
  exact (us_path (S := Sl) (x := ⟨_, hm s le_rfl h⟩) (y := ⟨_, hm t h le_rfl⟩) ((lin s t).map g.continuous)
    fun r => hm _ (lin_mem h r).1 (lin_mem h r).2).symm
theorem un_r (g : C(ℝ, WW)) (s t : ℝ) (h : s ≤ t) (hm : ∀ r, s ≤ r → r ≤ t → g r ∈ Sr) :
    un g s t = ur (g s) (g t) (hm s le_rfl h) (hm t h le_rfl) := by
  rw [un_of g s t (.mk (lin s t))]
  exact (us_path (S := Sr) (x := ⟨_, hm s le_rfl h⟩) (y := ⟨_, hm t h le_rfl⟩) ((lin s t).map g.continuous)
    fun r => hm _ (lin_mem h r).1 (lin_mem h r).2).symm

theorem cast_lpx {a b c d x : WW} (h1 h2 h3 h4 h5 h6) (ha : a = w0) (hb : b = x) (hc : c = x0) (hd : d = w0) (hl hr) :
    Path.Homotopic.Quotient.cast (ul a b h1 h2 ≫ ur b c h3 h4 ≫ ul c d h5 h6) ha.symm hd.symm = lpx x hl hr := by
  subst ha; subst hb; subst hc; subst hd
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

theorem lq_lpx (g : C(ℝ, WW)) (x : WW) (hl hr) (h0 : g 0 = w0) (h1 : g 1 = w0) (h3 : g (3/8) = x) (h7 : g (7/8) = x0)
    (m1 : ∀ r, 0 ≤ r → r ≤ 3/8 → g r ∈ Sl) (m2 : ∀ r, 3/8 ≤ r → r ≤ 7/8 → g r ∈ Sr)
    (m3 : ∀ r, 7/8 ≤ r → r ≤ 1 → g r ∈ Sl) : lq g 0 1 h0 h1 = lpx x hl hr := by
  unfold lq
  rw [← un_trans g 0 (3/8) 1, ← un_trans g (3/8) (7/8) 1, un_l g 0 (3/8) (by norm_num) m1,
    un_r g (3/8) (7/8) (by norm_num) m2, un_l g (7/8) 1 (by norm_num) m3]
  exact cast_lpx _ _ _ _ _ _ h0 h3 h7 h1 hl hr

theorem al_x1 {r : ℝ} (h : r ≤ 3/8) : (al r).1 < 2 := by
  have : cl (4*r-1) ≤ 1/2 := by
    unfold cl; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
  have := cl_nn (4*r-3); simp only [al]; linarith
theorem al_x2 {r : ℝ} (h : 3/8 ≤ r) (h' : r ≤ 7/8) : 1 < (al r).1 := by
  have h1 : 1/2 ≤ cl (4*r-1) := by
    unfold cl; exact le_max_of_le_right (le_min (by norm_num) (by linarith))
  simp only [al]
  rcases le_total (4*r) 3 with h3 | h3
  · rw [cl0 (by linarith : 4*r-3 ≤ 0)]; linarith
  · rw [cl1 (by linarith : 1 ≤ 4*r-1)]
    have : cl (4*r-3) ≤ 1/2 := by
      unfold cl; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
    linarith
theorem al_x3 {r : ℝ} (h : 7/8 ≤ r) : (al r).1 < 2 := by
  have h1 : 1/2 ≤ cl (4*r-3) := by
    unfold cl; exact le_max_of_le_right (le_min (by norm_num) (by linarith))
  have := cl_le (4*r-1)
  simp only [al]; linarith
theorem al_38 : al (3/8) = (3/2, 5) := by
  simp only [al]; rw [clm (by norm_num) (by norm_num), cl0 (by norm_num), cl1 (by norm_num), cl0 (by norm_num)]; norm_num
theorem al_78 : al (7/8) = (3/2, 0) := by
  simp only [al]; rw [cl1 (by norm_num), clm (by norm_num) (by norm_num), cl1 (by norm_num), cl1 (by norm_num)]; norm_num

theorem cls_a : lq (LW lal) 0 1 (LW0 _) (LW1 _) = lA :=
  lq_lpx _ x1 x1l x1r _ _ (Subtype.ext al_38) (Subtype.ext al_78) (fun _ _ h => al_x1 h)
    (fun _ h h' => al_x2 h h') (fun _ h _ => al_x3 h)
theorem cls_b : lq (LW lbe) 0 1 (LW0 _) (LW1 _) = lB :=
  lq_lpx _ x2 x2l x2r _ _ (Subtype.ext (by change be (3/8) = (3/2,-5); simp [be, al_38]))
    (Subtype.ext (by change be (7/8) = (3/2,0); simp [be, al_78])) (fun _ _ h => al_x1 h)
    (fun _ h h' => al_x2 h h') (fun _ h _ => al_x3 h)
theorem cls_rev {a a' : ℝ → P} (h : Lp a) (h' : Lp a') (e : ∀ t, a' t = a (1-t)) :
    lq (LW h') 0 1 (LW0 _) (LW1 _) = (lq (LW h) 0 1 (LW0 _) (LW1 _))⁻¹ := by
  rw [← lq_inv, lq_comp (LW h) (LW h') (fun t => 1-t) (by fun_prop) 0 1 (by norm_num)
    (fun r _ _ => Subtype.ext (e r)) _ _ (by simpa using LW1 h) (by simpa using LW0 h)]
  congr 1 <;> norm_num

noncomputable def CW {a b} (ha : Lp a) (hb : Lp b) : C(ℝ, WW) :=
  ⟨fun t => ⟨cm a b t, core_W (cm_core ha hb t)⟩, by
    have := ha.c; have := hb.c; unfold cm; have := pa_cont; have := pb_cont; fun_prop⟩
theorem pa_v : pa 0 = 0 ∧ pa 2 = 1 ∧ pa 4 = 1 ∧ pa 6 = 0 ∧ pa 8 = 0 := by
  unfold pa
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cl0 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl1 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl1 (by norm_num)]; norm_num
theorem pb_v : pb 0 = 0 ∧ pb 2 = 0 ∧ pb 4 = 1 ∧ pb 6 = 1 ∧ pb 8 = 0 := by
  unfold pb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cl0 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl0 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl0 (by norm_num)]; norm_num
  · rw [cl1 (by norm_num), cl1 (by norm_num)]; norm_num

theorem cls_cm {a b} (ha : Lp a) (hb : Lp b) (h0 h8) :
    lq (CW ha hb) 0 8 h0 h8 = (lq (LW hb) 0 1 (LW0 _) (LW1 _))⁻¹ * (lq (LW ha) 0 1 (LW0 _) (LW1 _))⁻¹ *
      lq (LW hb) 0 1 (LW0 _) (LW1 _) * lq (LW ha) 0 1 (LW0 _) (LW1 _) := by
  obtain ⟨a0, a2, a4, a6, a8⟩ := pa_v
  obtain ⟨b0, b2, b4, b6, b8⟩ := pb_v
  have h2 : CW ha hb 2 = w0 := Subtype.ext (by change a (pa 2) + b (pb 2) = 0; rw [a2, b2, ha.o, hb.z, add_zero])
  have h4 : CW ha hb 4 = w0 := Subtype.ext (by change a (pa 4) + b (pb 4) = 0; rw [a4, b4, ha.o, hb.o, add_zero])
  have h6 : CW ha hb 6 = w0 := Subtype.ext (by change a (pa 6) + b (pb 6) = 0; rw [a6, b6, ha.z, hb.o, add_zero])
  have e1 : lq (CW ha hb) 0 2 h0 h2 = lq (LW ha) 0 1 (LW0 _) (LW1 _) := by
    rw [lq_comp (LW ha) (CW ha hb) pa pa_cont 0 2 (by norm_num) (fun r r0 r2 => Subtype.ext (by
      change a (pa r) + b (pb r) = a (pa r)
      rw [show pb r = 0 by unfold pb; rw [cl0 (by linarith), cl0 (by linarith)]; norm_num, hb.z, add_zero]))
      h0 h2 (by rw [a0]; exact LW0 _) (by rw [a2]; exact LW1 _)]
    congr 1
  have e2 : lq (CW ha hb) 2 4 h2 h4 = lq (LW hb) 0 1 (LW0 _) (LW1 _) := by
    rw [lq_comp (LW hb) (CW ha hb) pb pb_cont 2 4 (by norm_num) (fun r r0 r2 => Subtype.ext (by
      change a (pa r) + b (pb r) = b (pb r)
      rw [show pa r = 1 by unfold pa; rw [cl1 (by linarith), cl0 (by linarith)]; norm_num, ha.o, zero_add]))
      h2 h4 (by rw [b2]; exact LW0 _) (by rw [b4]; exact LW1 _)]
    congr 1
  have e3 : lq (CW ha hb) 4 6 h4 h6 = (lq (LW ha) 0 1 (LW0 _) (LW1 _))⁻¹ := by
    rw [lq_comp (LW ha) (CW ha hb) pa pa_cont 4 6 (by norm_num) (fun r r0 r2 => Subtype.ext (by
      change a (pa r) + b (pb r) = a (pa r)
      rw [show pb r = 1 by unfold pb; rw [cl1 (by linarith), cl0 (by linarith)]; norm_num, hb.o, add_zero]))
      h4 h6 (by rw [a4]; exact LW1 _) (by rw [a6]; exact LW0 _), ← lq_inv]
    congr 1
  have e4 : lq (CW ha hb) 6 8 h6 h8 = (lq (LW hb) 0 1 (LW0 _) (LW1 _))⁻¹ := by
    rw [lq_comp (LW hb) (CW ha hb) pb pb_cont 6 8 (by norm_num) (fun r r0 r2 => Subtype.ext (by
      change a (pa r) + b (pb r) = b (pb r)
      rw [show pa r = 0 by unfold pa; rw [cl1 (by linarith), cl1 (by linarith)]; norm_num, ha.z, zero_add]))
      h6 h8 (by rw [b6]; exact LW1 _) (by rw [b8]; exact LW0 _), ← lq_inv]
    congr 1
  rw [← lq_trans (CW ha hb) 0 2 8 h0 h2 h8, ← lq_trans (CW ha hb) 2 4 8 h2 h4 h8,
    ← lq_trans (CW ha hb) 4 6 8 h4 h6 h8, e1, e2, e3, e4]

/-! ### The action of f on the fundamental group -/

noncomputable def fW : C(WW, WW) := ⟨fun x => ⟨f x.1, core_W (f_core (W_sub x.2))⟩, by have := f_cont; fun_prop⟩
theorem fW0 : fW w0 = w0 := Subtype.ext f0
noncomputable def FS : GW →* GW := FundamentalGroup.mapOfEq fW fW0
theorem FS_mk (γ : Path w0 w0) : FS (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient w0 w0) =
    (Path.Homotopic.Quotient.mk ((γ.map fW.continuous).cast fW0.symm fW0.symm) : Path.Homotopic.Quotient w0 w0) :=
  FundamentalGroup.mapOfEq_apply fW fW0 _

theorem FS_lq (g : C(ℝ, WW)) (s t hs ht) (hs' ht') : FS (lq g s t hs ht) = lq (fW.comp g) s t hs' ht' := by
  let γ : Path w0 w0 := ((lin s t).map g.continuous).cast hs.symm ht.symm
  rw [lq_mk g s t hs ht (lin s t) γ (fun _ => rfl), FS_mk]
  exact (lq_mk _ _ _ _ _ (lin s t) _ (fun _ => rfl)).symm

noncomputable def Th (t : ℝ) : ℝ := 8 * cl (3 * cl (4*t-1) - 1)
theorem Th_cont : Continuous Th := by unfold Th; have := cl_cont; fun_prop
theorem Th0 : Th 0 = 0 := by unfold Th; rw [cl0 (by norm_num : (4*0-1:ℝ) ≤ 0), cl0 (by norm_num)]; norm_num
theorem Th1 : Th 1 = 8 := by unfold Th; rw [cl1 (by norm_num : (1:ℝ) ≤ 4*1-1), cl1 (by norm_num)]; norm_num

theorem f_al (t : ℝ) : f (al t) = cm al be (Th t) := by
  have c0 := cm_0 lal lbe; have c8 := cm_8 lal lbe; have c0' := cm_0 lal' lbe'; have c8' := cm_8 lal' lbe'
  unfold f gl Th
  simp only [al]
  rcases le_total (4*t) 1 with h | h
  · rw [cl0 (by linarith : 4*t-1 ≤ 0), cl0 (by linarith : 4*t-3 ≤ 0), cl0 (by norm_num : (3*(0-0)-1:ℝ) ≤ 0),
      cl0 (by norm_num : (3*0-1:ℝ) ≤ 0)]; simp [c0, c0']
  rcases le_total (4*t) 2 with h2 | h2
  · rw [cl1 (by linarith : 1 ≤ 4*t), cl0 (by linarith : 4*t-2 ≤ 0), cl0 (by linarith : 4*t-3 ≤ 0), sub_zero,
      cl1 (by norm_num : (1:ℝ) ≤ 5*1-1), cl0 (by norm_num : (-(5*1)-1:ℝ) ≤ 0)]; simp
  rcases le_total (4*t) 3 with h3 | h3
  · rw [cl1 (by linarith : 1 ≤ 4*t-1), cl0 (by linarith : 4*t-3 ≤ 0), cl1 (by norm_num : (1:ℝ) ≤ 3*(1-0)-1),
      cl1 (by norm_num : (1:ℝ) ≤ 3*1-1)]; simp [c8, c8']
  · rw [cl1 (by linarith : 1 ≤ 4*t), cl1 (by linarith : 1 ≤ 4*t-2), cl1 (by linarith : 1 ≤ 4*t-1),
      cl0 (by norm_num : (5*(1-1)-1:ℝ) ≤ 0), cl0 (by norm_num : (-(5*(1-1))-1:ℝ) ≤ 0),
      cl1 (by norm_num : (1:ℝ) ≤ 3*1-1)]; simp [c8]

theorem f_be (t : ℝ) : f (be t) = cm al' be' (Th t) := by
  have c0 := cm_0 lal lbe; have c8 := cm_8 lal lbe; have c0' := cm_0 lal' lbe'; have c8' := cm_8 lal' lbe'
  unfold f gl Th
  simp only [be, al]
  rcases le_total (4*t) 1 with h | h
  · rw [cl0 (by linarith : 4*t-1 ≤ 0), cl0 (by linarith : 4*t-3 ≤ 0), cl0 (by norm_num : (3*(0-0)-1:ℝ) ≤ 0),
      cl0 (by norm_num : (3*0-1:ℝ) ≤ 0)]; simp [c0, c0']
  rcases le_total (4*t) 2 with h2 | h2
  · rw [cl1 (by linarith : 1 ≤ 4*t), cl0 (by linarith : 4*t-2 ≤ 0), cl0 (by linarith : 4*t-3 ≤ 0), sub_zero,
      cl0 (by norm_num : (-(5*1)-1:ℝ) ≤ 0), cl1 (by norm_num : (1:ℝ) ≤ -(-(5*1))-1)]; simp
  rcases le_total (4*t) 3 with h3 | h3
  · rw [cl1 (by linarith : 1 ≤ 4*t-1), cl0 (by linarith : 4*t-3 ≤ 0), cl1 (by norm_num : (1:ℝ) ≤ 3*(1-0)-1),
      cl1 (by norm_num : (1:ℝ) ≤ 3*1-1)]; simp [c8, c8']
  · rw [cl1 (by linarith : 1 ≤ 4*t), cl1 (by linarith : 1 ≤ 4*t-2), cl1 (by linarith : 1 ≤ 4*t-1),
      cl0 (by norm_num : (-(5*(1-1))-1:ℝ) ≤ 0), cl0 (by norm_num : (-(-(5*(1-1)))-1:ℝ) ≤ 0),
      cl1 (by norm_num : (1:ℝ) ≤ 3*1-1)]; simp [c8']

theorem FS_gen {a b c : ℝ → P} (hc : Lp c) (ha : Lp a) (hb : Lp b) (e : ∀ t, f (c t) = cm a b (Th t)) :
    FS (lq (LW hc) 0 1 (LW0 _) (LW1 _)) = (lq (LW hb) 0 1 (LW0 _) (LW1 _))⁻¹ * (lq (LW ha) 0 1 (LW0 _) (LW1 _))⁻¹ *
      lq (LW hb) 0 1 (LW0 _) (LW1 _) * lq (LW ha) 0 1 (LW0 _) (LW1 _) := by
  have h0 : CW ha hb 0 = w0 := Subtype.ext (cm_0 ha hb)
  have h8 : CW ha hb 8 = w0 := Subtype.ext (cm_8 ha hb)
  rw [FS_lq _ _ _ _ _ (by change fW (LW hc 0) = w0; rw [LW0, fW0]) (by change fW (LW hc 1) = w0; rw [LW1, fW0]),
    lq_comp (CW ha hb) _ Th Th_cont 0 1 (by norm_num) (fun r _ _ => Subtype.ext (e r)) _ _
      (by rw [Th0]; exact h0) (by rw [Th1]; exact h8), ← cls_cm ha hb h0 h8]
  congr 1
  · exact Th0
  · exact Th1

theorem FS_ell (w : F2) : FS (ell w) = ell (phi w) := by
  have : FS.comp ell = ell.comp phi := by
    ext i
    cases i
    · change FS (ell gb) = ell (phi gb)
      rw [ell_b, ← cls_b, FS_gen lbe lal' lbe' f_be, cls_rev lal lal' (fun _ => rfl),
        cls_rev lbe lbe' (fun _ => rfl), cls_a, cls_b]
      simp [phi, gb, ga]; simp [ell]
    · change FS (ell ga) = ell (phi ga)
      rw [ell_a, ← cls_a, FS_gen lal lal lbe f_al, cls_a, cls_b]
      simp [phi, gb, ga]; simp [ell]
  exact DFunLike.congr_fun this w

/-! ### Coordinates on the neighbourhoods of the end -/

noncomputable def co (x : OE) : E := Option.getD x 0
theorem co_coe (q : E) : co (q : OE) = q := rfl
theorem co_cont : ContinuousOn co (range ((↑) : E → OE)) := by
  rintro _ ⟨q, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := q)).1 ?_
  exact continuousAt_id

noncomputable def cq (i : ℕ) (x : V) : E := co ((τ i).symm x.1)
theorem cq_eq {i : ℕ} {x : V} (h : x ∈ UU i) : (τ i).symm x.1 = (cq i x : OE) := by
  obtain ⟨q, _, hq⟩ := h; unfold cq; rw [← hq, co_coe]
theorem cq_eq' {i : ℕ} {x : V} (h : x ∈ UU i) : x.1 = τ i (cq i x : OE) := by
  rw [← cq_eq h, Homeomorph.apply_symm_apply]
theorem cq_No {i : ℕ} {x : V} (h : x ∈ UU i) : cq i x ∈ No := by
  have h' := h
  change (τ i).symm x.1 ∈ NN at h'
  rw [cq_eq h, NN, OnePoint.coe_injective.mem_set_image] at h'; exact h'
theorem cq_cont (i : ℕ) : Continuous fun x : UU i => cq i x.1 := by
  have h : ContinuousOn (cq i) (UU i) := by
    refine co_cont.comp ((τ i).symm.continuous.comp continuous_subtype_val).continuousOn ?_
    rintro x ⟨q, _, hq⟩; exact ⟨q, hq⟩
  rw [continuousOn_iff_continuous_domRestrict] at h; exact h

theorem τ_add (i k : ℕ) (x : OE) : (τ (i+k)).symm x = (τ k).symm ((τ i).symm x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, τ_symm_succ, ih, τ_symm_succ]
theorem V_τ (i : ℕ) {x : OE} (h : x ∈ V) : τ i x ∈ V := by
  obtain ⟨k, hk⟩ := h
  exact ⟨i+k, by rw [τ_add, Homeomorph.symm_apply_apply]; exact hk⟩
theorem V_τ' (i : ℕ) {x : OE} (h : x ∈ V) : (τ i).symm x ∈ V := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [← τ_add, add_comm, τ_add]
  induction i with
  | zero => exact hk
  | succ i ih => rw [τ_symm_succ]; exact step' ih

theorem cq_succ {i : ℕ} {x : V} (h : x ∈ UU (i+1)) : cq i x = Hf (cq (i+1) x) := by
  have h1 := cq_eq h
  rw [τ_symm_succ, Homeomorph.symm_apply_eq, T_coe, cq_eq (UU_mono i h)] at h1
  exact OnePoint.coe_injective h1

abbrev R3 := ℝ × ℝ × ℝ
theorem finR3 : 2 < Module.finrank ℝ R3 := by simp [R3]
abbrev PB := {s : R3 // s ≠ 0 ∧ ‖s‖ < 1}
abbrev Bx := {y : P // |y.1| < 11 ∧ |y.2| < 11}

theorem nR3 {s : R3} (h : ‖s‖ < 1) : |s.1| < 1 ∧ |s.2.1| < 1 ∧ |s.2.2| < 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using h
theorem nR3' {s : R3} (h : |s.1| < 1 ∧ |s.2.1| < 1 ∧ |s.2.2| < 1) : ‖s‖ < 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using h

theorem tV {i : ℕ} {q : E} (hN : q ∈ No) (hV : (q:OE) ∈ V) : (⟨τ i (q:OE), V_τ i hV⟩ : V) ∈ UU i := by
  change (τ i).symm (τ i (q:OE)) ∈ NN
  rw [Homeomorph.symm_apply_apply]; exact ⟨q, hN, rfl⟩
theorem cq_t {i : ℕ} {q : E} (hV : (q:OE) ∈ V) : cq i (⟨τ i (q:OE), V_τ i hV⟩ : V) = q := by
  unfold cq; rw [Homeomorph.symm_apply_apply, co_coe]

noncomputable def JU (i : ℕ) : C(WW × Bx × PB, UU i) :=
  ⟨fun p => ⟨⟨τ i ((p.1.1, p.2.1.1, p.2.2.1) : E), V_τ i (V_of_s p.2.2.2.1)⟩,
    tV ⟨p.1.2, p.2.1.2, nR3 p.2.2.2.2⟩ (V_of_s p.2.2.2.1)⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((τ i).continuous.comp (OnePoint.continuous_coe.comp ?_)) _) _
    fun_prop⟩
theorem JU_cq (i p) : cq i (JU i p).1 = (p.1.1, p.2.1.1, p.2.2.1) := cq_t (V_of_s p.2.2.2.1)

/-- the punctured ball is a copy of the punctured space -/
noncomputable def pbi : C(PB, {y : R3 // y ≠ 0}) :=
  ⟨fun s => ⟨(1-‖s.1‖)⁻¹ • s.1, smul_ne_zero (inv_ne_zero (by have := s.2.2; linarith)) s.2.1⟩, by
    have h1 : Continuous fun s : PB => 1 - ‖s.1‖ := by fun_prop
    have h2 : Continuous fun s : PB => s.1 := by fun_prop
    exact Continuous.subtype_mk ((h1.inv₀ fun s => by have := s.2.2; linarith).smul h2) _⟩
theorem pbo_aux (y : R3) : ‖(1+‖y‖)⁻¹ • y‖ < 1 := by
  have := norm_nonneg y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_lt_one (by linarith)]; linarith
noncomputable def pbo : C({y : R3 // y ≠ 0}, PB) :=
  ⟨fun y => ⟨(1+‖y.1‖)⁻¹ • y.1, smul_ne_zero (inv_ne_zero (by have := norm_nonneg y.1; linarith)) y.2, pbo_aux _⟩, by
    have h1 : Continuous fun s : {y : R3 // y ≠ 0} => 1 + ‖s.1‖ := by fun_prop
    have h2 : Continuous fun s : {y : R3 // y ≠ 0} => s.1 := by fun_prop
    exact Continuous.subtype_mk ((h1.inv₀ fun s => by have := norm_nonneg s.1; linarith).smul h2) _⟩
theorem pboi (s : PB) : pbo (pbi s) = s := by
  apply Subtype.ext
  change (1+‖(1-‖s.1‖)⁻¹ • s.1‖)⁻¹ • ((1-‖s.1‖)⁻¹ • s.1) = s.1
  have h := s.2.2; have h0 := norm_nonneg s.1
  have hp : 0 < 1 - ‖s.1‖ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hp).le, smul_smul]
  have : (1 + (1 - ‖s.1‖)⁻¹ * ‖s.1‖)⁻¹ * (1 - ‖s.1‖)⁻¹ = 1 := by
    have h1 : 1 + (1 - ‖s.1‖)⁻¹ * ‖s.1‖ = (1 - ‖s.1‖)⁻¹ := by field_simp; ring
    rw [h1, inv_inv, mul_inv_cancel₀ hp.ne']
  rw [this, one_smul]

theorem loops_PB {x : PB} (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  obtain ⟨K⟩ := loops_punct finR3 (γ.map pbi.continuous)
  refine mkHom _ _ (fun p => pbo (K p)) (by fun_prop) ?_ ?_ ?_ ?_
  · intro t; rw [K.apply_zero]; exact pboi _
  · intro t; rw [K.apply_one]; exact pboi _
  · intro r; rw [K.source]; exact pboi _
  · intro r; rw [K.target]; exact pboi _

instance : PathConnectedSpace PB := by
  have : PathConnectedSpace {y : R3 // y ≠ 0} := by
    have h := isPathConnected_compl_singleton_of_one_lt_rank (E := R3)
      (by rw [← Module.finrank_eq_rank]; exact_mod_cast (by have := finR3; omega : 1 < Module.finrank ℝ R3)) 0
    exact isPathConnected_iff_pathConnectedSpace.1 h
  exact Function.Surjective.pathConnectedSpace (f := pbo) (fun s => ⟨_, pboi s⟩) pbo.continuous

instance : PathConnectedSpace Bx := by
  have : Convex ℝ {y : P | |y.1| < 11 ∧ |y.2| < 11} := by
    have : {y : P | |y.1| < 11 ∧ |y.2| < 11} = Ioo (-11) 11 ×ˢ Ioo (-11) 11 := by
      ext y; simp [abs_lt, Set.mem_prod]
    rw [this]; exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  exact isPathConnected_iff_pathConnectedSpace.1 (this.isPathConnected ⟨0, by simp⟩)

instance : PathConnectedSpace WW := by
  have key : ∀ x : WW, Joined w0 x := by
    intro x
    have hl : ∀ y ∈ Sl, Joined w0 y := fun y hy =>
      ⟨(PathConnectedSpace.somePath (⟨w0, w0l⟩ : Sl) ⟨y, hy⟩).map continuous_subtype_val⟩
    rcases S_cov x with h | h
    · exact hl x h
    · exact (hl x0 x0l).trans
        ⟨(PathConnectedSpace.somePath (⟨x0, x0r⟩ : Sr) ⟨x, h⟩).map continuous_subtype_val⟩
  exact ⟨⟨w0⟩, fun x y => (key x).symm.trans (key y)⟩

theorem UU_conn (i : ℕ) : IsConnected (UU i) := by
  refine IsPathConnected.isConnected (isPathConnected_iff_pathConnectedSpace.2 ?_)
  have hJ : ∀ p p', Joined (JU i p) (JU i p') := fun p p' =>
    ⟨(PathConnectedSpace.somePath p p').map (JU i).continuous⟩
  let s1 : PB := ⟨(1/2,0,0), by simp, nR3' (by norm_num [abs_of_pos])⟩
  have key : ∀ x : UU i, ∃ p, Joined (JU i p) x := by
    intro x
    have hN := cq_No x.2
    have hV : (cq i x.1 : OE) ∈ V := by rw [← cq_eq x.2]; exact V_τ' i x.1.2
    have hx := cq_eq' x.2
    set q := cq i x.1 with hq
    by_cases hs : q.2.2 = 0
    · refine ⟨(⟨q.1, hN.1⟩, ⟨q.2.1, hN.2.1⟩, s1), Joined.symm ?_⟩
      have m1 : ∀ t : I, ((q.1, q.2.1, (t:ℝ) • ((1/2,0,0) : R3)) : E) ∈ No := fun t => by
        have a := t.2.1; have b := t.2.2
        refine ⟨hN.1, hN.2.1, ?_, by simp, by simp⟩
        simp only [Prod.smul_mk, smul_eq_mul]; rw [abs_of_nonneg (by positivity)]; linarith
      have m2 : ∀ t : I, (((q.1, q.2.1, (t:ℝ) • ((1/2,0,0) : R3)) : E) : OE) ∈ V := fun t => by
        by_cases ht : (t:ℝ) = 0
        · rw [ht, zero_smul, ← hs]; exact hV
        · exact V_of_s (by simp [ht])
      refine ⟨⟨⟨fun t => ⟨⟨τ i _, V_τ i (m2 t)⟩, tV (m1 t) (m2 t)⟩, ?_⟩, ?_, ?_⟩⟩
      · exact Continuous.subtype_mk (Continuous.subtype_mk
          ((τ i).continuous.comp (OnePoint.continuous_coe.comp (by fun_prop))) _) _
      · apply Subtype.ext; apply Subtype.ext
        change τ i (((q.1, q.2.1, (0:ℝ) • ((1/2,0,0) : R3)) : E) : OE) = _
        rw [zero_smul, ← hs]; exact hx.symm
      · apply Subtype.ext; apply Subtype.ext
        change τ i (((q.1, q.2.1, (1:ℝ) • ((1/2,0,0) : R3)) : E) : OE) = _
        rw [one_smul]; rfl
    · refine ⟨(⟨q.1, hN.1⟩, ⟨q.2.1, hN.2.1⟩, ⟨q.2.2, hs, nR3' hN.2.2⟩), ?_⟩
      have : JU i (⟨q.1, hN.1⟩, ⟨q.2.1, hN.2.1⟩, ⟨q.2.2, hs, nR3' hN.2.2⟩) = x := by
        apply Subtype.ext; apply Subtype.ext; exact hx.symm
      rw [this]
  refine ⟨⟨JU i (w0, ⟨0, by simp⟩, s1)⟩, fun x y => ?_⟩
  obtain ⟨p, hp⟩ := key x
  obtain ⟨p', hp'⟩ := key y
  exact hp.symm.trans ((hJ p p').trans hp')

open OMA.S_mo_515046 in
noncomputable def SS : EndSystem V where
  U := UU
  isOpen := UU_open
  isConnected := UU_conn
  decreasing := UU_ss
  compactComplement := UU_compl
  cofinal := UU_cof
  ray := ry
  proper := ry_proper
  tail := ry_tail

/-! ### The projection to the plane detects loops near the end -/

noncomputable def pr (i : ℕ) : C(UU i, WW) :=
  ⟨fun x => ⟨(cq i x.1).1, (cq_No x.2).1⟩, Continuous.subtype_mk (continuous_fst.comp (cq_cont i)) _⟩

noncomputable def Kl (i : ℕ) (b : UU i) (hb : pr i b = w0) (γ : Path b b) : GW :=
  (Path.Homotopic.Quotient.mk ((γ.map (pr i).continuous).cast hb.symm hb.symm) : Path.Homotopic.Quotient w0 w0)

theorem Kl_hom {i b hb} {γ γ' : Path b b} (h : γ.Homotopic γ') : Kl i b hb γ = Kl i b hb γ' :=
  Path.Homotopic.Quotient.eq.2 ((h.map (pr i)).pathCast hb.symm hb.symm)

theorem Kl_inj (i : ℕ) (b : UU i) (hb : pr i b = w0) (hs : (cq i b.1).2.2 ≠ 0) (γ : Path b b)
    (h : Kl i b hb γ = 1) : γ.Homotopic (Path.refl b) := by
  have qc : Continuous fun t => cq i (γ t).1 := (cq_cont i).comp γ.continuous
  set q : I → E := fun t => cq i (γ t).1 with hq
  have qN : ∀ t, q t ∈ No := fun t => cq_No (γ t).2
  have qV : ∀ t, (q t : OE) ∈ V := fun t => by
    rw [hq]; simp only; rw [← cq_eq (γ t).2]; exact V_τ' i (γ t).1.2
  have qe : ∀ t, (γ t).1.1 = τ i (q t : OE) := fun t => cq_eq' (γ t).2
  have q0 : q 0 = cq i b.1 := by simp [hq]
  have q1 : q 1 = cq i b.1 := by simp [hq]
  -- a uniform margin
  obtain ⟨δ1, hδ1, h1⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t, ‖(q t).2.2‖ + δ ≤ 1 := by
    obtain ⟨t0, _, ht0⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := I))
      (f := fun t => ‖(q t).2.2‖) (by fun_prop)
    have := nR3' (qN t0).2.2
    exact ⟨1 - ‖(q t0).2.2‖, by linarith, fun t => by
      have : ‖(q t).2.2‖ ≤ ‖(q t0).2.2‖ := ht0 (mem_univ t); linarith⟩
  obtain ⟨δ2, hδ2, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t, (((q t).1, (q t).2.1, (0:R3)) : E) ∉ ((↑) ⁻¹' V : Set E) →
      δ ≤ ‖(q t).2.2‖ := by
    let B : Set I := {t | (((q t).1, (q t).2.1, (0:R3)) : E) ∉ ((↑) ⁻¹' V : Set E)}
    have hB : IsClosed B := ((V_open.preimage OnePoint.continuous_coe).preimage
      (by fun_prop : Continuous fun t => (((q t).1, (q t).2.1, (0:R3)) : E))).isClosed_compl
    rcases B.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, fun t ht => absurd (show t ∈ B from ht) (by rw [e]; exact Set.notMem_empty t)⟩
    · obtain ⟨t0, ht0, hm⟩ := hB.isCompact.exists_isMinOn hne (f := fun t => ‖(q t).2.2‖) (by fun_prop)
      refine ⟨‖(q t0).2.2‖, norm_pos_iff.2 fun h0 => ht0 ?_, fun t ht => hm ht⟩
      have : (((q t0).1, (q t0).2.1, (0:R3)) : E) = q t0 := by rw [← h0]
      change ((((q t0).1, (q t0).2.1, (0:R3)) : E) : OE) ∈ V
      rw [this]; exact qV t0
  let s : ℝ → R3 := fun t => (q (projIcc 0 1 zero_le_one t)).2.2
  have sc : Continuous s := by
    have := continuous_projIcc (h := zero_le_one (α := ℝ)); fun_prop
  have sI : ∀ t : I, s t = (q t).2.2 := fun t => by simp [s]
  obtain ⟨g, gc, g0, g1, gd, gn⟩ := approx_loop finR3 s sc (cq i b.1).2.2
    (by have := sI 0; rw [q0] at this; simpa using this) (by have := sI 1; rw [q1] at this; simpa using this)
    hs (min δ1 δ2) (lt_min hδ1 hδ2)
  have gcc := gc.continuous
  have d1 : ∀ t : I, ‖g t - (q t).2.2‖ < δ1 := fun t => by
    have := gd t t.2; rw [sI] at this; exact this.trans_le (min_le_left _ _)
  have d2 : ∀ t : I, ‖g t - (q t).2.2‖ < δ2 := fun t => by
    have := gd t t.2; rw [sI] at this; exact this.trans_le (min_le_right _ _)
  let m : I × I → R3 := fun p => (1-(p.1:ℝ)) • (q p.2).2.2 + (p.1:ℝ) • g p.2
  have me : ∀ p, m p = (q p.2).2.2 + (p.1:ℝ) • (g p.2 - (q p.2).2.2) := fun p => by
    simp only [m]; module
  have mr : ∀ p : I × I, ‖(p.1:ℝ) • (g p.2 - (q p.2).2.2)‖ ≤ ‖g p.2 - (q p.2).2.2‖ := fun p => by
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
    nlinarith [p.1.2.2, norm_nonneg (g p.2 - (q p.2).2.2)]
  have mn : ∀ p, ‖m p‖ < 1 := fun p => by
    rw [me]
    have := norm_add_le (q p.2).2.2 ((p.1:ℝ) • (g p.2 - (q p.2).2.2))
    linarith [mr p, d1 p.2, h1 p.2]
  have mV : ∀ p : I × I, ((((q p.2).1, (q p.2).2.1, m p) : E) : OE) ∈ V := fun p => by
    by_cases h0 : m p = 0
    · rw [h0]
      by_contra hV
      have h3 := h2 p.2 hV
      have h4 : (q p.2).2.2 = -((p.1:ℝ) • (g p.2 - (q p.2).2.2)) :=
        eq_neg_of_add_eq_zero_left ((me p).symm.trans h0)
      have h5 : ‖(q p.2).2.2‖ = ‖(p.1:ℝ) • (g p.2 - (q p.2).2.2)‖ := by
        conv_lhs => rw [h4]
        exact norm_neg _
      linarith [mr p, d2 p.2]
    · exact V_of_s h0
  have mN : ∀ p : I × I, (((q p.2).1, (q p.2).2.1, m p) : E) ∈ No := fun p =>
    ⟨(qN p.2).1, (qN p.2).2.1, nR3 (mn p)⟩
  have gb : ∀ t : I, g t ≠ 0 ∧ ‖g t‖ < 1 := fun t => ⟨gn t t.2, by
    have := mn (1, t); simpa [m] using this⟩
  -- the coordinates of the base point
  have bV : b.1.1 = τ i (cq i b.1 : OE) := cq_eq' b.2
  let xx : I → WW := fun t => ⟨(q t).1, (qN t).1⟩
  let yy : I → Bx := fun t => ⟨(q t).2.1, (qN t).2.1⟩
  let gg : I → PB := fun t => ⟨g t, gb t⟩
  have xc : Continuous xx := Continuous.subtype_mk (by fun_prop) _
  have yc : Continuous yy := Continuous.subtype_mk (by fun_prop) _
  have zc : Continuous gg := Continuous.subtype_mk (by fun_prop) _
  have gg1 : gg 1 = gg 0 := Subtype.ext (by change g 1 = g 0; rw [g0, g1])
  have yy1 : yy 1 = yy 0 := Subtype.ext (by change (q 1).2.1 = (q 0).2.1; rw [q0, q1])
  have xx0 : xx 0 = w0 := by rw [← hb]; apply Subtype.ext; change (q 0).1 = _; rw [q0]; rfl
  have xx1 : xx 1 = w0 := by rw [← hb]; apply Subtype.ext; change (q 1).1 = _; rw [q1]; rfl
  have base : JU i (w0, yy 0, gg 0) = b := by
    rw [← xx0]
    apply Subtype.ext; apply Subtype.ext
    change τ i ((((q 0).1, (q 0).2.1, g 0) : E) : OE) = _
    rw [bV, g0, q0]
  let γ1 : Path b b := ⟨⟨fun t => JU i (xx t, yy t, gg t), by fun_prop⟩, by
    change JU i (xx 0, yy 0, gg 0) = b; rw [xx0, base], by
    change JU i (xx 1, yy 1, gg 1) = b; rw [xx1, yy1, gg1, base]⟩
  have H1 : γ.Homotopic γ1 := by
    refine mkHom _ _ (fun p => ⟨⟨τ i _, V_τ i (mV p)⟩, tV (mN p) (mV p)⟩) ?_ ?_ ?_ ?_ ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk
          ((τ i).continuous.comp (OnePoint.continuous_coe.comp ?_)) _) _
      simp only [m]; fun_prop
    · intro t; apply Subtype.ext; apply Subtype.ext
      rw [qe t]
      change τ i ((((q t).1, (q t).2.1, m (0,t)) : E) : OE) = _
      rw [show m (0,t) = (q t).2.2 by simp [m]]
    · intro t; apply Subtype.ext; apply Subtype.ext
      change τ i ((((q t).1, (q t).2.1, m (1,t)) : E) : OE) = τ i ((((q t).1, (q t).2.1, g t) : E) : OE)
      rw [show m (1,t) = g t by simp [m]]
    · intro r; apply Subtype.ext; apply Subtype.ext
      change τ i ((((q 0).1, (q 0).2.1, m (r,0)) : E) : OE) = _
      rw [bV, show m (r,0) = (cq i b.1).2.2 by simp only [m, q0]; rw [show g ((0:I):ℝ) = _ from g0]; module, q0]
    · intro r; apply Subtype.ext; apply Subtype.ext
      change τ i ((((q 1).1, (q 1).2.1, m (r,1)) : E) : OE) = _
      rw [bV, show m (r,1) = (cq i b.1).2.2 by simp only [m, q1]; rw [show g ((1:I):ℝ) = _ from g1]; module, q1]
  refine H1.trans ?_
  obtain ⟨Kx⟩ := Path.Homotopic.Quotient.exact h
  obtain ⟨Ks⟩ := loops_PB (⟨⟨gg, zc⟩, rfl, gg1⟩ : Path (gg 0) (gg 0))
  have ymem : ∀ p : I × I, |((1-(p.1:ℝ)) • (yy p.2).1 + (p.1:ℝ) • (yy 0).1).1| < 11 ∧
      |((1-(p.1:ℝ)) • (yy p.2).1 + (p.1:ℝ) • (yy 0).1).2| < 11 := by
    intro p
    have a := (yy p.2).2; have c := (yy 0).2
    have r0 := p.1.2.1; have r1 := p.1.2.2
    have cv : ∀ u v : ℝ, |u| < 11 → |v| < 11 → |(1-(p.1:ℝ)) * u + p.1 * v| < 11 := by
      intro u v hu hv
      rw [abs_lt] at *
      rcases r1.eq_or_lt with e | r1
      · rw [e]; constructor <;> linarith
      · constructor <;> nlinarith
    exact ⟨cv _ _ a.1 c.1, cv _ _ a.2 c.2⟩
  let Ky : I × I → Bx := fun p => ⟨_, ymem p⟩
  have Kyc : Continuous Ky := Continuous.subtype_mk (by fun_prop) _
  refine mkHom _ _ (fun p => JU i (Kx p, Ky p, Ks p)) (by fun_prop) ?_ ?_ ?_ ?_
  · intro t
    rw [Kx.apply_zero, Ks.apply_zero, show Ky (0,t) = yy t from Subtype.ext (by simp [Ky])]; rfl
  · intro t
    rw [Kx.apply_one, Ks.apply_one, show Ky (1,t) = yy 0 from Subtype.ext (by simp [Ky])]; exact base
  · intro r
    rw [Kx.source, Ks.source, show Ky (r,0) = yy 0 from Subtype.ext (by simp only [Ky]; module)]; exact base
  · intro r
    rw [Kx.target, Ks.target, show Ky (r,1) = yy 0 from Subtype.ext (by simp only [Ky, yy1]; module)]; exact base

/-! ### Passing from one neighbourhood to the previous one -/

noncomputable def inc (i : ℕ) : C(UU (i+1), UU i) := ⟨Set.inclusion (UU_mono i), continuous_inclusion _⟩

theorem pr_inc {i : ℕ} (b : UU (i+1)) (hb : pr (i+1) b = w0) (hy : (cq (i+1) b.1).2.1 = 0) :
    pr i (inc i b) = w0 := by
  apply Subtype.ext
  change (cq i b.1).1 = 0
  have h1 : (cq (i+1) b.1).1 = 0 := congrArg Subtype.val hb
  rw [cq_succ b.2]; simp only [Hf]; rw [h1, hy, f0]; simp

theorem homW (u v : Path w0 w0) (X Y : I → P) (hX : Continuous X) (hY : Continuous Y) (mX : ∀ t, X t ∈ Wc)
    (mY : ∀ t, |(Y t).1| < 11 ∧ |(Y t).2| < 11) (hu : ∀ t, (u t).1 = f (X t) + (1/100:ℝ) • Y t)
    (hv : ∀ t, (v t).1 = f (X t)) (Y0 : Y 0 = 0) (Y1 : Y 1 = 0) : u.Homotopic v := by
  have mem : ∀ p : I × I, f (X p.2) + (1/100:ℝ) • ((1-(p.1:ℝ)) • Y p.2) ∈ W := by
    intro p
    have cv : ∀ u : ℝ, |u| < 11 → |(1-(p.1:ℝ)) * u| ≤ 11 := fun u hu => by
      have r0 := p.1.2.1; have r1 := p.1.2.2
      rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg u]
    exact near1 (f_core (mX p.2)) (cv _ (mY p.2).1) (cv _ (mY p.2).2)
  refine mkHom _ _ (fun p => ⟨_, mem p⟩) (Continuous.subtype_mk (by have := f_cont; fun_prop) _) ?_ ?_ ?_ ?_
  · intro t; apply Subtype.ext; rw [hu t]; simp
  · intro t; apply Subtype.ext; rw [hv t]; simp
  · intro r; apply Subtype.ext; simp only [Y0, smul_zero, add_zero]; rw [← hv 0, v.source]
  · intro r; apply Subtype.ext; simp only [Y1, smul_zero, add_zero]; rw [← hv 1, v.target]

theorem Kl_step (i : ℕ) (b : UU (i+1)) (hb : pr (i+1) b = w0) (hy : (cq (i+1) b.1).2.1 = 0) (γ : Path b b) (hb') :
    Kl i (inc i b) hb' (γ.map (inc i).continuous) = FS (Kl (i+1) b hb γ) := by
  unfold Kl
  rw [FS_mk]
  refine Path.Homotopic.Quotient.eq.2 ?_
  have qN : ∀ t, cq (i+1) (γ t).1 ∈ No := fun t => cq_No (γ t).2
  have qc : Continuous fun t => cq (i+1) (γ t).1 := (cq_cont (i+1)).comp γ.continuous
  refine homW _ _ (fun t => (cq (i+1) (γ t).1).1) (fun t => (cq (i+1) (γ t).1).2.1)
    (continuous_fst.comp qc) (continuous_fst.comp (continuous_snd.comp qc)) (fun t => W_sub (qN t).1)
    (fun t => (qN t).2.1) (fun t => ?_) (fun t => rfl) ?_ ?_
  · exact congrArg Prod.fst (cq_succ (γ t).2)
  · simp only [γ.source]; exact hy
  · simp only [γ.target]; exact hy

theorem conj_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) {a b : X} (rs : Path a b)
    (p : Path b b) (w : Y) (hr : ∀ t, g (rs t) = w) (ha : g a = w) (hb : g b = w) :
    ((((rs.trans p).trans rs.symm).map g.continuous).cast ha.symm ha.symm).Homotopic
      ((p.map g.continuous).cast hb.symm hb.symm) := by
  subst hb
  have e : ((((rs.trans p).trans rs.symm).map g.continuous).cast ha.symm ha.symm) =
      ((Path.refl (g b)).trans (p.map g.continuous)).trans (Path.refl (g b)) := by
    apply Path.ext; funext t
    change g (((rs.trans p).trans rs.symm) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · exact hr _
    · rfl
    · exact hr _
  rw [e]
  have h1 : (((Path.refl (g b)).trans (p.map g.continuous)).trans (Path.refl (g b))).Homotopic
      ((Path.refl (g b)).trans (p.map g.continuous)) := ⟨Path.Homotopy.transRefl _⟩
  exact h1.trans ⟨Path.Homotopy.reflTrans _⟩

/-! ### Conclusion -/

theorem cq_ax {s : ℝ} (h : s ≠ 0) (i : ℕ) : cq i (⟨ax s, ax_V h⟩ : V) = ax (100^i * s) := by
  unfold cq; rw [τ_ax, co_coe]

theorem cq_ry (u : ℝ≥0) (i : ℕ) : cq i (ry u) = ax (100^i * rs u) := cq_ax (rs_pos _).ne' i

open OMA.S_mo_515046 in
theorem trivial_limit : TrivialLimit SS := by
  intro g hg
  have hx : ∀ i j, (hij : i ≤ j) → ∀ h, pr i ⟨ry j, h⟩ = w0 := fun i j _ h => Subtype.ext (by
    change (cq i (ry j)).1 = 0
    rw [cq_ry]; rfl)
  have rep : ∀ i, ∃ γ : Path (basePoint SS i) (basePoint SS i),
      (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient _ _) = g i :=
    fun i => Path.Homotopic.Quotient.mk_surjective (g i)
  choose γ hγ using rep
  have hb : ∀ i, pr i (basePoint SS i) = w0 := fun i => hx i i le_rfl _
  let c : ℕ → GW := fun i => Kl i (basePoint SS i) (hb i) (γ i)
  have hc : ∀ i, FS (c (i+1)) = c i := by
    intro i
    have hy : (cq (i+1) (basePoint SS (i+1)).1).2.1 = 0 := by
      change (cq (i+1) (ry ((i+1:ℕ):ℝ≥0))).2.1 = 0
      rw [cq_ry]; rfl
    have hb' := pr_inc _ (hb (i+1)) hy
    have k1 := Kl_step i _ (hb (i+1)) hy (γ (i+1)) hb'
    have k2 : (Path.Homotopic.Quotient.mk (((raySegment SS i).trans ((γ (i+1)).map (inc i).continuous)).trans
        (raySegment SS i).symm) : Path.Homotopic.Quotient _ _) = Path.Homotopic.Quotient.mk (γ i) := by
      rw [hγ i, ← hg i, ← hγ (i+1)]
      refine (CategoryTheory.Category.assoc (obj := FundamentalGroupoid (UU i))
        (Path.Homotopic.Quotient.mk (raySegment SS i))
        (Path.Homotopic.Quotient.mk ((γ (i+1)).map (inc i).continuous))
        (Path.Homotopic.Quotient.mk (raySegment SS i).symm)).trans ?_
      rfl
    have k3 := Kl_hom (hb := hb i) (Path.Homotopic.Quotient.exact k2)
    change FS (Kl (i+1) _ _ _) = Kl i _ _ _
    rw [← k1, ← k3]
    refine (Path.Homotopic.Quotient.eq.2 (conj_const (pr i) (raySegment SS i) _ w0 (fun t => ?_) (hb i) hb')).symm
    apply Subtype.ext
    change (cq i (ry _)).1 = 0
    rw [cq_ry]; rfl
  have hl := phi_limit (fun i => ellE.symm (c i)) (fun i => by
    apply ellE.injective
    rw [MulEquiv.apply_symm_apply, ← hc i]
    change ell (phi _) = _
    rw [← FS_ell]; congr 1; exact ellE.apply_symm_apply _)
  intro i
  have hci : c i = 1 := by
    have := hl i; rwa [EmbeddingLike.map_eq_one_iff] at this
  have := Kl_inj i _ (hb i) (by
    change (cq i (ry i)).2.2 ≠ 0
    rw [cq_ry]
    have := rs_pos i
    simp [ax]; exact this.ne') (γ i) hci
  rw [← hγ i]
  exact Path.Homotopic.Quotient.eq.2 this

/-- iterated inclusion into the first neighbourhood -/
noncomputable def inz : (j : ℕ) → C(UU j, UU 0)
  | 0 => ContinuousMap.id _
  | j+1 => (inz j).comp (inc j)
theorem inz_val (j) (x : UU j) : (inz j x).1 = x.1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih _

theorem Kl_iter (j : ℕ) : ∀ (b : UU j) (hb : pr j b = w0) (_ : (cq j b.1).2.1 = 0) (γ : Path b b),
    ∃ hb', Kl 0 (inz j b) hb' (γ.map (inz j).continuous) = FS^[j] (Kl j b hb γ) := by
  induction j with
  | zero => intro b hb _ γ; exact ⟨hb, rfl⟩
  | succ j ih =>
    intro b hb hy γ
    have hb1 := pr_inc b hb hy
    have hy1 : (cq j (inc j b).1).2.1 = 0 := by
      change (cq j b.1).2.1 = 0
      rw [cq_succ b.2]; exact congrArg Subtype.val hb
    obtain ⟨h, e⟩ := ih (inc j b) hb1 hy1 (γ.map (inc j).continuous)
    refine ⟨h, ?_⟩
    rw [Function.iterate_succ_apply, ← Kl_step j b hb hy γ hb1]
    exact e

theorem FS_iter (j : ℕ) (w : F2) : FS^[j] (ell w) = ell (phi^[j] w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, FS_ell, ih, Function.iterate_succ_apply]

theorem not_euclidean : ¬ Nonempty (V ≃ₜ EuclideanSpace ℝ (Fin 7)) := by
  rintro ⟨h⟩
  obtain ⟨M0, hM0⟩ := ((UU_compl 0).image h.continuous).isBounded.exists_norm_le
  let M := max M0 0
  have hM : ∀ x : V, M < ‖h x‖ → x ∈ UU 0 := fun x hx => by
    by_contra h'
    have := hM0 _ ⟨x, h', rfl⟩
    exact absurd (this.trans (le_max_left _ _)) (not_le.2 hx)
  obtain ⟨j, hj⟩ := UU_cof (h ⁻¹' Metric.closedBall 0 M)
    (h.isCompact_preimage.2 (isCompact_closedBall _ _))
  have hj' : ∀ x ∈ UU j, M < ‖h x‖ := fun x hx => by
    by_contra h'
    exact Set.disjoint_left.1 hj (by simpa using not_lt.1 h') hx
  -- an essential loop far out
  let s1 : PB := ⟨(1/2,0,0), by simp, nR3' (by norm_num [abs_of_pos])⟩
  let y0 : Bx := ⟨0, by simp⟩
  let b : UU j := JU j (w0, y0, s1)
  let a : Path w0 w0 := ((lin 0 1).map (LW lal).continuous).cast (LW0 lal).symm (LW1 lal).symm
  let γ : Path b b := ⟨⟨fun t => JU j (a t, y0, s1), by fun_prop⟩, by simp [b], by simp [b]⟩
  have hb : pr j b = w0 := Subtype.ext (by change (cq j b.1).1 = 0; rw [JU_cq]; rfl)
  have hy : (cq j b.1).2.1 = 0 := by rw [JU_cq]
  obtain ⟨hb', e⟩ := Kl_iter j b hb hy γ
  have e1 : Kl j b hb γ = lA := by
    rw [← cls_a, lq_mk _ 0 1 _ _ (lin 0 1) a (fun _ => rfl)]
    unfold Kl; congr 1; apply Path.ext; funext t; apply Subtype.ext
    change (cq j (JU j (a t, y0, s1)).1).1 = _; rw [JU_cq]
  rw [e1, ← ell_a, FS_iter] at e
  -- the same loop is null-homotopic outside a ball of Euclidean space
  let β : C(UU j, {y : EuclideanSpace ℝ (Fin 7) // M < ‖y‖}) := ⟨fun x => ⟨h x.1, hj' x.1 x.2⟩, by fun_prop⟩
  let κ : C({y : EuclideanSpace ℝ (Fin 7) // M < ‖y‖}, UU 0) :=
    ⟨fun y => ⟨h.symm y.1, hM _ (by rw [h.apply_symm_apply]; exact y.2)⟩, by fun_prop⟩
  have κβ : ∀ x, κ (β x) = inz j x := fun x => Subtype.ext (by
    rw [inz_val]; exact h.symm_apply_apply _)
  obtain ⟨K⟩ := loops_ext (by simp) M (le_max_right _ _) (γ.map β.continuous)
  have hn : (γ.map (inz j).continuous).Homotopic (Path.refl _) := by
    refine mkHom _ _ (fun p => κ (K p)) (by fun_prop) ?_ ?_ ?_ ?_
    · intro t; rw [K.apply_zero]; exact κβ _
    · intro t; rw [K.apply_one]; exact κβ _
    · intro r; rw [K.source]; exact κβ _
    · intro r; rw [K.target]; exact κβ _
  rw [Kl_hom hn] at e
  have e2 : Kl 0 (inz j b) hb' (Path.refl _) = 1 := by
    unfold Kl
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)) |>.trans (b := Path.Homotopic.Quotient.mk (Path.refl w0)) rfl
    exact hb'
  rw [e2] at e
  exact phi_iter_ne j (ell_inj (e.symm.trans (map_one ell).symm))

/-- This is an embedded proper ray, also under the convention requiring injectivity. -/
theorem ry_embedded : Topology.IsClosedEmbedding ry := by
  refine Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨ry.continuous, ?_, ry_proper.isClosedMap⟩
  intro t u h
  have he : (ax (rs t) : OE) = (ax (rs u) : OE) := congrArg Subtype.val h
  have hr : rs t = rs u :=
    congrArg (fun x : E => x.2.2.1) (OnePoint.coe_injective he)
  unfold rs at hr
  have hp : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hmul := Real.exp_injective (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0) |>.mp hr)
  exact Subtype.ext (mul_left_cancel₀ (neg_ne_zero.mpr hp.ne') hmul)

/-- The very same nested sets satisfy the empty-intersection condition in the question. -/
theorem UU_empty : (⋂ i : ℕ, SS.U i) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i, hi⟩ := SS.cofinal {x} isCompact_singleton
  exact Set.disjoint_left.mp hi (Set.mem_singleton x) (Set.mem_iInter.mp hx i)


end CC

theorem OMA.solution : type_of% @OMA.S_mo_515046.main := by
  exact ⟨7, by norm_num, TopCat.of CC.V, inferInstanceAs (T2Space CC.V),
    inferInstanceAs (SecondCountableTopology CC.V), inferInstanceAs (NoncompactSpace CC.V),
    CC.V_charted, CC.V_contr, CC.not_euclidean, CC.SS, CC.trivial_limit⟩
