import OMAStatements.S_mo_296607

open OMA.S_mo_296607
open Set Filter Topology

namespace OMA.P_mo_296607

noncomputable def X₁ : Poly := MvPolynomial.X false
noncomputable def X₂ : Poly := MvPolynomial.X true

noncomputable def potential : Poly :=
  MvPolynomial.C (1 / 3) * X₁ ^ 3 + X₁ * X₂ ^ 2 - X₁

lemma eval_dx (z : Point) : eval (dx potential) z = z.1 ^ 2 + z.2 ^ 2 - 1 := by
  simp [eval, dx, potential, X₁, X₂]

lemma eval_dy (z : Point) : eval (dy potential) z = 2 * z.1 * z.2 := by
  simp [eval, dy, potential, X₁, X₂]
  ring

lemma hessian (z : Point) :
    eval (dx (dx potential)) z = 2 * z.1 ∧
    eval (dy (dx potential)) z = 2 * z.2 ∧
    eval (dx (dy potential)) z = 2 * z.2 ∧
    eval (dy (dy potential)) z = 2 * z.1 := by
  have hd₂ (i : Bool) : MvPolynomial.pderiv i (2 : Poly) = 0 :=
    (MvPolynomial.pderiv i).map_natCast 2
  have hd₃ (i : Bool) : MvPolynomial.pderiv i (3 : Poly) = 0 :=
    (MvPolynomial.pderiv i).map_natCast 3
  simp [eval, dx, dy, potential, X₁, X₂, hd₂, hd₃, mul_comm]

lemma critical_iff (x y : ℝ) :
    Critical potential (x, y) ↔
      (x = -1 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨
      (x = 0 ∧ y = -1) ∨ (x = 0 ∧ y = 1) := by
  simp only [Critical, eval_dx, eval_dy]
  constructor
  · rintro ⟨h, hh⟩
    rcases mul_eq_zero.mp hh with hxy | rfl
    · have hx : x = 0 := by linarith
      subst x
      have hy : (y - 1) * (y + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hy with h₁ | h₂
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
    · have hx : (x - 1) * (x + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx with h₁ | h₂
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
      · exact Or.inl ⟨by linarith, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

lemma potential_morse : IsMorse potential := by
  rintro ⟨x, y⟩ hc
  obtain ⟨hxx, hxy, hyx, hyy⟩ := hessian (x, y)
  rw [hxx, hxy, hyx, hyy]
  rcases (critical_iff x y).mp hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

lemma discrete_critical : IsDiscrete {z | Critical potential z} := by
  apply Set.Finite.isDiscrete
  refine Set.Finite.subset (s := {(-1, 0), (1, 0), (0, -1), (0, 1)}) (by simp) ?_
  rintro ⟨x, y⟩ hc
  rcases (critical_iff x y).mp hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

noncomputable def radius (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

lemma radius_sq {x : ℝ} (h : x ∈ Ioo (-1) 1) : radius x ^ 2 = 1 - x ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_pos (show 0 < 1 - x by linarith [h.2])
    (show 0 < 1 + x by linarith [h.1])]

lemma radius_pos {x : ℝ} (h : x ∈ Ioo (-1) 1) : 0 < radius x := by
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (show 0 < 1 - x by linarith [h.2])
    (show 0 < 1 + x by linarith [h.1])]

noncomputable def oneSection (B : Set ℝ) : Stack := ⟨B, [fun _ => 0]⟩

noncomputable def threeSections (B : Set ℝ) : Stack :=
  ⟨B, [fun x => -radius x, fun _ => 0, radius]⟩

def IsBase (B : Set ℝ) : Prop :=
  B.Nonempty ∧ B.OrdConnected ∧ (IsOpen B ∨ ∃ a : ℝ, B = {a})

lemma base_Iio (a : ℝ) : IsBase (Iio a) :=
  ⟨⟨a - 1, by simp⟩, inferInstance, Or.inl isOpen_Iio⟩

lemma base_Ioi (a : ℝ) : IsBase (Ioi a) :=
  ⟨⟨a + 1, by simp⟩, inferInstance, Or.inl isOpen_Ioi⟩

lemma base_Ioo {a b : ℝ} (hab : a < b) : IsBase (Ioo a b) :=
  ⟨⟨(a + b) / 2, by constructor <;> linarith⟩, inferInstance, Or.inl isOpen_Ioo⟩

lemma base_singleton (a : ℝ) : IsBase {a} :=
  ⟨⟨a, rfl⟩, inferInstance, Or.inr ⟨a, rfl⟩⟩

lemma zero_graph (B : Set ℝ) :
    ContinuousOn (fun _ : ℝ => (0 : ℝ)) B ∧
      ∃ g : Set Point, SemiAlg g ∧ ∀ z : Point, z.1 ∈ B → (z ∈ g ↔ z.2 = 0) := by
  refine ⟨continuousOn_const, _, SemiAlg.zero X₂, ?_⟩
  simp [eval, X₂]

lemma valid_one {B : Set ℝ} (hB : IsBase B) : (oneSection B).IsValid := by
  refine ⟨hB.1, hB.2.1, hB.2.2, by simp [oneSection], ?_⟩
  intro h hh
  simp [oneSection] at hh
  subst h
  exact zero_graph B

lemma valid_three {B : Set ℝ} (hB : IsBase B) (hi : B ⊆ Ioo (-1) 1) :
    (threeSections B).IsValid := by
  have hc : Continuous radius := by unfold radius; fun_prop
  refine ⟨hB.1, hB.2.1, hB.2.2, ?_, ?_⟩
  · simp only [threeSections, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨fun x hx => neg_lt_zero.mpr (radius_pos (hi hx)),
      fun x hx => by linarith [radius_pos (hi hx)]⟩,
      ⟨fun x hx => radius_pos (hi hx), by simp⟩⟩
  · intro h hh
    simp only [threeSections, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · refine ⟨hc.neg.continuousOn, _, (SemiAlg.zero (dx potential)).inter
        ((SemiAlg.pos X₂).compl), ?_⟩
      intro z hz
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, eval_dx]
      have hr := radius_sq (hi hz)
      have hp := radius_pos (hi hz)
      have he : eval X₂ z = z.2 := by simp [eval, X₂]
      rw [he]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hh : (z.2 - radius z.1) * (z.2 + radius z.1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hh with hh | hh <;> linarith
      · intro hh
        rw [hh]
        constructor <;> nlinarith
    · exact zero_graph B
    · refine ⟨hc.continuousOn, _, (SemiAlg.zero (dx potential)).inter
        ((SemiAlg.pos (-X₂)).compl), ?_⟩
      intro z hz
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, eval_dx]
      have hr := radius_sq (hi hz)
      have hp := radius_pos (hi hz)
      have he : eval (-X₂) z = -z.2 := by simp [eval, X₂]
      rw [he]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hh : (z.2 - radius z.1) * (z.2 + radius z.1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hh with hh | hh <;> linarith
      · intro hh
        rw [hh]
        constructor <;> nlinarith

noncomputable def decomposition : List Stack :=
  [oneSection (Iio (-1)), oneSection {-1}, threeSections (Ioo (-1) 0),
    threeSections {0}, threeSections (Ioo 0 1), oneSection {1}, oneSection (Ioi 1)]

lemma base_cover (x : ℝ) : ∃ S ∈ decomposition, x ∈ S.base := by
  rcases lt_trichotomy x (-1) with h | rfl | h
  · exact ⟨oneSection (Iio (-1)), by simp [decomposition], h⟩
  · exact ⟨oneSection {-1}, by simp [decomposition], rfl⟩
  rcases lt_trichotomy x 0 with h₀ | rfl | h₀
  · exact ⟨threeSections (Ioo (-1) 0), by simp [decomposition], ⟨h, h₀⟩⟩
  · exact ⟨threeSections {0}, by simp [decomposition], rfl⟩
  rcases lt_trichotomy x 1 with h₁ | rfl | h₁
  · exact ⟨threeSections (Ioo 0 1), by simp [decomposition], ⟨h₀, h₁⟩⟩
  · exact ⟨oneSection {1}, by simp [decomposition], rfl⟩
  · exact ⟨oneSection (Ioi 1), by simp [decomposition], h₁⟩

lemma unique_base {x : ℝ} {S T : Stack}
    (hs : S ∈ decomposition) (hx : x ∈ S.base)
    (ht : T ∈ decomposition) (hy : x ∈ T.base) : S = T := by
  simp only [decomposition, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (
    simp only [oneSection, threeSections, mem_Iio, mem_Ioi, mem_Ioo, mem_singleton_iff] at hx hy
    first | obtain ⟨_, _⟩ := hx | skip
    first | obtain ⟨_, _⟩ := hy | skip
    exfalso
    linarith)

lemma decomposition_cad : IsCAD decomposition := by
  constructor
  · intro x
    obtain ⟨S, hS, hx⟩ := base_cover x
    exact ⟨S, ⟨hS, hx⟩, fun T hT => unique_base hT.1 hT.2 hS hx⟩
  · intro S hS
    simp only [decomposition, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact valid_one (base_Iio _)
    · exact valid_one (base_singleton _)
    · exact valid_three (base_Ioo (by norm_num)) fun _ h => ⟨h.1, by linarith [h.2]⟩
    · apply valid_three (base_singleton _)
      rintro _ rfl
      norm_num
    · exact valid_three (base_Ioo (by norm_num)) fun _ h => ⟨by linarith [h.1], h.2⟩
    · exact valid_one (base_singleton _)
    · exact valid_one (base_Ioi _)

lemma sameSign_mul {a b c d : ℝ}
    (h₁ : SameSign a b) (h₂ : SameSign c d) : SameSign (a * c) (b * d) := by
  simp only [SameSign, mul_neg_iff, mul_pos_iff, h₁.1, h₁.2, h₂.1, h₂.2, and_self]

lemma sameSign_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : SameSign a b :=
  ⟨iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge hb.le), iff_of_true ha hb⟩

lemma sameSign_axis {x y : ℝ} {S : Stack}
    (hS : S ∈ decomposition) (hx : x ∈ S.base) (hy : y ∈ S.base) :
    SameSign x y := by
  simp only [decomposition, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [oneSection, threeSections, mem_Iio, mem_Ioi, mem_Ioo, mem_singleton_iff] at hx hy
    first | obtain ⟨_, _⟩ := hx | skip
    first | obtain ⟨_, _⟩ := hy | skip
    exact ⟨⟨by intro; linarith, by intro; linarith⟩, ⟨by intro; linarith, by intro; linarith⟩⟩

lemma mem_zero {S : Stack} (hS : S ∈ decomposition) : (fun _ => 0) ∈ S.sections := by
  simp only [decomposition, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [oneSection, threeSections]

lemma dy_invariant : SignInvariant decomposition (dy potential) := by
  rintro z w ⟨S, hS, hz, hw, h⟩
  have h₂ : SameSign z.2 w.2 := by simpa using h (fun _ => 0) (mem_zero hS)
  rw [eval_dy, eval_dy]
  exact sameSign_mul (sameSign_mul ⟨Iff.rfl, Iff.rfl⟩ (sameSign_axis hS hz hw)) h₂

lemma circle_sign_inside {z w : Point}
    (hz : z.1 ∈ Ioo (-1) 1) (hw : w.1 ∈ Ioo (-1) 1)
    (hlo : SameSign (z.2 - -radius z.1) (w.2 - -radius w.1))
    (hhi : SameSign (z.2 - radius z.1) (w.2 - radius w.1)) :
    SameSign (eval (dx potential) z) (eval (dx potential) w) := by
  have factor {p : Point} (hp : p.1 ∈ Ioo (-1) 1) :
      eval (dx potential) p = (p.2 - -radius p.1) * (p.2 - radius p.1) := by
    rw [eval_dx]
    nlinarith [radius_sq hp]
  rw [factor hz, factor hw]
  exact sameSign_mul hlo hhi

lemma dx_invariant : SignInvariant decomposition (dx potential) := by
  rintro z w ⟨S, hS, hz, hw, h⟩
  have h₀ : SameSign z.2 w.2 := by simpa using h (fun _ => 0) (mem_zero hS)
  have inside {B : Set ℝ} (hz : z.1 ∈ B) (hw : w.1 ∈ B) (hb : B ⊆ Ioo (-1) 1)
      (h : ∀ g ∈ (threeSections B).sections, SameSign (z.2 - g z.1) (w.2 - g w.1)) :
      SameSign (eval (dx potential) z) (eval (dx potential) w) :=
    circle_sign_inside (hb hz) (hb hw) (h (fun x => -radius x) (by simp [threeSections]))
      (h radius (by simp [threeSections]))
  simp only [decomposition, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_dx, eval_dx]
    apply sameSign_pos
    · change z.1 < -1 at hz
      nlinarith [sq_nonneg z.2, sq_nonneg (z.1 + 1)]
    · change w.1 < -1 at hw
      nlinarith [sq_nonneg w.2, sq_nonneg (w.1 + 1)]
  · change z.1 = -1 at hz
    change w.1 = -1 at hw
    simpa [eval_dx, hz, hw, pow_two] using sameSign_mul h₀ h₀
  · exact inside hz hw (fun _ hx => ⟨hx.1, by linarith [hx.2]⟩) h
  · exact inside hz hw (by intro x hx; change x = 0 at hx; subst x; norm_num) h
  · exact inside hz hw (fun _ hx => ⟨by linarith [hx.1], hx.2⟩) h
  · change z.1 = 1 at hz
    change w.1 = 1 at hw
    simpa [eval_dx, hz, hw, pow_two] using sameSign_mul h₀ h₀
  · rw [eval_dx, eval_dx]
    apply sameSign_pos
    · change 1 < z.1 at hz
      nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 1)]
    · change 1 < w.1 at hw
      nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]

lemma tanh_ode (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have he :
      (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 =
        1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  rw [he] at h
  have hf : Real.sinh / Real.cosh = Real.tanh :=
    funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
  rwa [hf] at h

lemma tanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have hn : Tendsto (fun t : ℝ => 1 - Real.exp (-t) ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
    tendsto_const_nhds.sub h
  have hd : Tendsto (fun t : ℝ => 1 + Real.exp (-t) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
    tendsto_const_nhds.add h
  have hl : Tendsto (fun t : ℝ => (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2))
      atTop (𝓝 (1 : ℝ)) := by
    have hlim := hn.div hd (by norm_num)
    change Tendsto (fun t : ℝ => (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2))
      atTop (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) at hlim
    simpa using hlim
  refine hl.congr fun t => ?_
  rw [Real.tanh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne', show Real.exp t + (Real.exp t)⁻¹ ≠ 0 by positivity,
    show (Real.exp t) ^ 2 + 1 ≠ 0 by positivity]

lemma tanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
  have h := (tanh_top.comp hneg).neg
  convert h using 1
  funext t
  simp [Real.tanh_neg]

lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)

noncomputable def coordinates (u v : ℝ) : Point := ((u + v) / 2, (u - v) / 2)

lemma flow_of_scalars {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (1 - u t ^ 2) t) (hv : ∀ t, HasDerivAt v (1 - v t ^ 2) t)
    {a b c d : ℝ}
    (ha : Tendsto u atBot (𝓝 a)) (hb : Tendsto v atBot (𝓝 b))
    (hc : Tendsto u atTop (𝓝 c)) (hd : Tendsto v atTop (𝓝 d)) :
    Connects potential (coordinates (u 0) (v 0)) (coordinates a b) (coordinates c d) := by
  refine ⟨fun t => coordinates (u t) (v t), rfl, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rw [eval_dx]
      have he : -((coordinates (u t) (v t)).1 ^ 2 + (coordinates (u t) (v t)).2 ^ 2 - 1) =
          ((1 - u t ^ 2) + (1 - v t ^ 2)) / 2 := by simp [coordinates]; ring
      rw [he]
      exact ((hu t).add (hv t)).div_const 2
    · rw [eval_dy]
      have he : -(2 * (coordinates (u t) (v t)).1 * (coordinates (u t) (v t)).2) =
          ((1 - u t ^ 2) - (1 - v t ^ 2)) / 2 := by simp [coordinates]; ring
      rw [he]
      exact ((hu t).sub (hv t)).div_const 2
  · exact ((ha.add hb).div_const 2).prodMk_nhds ((ha.sub hb).div_const 2)
  · exact ((hc.add hd).div_const 2).prodMk_nhds ((hc.sub hd).div_const 2)

lemma trajectory₁ :
    Connects potential (coordinates 1 0) (coordinates 1 (-1)) (coordinates 1 1) := by
  have hconst (t : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (1 - 1 ^ 2) t := by
    simpa using (hasDerivAt_const t (1 : ℝ))
  simpa only [Real.tanh_zero] using flow_of_scalars hconst tanh_ode
    tendsto_const_nhds tanh_bot tendsto_const_nhds tanh_top

lemma trajectory₂ :
    Connects potential (coordinates (Real.tanh 1) 0) (coordinates (-1) (-1)) (coordinates 1 1) := by
  have hshift (t : ℝ) : HasDerivAt (fun s => Real.tanh (s + 1))
      (1 - Real.tanh (t + 1) ^ 2) t := by
    simpa [Function.comp_def] using
      (tanh_ode (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  have hb : Tendsto (fun t : ℝ => t + 1) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have ht : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [zero_add, Real.tanh_zero] using flow_of_scalars hshift tanh_ode
    (tanh_bot.comp hb) tanh_bot (tanh_top.comp ht) tanh_top

lemma diagonal_cell {u v : ℝ} (hu : 0 < u) (hum : u ≤ 1) (hv : 0 < v) (hvm : v ≤ 1) :
    SameCell decomposition (coordinates u 0) (coordinates v 0) := by
  have mem {s : ℝ} (hs : 0 < s) (hm : s ≤ 1) : (coordinates s 0).1 ∈ Ioo 0 1 := by
    change 0 < (s + 0) / 2 ∧ (s + 0) / 2 < 1
    constructor <;> linarith
  refine ⟨threeSections (Ioo 0 1), by simp [decomposition], mem hu hum, mem hv hvm, ?_⟩
  have lower {s : ℝ} (hs : 0 < s) (hm : s ≤ 1) :
      0 < (coordinates s 0).2 - -radius (coordinates s 0).1 := by
    have hr := radius_pos (show (coordinates s 0).1 ∈ Ioo (-1) 1 from
      ⟨by linarith [(mem hs hm).1], (mem hs hm).2⟩)
    change 0 < (s - 0) / 2 - -radius (coordinates s 0).1
    linarith
  have upper {s : ℝ} (hs : 0 < s) (hm : s ≤ 1) :
      (coordinates s 0).2 - radius (coordinates s 0).1 < 0 := by
    have hmem : (coordinates s 0).1 ∈ Ioo (-1) 1 :=
      ⟨by linarith [(mem hs hm).1], (mem hs hm).2⟩
    have hr := radius_sq hmem
    have hp := radius_pos hmem
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1 + s by linarith)]
    change radius (coordinates s 0).1 ^ 2 = 1 - ((s + 0) / 2) ^ 2 at hr
    change (s - 0) / 2 - radius (coordinates s 0).1 < 0
    by_contra! hh
    nlinarith [mul_nonneg hh (show 0 ≤ (s - 0) / 2 + radius (coordinates s 0).1 by linarith)]
  intro g hg
  simp only [threeSections, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact sameSign_pos (lower hu hum) (lower hv hvm)
  · apply sameSign_pos
    · change 0 < (u - 0) / 2 - 0
      linarith
    · change 0 < (v - 0) / 2 - 0
      linarith
  · have h₁ := upper hu hum
    have h₂ := upper hv hvm
    exact ⟨iff_of_true h₁ h₂, iff_of_false (not_lt_of_ge h₁.le) (not_lt_of_ge h₂.le)⟩

/-- The two scalar solutions have a constant difference after multiplication by
the integrating factor. -/
lemma scalar_unique {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (1 - u t ^ 2) t)
    (hv : ∀ t, HasDerivAt v (1 - v t ^ 2) t)
    (h₀ : u 0 = v 0) : u = v := by
  let I (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, u x + v x
  have hc : Continuous (fun s => u s + v s) :=
    (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).add
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
  have hi (t : ℝ) : HasDerivAt I (u t + v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (I s) * (u s - v s)) 0 t := by
    have h := (hi t).exp.mul ((hu t).sub (hv t))
    change HasDerivAt (fun s => Real.exp (I s) * (u s - v s))
      (Real.exp (I t) * (u t + v t) * (u t - v t) +
        Real.exp (I t) * ((1 - u t ^ 2) - (1 - v t ^ 2))) t at h
    have he : Real.exp (I t) * (u t + v t) * (u t - v t) +
        Real.exp (I t) * ((1 - u t ^ 2) - (1 - v t ^ 2)) = 0 := by ring
    rwa [he] at h
  funext t
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h₀, sub_self, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne')

lemma sum_ode {c : ℝ → Point}
    (h : ∀ t, HasDerivAt (fun s => (c s).1) (-eval (dx potential) (c t)) t ∧
      HasDerivAt (fun s => (c s).2) (-eval (dy potential) (c t)) t) (t : ℝ) :
    HasDerivAt (fun s => (c s).1 + (c s).2) (1 - ((c t).1 + (c t).2) ^ 2) t := by
  have hd := (h t).1.add (h t).2
  rw [eval_dx, eval_dy] at hd
  have he : -((c t).1 ^ 2 + (c t).2 ^ 2 - 1) + -(2 * (c t).1 * (c t).2) =
      1 - ((c t).1 + (c t).2) ^ 2 := by ring
  rwa [he] at hd

lemma unique_past_sum {z a b a' b' : Point}
    (h₁ : Connects potential z a b) (h₂ : Connects potential z a' b') :
    a.1 + a.2 = a'.1 + a'.2 := by
  obtain ⟨c, hc₀, hc, ha, _⟩ := h₁
  obtain ⟨d, hd₀, hd, ha', _⟩ := h₂
  have he := scalar_unique (sum_ode hc) (sum_ode hd) (by rw [hc₀, hd₀])
  have hca := ha.fst_nhds.add ha.snd_nhds
  have hda := ha'.fst_nhds.add ha'.snd_nhds
  change Tendsto (fun t => (c t).1 + (c t).2) atBot (𝓝 (a.1 + a.2)) at hca
  rw [he] at hca
  exact tendsto_nhds_unique hca hda

end OMA.P_mo_296607

open OMA.P_mo_296607 in
theorem OMA.solution : type_of% @OMA.S_mo_296607.main := by
  refine ⟨potential, decomposition, potential_morse, discrete_critical, decomposition_cad,
    dx_invariant, dy_invariant, coordinates 1 0, coordinates (Real.tanh 1) 0,
    coordinates 1 (-1), coordinates 1 1, coordinates (-1) (-1), coordinates 1 1,
    diagonal_cell (by norm_num) (by norm_num) tanh_one_pos (Real.tanh_lt_one 1).le,
    ?_, ?_, ?_, ?_, trajectory₁, trajectory₂, ?_⟩
  · norm_num [Critical, eval_dx, eval_dy, coordinates]
  · norm_num [Critical, eval_dx, eval_dy, coordinates]
  · norm_num [Critical, eval_dx, eval_dy, coordinates]
  · norm_num [Critical, eval_dx, eval_dy, coordinates]
  · rintro ⟨c, d, hz, hw⟩
    have ha := unique_past_sum trajectory₁ hz
    have hb := unique_past_sum trajectory₂ hw
    norm_num [coordinates] at ha hb
    linarith
