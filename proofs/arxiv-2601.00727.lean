import OMAStatements.S_arxiv_2601_00727
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace DragonProof2601

/-! ### Section 1: Elementary Taylor bounds on `Real.tan` for `98.195° ≤ α ≤ 108°` -/

private lemma nonneg_of_deriv_nonneg_on_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun x hx => by
        rw [(hf x).deriv]
        exact hd x (le_of_lt (by simpa [interior_Ici] using hx)))
  intro x hx
  exact h0.trans (hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx)

private lemma sin_le_self_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t _ => by linarith [Real.cos_le_one t]) x hx
  linarith

private lemma cos_ge_deg2 (x : ℝ) (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (fun t => by
      have h1 := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      have heq : -Real.sin t - (0 - (2 : ℕ) * t ^ (2 - 1) / 2) = t - Real.sin t := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [sin_le_self_nonneg t ht]) x hx
  linarith

private lemma sin_ge_deg3 (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t => by
      have h1 := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      have heq : Real.cos t - (1 - (3 : ℕ) * t ^ (3 - 1) / 6) = Real.cos t - (1 - t ^ 2 / 2) := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [cos_ge_deg2 t ht]) x hx
  linarith

private lemma cos_le_deg4 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t => by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have heq : 0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6) := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [sin_ge_deg3 t ht]) x hx
  linarith

private lemma sin_le_deg5 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t => by
      have h1 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      have heq : 1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 - Real.cos t =
          1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [cos_le_deg4 t ht]) x hx
  linarith

private lemma cos_ge_deg6 (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t => by
      have h1 := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      have heq : -Real.sin t -
          (0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 -
            (6 : ℕ) * t ^ (6 - 1) / 720) =
          t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [sin_le_deg5 t ht]) x hx
  linarith

private lemma sin_ge_deg7 (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      have h1 := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      have heq : Real.cos t -
          (1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 -
            (7 : ℕ) * t ^ (7 - 1) / 5040) =
          Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [cos_ge_deg6 t ht]) x hx
  linarith

private lemma cos_le_deg8 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      have h1 := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      have heq : 0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 -
          (6 : ℕ) * t ^ (6 - 1) / 720 + (8 : ℕ) * t ^ (8 - 1) / 40320 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [sin_ge_deg7 t ht]) x hx
  linarith

private lemma sin_le_deg9 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg_on_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (fun t => by
      have h1 := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      have heq : 1 - (3 : ℕ) * t ^ (3 - 1) / 6 + (5 : ℕ) * t ^ (5 - 1) / 120 -
          (7 : ℕ) * t ^ (7 - 1) / 5040 + (9 : ℕ) * t ^ (9 - 1) / 362880 - Real.cos t =
          1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t := by
        norm_num; ring
      exact heq ▸ h1)
    (by simp) (fun t ht => by linarith [cos_le_deg8 t ht]) x hx
  linarith

private noncomputable abbrev hOf (α : ℝ) : ℝ := Real.tan ((Real.pi - α) / 2) / 2

private lemma h_bounds {α : ℝ}
    (hlo : (98195 : ℝ) / 1000 * Real.pi / 180 ≤ α) (hhi : α ≤ 108 * Real.pi / 180) :
    (380842 : ℝ) / 1048576 ≤ hOf α ∧ hOf α ≤ (454202 : ℝ) / 1048576 := by
  set θ := (Real.pi - α) / 2
  set θ₁ : ℝ := 6283184 / 10000000
  set θ₂ : ℝ := 713884 / 1000000
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hθ₁_le : θ₁ ≤ θ := by dsimp [θ, θ₁]; linarith
  have hθ_le : θ ≤ θ₂ := by dsimp [θ, θ₂]; linarith
  have hθ₁_mem : θ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> dsimp [θ₁] <;> linarith
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> dsimp [θ] <;> linarith
  have hθ₂_mem : θ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> dsimp [θ₂] <;> linarith
  have htan_lo : Real.tan θ₁ ≤ Real.tan θ :=
    Real.strictMonoOn_tan.monotoneOn hθ₁_mem hθ_mem hθ₁_le
  have htan_hi : Real.tan θ ≤ Real.tan θ₂ :=
    Real.strictMonoOn_tan.monotoneOn hθ_mem hθ₂_mem hθ_le
  constructor
  · have hsin := sin_ge_deg7 θ₁ (by norm_num [θ₁])
    have hcos_hi := cos_le_deg8 θ₁ (by norm_num [θ₁])
    have hcos_lo := cos_ge_deg6 θ₁ (by norm_num [θ₁])
    have hcos_pos : 0 < Real.cos θ₁ :=
      lt_of_lt_of_le (by norm_num [θ₁] : (0 : ℝ) < 1 - θ₁ ^ 2 / 2 + θ₁ ^ 4 / 24 - θ₁ ^ 6 / 720) hcos_lo
    have hnum : (2 * (380842 : ℝ) / 1048576) * Real.cos θ₁ ≤ Real.sin θ₁ := by
      have h1 : (2 * (380842 : ℝ) / 1048576) *
          (1 - θ₁ ^ 2 / 2 + θ₁ ^ 4 / 24 - θ₁ ^ 6 / 720 + θ₁ ^ 8 / 40320) ≤
          θ₁ - θ₁ ^ 3 / 6 + θ₁ ^ 5 / 120 - θ₁ ^ 7 / 5040 := by norm_num [θ₁]
      nlinarith
    have htan1 : 2 * (380842 : ℝ) / 1048576 ≤ Real.tan θ₁ := by
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos]
      exact hnum
    show (380842 : ℝ) / 1048576 ≤ Real.tan θ / 2
    calc (380842 : ℝ) / 1048576
        = (2 * (380842 : ℝ) / 1048576) / 2 := by norm_num
      _ ≤ Real.tan θ₁ / 2 := div_le_div_of_nonneg_right htan1 (by norm_num)
      _ ≤ Real.tan θ / 2 := div_le_div_of_nonneg_right htan_lo (by norm_num)
  · have hsin := sin_le_deg9 θ₂ (by norm_num [θ₂])
    have hcos_lo := cos_ge_deg6 θ₂ (by norm_num [θ₂])
    have hcos_pos : 0 < Real.cos θ₂ :=
      lt_of_lt_of_le (by norm_num [θ₂] : (0 : ℝ) < 1 - θ₂ ^ 2 / 2 + θ₂ ^ 4 / 24 - θ₂ ^ 6 / 720) hcos_lo
    have hnum : Real.sin θ₂ ≤ (2 * (454202 : ℝ) / 1048576) * Real.cos θ₂ := by
      have h1 : θ₂ - θ₂ ^ 3 / 6 + θ₂ ^ 5 / 120 - θ₂ ^ 7 / 5040 + θ₂ ^ 9 / 362880 ≤
          (2 * (454202 : ℝ) / 1048576) *
          (1 - θ₂ ^ 2 / 2 + θ₂ ^ 4 / 24 - θ₂ ^ 6 / 720) := by norm_num [θ₂]
      nlinarith
    have htan2 : Real.tan θ₂ ≤ 2 * (454202 : ℝ) / 1048576 := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
      exact hnum
    show Real.tan θ / 2 ≤ (454202 : ℝ) / 1048576
    calc Real.tan θ / 2
        ≤ Real.tan θ₂ / 2 := div_le_div_of_nonneg_right htan_hi (by norm_num)
      _ ≤ (2 * (454202 : ℝ) / 1048576) / 2 := div_le_div_of_nonneg_right htan2 (by norm_num)
      _ = (454202 : ℝ) / 1048576 := by norm_num

/-! ### Section 2: IFS maps, edge list recursion, and `AvoidsEdges` -/

noncomputable def pOf (h : ℝ) : ℂ := ⟨1 / 2, -h⟩

noncomputable def pi0 (h : ℝ) (z : ℂ) : ℂ := pOf h * z

noncomputable def pi1 (h : ℝ) (z : ℂ) : ℂ := 1 + (pOf h - 1) * z

noncomputable def U (h : ℝ) : ℕ → Set ℂ
  | 0 => segment ℝ (0 : ℂ) 1
  | n + 1 => (pi0 h '' U h n) ∪ (pi1 h '' U h n)

private lemma pOf_ne_zero (h : ℝ) : pOf h ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [pOf] at this

private lemma pOf_sub_one_ne_zero (h : ℝ) : pOf h - 1 ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [pOf] at this
  linarith

private lemma pOf_eq_std (h : ℝ) :
    pOf h = (1 : ℂ) / 2 + ((-h : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [pOf]

private lemma one_sub_pOf_eq_std (h : ℝ) :
    1 - pOf h = (1 : ℂ) / 2 + (h : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [pOf]; ring
  · simp [pOf]

private lemma apex_even (α : ℝ) {k : ℕ} (hk : Even k) (a b : ℂ) :
    OMA.S_arxiv_2601_00727.apex α k a b = a + (b - a) * pOf (hOf α) := by
  unfold OMA.S_arxiv_2601_00727.apex
  simp only [hk, ↓reduceIte, pOf_eq_std, hOf]

private lemma apex_odd (α : ℝ) {k : ℕ} (hk : ¬ Even k) (a b : ℂ) :
    OMA.S_arxiv_2601_00727.apex α k a b = a + (b - a) * (1 - pOf (hOf α)) := by
  unfold OMA.S_arxiv_2601_00727.apex
  simp only [hk, ↓reduceIte, one_sub_pOf_eq_std, hOf]

private lemma apex_swap (α : ℝ) (b : Bool) (x y : ℂ) :
    OMA.S_arxiv_2601_00727.apex α (if b then 1 else 0) y x =
      OMA.S_arxiv_2601_00727.apex α (if !b then 1 else 0) x y := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [apex_even α (by decide), apex_odd α (by decide)]; ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [apex_odd α (by decide), apex_even α (by decide)]; ring

private lemma apex_pi0 (α : ℝ) (k : ℕ) (a b : ℂ) :
    OMA.S_arxiv_2601_00727.apex α k (pi0 (hOf α) a) (pi0 (hOf α) b) =
      pi0 (hOf α) (OMA.S_arxiv_2601_00727.apex α k a b) := by
  dsimp only [pi0]
  by_cases hk : Even k
  · rw [apex_even α hk, apex_even α hk]; ring
  · rw [apex_odd α hk, apex_odd α hk]; ring

private lemma apex_pi1 (α : ℝ) (k : ℕ) (a b : ℂ) :
    OMA.S_arxiv_2601_00727.apex α k (pi1 (hOf α) a) (pi1 (hOf α) b) =
      pi1 (hOf α) (OMA.S_arxiv_2601_00727.apex α k a b) := by
  dsimp only [pi1]
  by_cases hk : Even k
  · rw [apex_even α hk, apex_even α hk]; ring
  · rw [apex_odd α hk, apex_odd α hk]; ring

private def mapEdge (f : ℂ → ℂ) (e : ℂ × ℂ) : ℂ × ℂ := (f e.1, f e.2)
private def revEdge (e : ℂ × ℂ) : ℂ × ℂ := (e.2, e.1)
private def revEdges (E : List (ℂ × ℂ)) : List (ℂ × ℂ) := (E.map revEdge).reverse
private def adjEdges (P : List ℂ) : List (ℂ × ℂ) := P.zip (P.drop 1)

private noncomputable def subdivEdges (α : ℝ) : Bool → List (ℂ × ℂ) → List (ℂ × ℂ)
  | _, [] => []
  | b, (x, y) :: rest =>
      let m := OMA.S_arxiv_2601_00727.apex α (if b then 1 else 0) x y
      (x, m) :: (m, y) :: subdivEdges α (!b) rest

private noncomputable def edgeList (α : ℝ) : ℕ → List (ℂ × ℂ)
  | 0 => [(0, 1)]
  | n + 1 => subdivEdges α false (edgeList α n)

private noncomputable def subdivVerts (α : ℝ) (m : ℕ) : List (ℂ × ℂ) → List ℂ
  | [] => []
  | (a, b) :: rest => a :: OMA.S_arxiv_2601_00727.apex α m a b :: subdivVerts α (m + 1) rest

private lemma mod2_succ_beq (m : ℕ) : ((m + 1) % 2 == 1) = !(m % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.add_mod, h]

private lemma xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma flatMap_zipIdx_eq_subdivVerts (α : ℝ) (E : List (ℂ × ℂ)) (m : ℕ) :
    (E.zipIdx m).flatMap (fun (edge, k) => [edge.1, OMA.S_arxiv_2601_00727.apex α k edge.1 edge.2]) =
      subdivVerts α m E := by
  induction E generalizing m with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨a, b⟩
      simp [List.zipIdx_cons, subdivVerts, ih]

private lemma apex_mod2 (α : ℝ) (m : ℕ) (a b : ℂ) :
    OMA.S_arxiv_2601_00727.apex α m a b =
      OMA.S_arxiv_2601_00727.apex α (if (m % 2 == 1) then 1 else 0) a b := by
  by_cases hm : m % 2 = 1
  · have hodd : ¬ Even m := by rw [Nat.even_iff]; omega
    simp only [hm, beq_self_eq_true, ↓reduceIte]
    rw [apex_odd α hodd, apex_odd α (by decide)]
  · have hev : Even m := by rw [Nat.even_iff]; omega
    have hneq : (m % 2 == 1) = false := by simp [hm]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    rw [apex_even α hev, apex_even α (by decide)]

private lemma adjEdges_subdivVerts (α : ℝ) (c : ℂ) :
    ∀ (P : List ℂ) (m : ℕ), P.getLast? = some c →
      adjEdges (subdivVerts α m (adjEdges P) ++ [c]) =
        subdivEdges α (m % 2 == 1) (adjEdges P)
  | [], _, h => by simp at h
  | [a], m, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      rfl
  | a :: b :: rest, m, h => by
      have hlast : (b :: rest).getLast? = some c := by simpa using h
      have ih := adjEdges_subdivVerts α c (b :: rest) (m + 1) hlast
      have hhead : ∃ tl, subdivVerts α (m + 1) (adjEdges (b :: rest)) ++ [c] = b :: tl := by
        cases rest with
        | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact ⟨[], rfl⟩
        | cons d rest' =>
            exact ⟨OMA.S_arxiv_2601_00727.apex α (m + 1) b d ::
              subdivVerts α (m + 2) (adjEdges (d :: rest')) ++ [c], rfl⟩
      rcases hhead with ⟨tl, htl⟩
      have h1 : adjEdges (a :: b :: rest) = (a, b) :: adjEdges (b :: rest) := rfl
      rw [h1]
      simp only [subdivVerts, List.cons_append]
      rw [htl]
      have h2 : adjEdges (a :: OMA.S_arxiv_2601_00727.apex α m a b :: b :: tl) =
          (a, OMA.S_arxiv_2601_00727.apex α m a b) ::
          (OMA.S_arxiv_2601_00727.apex α m a b, b) :: adjEdges (b :: tl) := rfl
      rw [h2, ← htl, ih]
      simp only [subdivEdges]
      rw [mod2_succ_beq m, apex_mod2 α m a b]

private lemma vertices_getLast? (α : ℝ) :
    ∀ n, (OMA.S_arxiv_2601_00727.vertices α n).getLast? = some 1
  | 0 => rfl
  | n + 1 => by simp [OMA.S_arxiv_2601_00727.vertices]

private lemma adjEdges_vertices (α : ℝ) :
    ∀ n, adjEdges (OMA.S_arxiv_2601_00727.vertices α n) = edgeList α n
  | 0 => rfl
  | n + 1 => by
      have hdef : OMA.S_arxiv_2601_00727.vertices α (n + 1) =
          subdivVerts α 0 (adjEdges (OMA.S_arxiv_2601_00727.vertices α n)) ++ [1] := by
        change (((adjEdges (OMA.S_arxiv_2601_00727.vertices α n)).zipIdx 0).flatMap
          (fun (edge, k) => [edge.1, OMA.S_arxiv_2601_00727.apex α k edge.1 edge.2])) ++ [1] = _
        rw [flatMap_zipIdx_eq_subdivVerts]
      rw [hdef, adjEdges_subdivVerts α 1 _ 0 (vertices_getLast? α n), adjEdges_vertices α n]
      rfl

private lemma subdivEdges_append (α : ℝ) (b : Bool) (L1 L2 : List (ℂ × ℂ)) :
    subdivEdges α b (L1 ++ L2) =
      subdivEdges α b L1 ++ subdivEdges α (xor b (L1.length % 2 == 1)) L2 := by
  induction L1 generalizing b with
  | nil => simp [subdivEdges]
  | cons e rest ih =>
      rcases e with ⟨x, y⟩
      simp only [List.cons_append, subdivEdges, List.length_cons]
      rw [ih (!b), xor_not_left, mod2_succ_beq, xor_not_right]

private lemma subdivEdges_map_pi0 (α : ℝ) (b : Bool) (L : List (ℂ × ℂ)) :
    subdivEdges α b (L.map (mapEdge (pi0 (hOf α)))) =
      (subdivEdges α b L).map (mapEdge (pi0 (hOf α))) := by
  induction L generalizing b with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨x, y⟩
      simp only [List.map_cons, mapEdge, subdivEdges, apex_pi0, ih (!b)]

private lemma subdivEdges_map_pi1 (α : ℝ) (b : Bool) (L : List (ℂ × ℂ)) :
    subdivEdges α b (L.map (mapEdge (pi1 (hOf α)))) =
      (subdivEdges α b L).map (mapEdge (pi1 (hOf α))) := by
  induction L generalizing b with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨x, y⟩
      simp only [List.map_cons, mapEdge, subdivEdges, apex_pi1, ih (!b)]

private lemma revEdges_append (L1 L2 : List (ℂ × ℂ)) :
    revEdges (L1 ++ L2) = revEdges L2 ++ revEdges L1 := by
  simp [revEdges, List.map_append, List.reverse_append]

private lemma revEdges_length (L : List (ℂ × ℂ)) : (revEdges L).length = L.length := by
  simp [revEdges]

private lemma revEdges_getElem (L : List (ℂ × ℂ)) (k : ℕ) (hk : k < (revEdges L).length) :
    (revEdges L)[k]'hk = revEdge (L[L.length - 1 - k]'(by rw [revEdges_length] at hk; omega)) := by
  have hk' : k < (L.map revEdge).reverse.length := hk
  show (L.map revEdge).reverse[k]'hk' = _
  rw [List.getElem_reverse]
  simp only [List.length_map, List.getElem_map]

private lemma subdivEdges_revEdges (α : ℝ) (b : Bool) (L : List (ℂ × ℂ)) :
    subdivEdges α b (revEdges L) =
      revEdges (subdivEdges α (xor b (L.length % 2 == 1)) L) := by
  induction L generalizing b with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨x, y⟩
      have hrev : revEdges ((x, y) :: rest) = revEdges rest ++ [(y, x)] := by
        simp [revEdges, revEdge]
      rw [hrev, subdivEdges_append, ih b, revEdges_length]
      have hsingle : subdivEdges α (xor b (rest.length % 2 == 1)) [(y, x)] =
          revEdges (subdivEdges α (xor b ((rest.length + 1) % 2 == 1)) [(x, y)]) := by
        simp only [subdivEdges, revEdges, revEdge, List.map_cons, List.map_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        rw [apex_swap, mod2_succ_beq, xor_not_right]
      rw [hsingle, ← revEdges_append]
      congr 1
      simp only [List.length_cons, subdivEdges, List.cons_append, List.nil_append]
      have hflip : (!(xor b ((rest.length + 1) % 2 == 1))) = xor b (rest.length % 2 == 1) := by
        rw [mod2_succ_beq, xor_not_right, Bool.not_not]
      rw [hflip]

private lemma edgeList_succ_ifs (α : ℝ) (n : ℕ) :
    edgeList α (n + 1) =
      (edgeList α n).map (mapEdge (pi0 (hOf α))) ++
        revEdges ((edgeList α n).map (mapEdge (pi1 (hOf α)))) := by
  induction n with
  | zero =>
      simp only [edgeList, subdivEdges, List.map_cons, List.map_nil, mapEdge, revEdges, revEdge,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Bool.false_eq_true, ↓reduceIte, apex_even α (k := 0) (by decide), pi0, pi1]
      congr 1
      · apply Prod.ext <;> ring
      · congr 1; apply Prod.ext <;> ring
  | succ n ih =>
      change subdivEdges α false (edgeList α (n + 1)) =
        (subdivEdges α false (edgeList α n)).map (mapEdge (pi0 (hOf α))) ++
          revEdges ((subdivEdges α false (edgeList α n)).map (mapEdge (pi1 (hOf α))))
      rw [ih, subdivEdges_append, List.length_map, subdivEdges_map_pi0]
      congr 1
      rw [subdivEdges_revEdges, List.length_map]
      have hxor : xor (xor false ((edgeList α n).length % 2 == 1))
          ((edgeList α n).length % 2 == 1) = false := by
        cases ((edgeList α n).length % 2 == 1) <;> rfl
      rw [hxor, subdivEdges_map_pi1]

private lemma edgeList_length (α : ℝ) (n : ℕ) : (edgeList α n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [edgeList_succ_ifs, List.length_append, List.length_map, revEdges_length,
        List.length_map, ih, pow_succ]
      ring

/-! ### Section 3: Affine segment preservation, chain property, and `AvoidsEdges` combinators -/

private def AvoidsEdges (E : List (ℂ × ℂ)) : Prop :=
  ∀ i j : Fin E.length, i < j →
    let e := E.get i
    let f := E.get j
    segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
      if i.val + 1 = j.val then {e.2} else ∅

private def IsChain (E : List (ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < E.length),
    (E[k]'(Nat.lt_of_succ_lt hk)).2 = (E[k + 1]'hk).1

private lemma segment_affine_image (a b u v : ℂ) :
    segment ℝ (a + b * u) (a + b * v) = (fun z => a + b * z) '' segment ℝ u v := by
  rw [segment_eq_image, segment_eq_image, Set.image_image]
  congr 1
  ext θ
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma segment_pi0 (h : ℝ) (u v : ℂ) :
    segment ℝ (pi0 h u) (pi0 h v) = pi0 h '' segment ℝ u v := by
  have hf : (fun z => (0 : ℂ) + pOf h * z) = pi0 h := by ext z; simp [pi0]
  have h1 := segment_affine_image 0 (pOf h) u v
  rw [hf] at h1
  simpa [pi0] using h1

private lemma segment_pi1 (h : ℝ) (u v : ℂ) :
    segment ℝ (pi1 h u) (pi1 h v) = pi1 h '' segment ℝ u v :=
  segment_affine_image 1 (pOf h - 1) u v

private lemma avoidsEdges_map_affine {E : List (ℂ × ℂ)} {a b : ℂ} (hb : b ≠ 0)
    (hE : AvoidsEdges E) : AvoidsEdges (E.map (mapEdge (fun z => a + b * z))) := by
  intro i j hij
  have hfinj : Function.Injective (fun z => a + b * z) :=
    fun _ _ heq => mul_left_cancel₀ hb (add_left_cancel heq)
  let i' : Fin E.length := ⟨i.val, by simpa using i.isLt⟩
  let j' : Fin E.length := ⟨j.val, by simpa using j.isLt⟩
  have hij' : i' < j' := show i'.val < j'.val from hij
  have he : (E.map (mapEdge (fun z => a + b * z))).get i =
      mapEdge (fun z => a + b * z) (E.get i') := by simp [i']
  have hf : (E.map (mapEdge (fun z => a + b * z))).get j =
      mapEdge (fun z => a + b * z) (E.get j') := by simp [j']
  dsimp only
  rw [he, hf]
  dsimp only [mapEdge]
  rw [segment_affine_image, segment_affine_image, ← Set.image_inter hfinj, hE i' j' hij']
  split_ifs with h
  · simp
  · simp

private lemma avoidsEdges_revEdges {E : List (ℂ × ℂ)} (hC : IsChain E) (hE : AvoidsEdges E) :
    AvoidsEdges (revEdges E) := by
  intro i j hij
  have hi_lt : i.val < E.length := by simpa [revEdges_length] using i.isLt
  have hj_lt : j.val < E.length := by simpa [revEdges_length] using j.isLt
  have hij_val : i.val < j.val := hij
  let i' : Fin E.length := ⟨E.length - 1 - j.val, by omega⟩
  let j' : Fin E.length := ⟨E.length - 1 - i.val, by omega⟩
  have hij' : i' < j' := show E.length - 1 - j.val < E.length - 1 - i.val by omega
  have hget : ∀ (k : Fin (revEdges E).length) (hk : k.val < E.length),
      (revEdges E).get k = revEdge (E.get ⟨E.length - 1 - k.val, by omega⟩) := by
    intro k hk
    rw [List.get_eq_getElem, revEdges_getElem]
    rfl
  dsimp only
  rw [hget i hi_lt, hget j hj_lt]
  dsimp only [revEdge]
  have hres := hE i' j' hij'
  dsimp only at hres
  rw [segment_symm ℝ (E.get j').2 (E.get j').1, segment_symm ℝ (E.get i').2 (E.get i').1,
    Set.inter_comm]
  change segment ℝ (E.get i').1 (E.get i').2 ∩ segment ℝ (E.get j').1 (E.get j').2 = _
  rw [hres]
  by_cases hstep : i.val + 1 = j.val
  · have hstep' : i'.val + 1 = j'.val := by
      show E.length - 1 - j.val + 1 = E.length - 1 - i.val
      omega
    rw [if_pos hstep', if_pos hstep]
    have hch := hC i'.val (by omega)
    simp only [List.get_eq_getElem]
    have heq : (E[i'.val]).2 = (E[j'.val]).1 := by
      rw [hch]
      congr 2
    rw [heq]
  · have hstep' : ¬ (i'.val + 1 = j'.val) := by
      show ¬ (E.length - 1 - j.val + 1 = E.length - 1 - i.val)
      omega
    rw [if_neg hstep', if_neg hstep]

private lemma isChain_map {E : List (ℂ × ℂ)} (f : ℂ → ℂ) (hC : IsChain E) :
    IsChain (E.map (mapEdge f)) := by
  intro k hk
  simp only [List.length_map] at hk
  simp only [List.getElem_map, mapEdge]
  exact congrArg f (hC k hk)

private lemma isChain_revEdges {E : List (ℂ × ℂ)} (hC : IsChain E) :
    IsChain (revEdges E) := by
  intro k hk
  have hkL : k + 1 < E.length := by simpa [revEdges_length] using hk
  have hk' : E.length - 1 - (k + 1) + 1 < E.length := by omega
  have h1 := hC (E.length - 1 - (k + 1)) hk'
  rw [revEdges_getElem, revEdges_getElem]
  dsimp only [revEdge]
  have h2 : (E[E.length - 1 - k]'(by omega)).1 = (E[E.length - 1 - (k + 1) + 1]'hk').1 := by
    congr 2; omega
  rw [h2, ← h1]

private lemma isChain_append {E1 E2 : List (ℂ × ℂ)} (h1 : IsChain E1) (h2 : IsChain E2)
    (hne1 : E1 ≠ []) (hne2 : E2 ≠ [])
    (hseam : (E1[E1.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne1) Nat.one_pos)).2 =
      (E2[0]'(List.length_pos_iff.mpr hne2)).1) :
    IsChain (E1 ++ E2) := by
  intro k hk
  simp only [List.length_append] at hk
  by_cases hlt1 : k + 1 < E1.length
  · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt1), List.getElem_append_left hlt1]
    exact h1 k hlt1
  · by_cases heq : k + 1 = E1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hL : (E1[k]'(by omega)).2 =
          (E1[E1.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne1) Nat.one_pos)).2 := by
        congr 2; omega
      have hR : (E2[k + 1 - E1.length]'(by omega)).1 =
          (E2[0]'(List.length_pos_iff.mpr hne2)).1 := by
        congr 2; omega
      rw [hL, hR]
      exact hseam
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : (E2[k + 1 - E1.length]'(by omega)).1 =
          (E2[(k - E1.length) + 1]'(by omega)).1 := by
        congr 2; omega
      rw [hidx]
      exact h2 (k - E1.length) (by omega)

private lemma edgeList_first_last (α : ℝ) (n : ℕ) :
    ((edgeList α n)[0]'(by rw [edgeList_length]; positivity)).1 = 0 ∧
    ((edgeList α n)[(edgeList α n).length - 1]'(by rw [edgeList_length]; exact Nat.sub_lt (by positivity) Nat.one_pos)).2 = 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hpos : 0 < (edgeList α n).length := by rw [edgeList_length]; positivity
      have heq := edgeList_succ_ifs α n
      constructor
      · simp only [heq]
        rw [List.getElem_append_left (by simp [hpos]), List.getElem_map]
        simp only [mapEdge, ih.1, pi0, mul_zero]
      · simp only [heq]
        rw [List.getElem_append_right (by simp [revEdges_length]; omega)]
        rw [revEdges_getElem]
        simp only [List.length_append, List.length_map, revEdges_length, List.getElem_map,
          revEdge, mapEdge]
        have h0 : ((edgeList α n)[(edgeList α n).length - 1 -
            ((edgeList α n).length + (edgeList α n).length - 1 - (edgeList α n).length)]'(by
              omega)).1 = ((edgeList α n)[0]'hpos).1 := by
          congr 2; omega
        rw [h0, ih.1]
        simp [pi1]

private lemma edgeList_isChain (α : ℝ) (n : ℕ) : IsChain (edgeList α n) := by
  induction n with
  | zero =>
      intro k hk
      simp [edgeList] at hk
  | succ n ih =>
      rw [edgeList_succ_ifs α n]
      have hpos : 0 < (edgeList α n).length := by rw [edgeList_length]; positivity
      have hne : edgeList α n ≠ [] := List.length_pos_iff.mp hpos
      apply isChain_append (isChain_map (pi0 (hOf α)) ih)
        (isChain_revEdges (isChain_map (pi1 (hOf α)) ih))
        (by simp [hne]) (by simp [revEdges, hne])
      have hlast := (edgeList_first_last α n).2
      simp only [List.length_map, List.getElem_map, revEdges, revEdge, List.getElem_reverse,
        Nat.sub_zero, mapEdge]
      rw [hlast]
      simp only [pi0, pi1]
      ring

private lemma avoidsEdges_append {E1 E2 : List (ℂ × ℂ)}
    (h1 : AvoidsEdges E1) (h2 : AvoidsEdges E2)
    (hcross : ∀ (i : Fin E1.length) (j : Fin E2.length),
      let e := E1.get i
      let f := E2.get j
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
        if i.val + 1 = E1.length ∧ j.val = 0 then {e.2} else ∅) :
    AvoidsEdges (E1 ++ E2) := by
  intro i j hij
  have hi_tot : i.val < E1.length + E2.length := by simpa [List.length_append] using i.isLt
  have hj_tot : j.val < E1.length + E2.length := by simpa [List.length_append] using j.isLt
  have hij_val : i.val < j.val := hij
  by_cases hj1 : j.val < E1.length
  · have hi1 : i.val < E1.length := lt_trans hij_val hj1
    dsimp only
    simp only [List.get_eq_getElem, List.getElem_append_left hi1, List.getElem_append_left hj1]
    exact h1 ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hij_val
  · by_cases hi1 : i.val < E1.length
    · have hj2 : j.val - E1.length < E2.length := by omega
      dsimp only
      simp only [List.get_eq_getElem, List.getElem_append_left hi1,
        List.getElem_append_right (Nat.le_of_not_lt hj1)]
      have hc := hcross ⟨i.val, hi1⟩ ⟨j.val - E1.length, hj2⟩
      simp only [List.get_eq_getElem] at hc
      rw [hc]
      have hiff : (i.val + 1 = E1.length ∧ j.val - E1.length = 0) ↔ i.val + 1 = j.val := by omega
      simp [hiff]
    · have hi2 : i.val - E1.length < E2.length := by omega
      have hj2 : j.val - E1.length < E2.length := by omega
      dsimp only
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hi1),
        List.getElem_append_right (Nat.le_of_not_lt hj1)]
      have hres := h2 ⟨i.val - E1.length, hi2⟩ ⟨j.val - E1.length, hj2⟩
        (show i.val - E1.length < j.val - E1.length by omega)
      simp only [List.get_eq_getElem] at hres
      rw [hres]
      have hiff : (i.val - E1.length + 1 = j.val - E1.length) ↔ i.val + 1 = j.val := by omega
      simp [hiff]

/-! ### Section 4: Peeling decomposition and `p^r` similarity factoring -/

private lemma edge_subset_U (α : ℝ) :
    ∀ (n : ℕ) (e : ℂ × ℂ), e ∈ edgeList α n → segment ℝ e.1 e.2 ⊆ U (hOf α) n
  | 0, e, he => by
      simp only [edgeList, List.mem_singleton] at he
      subst he
      exact Set.Subset.rfl
  | n + 1, e, he => by
      rw [edgeList_succ_ifs α n, List.mem_append] at he
      rcases he with he0 | he1
      · rw [List.mem_map] at he0
        rcases he0 with ⟨e', he', rfl⟩
        dsimp only [mapEdge]
        rw [segment_pi0]
        exact (Set.image_mono (edge_subset_U α n e' he')).trans Set.subset_union_left
      · simp only [revEdges, List.mem_reverse, List.mem_map] at he1
        rcases he1 with ⟨e1, ⟨e', he', rfl⟩, rfl⟩
        dsimp only [revEdge, mapEdge]
        rw [segment_symm, segment_pi1]
        exact (Set.image_mono (edge_subset_U α n e' he')).trans Set.subset_union_right

private lemma pi0_iter_U_subset (h : ℝ) :
    ∀ (r m : ℕ), (pi0 h)^[r] '' U h m ⊆ U h (m + r)
  | 0, m => by simp
  | r + 1, m => by
      rw [Function.iterate_succ', Set.image_comp]
      have hstep : pi0 h '' U h (m + r) ⊆ U h (m + r + 1) := Set.subset_union_left
      exact (Set.image_mono (pi0_iter_U_subset h r m)).trans hstep

private lemma peel_from_left (α : ℝ) :
    ∀ (m : ℕ) (j : Fin (edgeList α m).length),
      let e := (edgeList α m).get j
      (j.val = 0 → segment ℝ e.1 e.2 = (pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1) ∧
      (j.val ≠ 0 → ∃ k < m, segment ℝ e.1 e.2 ⊆ (pi0 (hOf α))^[k] '' (pi1 (hOf α) '' U (hOf α) (m - 1 - k)))
  | 0, j => by
      have hj : j.val = 0 := by
        have := j.isLt; simp [edgeList] at this; omega
      refine ⟨fun _ => ?_, fun hne => (hne hj).elim⟩
      have he : (edgeList α 0).get j = (0, 1) := by
        cases j with
        | mk v hv =>
            have hv0 : v = 0 := by simp [edgeList] at hv; omega
            subst hv0; rfl
      rw [he]
      simp
  | m + 1, j => by
      have hifs := edgeList_succ_ifs α m
      have hpos : 0 < (edgeList α m).length := by rw [edgeList_length]; positivity
      have htot : (edgeList α (m + 1)).length = (edgeList α m).length + (edgeList α m).length := by
        rw [hifs, List.length_append, List.length_map, revEdges_length, List.length_map]
      have hj_tot : j.val < (edgeList α m).length + (edgeList α m).length := htot ▸ j.isLt
      constructor
      · intro hj0
        have he : (edgeList α (m + 1)).get j =
            mapEdge (pi0 (hOf α)) ((edgeList α m).get ⟨0, hpos⟩) := by
          simp only [List.get_eq_getElem]
          have h1 : (edgeList α (m + 1))[j.val] =
              ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
                revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[0]'(by simp [hpos]) := by
            congr 1
          rw [h1, List.getElem_append_left (by simp [hpos]), List.getElem_map]
        rw [he]
        dsimp only [mapEdge]
        rw [segment_pi0, (peel_from_left α m ⟨0, hpos⟩).1 rfl, Function.iterate_succ', Set.image_comp]
      · intro hjne
        by_cases hjlt : j.val < (edgeList α m).length
        · have he : (edgeList α (m + 1)).get j =
              mapEdge (pi0 (hOf α)) ((edgeList α m).get ⟨j.val, hjlt⟩) := by
            simp only [List.get_eq_getElem]
            have h1 : (edgeList α (m + 1))[j.val] =
                ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
                  revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[j.val]'(by
                    simp [revEdges_length]; omega) := by congr 1
            rw [h1, List.getElem_append_left (by simp [hjlt]), List.getElem_map]
          rcases (peel_from_left α m ⟨j.val, hjlt⟩).2 hjne with ⟨k, hkm, hsub⟩
          refine ⟨k + 1, Nat.succ_lt_succ hkm, ?_⟩
          rw [he]
          dsimp only [mapEdge]
          rw [segment_pi0, Function.iterate_succ', Set.image_comp]
          have hidx : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
          rw [hidx]
          exact Set.image_mono hsub
        · refine ⟨0, Nat.succ_pos m, ?_⟩
          have hj2 : j.val - (edgeList α m).length <
              (revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α))))).length := by
            rw [revEdges_length, List.length_map]; omega
          have he : (edgeList α (m + 1)).get j =
              (revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[j.val - (edgeList α m).length]'hj2 := by
            simp only [List.get_eq_getElem]
            have h1 : (edgeList α (m + 1))[j.val] =
                ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
                  revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[j.val]'(by
                    simp [revEdges_length]; omega) := by congr 1
            rw [h1, List.getElem_append_right (by simp; omega)]
            simp
          have hmem : (edgeList α (m + 1)).get j ∈ revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))) := by
            rw [he]; exact List.getElem_mem hj2
          simp only [revEdges, List.mem_reverse, List.mem_map] at hmem
          rcases hmem with ⟨e1, ⟨e', he', rfl⟩, heq⟩
          rw [← heq]
          dsimp only [revEdge, mapEdge]
          rw [segment_symm, segment_pi1]
          simpa using Set.image_mono (edge_subset_U α m e' he')

private lemma peel_from_right (α : ℝ) (m : ℕ) (i : Fin (edgeList α (m + 1)).length) :
    let e := (edgeList α (m + 1)).get i
    (i.val + 1 = (edgeList α (m + 1)).length →
      segment ℝ e.1 e.2 = pi1 (hOf α) '' ((pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1)) ∧
    (i.val + 1 ≠ (edgeList α (m + 1)).length →
      segment ℝ e.1 e.2 ⊆ pi0 (hOf α) '' U (hOf α) m ∨
      ∃ k < m, segment ℝ e.1 e.2 ⊆
        pi1 (hOf α) '' ((pi0 (hOf α))^[k] '' (pi1 (hOf α) '' U (hOf α) (m - 1 - k)))) := by
  have hifs := edgeList_succ_ifs α m
  have hpos : 0 < (edgeList α m).length := by rw [edgeList_length]; positivity
  have htot : (edgeList α (m + 1)).length = (edgeList α m).length + (edgeList α m).length := by
    rw [hifs, List.length_append, List.length_map, revEdges_length, List.length_map]
  have hi_tot : i.val < (edgeList α m).length + (edgeList α m).length := htot ▸ i.isLt
  constructor
  · intro hlast
    have hlast' : i.val + 1 = (edgeList α m).length + (edgeList α m).length := hlast.trans htot
    have hget : (edgeList α (m + 1)).get i =
        revEdge (mapEdge (pi1 (hOf α)) ((edgeList α m).get ⟨0, hpos⟩)) := by
      simp only [List.get_eq_getElem]
      have h1 : (edgeList α (m + 1))[i.val] =
          ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
            revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[i.val]'(by
              simp [revEdges_length]; omega) := by congr 1
      rw [h1, List.getElem_append_right (by simp; omega), revEdges_getElem]
      simp only [List.length_map, List.getElem_map]
      have hidx : (edgeList α m).length - 1 - (i.val - (edgeList α m).length) = 0 := by omega
      simp only [hidx]
    rw [hget]
    dsimp only [revEdge, mapEdge]
    rw [segment_symm, segment_pi1, (peel_from_left α m ⟨0, hpos⟩).1 rfl]
  · intro hnotlast
    by_cases hilt : i.val < (edgeList α m).length
    · left
      have hget : (edgeList α (m + 1)).get i =
          mapEdge (pi0 (hOf α)) ((edgeList α m).get ⟨i.val, hilt⟩) := by
        simp only [List.get_eq_getElem]
        have h1 : (edgeList α (m + 1))[i.val] =
            ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
              revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[i.val]'(by
                simp [revEdges_length]; omega) := by congr 1
        rw [h1, List.getElem_append_left (by simp [hilt]), List.getElem_map]
      rw [hget]
      dsimp only [mapEdge]
      rw [segment_pi0]
      exact Set.image_mono (edge_subset_U α m _ (List.get_mem _ _))
    · right
      let j : Fin (edgeList α m).length := ⟨(edgeList α m).length - 1 - (i.val - (edgeList α m).length), by omega⟩
      have hjne : j.val ≠ 0 := by
        show (edgeList α m).length - 1 - (i.val - (edgeList α m).length) ≠ 0
        omega
      have hget : (edgeList α (m + 1)).get i =
          revEdge (mapEdge (pi1 (hOf α)) ((edgeList α m).get j)) := by
        simp only [List.get_eq_getElem]
        have h1 : (edgeList α (m + 1))[i.val] =
            ((edgeList α m).map (mapEdge (pi0 (hOf α))) ++
              revEdges ((edgeList α m).map (mapEdge (pi1 (hOf α)))))[i.val]'(by
                simp [revEdges_length]; omega) := by congr 1
        rw [h1, List.getElem_append_right (by simp; omega)]
        simp only [revEdges, List.getElem_reverse, List.length_map, List.getElem_map, j]
      rcases (peel_from_left α m j).2 hjne with ⟨k, hkm, hsub⟩
      refine ⟨k, hkm, ?_⟩
      rw [hget]
      dsimp only [revEdge, mapEdge]
      rw [segment_symm, segment_pi1]
      exact Set.image_mono hsub

private noncomputable def shiftP (h : ℝ) (r : ℕ) (z : ℂ) : ℂ :=
  pOf h + (pOf h) ^ r * (z - pOf h)

private lemma shiftP_injective (h : ℝ) (r : ℕ) : Function.Injective (shiftP h r) := by
  intro x y hxy
  have h1 : (pOf h) ^ r * (x - pOf h) = (pOf h) ^ r * (y - pOf h) := add_left_cancel hxy
  have h2 : x - pOf h = y - pOf h := mul_left_cancel₀ (pow_ne_zero r (pOf_ne_zero h)) h1
  exact sub_left_inj.mp h2

private lemma pi0_iter_apply (h : ℝ) : ∀ (r : ℕ) (z : ℂ), (pi0 h)^[r] z = (pOf h) ^ r * z
  | 0, z => by simp
  | r + 1, z => by
      rw [Function.iterate_succ_apply', pi0_iter_apply h r z]
      simp only [pi0, pow_succ']
      ring

private lemma pi0_pi1_pi0_iter (h : ℝ) (r d : ℕ) (z : ℂ) :
    pi0 h (pi1 h ((pi0 h)^[r + d] z)) = shiftP h r (pi0 h (pi1 h ((pi0 h)^[d] z))) := by
  simp only [pi0_iter_apply, pi0, pi1, shiftP, pow_add]
  ring

private lemma pi1_pi1_pi0_iter (h : ℝ) (r d : ℕ) (z : ℂ) :
    pi1 h (pi1 h ((pi0 h)^[r + d] z)) = shiftP h r (pi1 h (pi1 h ((pi0 h)^[d] z))) := by
  simp only [pi0_iter_apply, pi1, shiftP, pow_add]
  ring

private lemma seam_base_inter (h : ℝ) :
    (pi0 h '' (pi1 h '' segment ℝ (0 : ℂ) 1)) ∩ (pi1 h '' (pi1 h '' segment ℝ (0 : ℂ) 1)) =
      {pOf h} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨w1, ⟨t1, ht1, rfl⟩, rfl⟩, ⟨w2, ⟨t2, ht2, rfl⟩, heq⟩⟩
    rw [segment_eq_image] at ht1 ht2
    rcases ht1 with ⟨s1, ⟨hs10, hs11⟩, rfl⟩
    rcases ht2 with ⟨s2, ⟨hs20, hs21⟩, rfl⟩
    dsimp only at heq
    have ht1' : (1 - s1) • (0 : ℂ) + s1 • (1 : ℂ) = (s1 : ℂ) := by simp [Complex.real_smul]
    have ht2' : (1 - s2) • (0 : ℂ) + s2 • (1 : ℂ) = (s2 : ℂ) := by simp [Complex.real_smul]
    rw [ht1', ht2'] at heq
    have hmul : (pOf h - 1) * (pOf h * (s1 : ℂ)) = (pOf h - 1) * ((pOf h - 1) * (s2 : ℂ)) := by
      simp only [pi0, pi1] at heq
      linear_combination -heq
    have hc := mul_left_cancel₀ (pOf_sub_one_ne_zero h) hmul
    have hre := congrArg Complex.re hc
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, mul_zero, sub_zero, pOf] at hre
    have hs1_eq : s1 = 0 := by linarith
    dsimp only
    rw [ht1', hs1_eq]
    simp [pi0, pi1]
  · rintro rfl
    refine ⟨⟨1, ⟨0, left_mem_segment ℝ 0 1, by simp [pi1]⟩, by simp [pi0]⟩,
      ⟨1, ⟨0, left_mem_segment ℝ 0 1, by simp [pi1]⟩, by simp [pi1]⟩⟩

private lemma seam_inter (h : ℝ) (m : ℕ) :
    (pi0 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1))) ∩
      (pi1 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1))) = {pOf h} := by
  have h1 : pi0 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1)) =
      shiftP h m '' (pi0 h '' (pi1 h '' segment ℝ (0 : ℂ) 1)) := by
    simp only [Set.image_image]
    congr 1; ext z
    simpa using pi0_pi1_pi0_iter h m 0 z
  have h2 : pi1 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1)) =
      shiftP h m '' (pi1 h '' (pi1 h '' segment ℝ (0 : ℂ) 1)) := by
    simp only [Set.image_image]
    congr 1; ext z
    simpa using pi1_pi1_pi0_iter h m 0 z
  rw [h1, h2, ← Set.image_inter (shiftP_injective h m), seam_base_inter]
  simp [shiftP]

private lemma level1_inter (h : ℝ) :
    segment ℝ (0 : ℂ) (pOf h) ∩ segment ℝ (pOf h) 1 = {pOf h} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [segment_eq_image] at h1 h2
    rcases h1 with ⟨s1, ⟨hs10, hs11⟩, rfl⟩
    rcases h2 with ⟨s2, ⟨hs20, hs21⟩, heq⟩
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im,
      mul_zero, sub_zero, zero_add, pOf] at hre
    have hs1_eq : s1 = 1 := by linarith
    simp [hs1_eq]
  · rintro rfl
    exact ⟨right_mem_segment ℝ 0 (pOf h), left_mem_segment ℝ (pOf h) 1⟩

/-! ### Section 5: Fixed-point `ℤ` ball arithmetic & 5-constructor `Tree` soundness -/

def S : Int := 1048576
def HALF_S : Int := 524288
def CX : Int := 450888
def CY : Int := -136315
def C_UB : Int := 471044
def C1_UB : Int := 613036

structure Tile where
  ax : Int
  ay : Int
  ea : Int
  bx : Int
  by_ : Int
  eb : Int
  bub : Int

inductive Kind where
  | iter
  | seg
  deriving DecidableEq

inductive Tree where
  | leaf
  | sIL (base t0 t1 : Tree)
  | sIR (base t0 t1 : Tree)
  | sSL (t0 t1 : Tree)
  | sSR (t0 t1 : Tree)

structure SubCert where
  ha : Int
  hb : Int
  hm : Int
  dh : Int
  qm : Int
  R : Int
  trees : List Tree

def cmul (x1 y1 x2 y2 : Int) : Int × Int :=
  ((x1 * x2 - y1 * y2 + HALF_S) / S, (x1 * y2 + y1 * x2 + HALF_S) / S)

def idTile : Tile := ⟨0, 0, 0, S, 0, 0, S⟩

def child0 (hm dh qm : Int) (t : Tile) : Tile :=
  let (bx2, by2) := cmul t.bx t.by_ HALF_S (-hm)
  ⟨t.ax, t.ay, t.ea, bx2, by2, (t.eb * qm + (t.bub + t.eb) * dh) / S + 2, (t.bub * qm) / S + 1⟩

def child1 (hm dh qm : Int) (t : Tile) : Tile :=
  let (bx2, by2) := cmul t.bx t.by_ (-HALF_S) (-hm)
  ⟨t.ax + t.bx, t.ay + t.by_, t.ea + t.eb, bx2, by2,
    (t.eb * qm + (t.bub + t.eb) * dh) / S + 2, (t.bub * qm) / S + 1⟩

def segLeft (t : Tile) : Tile :=
  ⟨t.ax, t.ay, t.ea, t.bx / 2, t.by_ / 2, t.eb / 2 + 2, t.bub / 2 + 1⟩

def segRight (t : Tile) : Tile :=
  let bx2 := t.bx / 2
  let by2 := t.by_ / 2
  let eb2 := t.eb / 2 + 2
  ⟨t.ax + bx2, t.ay + by2, t.ea + eb2, bx2, by2, eb2, t.bub / 2 + 1⟩

def wordTile (hm dh qm : Int) (w : List Bool) : Tile :=
  w.foldl (fun t b => if b then child1 hm dh qm t else child0 hm dh qm t) idTile

def tileBall (R : Int) (k : Kind) (t : Tile) : Int × Int × Int :=
  match k with
  | .iter =>
      let (mx, my) := cmul t.bx t.by_ CX CY
      (t.ax + mx, t.ay + my, t.ea + (t.eb * C_UB + t.bub * R) / S + 2)
  | .seg =>
      let (mx, my) := cmul t.bx t.by_ HALF_S 0
      (t.ax + mx, t.ay + my, t.ea + (t.eb * HALF_S + t.bub * HALF_S) / S + 2)

def disksDisjoint (d1 d2 : Int × Int × Int) : Bool :=
  let dx := d1.1 - d2.1
  let dy := d1.2.1 - d2.2.1
  let rs := d1.2.2 + d2.2.2
  dx * dx + dy * dy > rs * rs

def diskInsideB (R : Int) (d : Int × Int × Int) : Bool :=
  let (x, y, r) := d
  if r > R then false
  else
    let dx := x - CX
    let dy := y - CY
    let m := R - r
    dx * dx + dy * dy ≤ m * m

def checkTree (hm dh qm R : Int) (k1 k2 : Kind) (t1 t2 : Tile) : Tree → Bool
  | .leaf => disksDisjoint (tileBall R k1 t1) (tileBall R k2 t2)
  | .sIL base t0 t1' =>
      k1 == .iter &&
      checkTree hm dh qm R .seg k2 t1 t2 base &&
      checkTree hm dh qm R .iter k2 (child0 hm dh qm t1) t2 t0 &&
      checkTree hm dh qm R .iter k2 (child1 hm dh qm t1) t2 t1'
  | .sIR base t0 t1' =>
      k2 == .iter &&
      checkTree hm dh qm R k1 .seg t1 t2 base &&
      checkTree hm dh qm R k1 .iter t1 (child0 hm dh qm t2) t0 &&
      checkTree hm dh qm R k1 .iter t1 (child1 hm dh qm t2) t1'
  | .sSL t0 t1' =>
      k1 == .seg &&
      checkTree hm dh qm R .seg k2 (segLeft t1) t2 t0 &&
      checkTree hm dh qm R .seg k2 (segRight t1) t2 t1'
  | .sSR t0 t1' =>
      k2 == .seg &&
      checkTree hm dh qm R k1 .seg t1 (segLeft t2) t0 &&
      checkTree hm dh qm R k1 .seg t1 (segRight t2) t1'

def obligations : List (Kind × List Bool × Kind × List Bool) := [
  (.iter, [false, false], .iter, [true, false]),
  (.iter, [false, false], .iter, [true, true]),
  (.iter, [false, true], .iter, [true, false]),
  (.iter, [false, true, true], .iter, [true, true, true]),
  (.iter, [false, true, true], .iter, [true, true, false]),
  (.iter, [false, true, false, true], .iter, [true, true, true]),
  (.iter, [false, true, false, false, true], .iter, [true, true, true]),
  (.iter, [false, true, false, false, false, true], .iter, [true, true, true]),
  (.iter, [false, true, false, false, false, false, true], .iter, [true, true, true]),
  (.iter, [false, true, false, false, false, false, false], .iter, [true, true, true]),
  (.seg,  [false, true, false], .iter, [true, true, true]),
  (.seg,  [false, true, false, false], .iter, [true, true, true]),
  (.seg,  [false, true, false, false, false], .iter, [true, true, true]),
  (.seg,  [false, true, false, false, false, false], .iter, [true, true, true])
]

def checkObligs (hm dh qm R : Int) :
    List (Kind × List Bool × Kind × List Bool) → List Tree → Bool
  | [], [] => true
  | (k1, w1, k2, w2) :: os, tr :: ts =>
      checkTree hm dh qm R k1 k2 (wordTile hm dh qm w1) (wordTile hm dh qm w2) tr &&
      checkObligs hm dh qm R os ts
  | _, _ => false

def checkSub (s : SubCert) : Bool :=
  decide (0 ≤ s.ha) && decide (s.ha ≤ s.hb) && decide (0 ≤ s.dh) &&
  decide (s.hm - s.dh ≤ s.ha) && decide (s.hb ≤ s.hm + s.dh) &&
  decide (0 < s.qm) && decide (0 < s.R) &&
  decide (HALF_S * HALF_S + s.hb * s.hb ≤ s.qm * s.qm) &&
  decide (CX * CX + CY * CY ≤ C_UB * C_UB) &&
  decide ((CX - S) * (CX - S) + CY * CY ≤ C1_UB * C1_UB) &&
  decide (C_UB ≤ s.R) && decide (C1_UB ≤ s.R) &&
  diskInsideB s.R (tileBall s.R .iter (child0 s.hm s.dh s.qm idTile)) &&
  diskInsideB s.R (tileBall s.R .iter (child1 s.hm s.dh s.qm idTile)) &&
  checkObligs s.hm s.dh s.qm s.R obligations s.trees

/-! ### Section 6: Soundness of fixed-point ball arithmetic -/

private noncomputable def toC (x y : Int) : ℂ :=
  ⟨(x : ℝ) / (S : ℝ), (y : ℝ) / (S : ℝ)⟩

private lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private lemma int_cast_nn {n : Int} (h : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h

private lemma toC_add (x1 y1 x2 y2 : Int) :
    toC x1 y1 + toC x2 y2 = toC (x1 + x2) (y1 + y2) := by
  apply Complex.ext <;> simp [toC] <;> ring

private lemma toC_sub (x1 y1 x2 y2 : Int) :
    toC x1 y1 - toC x2 y2 = toC (x1 - x2) (y1 - y2) := by
  apply Complex.ext <;> simp [toC] <;> ring

private lemma norm_le_of_sq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : z.re * z.re + z.im * z.im ≤ r ^ 2) : ‖z‖ ≤ r := by
  have h1 : ‖z‖ ^ 2 ≤ r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact hsq
  nlinarith [norm_nonneg z]

private lemma norm_toC_le_of_int_sq {x y r : Int} (hr : 0 ≤ r)
    (hsq : x * x + y * y ≤ r * r) : ‖toC x y‖ ≤ (r : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  apply norm_le_of_sq_le (div_nonneg (int_cast_nn hr) hS.le)
  have hsqR : ((x : ℝ) * x + (y : ℝ) * y) ≤ (r : ℝ) * r := by exact_mod_cast hsq
  simp only [toC]
  have : ((x : ℝ) / S) * ((x : ℝ) / S) + ((y : ℝ) / S) * ((y : ℝ) / S) =
      ((x : ℝ) * x + (y : ℝ) * y) / (S : ℝ) ^ 2 := by ring
  rw [this, div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

private lemma int_ediv_real_le (a : Int) : (a : ℝ) / (S : ℝ) ≤ ((a / S : Int) : ℝ) + 1 := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  rw [div_le_iff₀ hS]
  have h1 : a ≤ S * (a / S + 1) := by dsimp [S]; omega
  have h1R : (a : ℝ) ≤ (S : ℝ) * ((a / S : Int) + 1) := by exact_mod_cast h1
  linarith

private lemma int_ediv_two_err (a : Int) :
    0 ≤ (a : ℝ) / 2 - ((a / 2 : Int) : ℝ) ∧ (a : ℝ) / 2 - ((a / 2 : Int) : ℝ) ≤ 1 / 2 := by
  have hlo : 2 * (a / 2) ≤ a := by omega
  have hhi : a ≤ 2 * (a / 2) + 1 := by omega
  have hloR : (2 : ℝ) * ((a / 2 : Int) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlo
  have hhiR : (a : ℝ) ≤ (2 : ℝ) * ((a / 2 : Int) : ℝ) + 1 := by exact_mod_cast hhi
  constructor <;> linarith

private lemma cmul_err (x1 y1 x2 y2 : Int) :
    let (mx, my) := cmul x1 y1 x2 y2
    ‖toC x1 y1 * toC x2 y2 - toC mx my‖ ≤ 1 / (S : ℝ) := by
  dsimp only [cmul]
  set ux := x1 * x2 - y1 * y2
  set uy := x1 * y2 + y1 * x2
  set qx := (ux + HALF_S) / S
  set qy := (uy + HALF_S) / S
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hrx : -(HALF_S : ℝ) ≤ (ux : ℝ) - (S : ℝ) * (qx : ℝ) ∧
      (ux : ℝ) - (S : ℝ) * (qx : ℝ) ≤ (HALF_S : ℝ) := by
    have ha : -HALF_S ≤ ux - S * qx := by dsimp [S, HALF_S, qx]; omega
    have hb : ux - S * qx ≤ HALF_S := by dsimp [S, HALF_S, qx]; omega
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  have hry : -(HALF_S : ℝ) ≤ (uy : ℝ) - (S : ℝ) * (qy : ℝ) ∧
      (uy : ℝ) - (S : ℝ) * (qy : ℝ) ≤ (HALF_S : ℝ) := by
    have ha : -HALF_S ≤ uy - S * qy := by dsimp [S, HALF_S, qy]; omega
    have hb : uy - S * qy ≤ HALF_S := by dsimp [S, HALF_S, qy]; omega
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  apply norm_le_of_sq_le (div_nonneg zero_le_one hS.le)
  have hre : (toC x1 y1 * toC x2 y2 - toC qx qy).re =
      ((ux : ℝ) - (S : ℝ) * (qx : ℝ)) / (S : ℝ) ^ 2 := by
    simp only [Complex.sub_re, Complex.mul_re, toC, ux]
    push_cast
    field_simp [hS.ne']
  have him : (toC x1 y1 * toC x2 y2 - toC qx qy).im =
      ((uy : ℝ) - (S : ℝ) * (qy : ℝ)) / (S : ℝ) ^ 2 := by
    simp only [Complex.sub_im, Complex.mul_im, toC, uy]
    push_cast
    field_simp [hS.ne']
  rw [hre, him]
  have hHS : (HALF_S : ℝ) = (S : ℝ) / 2 := by norm_num [S, HALF_S]
  have hx2 : ((ux : ℝ) - (S : ℝ) * (qx : ℝ)) ^ 2 ≤ ((S : ℝ) / 2) ^ 2 := by
    nlinarith [hrx.1, hrx.2]
  have hy2 : ((uy : ℝ) - (S : ℝ) * (qy : ℝ)) ^ 2 ≤ ((S : ℝ) / 2) ^ 2 := by
    nlinarith [hry.1, hry.2]
  have hnum : ((ux : ℝ) - (S : ℝ) * (qx : ℝ)) ^ 2 + ((uy : ℝ) - (S : ℝ) * (qy : ℝ)) ^ 2 ≤
      (S : ℝ) ^ 2 := by nlinarith
  have hcalc : (((ux : ℝ) - (S : ℝ) * (qx : ℝ)) / (S : ℝ) ^ 2) *
      (((ux : ℝ) - (S : ℝ) * (qx : ℝ)) / (S : ℝ) ^ 2) +
      (((uy : ℝ) - (S : ℝ) * (qy : ℝ)) / (S : ℝ) ^ 2) *
      (((uy : ℝ) - (S : ℝ) * (qy : ℝ)) / (S : ℝ) ^ 2) =
      (((ux : ℝ) - (S : ℝ) * (qx : ℝ)) ^ 2 + ((uy : ℝ) - (S : ℝ) * (qy : ℝ)) ^ 2) /
        (S : ℝ) ^ 4 := by ring
  rw [hcalc, div_pow, one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private structure SubParam (s : SubCert) (h : ℝ) : Prop where
  ha_nonneg : 0 ≤ s.ha
  ha_le_hb : s.ha ≤ s.hb
  dh_nonneg : 0 ≤ s.dh
  hm_lo : s.hm - s.dh ≤ s.ha
  hm_hi : s.hb ≤ s.hm + s.dh
  qm_pos : 0 < s.qm
  R_pos : 0 < s.R
  qm_sq : HALF_S * HALF_S + s.hb * s.hb ≤ s.qm * s.qm
  cub_sq : CX * CX + CY * CY ≤ C_UB * C_UB
  c1ub_sq : (CX - S) * (CX - S) + CY * CY ≤ C1_UB * C1_UB
  cub_le_R : C_UB ≤ s.R
  c1ub_le_R : C1_UB ≤ s.R
  h_lo : (s.ha : ℝ) / (S : ℝ) ≤ h
  h_hi : h ≤ (s.hb : ℝ) / (S : ℝ)

private lemma pOf_norm_le {s : SubCert} {h : ℝ} (hp : SubParam s h) :
    ‖pOf h‖ ≤ (s.qm : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  apply norm_le_of_sq_le (div_nonneg (int_cast_nn hp.qm_pos.le) hS.le)
  have h0 : 0 ≤ h := le_trans (div_nonneg (int_cast_nn hp.ha_nonneg) hS.le) hp.h_lo
  have hsqR : (HALF_S : ℝ) * HALF_S + (s.hb : ℝ) * s.hb ≤ (s.qm : ℝ) * s.qm := by
    exact_mod_cast hp.qm_sq
  have hHS : (HALF_S : ℝ) / (S : ℝ) = 1 / 2 := by norm_num [S, HALF_S]
  have hre : (pOf h).re = (HALF_S : ℝ) / (S : ℝ) := by simp [pOf, hHS]
  have him : (pOf h).im = -h := rfl
  rw [hre, him, div_pow]
  have hh2 : h * h ≤ ((s.hb : ℝ) / (S : ℝ)) ^ 2 := by
    have : h ≤ (s.hb : ℝ) / (S : ℝ) := hp.h_hi
    nlinarith
  have : ((HALF_S : ℝ) / S) * ((HALF_S : ℝ) / S) + ((s.hb : ℝ) / S) ^ 2 =
      ((HALF_S : ℝ) * HALF_S + (s.hb : ℝ) * s.hb) / (S : ℝ) ^ 2 := by ring
  have hdiv : ((HALF_S : ℝ) * HALF_S + (s.hb : ℝ) * s.hb) / (S : ℝ) ^ 2 ≤
      (s.qm : ℝ) ^ 2 / (S : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

private lemma pOf_sub_one_norm_le {s : SubCert} {h : ℝ} (hp : SubParam s h) :
    ‖pOf h - 1‖ ≤ (s.qm : ℝ) / (S : ℝ) := by
  have hnorm : ‖pOf h - 1‖ = ‖pOf h‖ := by
    have h1 : Complex.normSq (pOf h - 1) = Complex.normSq (pOf h) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, pOf]
      ring
    rw [Complex.norm_def, Complex.norm_def, h1]
  rw [hnorm]
  exact pOf_norm_le hp

private lemma pOf_approx {s : SubCert} {h : ℝ} (hp : SubParam s h) :
    ‖pOf h - toC HALF_S (-s.hm)‖ ≤ (s.dh : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  apply norm_le_of_sq_le (div_nonneg (int_cast_nn hp.dh_nonneg) hS.le)
  have hHS : (HALF_S : ℝ) / (S : ℝ) = 1 / 2 := by norm_num [S, HALF_S]
  have hre : (pOf h - toC HALF_S (-s.hm)).re = 0 := by simp [pOf, toC, hHS]
  have him : (pOf h - toC HALF_S (-s.hm)).im = (s.hm : ℝ) / (S : ℝ) - h := by
    simp [pOf, toC]; ring
  rw [hre, him]
  have hloR : (s.hm : ℝ) - (s.dh : ℝ) ≤ (s.ha : ℝ) := by exact_mod_cast hp.hm_lo
  have hhiR : (s.hb : ℝ) ≤ (s.hm : ℝ) + (s.dh : ℝ) := by exact_mod_cast hp.hm_hi
  have h1 : -((s.dh : ℝ) / S) ≤ (s.hm : ℝ) / S - h := by
    have hsub := div_le_div_of_nonneg_right (by linarith : (s.hb : ℝ) - s.hm ≤ s.dh) hS.le
    rw [sub_div] at hsub
    linarith [hp.h_hi]
  have h2 : (s.hm : ℝ) / S - h ≤ (s.dh : ℝ) / S := by
    have hsub := div_le_div_of_nonneg_right (by linarith : (s.hm : ℝ) - s.ha ≤ s.dh) hS.le
    rw [sub_div] at hsub
    linarith [hp.h_lo]
  nlinarith

private lemma pOf_sub_one_approx {s : SubCert} {h : ℝ} (hp : SubParam s h) :
    ‖(pOf h - 1) - toC (-HALF_S) (-s.hm)‖ ≤ (s.dh : ℝ) / (S : ℝ) := by
  have heq : (pOf h - 1) - toC (-HALF_S) (-s.hm) = pOf h - toC HALF_S (-s.hm) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, pOf, toC, Int.cast_neg]
      norm_num [S, HALF_S]
    · simp [pOf, toC]
  rw [heq]
  exact pOf_approx hp

private structure TileOk (a b : ℂ) (t : Tile) : Prop where
  ea_nonneg : 0 ≤ t.ea
  eb_nonneg : 0 ≤ t.eb
  bub_nonneg : 0 ≤ t.bub
  a_err : ‖a - toC t.ax t.ay‖ ≤ (t.ea : ℝ) / (S : ℝ)
  b_err : ‖b - toC t.bx t.by_‖ ≤ (t.eb : ℝ) / (S : ℝ)
  b_ub : ‖b‖ ≤ (t.bub : ℝ) / (S : ℝ)

private lemma idTile_ok : TileOk 0 1 idTile := by
  refine ⟨le_refl 0, le_refl 0, by decide, ?_, ?_, ?_⟩
  · have : toC 0 0 = 0 := by apply Complex.ext <;> simp [toC]
    simp [idTile, this]
  · have : toC S 0 = 1 := by
      apply Complex.ext <;> simp [toC, S_pos_real.ne']
    simp [idTile, this]
  · simp [idTile, S_pos_real.ne']

private lemma tile_mul_step {s : SubCert} {h : ℝ} (hp : SubParam s h)
    {a b q : ℂ} {qx qy : Int} {t : Tile} (ht : TileOk a b t)
    (hq_ub : ‖q‖ ≤ (s.qm : ℝ) / (S : ℝ))
    (hq_err : ‖q - toC qx qy‖ ≤ (s.dh : ℝ) / (S : ℝ)) :
    let (bx2, by2) := cmul t.bx t.by_ qx qy
    let eb2 := (t.eb * s.qm + (t.bub + t.eb) * s.dh) / S + 2
    let bub2 := (t.bub * s.qm) / S + 1
    0 ≤ eb2 ∧ 0 ≤ bub2 ∧
    ‖b * q - toC bx2 by2‖ ≤ (eb2 : ℝ) / (S : ℝ) ∧
    ‖b * q‖ ≤ (bub2 : ℝ) / (S : ℝ) := by
  dsimp only
  set p2 := cmul t.bx t.by_ qx qy
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hnum_eb : 0 ≤ t.eb * s.qm + (t.bub + t.eb) * s.dh := by
    have h1 := ht.eb_nonneg; have h2 := ht.bub_nonneg
    have h3 := hp.qm_pos.le; have h4 := hp.dh_nonneg
    nlinarith
  have hnum_bub : 0 ≤ t.bub * s.qm := mul_nonneg ht.bub_nonneg hp.qm_pos.le
  have heb_nn : 0 ≤ (t.eb * s.qm + (t.bub + t.eb) * s.dh) / S + 2 := by
    have : 0 ≤ (t.eb * s.qm + (t.bub + t.eb) * s.dh) / S := Int.ediv_nonneg hnum_eb (by decide)
    omega
  have hbub_nn : 0 ≤ (t.bub * s.qm) / S + 1 := by
    have : 0 ≤ (t.bub * s.qm) / S := Int.ediv_nonneg hnum_bub (by decide)
    omega
  refine ⟨heb_nn, hbub_nn, ?_, ?_⟩
  · have hsplit : b * q - toC p2.1 p2.2 =
        (b - toC t.bx t.by_) * q + toC t.bx t.by_ * (q - toC qx qy) +
        (toC t.bx t.by_ * toC qx qy - toC p2.1 p2.2) := by ring
    have hb0 : ‖toC t.bx t.by_‖ ≤ ((t.bub : ℝ) + (t.eb : ℝ)) / (S : ℝ) := by
      have h1 : ‖toC t.bx t.by_‖ ≤ ‖b‖ + ‖toC t.bx t.by_ - b‖ := by
        simpa [add_sub_cancel] using norm_add_le b (toC t.bx t.by_ - b)
      rw [norm_sub_rev] at h1
      linarith [ht.b_ub, ht.b_err, add_div (t.bub : ℝ) (t.eb : ℝ) (S : ℝ)]
    have h1 : ‖(b - toC t.bx t.by_) * q‖ ≤ ((t.eb : ℝ) * s.qm) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      calc ‖b - toC t.bx t.by_‖ * ‖q‖
          ≤ ((t.eb : ℝ) / S) * ((s.qm : ℝ) / S) :=
            mul_le_mul ht.b_err hq_ub (norm_nonneg _)
              (div_nonneg (int_cast_nn ht.eb_nonneg) hS.le)
        _ = ((t.eb : ℝ) * s.qm) / (S : ℝ) ^ 2 := by ring
    have h2 : ‖toC t.bx t.by_ * (q - toC qx qy)‖ ≤
        (((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ) ^ 2 := by
      rw [norm_mul]
      calc ‖toC t.bx t.by_‖ * ‖q - toC qx qy‖
          ≤ (((t.bub : ℝ) + t.eb) / S) * ((s.dh : ℝ) / S) :=
            mul_le_mul hb0 hq_err (norm_nonneg _)
              (div_nonneg (by exact_mod_cast add_nonneg ht.bub_nonneg ht.eb_nonneg) hS.le)
        _ = (((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ) ^ 2 := by ring
    have h3 : ‖toC t.bx t.by_ * toC qx qy - toC p2.1 p2.2‖ ≤ 1 / (S : ℝ) := cmul_err t.bx t.by_ qx qy
    have htri : ‖b * q - toC p2.1 p2.2‖ ≤
        ((t.eb : ℝ) * s.qm + ((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ) ^ 2 + 1 / (S : ℝ) := by
      rw [hsplit]
      calc ‖(b - toC t.bx t.by_) * q + toC t.bx t.by_ * (q - toC qx qy) +
              (toC t.bx t.by_ * toC qx qy - toC p2.1 p2.2)‖
          ≤ ‖(b - toC t.bx t.by_) * q + toC t.bx t.by_ * (q - toC qx qy)‖ +
              ‖toC t.bx t.by_ * toC qx qy - toC p2.1 p2.2‖ := norm_add_le _ _
        _ ≤ ‖(b - toC t.bx t.by_) * q‖ + ‖toC t.bx t.by_ * (q - toC qx qy)‖ +
              ‖toC t.bx t.by_ * toC qx qy - toC p2.1 p2.2‖ := by
            linarith [norm_add_le ((b - toC t.bx t.by_) * q) (toC t.bx t.by_ * (q - toC qx qy))]
        _ ≤ _ := by
            have := add_div ((t.eb : ℝ) * s.qm) (((t.bub : ℝ) + t.eb) * s.dh) ((S : ℝ) ^ 2)
            linarith
    have hed := int_ediv_real_le (t.eb * s.qm + (t.bub + t.eb) * s.dh)
    have hcast : ((t.eb * s.qm + (t.bub + t.eb) * s.dh : Int) : ℝ) =
        (t.eb : ℝ) * s.qm + ((t.bub : ℝ) + t.eb) * s.dh := by push_cast; ring
    rw [hcast] at hed
    have hdivS : (((t.eb : ℝ) * s.qm + ((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ)) / (S : ℝ) ≤
        ((((t.eb * s.qm + (t.bub + t.eb) * s.dh) / S : Int) : ℝ) + 1) / (S : ℝ) :=
      div_le_div_of_nonneg_right hed hS.le
    push_cast
    have hring1 : ((t.eb : ℝ) * s.qm + ((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ) ^ 2 =
        (((t.eb : ℝ) * s.qm + ((t.bub : ℝ) + t.eb) * s.dh) / (S : ℝ)) / (S : ℝ) := by ring
    have hring2 : ((((t.eb * s.qm + (t.bub + t.eb) * s.dh) / S : Int) : ℝ) + 2) / (S : ℝ) =
        ((((t.eb * s.qm + (t.bub + t.eb) * s.dh) / S : Int) : ℝ) + 1) / (S : ℝ) + 1 / (S : ℝ) := by
      ring
    linarith
  · rw [norm_mul]
    have hmul : ‖b‖ * ‖q‖ ≤ ((t.bub : ℝ) * s.qm) / (S : ℝ) ^ 2 := by
      calc ‖b‖ * ‖q‖
          ≤ ((t.bub : ℝ) / S) * ((s.qm : ℝ) / S) :=
            mul_le_mul ht.b_ub hq_ub (norm_nonneg _)
              (div_nonneg (int_cast_nn ht.bub_nonneg) hS.le)
        _ = ((t.bub : ℝ) * s.qm) / (S : ℝ) ^ 2 := by ring
    have hed := int_ediv_real_le (t.bub * s.qm)
    have hcast : ((t.bub * s.qm : Int) : ℝ) = (t.bub : ℝ) * s.qm := by push_cast; ring
    rw [hcast] at hed
    have hdivS : (((t.bub : ℝ) * s.qm) / (S : ℝ)) / (S : ℝ) ≤
        ((((t.bub * s.qm) / S : Int) : ℝ) + 1) / (S : ℝ) :=
      div_le_div_of_nonneg_right hed hS.le
    push_cast
    have hring1 : ((t.bub : ℝ) * s.qm) / (S : ℝ) ^ 2 =
        (((t.bub : ℝ) * s.qm) / (S : ℝ)) / (S : ℝ) := by ring
    linarith

private lemma child0_ok {s : SubCert} {h : ℝ} (hp : SubParam s h)
    {a b : ℂ} {t : Tile} (ht : TileOk a b t) :
    TileOk a (b * pOf h) (child0 s.hm s.dh s.qm t) := by
  have hst := tile_mul_step hp ht (pOf_norm_le hp) (pOf_approx hp)
  exact ⟨ht.ea_nonneg, hst.1, hst.2.1, ht.a_err, hst.2.2.1, hst.2.2.2⟩

private lemma child1_ok {s : SubCert} {h : ℝ} (hp : SubParam s h)
    {a b : ℂ} {t : Tile} (ht : TileOk a b t) :
    TileOk (a + b) (b * (pOf h - 1)) (child1 s.hm s.dh s.qm t) := by
  have hst := tile_mul_step hp ht (pOf_sub_one_norm_le hp) (pOf_sub_one_approx hp)
  refine ⟨add_nonneg ht.ea_nonneg ht.eb_nonneg, hst.1, hst.2.1, ?_, hst.2.2.1, hst.2.2.2⟩
  dsimp only [child1]
  rw [← toC_add]
  have hsplit : a + b - (toC t.ax t.ay + toC t.bx t.by_) =
      (a - toC t.ax t.ay) + (b - toC t.bx t.by_) := by ring
  rw [hsplit, Int.cast_add, add_div]
  exact (norm_add_le _ _).trans (add_le_add ht.a_err ht.b_err)

private lemma seg_half_step {a b : ℂ} {t : Tile} (ht : TileOk a b t) :
    let bx2 := t.bx / 2
    let by2 := t.by_ / 2
    let eb2 := t.eb / 2 + 2
    let bub2 := t.bub / 2 + 1
    0 ≤ eb2 ∧ 0 ≤ bub2 ∧
    ‖b / 2 - toC bx2 by2‖ ≤ (eb2 : ℝ) / (S : ℝ) ∧
    ‖b / 2‖ ≤ (bub2 : ℝ) / (S : ℝ) := by
  dsimp only
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have heb_nn : 0 ≤ t.eb / 2 + 2 := by
    have : 0 ≤ t.eb / 2 := Int.ediv_nonneg ht.eb_nonneg (by decide)
    omega
  have hbub_nn : 0 ≤ t.bub / 2 + 1 := by
    have : 0 ≤ t.bub / 2 := Int.ediv_nonneg ht.bub_nonneg (by decide)
    omega
  refine ⟨heb_nn, hbub_nn, ?_, ?_⟩
  · have hsplit : b / 2 - toC (t.bx / 2) (t.by_ / 2) =
        (b - toC t.bx t.by_) / 2 + (toC t.bx t.by_ / 2 - toC (t.bx / 2) (t.by_ / 2)) := by ring
    have h1 : ‖(b - toC t.bx t.by_) / 2‖ ≤ ((t.eb : ℝ) / 2) / (S : ℝ) := by
      rw [norm_div, Complex.norm_ofNat]
      calc ‖b - toC t.bx t.by_‖ / 2 ≤ ((t.eb : ℝ) / S) / 2 := by linarith [ht.b_err]
        _ = ((t.eb : ℝ) / 2) / S := by ring
    have h2 : ‖toC t.bx t.by_ / 2 - toC (t.bx / 2) (t.by_ / 2)‖ ≤ 1 / (S : ℝ) := by
      apply norm_le_of_sq_le (div_nonneg zero_le_one hS.le)
      have hrx := int_ediv_two_err t.bx
      have hry := int_ediv_two_err t.by_
      have hre : (toC t.bx t.by_ / 2 - toC (t.bx / 2) (t.by_ / 2)).re =
          ((t.bx : ℝ) / 2 - ((t.bx / 2 : Int) : ℝ)) / (S : ℝ) := by
        simp [toC]; ring
      have him : (toC t.bx t.by_ / 2 - toC (t.bx / 2) (t.by_ / 2)).im =
          ((t.by_ : ℝ) / 2 - ((t.by_ / 2 : Int) : ℝ)) / (S : ℝ) := by
        simp [toC]; ring
      rw [hre, him]
      have hx2 : ((t.bx : ℝ) / 2 - ((t.bx / 2 : Int) : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [hrx.1, hrx.2]
      have hy2 : ((t.by_ : ℝ) / 2 - ((t.by_ / 2 : Int) : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith [hry.1, hry.2]
      have hcalc : (((t.bx : ℝ) / 2 - ((t.bx / 2 : Int) : ℝ)) / S) *
          (((t.bx : ℝ) / 2 - ((t.bx / 2 : Int) : ℝ)) / S) +
          (((t.by_ : ℝ) / 2 - ((t.by_ / 2 : Int) : ℝ)) / S) *
          (((t.by_ : ℝ) / 2 - ((t.by_ / 2 : Int) : ℝ)) / S) =
          (((t.bx : ℝ) / 2 - ((t.bx / 2 : Int) : ℝ)) ^ 2 +
           ((t.by_ : ℝ) / 2 - ((t.by_ / 2 : Int) : ℝ)) ^ 2) / (S : ℝ) ^ 2 := by ring
      rw [hcalc, div_pow, one_pow]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heb_div := (int_ediv_two_err t.eb).2
    have htri := norm_add_le ((b - toC t.bx t.by_) / 2)
      (toC t.bx t.by_ / 2 - toC (t.bx / 2) (t.by_ / 2))
    rw [← hsplit] at htri
    push_cast
    have hle : ((t.eb : ℝ) / 2) / S + 1 / S ≤ (((t.eb / 2 : Int) : ℝ) + 2) / S := by
      have : (t.eb : ℝ) / 2 + 1 ≤ ((t.eb / 2 : Int) : ℝ) + 2 := by linarith
      have := div_le_div_of_nonneg_right this hS.le
      linarith [add_div ((t.eb : ℝ) / 2) 1 (S : ℝ)]
    linarith
  · rw [norm_div, Complex.norm_ofNat]
    have hbub_div := (int_ediv_two_err t.bub).2
    push_cast
    have : (t.bub : ℝ) / 2 ≤ ((t.bub / 2 : Int) : ℝ) + 1 := by linarith
    have := div_le_div_of_nonneg_right this hS.le
    have hcalc : ((t.bub : ℝ) / S) / 2 = ((t.bub : ℝ) / 2) / S := by ring
    linarith [ht.b_ub]

private lemma segLeft_ok {a b : ℂ} {t : Tile} (ht : TileOk a b t) :
    TileOk a (b / 2) (segLeft t) := by
  have hst := seg_half_step ht
  exact ⟨ht.ea_nonneg, hst.1, hst.2.1, ht.a_err, hst.2.2.1, hst.2.2.2⟩

private lemma segRight_ok {a b : ℂ} {t : Tile} (ht : TileOk a b t) :
    TileOk (a + b / 2) (b / 2) (segRight t) := by
  have hst := seg_half_step ht
  refine ⟨add_nonneg ht.ea_nonneg hst.1, hst.1, hst.2.1, ?_, hst.2.2.1, hst.2.2.2⟩
  dsimp only [segRight]
  rw [← toC_add]
  have hsplit : a + b / 2 - (toC t.ax t.ay + toC (t.bx / 2) (t.by_ / 2)) =
      (a - toC t.ax t.ay) + (b / 2 - toC (t.bx / 2) (t.by_ / 2)) := by ring
  rw [hsplit, Int.cast_add, add_div]
  exact (norm_add_le _ _).trans (add_le_add ht.a_err hst.2.2.1)

private noncomputable def evalWord (h : ℝ) (w : List Bool) (z : ℂ) : ℂ :=
  w.foldr (fun b acc => if b then pi1 h acc else pi0 h acc) z

private lemma evalWord_nil (h : ℝ) (z : ℂ) : evalWord h [] z = z := rfl
private lemma evalWord_false (h : ℝ) (w : List Bool) (z : ℂ) :
    evalWord h (false :: w) z = pi0 h (evalWord h w z) := rfl
private lemma evalWord_true (h : ℝ) (w : List Bool) (z : ℂ) :
    evalWord h (true :: w) z = pi1 h (evalWord h w z) := rfl

private noncomputable def wordAffine (h : ℝ) (w : List Bool) : ℂ × ℂ :=
  w.foldl (fun (a, b) bit => if bit then (a + b, b * (pOf h - 1)) else (a, b * pOf h)) (0, 1)

private lemma wordAffine_apply_aux (h : ℝ) (w : List Bool) (a b z : ℂ) :
    let ab := w.foldl
      (fun (p : ℂ × ℂ) bit => if bit then (p.1 + p.2, p.2 * (pOf h - 1)) else (p.1, p.2 * pOf h))
      (a, b)
    ab.1 + ab.2 * z = a + b * evalWord h w z := by
  induction w generalizing a b with
  | nil => simp [evalWord]
  | cons bit rest ih =>
      cases bit
      · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
        rw [ih a (b * pOf h), evalWord_false]
        simp only [pi0]; ring
      · simp only [List.foldl_cons, ↓reduceIte]
        rw [ih (a + b) (b * (pOf h - 1)), evalWord_true]
        simp only [pi1]; ring

private lemma wordAffine_apply (h : ℝ) (w : List Bool) (z : ℂ) :
    (wordAffine h w).1 + (wordAffine h w).2 * z = evalWord h w z := by
  have h1 := wordAffine_apply_aux h w 0 1 z
  dsimp only at h1
  simpa [wordAffine] using h1

private lemma wordTile_ok_aux {s : SubCert} {h : ℝ} (hp : SubParam s h)
    (w : List Bool) (a b : ℂ) (t : Tile) (ht : TileOk a b t) :
    let ab := w.foldl
      (fun (p : ℂ × ℂ) bit => if bit then (p.1 + p.2, p.2 * (pOf h - 1)) else (p.1, p.2 * pOf h))
      (a, b)
    TileOk ab.1 ab.2
      (w.foldl (fun t bit => if bit then child1 s.hm s.dh s.qm t else child0 s.hm s.dh s.qm t) t) := by
  induction w generalizing a b t with
  | nil => exact ht
  | cons bit rest ih =>
      cases bit
      · exact ih a (b * pOf h) (child0 s.hm s.dh s.qm t) (child0_ok hp ht)
      · exact ih (a + b) (b * (pOf h - 1)) (child1 s.hm s.dh s.qm t) (child1_ok hp ht)

private lemma wordTile_ok {s : SubCert} {h : ℝ} (hp : SubParam s h) (w : List Bool) :
    TileOk (wordAffine h w).1 (wordAffine h w).2 (wordTile s.hm s.dh s.qm w) :=
  wordTile_ok_aux hp w 0 1 idTile idTile_ok

private lemma tileBall_encloses_gen {a b z : ℂ} {t : Tile} (ht : TileOk a b t)
    {cx cy cub rk : Int} (hcub : 0 ≤ cub) (hrk : 0 ≤ rk)
    (hc_norm : ‖toC cx cy‖ ≤ (cub : ℝ) / (S : ℝ))
    (hz : ‖z - toC cx cy‖ ≤ (rk : ℝ) / (S : ℝ)) :
    let (mx, my) := cmul t.bx t.by_ cx cy
    let rad := t.ea + (t.eb * cub + t.bub * rk) / S + 2
    0 ≤ rad ∧ ‖(a + b * z) - toC (t.ax + mx) (t.ay + my)‖ ≤ (rad : ℝ) / (S : ℝ) := by
  dsimp only
  set m := cmul t.bx t.by_ cx cy
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hnum : 0 ≤ t.eb * cub + t.bub * rk :=
    add_nonneg (mul_nonneg ht.eb_nonneg hcub) (mul_nonneg ht.bub_nonneg hrk)
  have hrad_nn : 0 ≤ t.ea + (t.eb * cub + t.bub * rk) / S + 2 := by
    have : 0 ≤ (t.eb * cub + t.bub * rk) / S := Int.ediv_nonneg hnum (by decide)
    have := ht.ea_nonneg
    omega
  refine ⟨hrad_nn, ?_⟩
  rw [← toC_add]
  have hsplit : a + b * z - (toC t.ax t.ay + toC m.1 m.2) =
      (a - toC t.ax t.ay) + (b - toC t.bx t.by_) * toC cx cy +
      (toC t.bx t.by_ * toC cx cy - toC m.1 m.2) + b * (z - toC cx cy) := by ring
  rw [hsplit]
  have h1 : ‖(b - toC t.bx t.by_) * toC cx cy‖ ≤ ((t.eb : ℝ) * cub) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    calc ‖b - toC t.bx t.by_‖ * ‖toC cx cy‖
        ≤ ((t.eb : ℝ) / S) * ((cub : ℝ) / S) :=
          mul_le_mul ht.b_err hc_norm (norm_nonneg _)
            (div_nonneg (int_cast_nn ht.eb_nonneg) hS.le)
      _ = ((t.eb : ℝ) * cub) / (S : ℝ) ^ 2 := by ring
  have h2 : ‖toC t.bx t.by_ * toC cx cy - toC m.1 m.2‖ ≤ 1 / (S : ℝ) := cmul_err t.bx t.by_ cx cy
  have h3 : ‖b * (z - toC cx cy)‖ ≤ ((t.bub : ℝ) * rk) / (S : ℝ) ^ 2 := by
    rw [norm_mul]
    calc ‖b‖ * ‖z - toC cx cy‖
        ≤ ((t.bub : ℝ) / S) * ((rk : ℝ) / S) :=
          mul_le_mul ht.b_ub hz (norm_nonneg _)
            (div_nonneg (int_cast_nn ht.bub_nonneg) hS.le)
      _ = ((t.bub : ℝ) * rk) / (S : ℝ) ^ 2 := by ring
  have htri : ‖(a - toC t.ax t.ay) + (b - toC t.bx t.by_) * toC cx cy +
        (toC t.bx t.by_ * toC cx cy - toC m.1 m.2) + b * (z - toC cx cy)‖ ≤
      (t.ea : ℝ) / S + ((t.eb : ℝ) * cub + (t.bub : ℝ) * rk) / (S : ℝ) ^ 2 + 1 / S := by
    have t1 := norm_add_le ((a - toC t.ax t.ay) + (b - toC t.bx t.by_) * toC cx cy +
      (toC t.bx t.by_ * toC cx cy - toC m.1 m.2)) (b * (z - toC cx cy))
    have t2 := norm_add_le ((a - toC t.ax t.ay) + (b - toC t.bx t.by_) * toC cx cy)
      (toC t.bx t.by_ * toC cx cy - toC m.1 m.2)
    have t3 := norm_add_le (a - toC t.ax t.ay) ((b - toC t.bx t.by_) * toC cx cy)
    have hadd := add_div ((t.eb : ℝ) * cub) ((t.bub : ℝ) * rk) ((S : ℝ) ^ 2)
    linarith [ht.a_err]
  have hed := int_ediv_real_le (t.eb * cub + t.bub * rk)
  have hcast : ((t.eb * cub + t.bub * rk : Int) : ℝ) = (t.eb : ℝ) * cub + (t.bub : ℝ) * rk := by
    push_cast; ring
  rw [hcast] at hed
  have hdivS : (((t.eb : ℝ) * cub + (t.bub : ℝ) * rk) / S) / S ≤
      ((((t.eb * cub + t.bub * rk) / S : Int) : ℝ) + 1) / S :=
    div_le_div_of_nonneg_right hed hS.le
  push_cast
  have hr1 : ((t.eb : ℝ) * cub + (t.bub : ℝ) * rk) / (S : ℝ) ^ 2 =
      (((t.eb : ℝ) * cub + (t.bub : ℝ) * rk) / S) / S := by ring
  have hr2 : ((t.ea : ℝ) + (((t.eb * cub + t.bub * rk) / S : Int) : ℝ) + 2) / S =
      (t.ea : ℝ) / S + ((((t.eb * cub + t.bub * rk) / S : Int) : ℝ) + 1) / S + 1 / S := by ring
  linarith

private lemma segment_01_ball {z : ℂ} (hz : z ∈ segment ℝ (0 : ℂ) 1) :
    ‖z - toC HALF_S 0‖ ≤ (HALF_S : ℝ) / (S : ℝ) := by
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hHS : (HALF_S : ℝ) / (S : ℝ) = 1 / 2 := by norm_num [S, HALF_S]
  apply norm_le_of_sq_le (div_nonneg (by norm_num [HALF_S]) hS.le)
  have hre : ((1 - t) • (0 : ℂ) + t • (1 : ℂ) - toC HALF_S 0).re = t - 1 / 2 := by
    simp [Complex.real_smul, toC, hHS]
  have him : ((1 - t) • (0 : ℂ) + t • (1 : ℂ) - toC HALF_S 0).im = 0 := by
    simp [Complex.real_smul, toC]
  rw [hre, him, hHS]
  nlinarith

private lemma diskInsideB_sound {R x y r : Int} {w : ℂ} (_hr : 0 ≤ r)
    (hcheck : diskInsideB R (x, y, r) = true)
    (hw : ‖w - toC x y‖ ≤ (r : ℝ) / (S : ℝ)) :
    ‖w - toC CX CY‖ ≤ (R : ℝ) / (S : ℝ) := by
  dsimp only [diskInsideB] at hcheck
  by_cases hgt : r > R
  · simp [hgt] at hcheck
  · simp only [hgt, ↓reduceIte, decide_eq_true_eq] at hcheck
    have hle : r ≤ R := by omega
    have hdiff : ‖toC x y - toC CX CY‖ ≤ ((R - r : Int) : ℝ) / (S : ℝ) := by
      rw [toC_sub]
      exact norm_toC_le_of_int_sq (by omega) hcheck
    have htri : ‖w - toC CX CY‖ ≤ ‖w - toC x y‖ + ‖toC x y - toC CX CY‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - toC x y) (toC x y - toC CX CY)
    push_cast at hdiff
    have : (r : ℝ) / S + ((R : ℝ) - (r : ℝ)) / S = (R : ℝ) / S := by ring
    linarith

private lemma U_subset_B {s : SubCert} {h : ℝ} (hp : SubParam s h)
    (h0 : diskInsideB s.R (tileBall s.R .iter (child0 s.hm s.dh s.qm idTile)) = true)
    (h1 : diskInsideB s.R (tileBall s.R .iter (child1 s.hm s.dh s.qm idTile)) = true) :
    ∀ (m : ℕ) (z : ℂ), z ∈ U h m → ‖z - toC CX CY‖ ≤ (s.R : ℝ) / (S : ℝ)
  | 0, z, hz => by
      have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
      dsimp only [U] at hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h0B : ‖(0 : ℂ) - toC CX CY‖ ≤ (s.R : ℝ) / (S : ℝ) := by
        rw [zero_sub, norm_neg]
        have hc := norm_toC_le_of_int_sq (by decide : (0 : Int) ≤ C_UB) hp.cub_sq
        have hle : (C_UB : ℝ) / S ≤ (s.R : ℝ) / S :=
          div_le_div_of_nonneg_right (by exact_mod_cast hp.cub_le_R) hS.le
        exact hc.trans hle
      have h1B : ‖(1 : ℂ) - toC CX CY‖ ≤ (s.R : ℝ) / (S : ℝ) := by
        have heq : (1 : ℂ) - toC CX CY = -(toC (CX - S) CY) := by
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, toC, Int.cast_sub]
            field_simp [hS.ne']
            ring
          · simp [toC]
        rw [heq, norm_neg]
        have hc := norm_toC_le_of_int_sq (by decide : (0 : Int) ≤ C1_UB) hp.c1ub_sq
        have hle : (C1_UB : ℝ) / S ≤ (s.R : ℝ) / S :=
          div_le_div_of_nonneg_right (by exact_mod_cast hp.c1ub_le_R) hS.le
        exact hc.trans hle
      have hcomb : (1 - t) • (0 : ℂ) + t • (1 : ℂ) - toC CX CY =
          (1 - t) • ((0 : ℂ) - toC CX CY) + t • ((1 : ℂ) - toC CX CY) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hcomb]
      calc ‖(1 - t) • ((0 : ℂ) - toC CX CY) + t • ((1 : ℂ) - toC CX CY)‖
          ≤ ‖(1 - t) • ((0 : ℂ) - toC CX CY)‖ + ‖t • ((1 : ℂ) - toC CX CY)‖ := norm_add_le _ _
        _ = (1 - t) * ‖(0 : ℂ) - toC CX CY‖ + t * ‖(1 : ℂ) - toC CX CY‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * ((s.R : ℝ) / S) + t * ((s.R : ℝ) / S) := by nlinarith
        _ = (s.R : ℝ) / S := by ring
  | m + 1, z, hz => by
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hwB := U_subset_B hp h0 h1 m w hw
        have ht0 : TileOk 0 (pOf h) (child0 s.hm s.dh s.qm idTile) := by
          simpa using child0_ok hp idTile_ok
        have hc_norm : ‖toC CX CY‖ ≤ (C_UB : ℝ) / (S : ℝ) :=
          norm_toC_le_of_int_sq (by decide) hp.cub_sq
        have hball := tileBall_encloses_gen ht0 (by decide) hp.R_pos.le hc_norm hwB
        have hpi : 0 + pOf h * w = pi0 h w := by simp [pi0]
        rw [hpi] at hball
        exact diskInsideB_sound hball.1 h0 hball.2
      · have hwB := U_subset_B hp h0 h1 m w hw
        have ht1 : TileOk 1 (pOf h - 1) (child1 s.hm s.dh s.qm idTile) := by
          simpa using child1_ok hp idTile_ok
        have hc_norm : ‖toC CX CY‖ ≤ (C_UB : ℝ) / (S : ℝ) :=
          norm_toC_le_of_int_sq (by decide) hp.cub_sq
        have hball := tileBall_encloses_gen ht1 (by decide) hp.R_pos.le hc_norm hwB
        exact diskInsideB_sound hball.1 h1 hball.2

private noncomputable def evalKind (h : ℝ) (k : Kind) (m : ℕ) : Set ℂ :=
  match k with
  | .iter => U h m
  | .seg => segment ℝ (0 : ℂ) 1

private lemma disksDisjoint_sound {x1 y1 r1 x2 y2 r2 : Int} {z : ℂ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hdisj : disksDisjoint (x1, y1, r1) (x2, y2, r2) = true)
    (h1 : ‖z - toC x1 y1‖ ≤ (r1 : ℝ) / (S : ℝ))
    (h2 : ‖z - toC x2 y2‖ ≤ (r2 : ℝ) / (S : ℝ)) : False := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hgt : (r1 + r2) * (r1 + r2) < (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) := by
    dsimp only [disksDisjoint] at hdisj
    simpa using hdisj
  have hgtR : ((r1 : ℝ) + r2) ^ 2 < ((x1 : ℝ) - x2) ^ 2 + ((y1 : ℝ) - y2) ^ 2 := by
    have : ((r1 + r2 : Int) : ℝ) * ((r1 + r2 : Int) : ℝ) <
        ((x1 - x2 : Int) : ℝ) * ((x1 - x2 : Int) : ℝ) +
        ((y1 - y2 : Int) : ℝ) * ((y1 - y2 : Int) : ℝ) := by exact_mod_cast hgt
    push_cast at this
    nlinarith
  have hdist : ‖toC x1 y1 - toC x2 y2‖ ≤ ((r1 : ℝ) + r2) / (S : ℝ) := by
    have htri : ‖toC x1 y1 - toC x2 y2‖ ≤ ‖toC x1 y1 - z‖ + ‖z - toC x2 y2‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (toC x1 y1 - z) (z - toC x2 y2)
    rw [norm_sub_rev (toC x1 y1) z] at htri
    have hadd := add_div (r1 : ℝ) (r2 : ℝ) (S : ℝ)
    linarith
  have hsq : ‖toC x1 y1 - toC x2 y2‖ ^ 2 ≤ (((r1 : ℝ) + r2) / (S : ℝ)) ^ 2 := by
    have hnn : 0 ≤ ((r1 : ℝ) + r2) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast add_nonneg hr1 hr2) hS.le
    nlinarith [norm_nonneg (toC x1 y1 - toC x2 y2)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toC_sub] at hsq
  simp only [toC, Int.cast_sub] at hsq
  have hcalc : (((x1 : ℝ) - x2) / S) * (((x1 : ℝ) - x2) / S) +
      (((y1 : ℝ) - y2) / S) * (((y1 : ℝ) - y2) / S) =
      (((x1 : ℝ) - x2) ^ 2 + ((y1 : ℝ) - y2) ^ 2) / (S : ℝ) ^ 2 := by ring
  rw [hcalc, div_pow] at hsq
  have hle : ((x1 : ℝ) - x2) ^ 2 + ((y1 : ℝ) - y2) ^ 2 ≤ ((r1 : ℝ) + r2) ^ 2 := by
    have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
    exact (div_le_div_iff_of_pos_right hS2).mp hsq
  linarith

private lemma segment_01_split :
    segment ℝ (0 : ℂ) 1 =
      ((fun z => z / 2) '' segment ℝ (0 : ℂ) 1) ∪
      ((fun z => (1 : ℂ) / 2 + z / 2) '' segment ℝ (0 : ℂ) 1) := by
  ext z
  simp only [Set.mem_union, Set.mem_image, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases hhalf : t ≤ 1 / 2
    · left
      refine ⟨(2 * t : ℂ), ⟨2 * t, ⟨by linarith, by linarith⟩, by simp [Complex.real_smul]⟩, ?_⟩
      simp [Complex.real_smul]
    · right
      refine ⟨((2 * t - 1 : ℝ) : ℂ),
        ⟨2 * t - 1, ⟨by linarith, by linarith⟩, by simp [Complex.real_smul]⟩, ?_⟩
      simp [Complex.real_smul]; ring
  · rintro (⟨w, ⟨s, ⟨hs0, hs1⟩, rfl⟩, rfl⟩ | ⟨w, ⟨s, ⟨hs0, hs1⟩, rfl⟩, rfl⟩)
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp [Complex.real_smul]
    · refine ⟨(1 + s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp [Complex.real_smul]; ring

private lemma checkTree_sound {s : SubCert} {h : ℝ} (hp : SubParam s h)
    (hB : ∀ (m : ℕ) (z : ℂ), z ∈ U h m → ‖z - toC CX CY‖ ≤ (s.R : ℝ) / (S : ℝ))
    (tr : Tree) :
    ∀ {k1 k2 : Kind} {a1 b1 a2 b2 : ℂ} {t1 t2 : Tile},
      TileOk a1 b1 t1 → TileOk a2 b2 t2 →
      checkTree s.hm s.dh s.qm s.R k1 k2 t1 t2 tr = true →
      ∀ m1 m2 : ℕ,
        Disjoint ((fun z => a1 + b1 * z) '' evalKind h k1 m1)
          ((fun z => a2 + b2 * z) '' evalKind h k2 m2) := by
  induction tr with
  | leaf =>
      intro k1 k2 a1 b1 a2 b2 t1 t2 ht1 ht2 hchk m1 m2
      rw [Set.disjoint_left]
      rintro w ⟨z1, hz1, rfl⟩ ⟨z2, hz2, heq⟩
      dsimp only at heq
      have hball1 : 0 ≤ (tileBall s.R k1 t1).2.2 ∧
          ‖(a1 + b1 * z1) - toC (tileBall s.R k1 t1).1 (tileBall s.R k1 t1).2.1‖ ≤
            ((tileBall s.R k1 t1).2.2 : ℝ) / (S : ℝ) := by
        cases k1 with
        | iter =>
            exact tileBall_encloses_gen ht1 (by decide) hp.R_pos.le
              (norm_toC_le_of_int_sq (by decide) hp.cub_sq) (hB m1 z1 hz1)
        | seg =>
            have hhalf_norm : ‖toC HALF_S 0‖ ≤ (HALF_S : ℝ) / (S : ℝ) :=
              norm_toC_le_of_int_sq (by decide) (by decide)
            exact tileBall_encloses_gen ht1 (by decide) (by decide) hhalf_norm (segment_01_ball hz1)
      have hball2 : 0 ≤ (tileBall s.R k2 t2).2.2 ∧
          ‖(a2 + b2 * z2) - toC (tileBall s.R k2 t2).1 (tileBall s.R k2 t2).2.1‖ ≤
            ((tileBall s.R k2 t2).2.2 : ℝ) / (S : ℝ) := by
        cases k2 with
        | iter =>
            exact tileBall_encloses_gen ht2 (by decide) hp.R_pos.le
              (norm_toC_le_of_int_sq (by decide) hp.cub_sq) (hB m2 z2 hz2)
        | seg =>
            have hhalf_norm : ‖toC HALF_S 0‖ ≤ (HALF_S : ℝ) / (S : ℝ) :=
              norm_toC_le_of_int_sq (by decide) (by decide)
            exact tileBall_encloses_gen ht2 (by decide) (by decide) hhalf_norm (segment_01_ball hz2)
      rw [heq] at hball2
      exact disksDisjoint_sound hball1.1 hball2.1 hchk hball1.2 hball2.2
  | sIL base t0 t1' ihB ih0 ih1 =>
      intro k1 k2 a1 b1 a2 b2 t1 t2 ht1 ht2 hchk m1 m2
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, hbase⟩, hc0⟩, hc1⟩
      cases m1 with
      | zero => exact ihB ht1 ht2 hbase 0 m2
      | succ m1' =>
          simp only [evalKind, U, Set.image_union, Set.disjoint_union_left]
          constructor
          · have h0 := ih0 (child0_ok hp ht1) ht2 hc0 m1' m2
            have heq : (fun z => a1 + b1 * pi0 h z) = (fun z => a1 + (b1 * pOf h) * z) := by
              ext z; simp only [pi0]; ring
            rw [Set.image_image, heq]
            exact h0
          · have h1 := ih1 (child1_ok hp ht1) ht2 hc1 m1' m2
            have heq : (fun z => a1 + b1 * pi1 h z) = (fun z => (a1 + b1) + (b1 * (pOf h - 1)) * z) := by
              ext z; simp only [pi1]; ring
            rw [Set.image_image, heq]
            exact h1
  | sIR base t0 t1' ihB ih0 ih1 =>
      intro k1 k2 a1 b1 a2 b2 t1 t2 ht1 ht2 hchk m1 m2
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, hbase⟩, hc0⟩, hc1⟩
      cases m2 with
      | zero => exact ihB ht1 ht2 hbase m1 0
      | succ m2' =>
          simp only [evalKind, U, Set.image_union, Set.disjoint_union_right]
          constructor
          · have h0 := ih0 ht1 (child0_ok hp ht2) hc0 m1 m2'
            have heq : (fun z => a2 + b2 * pi0 h z) = (fun z => a2 + (b2 * pOf h) * z) := by
              ext z; simp only [pi0]; ring
            rw [Set.image_image, heq]
            exact h0
          · have h1 := ih1 ht1 (child1_ok hp ht2) hc1 m1 m2'
            have heq : (fun z => a2 + b2 * pi1 h z) = (fun z => (a2 + b2) + (b2 * (pOf h - 1)) * z) := by
              ext z; simp only [pi1]; ring
            rw [Set.image_image, heq]
            exact h1
  | sSL t0 t1' ih0 ih1 =>
      intro k1 k2 a1 b1 a2 b2 t1 t2 ht1 ht2 hchk m1 m2
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨rfl, hc0⟩, hc1⟩
      change Disjoint ((fun z => a1 + b1 * z) '' segment ℝ (0 : ℂ) 1)
        ((fun z => a2 + b2 * z) '' evalKind h k2 m2)
      rw [segment_01_split, Set.image_union, Set.disjoint_union_left]
      constructor
      · have h0 := ih0 (segLeft_ok ht1) ht2 hc0 m1 m2
        have heq : (fun z => a1 + b1 * (z / 2)) = (fun z => a1 + (b1 / 2) * z) := by ext z; ring
        rw [Set.image_image, heq]
        exact h0
      · have h1 := ih1 (segRight_ok ht1) ht2 hc1 m1 m2
        have heq : (fun z => a1 + b1 * ((1 : ℂ) / 2 + z / 2)) =
            (fun z => (a1 + b1 / 2) + (b1 / 2) * z) := by ext z; ring
        rw [Set.image_image, heq]
        exact h1
  | sSR t0 t1' ih0 ih1 =>
      intro k1 k2 a1 b1 a2 b2 t1 t2 ht1 ht2 hchk m1 m2
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨rfl, hc0⟩, hc1⟩
      change Disjoint ((fun z => a1 + b1 * z) '' evalKind h k1 m1)
        ((fun z => a2 + b2 * z) '' segment ℝ (0 : ℂ) 1)
      rw [segment_01_split, Set.image_union, Set.disjoint_union_right]
      constructor
      · have h0 := ih0 ht1 (segLeft_ok ht2) hc0 m1 m2
        have heq : (fun z => a2 + b2 * (z / 2)) = (fun z => a2 + (b2 / 2) * z) := by ext z; ring
        rw [Set.image_image, heq]
        exact h0
      · have h1 := ih1 ht1 (segRight_ok ht2) hc1 m1 m2
        have heq : (fun z => a2 + b2 * ((1 : ℂ) / 2 + z / 2)) =
            (fun z => (a2 + b2 / 2) + (b2 / 2) * z) := by ext z; ring
        rw [Set.image_image, heq]
        exact h1

private lemma checkObligs_sound {s : SubCert} {h : ℝ} (hp : SubParam s h)
    (hB : ∀ (m : ℕ) (z : ℂ), z ∈ U h m → ‖z - toC CX CY‖ ≤ (s.R : ℝ) / (S : ℝ))
    (os : List (Kind × List Bool × Kind × List Bool)) (ts : List Tree)
    (hchk : checkObligs s.hm s.dh s.qm s.R os ts = true) :
    ∀ ob ∈ os, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2) := by
  induction os generalizing ts with
  | nil => intro _ hmem; simp at hmem
  | cons ob rest ih =>
      cases ts with
      | nil => simp [checkObligs] at hchk
      | cons tr ts' =>
          rcases ob with ⟨k1, w1, k2, w2⟩
          simp only [checkObligs, Bool.and_eq_true] at hchk
          intro ob' hmem m1 m2
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · have hdisj := checkTree_sound hp hB tr (wordTile_ok hp w1) (wordTile_ok hp w2) hchk.1 m1 m2
            have hw1 : (fun z => (wordAffine h w1).1 + (wordAffine h w1).2 * z) = evalWord h w1 :=
              funext (wordAffine_apply h w1)
            have hw2 : (fun z => (wordAffine h w2).1 + (wordAffine h w2).2 * z) = evalWord h w2 :=
              funext (wordAffine_apply h w2)
            rwa [hw1, hw2] at hdisj
          · exact ih ts' hchk.2 ob' hmem' m1 m2

private lemma checkSub_obligs {s : SubCert} {h : ℝ}
    (hchk : checkSub s = true)
    (hlo : (s.ha : ℝ) / (S : ℝ) ≤ h) (hhi : h ≤ (s.hb : ℝ) / (S : ℝ)) :
    ∀ ob ∈ obligations, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2) := by
  unfold checkSub at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have hp : SubParam s h :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hlo, hhi⟩
  exact checkObligs_sound hp (U_subset_B hp h13 h14) obligations s.trees h15
def allSubs : List SubCert := [
  ⟨380842, 399182, 390012, 9170, 658957, 882097, [
    .leaf,
    (.sIR .leaf .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR .leaf .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf) .leaf)) (.sIR (.sSR .leaf (.sIL (.sSR .leaf .leaf) .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf))) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSR .leaf .leaf) (.sIR (.sSL .leaf .leaf) (.sSL .leaf .leaf) (.sSL .leaf .leaf)) (.sIR (.sSL .leaf .leaf) .leaf (.sIR (.sSL .leaf .leaf) (.sSL .leaf .leaf) (.sSL .leaf .leaf)))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf (.sSR .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf) (.sIR .leaf (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf)))) .leaf) (.sIR (.sIL .leaf (.sSR .leaf (.sIL .leaf .leaf .leaf)) .leaf) .leaf (.sIL .leaf (.sIR (.sSR (.sIL .leaf .leaf .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf))) .leaf) .leaf)))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    .leaf,
    (.sIR .leaf .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨399182, 408352, 403767, 4585, 664552, 882776, [
    .leaf,
    (.sIR .leaf .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    .leaf,
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) (.sIR (.sSR .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIR .leaf (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) .leaf (.sIR .leaf .leaf .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf .leaf)),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    .leaf
  ]⟩,
  ⟨408352, 417522, 412937, 4585, 670226, 891739, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    .leaf,
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR .leaf .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf) .leaf)) (.sIR (.sIL (.sSR .leaf .leaf) .leaf (.sSR .leaf .leaf)) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) (.sSL .leaf .leaf)) (.sIR .leaf .leaf .leaf) (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf .leaf .leaf))) .leaf))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf .leaf .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    .leaf
  ]⟩,
  ⟨417522, 426692, 422107, 4585, 675977, 901290, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf (.sIR .leaf .leaf (.sIL (.sIR .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf) .leaf) (.sIL .leaf .leaf .leaf) .leaf))) (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR .leaf .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf .leaf .leaf) .leaf)) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) .leaf (.sSR .leaf (.sIL .leaf .leaf .leaf))) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf .leaf .leaf) .leaf) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨426692, 435862, 431277, 4585, 681802, 911458, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR (.sIL .leaf .leaf (.sSR .leaf .leaf)) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL (.sIR .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf)))) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) .leaf .leaf) (.sIL .leaf .leaf .leaf))) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) (.sSR .leaf .leaf) (.sSR .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf))) (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf))) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf) (.sIR (.sIL .leaf (.sSR .leaf .leaf) .leaf) (.sIL .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf)))) (.sIR .leaf .leaf .leaf)) (.sIL .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIR .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) .leaf))) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf (.sIR .leaf .leaf .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨435862, 440447, 438154, 2293, 684742, 912813, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf .leaf),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL (.sIR .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf .leaf .leaf)))) (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf .leaf .leaf) .leaf .leaf) .leaf)) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) .leaf (.sSR .leaf (.sIL .leaf .leaf .leaf))) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf .leaf .leaf) .leaf) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf .leaf .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    .leaf
  ]⟩,
  ⟨440447, 445032, 442739, 2293, 687701, 918293, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf)),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR (.sIL .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL (.sIR .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf)))) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) .leaf .leaf) (.sIL .leaf .leaf .leaf))) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) (.sSR .leaf .leaf) (.sSR .leaf (.sIL .leaf .leaf .leaf))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) .leaf) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf (.sIR .leaf .leaf .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨445032, 449617, 447324, 2293, 690677, 923942, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf)),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR (.sIL .leaf .leaf (.sSR .leaf .leaf)) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL (.sIR (.sSL .leaf .leaf) .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR (.sIL .leaf .leaf .leaf) .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) .leaf)))) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) (.sIR .leaf .leaf .leaf))) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf .leaf .leaf))) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) (.sSR .leaf .leaf) (.sSR .leaf (.sIL .leaf (.sSR .leaf .leaf) .leaf))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))) (.sIR .leaf .leaf .leaf)) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL (.sIR .leaf .leaf .leaf) (.sIR .leaf .leaf .leaf) .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf .leaf))) (.sIR .leaf .leaf .leaf)) (.sIL .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨449617, 451909, 450763, 1146, 692171, 924828, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf)),
    (.sIL .leaf (.sIR .leaf .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR (.sIL .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL (.sIR .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR (.sIL .leaf .leaf .leaf) .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf)))) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf .leaf .leaf))) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) (.sSR .leaf .leaf) (.sSR .leaf (.sIL .leaf .leaf .leaf))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf (.sIR .leaf .leaf .leaf) (.sIR .leaf .leaf .leaf)) .leaf) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩,
  ⟨451909, 454202, 453055, 1147, 693670, 927760, [
    .leaf,
    (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIL .leaf .leaf .leaf)),
    (.sIL .leaf (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf)) .leaf),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR (.sIL .leaf .leaf (.sSR .leaf .leaf)) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) .leaf .leaf) .leaf (.sIR (.sIL .leaf (.sIL .leaf (.sSR (.sIL .leaf .leaf .leaf) .leaf) .leaf) .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) .leaf) .leaf)))) (.sIR (.sIL .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf (.sIL .leaf .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf (.sIR .leaf (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)))),
    (.sIR (.sSR .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) .leaf (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR .leaf (.sSL .leaf .leaf) .leaf) (.sIR .leaf .leaf .leaf) .leaf) (.sIL .leaf .leaf .leaf))) (.sIR (.sIL (.sSR .leaf (.sSL .leaf .leaf)) (.sSR .leaf .leaf) (.sSR .leaf (.sIL .leaf .leaf .leaf))) (.sIR .leaf .leaf .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL (.sIR (.sSL .leaf .leaf) (.sSL (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))) .leaf) (.sSL .leaf .leaf)) (.sIR .leaf (.sIL (.sIR .leaf .leaf .leaf) (.sIR .leaf .leaf .leaf) .leaf) .leaf) (.sIR (.sIL .leaf .leaf .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf (.sIR .leaf .leaf .leaf))) .leaf) (.sIL .leaf (.sIR .leaf .leaf (.sIL .leaf .leaf .leaf)) .leaf))) (.sIL .leaf .leaf .leaf)))),
    (.sIR .leaf .leaf (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf))),
    (.sIR .leaf .leaf .leaf),
    .leaf,
    (.sIR .leaf (.sIR .leaf .leaf (.sSL .leaf .leaf)) (.sIR .leaf .leaf (.sSL .leaf .leaf))),
    (.sIR .leaf (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)) (.sIR (.sSR .leaf .leaf) .leaf (.sIR .leaf (.sSL .leaf (.sIR .leaf (.sIR .leaf .leaf .leaf) .leaf)) .leaf))),
    (.sIR .leaf .leaf (.sIR .leaf .leaf .leaf)),
    (.sIR .leaf .leaf .leaf)
  ]⟩
]

def checkAllSubs : Bool := allSubs.all checkSub

private lemma allSubs_ok : checkAllSubs = true := by decide

private def coversRange (lo hi : Int) : List SubCert → Bool
  | [] => false
  | [s] => decide (s.ha ≤ lo) && decide (hi ≤ s.hb)
  | s1 :: s2 :: rest =>
      decide (s1.ha ≤ lo) && decide (s1.ha ≤ s1.hb) && coversRange s1.hb hi (s2 :: rest)

private lemma allSubs_covers : coversRange 380842 454202 allSubs = true := by decide

private lemma exists_sub_of_covers {lo hi : Int} {subs : List SubCert} {h : ℝ}
    (hcov : coversRange lo hi subs = true)
    (hall : subs.all checkSub = true)
    (hlo : (lo : ℝ) / (S : ℝ) ≤ h) (hhi : h ≤ (hi : ℝ) / (S : ℝ)) :
    ∃ s ∈ subs, checkSub s = true ∧ (s.ha : ℝ) / (S : ℝ) ≤ h ∧ h ≤ (s.hb : ℝ) / (S : ℝ) := by
  induction subs generalizing lo with
  | nil => simp [coversRange] at hcov
  | cons s1 rest ih =>
      cases rest with
      | nil =>
          simp only [coversRange, Bool.and_eq_true, decide_eq_true_eq] at hcov
          simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
          have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
          refine ⟨s1, List.mem_cons_self, hall, ?_, ?_⟩
          · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcov.1) hS.le) hlo
          · exact le_trans hhi (div_le_div_of_nonneg_right (by exact_mod_cast hcov.2) hS.le)
      | cons s2 rest' =>
          simp only [coversRange, Bool.and_eq_true, decide_eq_true_eq] at hcov
          rw [List.all_cons, Bool.and_eq_true] at hall
          have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
          by_cases hle : h ≤ (s1.hb : ℝ) / (S : ℝ)
          · refine ⟨s1, List.mem_cons_self, hall.1, ?_, hle⟩
            exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcov.1.1) hS.le) hlo
          · have hge : (s1.hb : ℝ) / (S : ℝ) ≤ h := le_of_not_ge hle
            rcases ih hcov.2 hall.2 hge with ⟨s, hs, hcs, hsl, hsh⟩
            exact ⟨s, List.mem_cons_of_mem s1 hs, hcs, hsl, hsh⟩

private lemma all_obligs_hold {h : ℝ}
    (hlo : (380842 : ℝ) / 1048576 ≤ h) (hhi : h ≤ (454202 : ℝ) / 1048576) :
    ∀ ob ∈ obligations, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2) := by
  have hlo' : ((380842 : Int) : ℝ) / (S : ℝ) ≤ h := by simpa [S] using hlo
  have hhi' : h ≤ ((454202 : Int) : ℝ) / (S : ℝ) := by simpa [S] using hhi
  rcases exists_sub_of_covers allSubs_covers allSubs_ok hlo' hhi' with ⟨s, _, hcs, hsl, hsh⟩
  exact checkSub_obligs hcs hsl hsh

private lemma disjoint_of_shiftP {h : ℝ} (r : ℕ) {X Y : Set ℂ}
    (hXY : Disjoint X Y) : Disjoint (shiftP h r '' X) (shiftP h r '' Y) :=
  Set.disjoint_image_of_injective (shiftP_injective h r) hXY

private lemma eval_010d_eq (h : ℝ) (r d : ℕ) (X : Set ℂ) :
    pi0 h '' (pi1 h '' ((pi0 h)^[r + d] '' X)) =
      shiftP h r '' (pi0 h '' (pi1 h '' ((pi0 h)^[d] '' X))) := by
  simp only [Set.image_image]
  congr 1; ext z
  exact pi0_pi1_pi0_iter h r d z

private lemma eval_110d_eq (h : ℝ) (r d : ℕ) (X : Set ℂ) :
    pi1 h '' (pi1 h '' ((pi0 h)^[r + d] '' X)) =
      shiftP h r '' (pi1 h '' (pi1 h '' ((pi0 h)^[d] '' X))) := by
  simp only [Set.image_image]
  congr 1; ext z
  exact pi1_pi1_pi0_iter h r d z

private lemma evalWord_image_nil (h : ℝ) (X : Set ℂ) : evalWord h [] '' X = X := by
  exact Set.image_id X

private lemma evalWord_image_false (h : ℝ) (w : List Bool) (X : Set ℂ) :
    evalWord h (false :: w) '' X = pi0 h '' (evalWord h w '' X) := by
  rw [Set.image_image]; rfl

private lemma evalWord_image_true (h : ℝ) (w : List Bool) (X : Set ℂ) :
    evalWord h (true :: w) '' X = pi1 h '' (evalWord h w '' X) := by
  rw [Set.image_image]; rfl

private lemma cross_disjoint_B_B {h : ℝ}
    (hob : ∀ ob ∈ obligations, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2))
    (k l m1 m2 : ℕ) :
    Disjoint (pi0 h '' (pi1 h '' ((pi0 h)^[k] '' (pi1 h '' U h m1))))
      (pi1 h '' (pi1 h '' ((pi0 h)^[l] '' (pi1 h '' U h m2)))) := by
  by_cases hkl : k ≤ l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hL : pi0 h '' (pi1 h '' ((pi0 h)^[k] '' (pi1 h '' U h m1))) =
        shiftP h k '' (evalWord h [false, true, true] '' evalKind h .iter m1) := by
      have h0 := eval_010d_eq h k 0 (pi1 h '' U h m1)
      simp only [Nat.add_zero, Function.iterate_zero, Set.image_id] at h0
      rw [h0]
      simp only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind]
    rw [hL, eval_110d_eq h k d (pi1 h '' U h m2)]
    apply disjoint_of_shiftP k
    cases d with
    | zero =>
        have hR : pi1 h '' (pi1 h '' ((pi0 h)^[0] '' (pi1 h '' U h m2))) =
            evalWord h [true, true, true] '' evalKind h .iter m2 := by
          simp only [Function.iterate_zero, Set.image_id,
            evalWord_image_true, evalWord_image_nil, evalKind]
        rw [hR]
        exact hob (.iter, [false, true, true], .iter, [true, true, true])
          (by simp [obligations]) m1 m2
    | succ d' =>
        have h1 : pi1 h '' U h m2 ⊆ U h (m2 + 1) := Set.subset_union_right
        have h2 : (pi0 h)^[d'] '' (pi1 h '' U h m2) ⊆ U h (m2 + 1 + d') :=
          (Set.image_mono h1).trans (pi0_iter_U_subset h d' (m2 + 1))
        have h3 : (pi0 h)^[d' + 1] '' (pi1 h '' U h m2) =
            pi0 h '' ((pi0 h)^[d'] '' (pi1 h '' U h m2)) := by
          rw [Function.iterate_succ', Set.image_comp]
        have hsub : pi1 h '' (pi1 h '' ((pi0 h)^[d' + 1] '' (pi1 h '' U h m2))) ⊆
            evalWord h [true, true, false] '' evalKind h .iter (m2 + 1 + d') := by
          rw [h3, evalWord_image_true, evalWord_image_true, evalWord_image_false,
            evalWord_image_nil]
          exact Set.image_mono (Set.image_mono (Set.image_mono h2))
        exact (hob (.iter, [false, true, true], .iter, [true, true, false])
          (by simp [obligations]) m1 (m2 + 1 + d')).mono_right hsub
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hkl))
    have hd : 1 ≤ d := by omega
    have hR : pi1 h '' (pi1 h '' ((pi0 h)^[l] '' (pi1 h '' U h m2))) =
        shiftP h l '' (evalWord h [true, true, true] '' evalKind h .iter m2) := by
      have h0 := eval_110d_eq h l 0 (pi1 h '' U h m2)
      simp only [Nat.add_zero, Function.iterate_zero, Set.image_id] at h0
      rw [h0]
      simp only [evalWord_image_true, evalWord_image_nil, evalKind]
    rw [eval_010d_eq h l d (pi1 h '' U h m1), hR]
    apply disjoint_of_shiftP l
    match d, hd with
    | 1, _ =>
        have hob' := hob (.iter, [false, true, false, true], .iter, [true, true, true])
          (by simp [obligations]) m1 m2
        simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
          Function.iterate_one] using hob'
    | 2, _ =>
        have hob' := hob (.iter, [false, true, false, false, true], .iter, [true, true, true])
          (by simp [obligations]) m1 m2
        simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
          Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
    | 3, _ =>
        have hob' := hob (.iter, [false, true, false, false, false, true], .iter, [true, true, true])
          (by simp [obligations]) m1 m2
        simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
          Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
    | 4, _ =>
        have hob' := hob (.iter, [false, true, false, false, false, false, true], .iter, [true, true, true])
          (by simp [obligations]) m1 m2
        simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
          Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
    | d' + 5, _ =>
        have h1 : pi1 h '' U h m1 ⊆ U h (m1 + 1) := Set.subset_union_right
        have h2 : (pi0 h)^[d'] '' (pi1 h '' U h m1) ⊆ U h (m1 + 1 + d') :=
          (Set.image_mono h1).trans (pi0_iter_U_subset h d' (m1 + 1))
        have h3 : (pi0 h)^[d' + 5] '' (pi1 h '' U h m1) =
            pi0 h '' (pi0 h '' (pi0 h '' (pi0 h '' (pi0 h '' ((pi0 h)^[d'] '' (pi1 h '' U h m1)))))) := by
          simp only [Function.iterate_succ', Set.image_comp]
        have hsub : pi0 h '' (pi1 h '' ((pi0 h)^[d' + 5] '' (pi1 h '' U h m1))) ⊆
            evalWord h [false, true, false, false, false, false, false] '' evalKind h .iter (m1 + 1 + d') := by
          rw [h3, evalWord_image_false, evalWord_image_true, evalWord_image_false,
            evalWord_image_false, evalWord_image_false, evalWord_image_false,
            evalWord_image_false, evalWord_image_nil]
          exact Set.image_mono (Set.image_mono (Set.image_mono (Set.image_mono
            (Set.image_mono (Set.image_mono (Set.image_mono h2))))))
        exact (hob (.iter, [false, true, false, false, false, false, false], .iter, [true, true, true])
          (by simp [obligations]) (m1 + 1 + d') m2).mono_left hsub

private lemma cross_disjoint_B_C {h : ℝ}
    (hob : ∀ ob ∈ obligations, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2))
    {k m m1 : ℕ} (hkm : k < m) :
    Disjoint (pi0 h '' (pi1 h '' ((pi0 h)^[k] '' (pi1 h '' U h m1))))
      (pi1 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkm)
  have hm : k + 1 + d = k + (d + 1) := by omega
  rw [hm]
  have hL : pi0 h '' (pi1 h '' ((pi0 h)^[k] '' (pi1 h '' U h m1))) =
      shiftP h k '' (evalWord h [false, true, true] '' evalKind h .iter m1) := by
    have h0 := eval_010d_eq h k 0 (pi1 h '' U h m1)
    simp only [Nat.add_zero, Function.iterate_zero, Set.image_id] at h0
    rw [h0]
    simp only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind]
  rw [hL, eval_110d_eq h k (d + 1) (segment ℝ (0 : ℂ) 1)]
  apply disjoint_of_shiftP k
  have h2 : (pi0 h)^[d] '' segment ℝ (0 : ℂ) 1 ⊆ U h d := by
    simpa [U] using pi0_iter_U_subset h d 0
  have h3 : (pi0 h)^[d + 1] '' segment ℝ (0 : ℂ) 1 =
      pi0 h '' ((pi0 h)^[d] '' segment ℝ (0 : ℂ) 1) := by
    rw [Function.iterate_succ', Set.image_comp]
  have hsub : pi1 h '' (pi1 h '' ((pi0 h)^[d + 1] '' segment ℝ (0 : ℂ) 1)) ⊆
      evalWord h [true, true, false] '' evalKind h .iter d := by
    rw [h3, evalWord_image_true, evalWord_image_true, evalWord_image_false, evalWord_image_nil]
    exact Set.image_mono (Set.image_mono (Set.image_mono h2))
  exact (hob (.iter, [false, true, true], .iter, [true, true, false])
    (by simp [obligations]) m1 d).mono_right hsub

private lemma cross_disjoint_C_B {h : ℝ}
    (hob : ∀ ob ∈ obligations, ∀ m1 m2 : ℕ,
      Disjoint (evalWord h ob.2.1 '' evalKind h ob.1 m1)
        (evalWord h ob.2.2.2 '' evalKind h ob.2.2.1 m2))
    {l m m2 : ℕ} (hlm : l < m) :
    Disjoint (pi0 h '' (pi1 h '' ((pi0 h)^[m] '' segment ℝ (0 : ℂ) 1)))
      (pi1 h '' (pi1 h '' ((pi0 h)^[l] '' (pi1 h '' U h m2)))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlm)
  have hd : 1 ≤ d := by omega
  have hR : pi1 h '' (pi1 h '' ((pi0 h)^[l] '' (pi1 h '' U h m2))) =
      shiftP h l '' (evalWord h [true, true, true] '' evalKind h .iter m2) := by
    have h0 := eval_110d_eq h l 0 (pi1 h '' U h m2)
    simp only [Nat.add_zero, Function.iterate_zero, Set.image_id] at h0
    rw [h0]
    simp only [evalWord_image_true, evalWord_image_nil, evalKind]
  rw [eval_010d_eq h l d (segment ℝ (0 : ℂ) 1), hR]
  apply disjoint_of_shiftP l
  match d, hd with
  | 1, _ =>
      have hob' := hob (.seg, [false, true, false], .iter, [true, true, true])
        (by simp [obligations]) 0 m2
      simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
        Function.iterate_one] using hob'
  | 2, _ =>
      have hob' := hob (.seg, [false, true, false, false], .iter, [true, true, true])
        (by simp [obligations]) 0 m2
      simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
        Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
  | 3, _ =>
      have hob' := hob (.seg, [false, true, false, false, false], .iter, [true, true, true])
        (by simp [obligations]) 0 m2
      simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
        Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
  | 4, _ =>
      have hob' := hob (.seg, [false, true, false, false, false, false], .iter, [true, true, true])
        (by simp [obligations]) 0 m2
      simpa only [evalWord_image_false, evalWord_image_true, evalWord_image_nil, evalKind,
        Function.iterate_succ', Set.image_comp, Function.iterate_zero, Set.image_id] using hob'
  | d' + 5, _ =>
      have h2 : (pi0 h)^[d'] '' segment ℝ (0 : ℂ) 1 ⊆ U h d' := by
        simpa [U] using pi0_iter_U_subset h d' 0
      have h3 : (pi0 h)^[d' + 5] '' segment ℝ (0 : ℂ) 1 =
          pi0 h '' (pi0 h '' (pi0 h '' (pi0 h '' (pi0 h '' ((pi0 h)^[d'] '' segment ℝ (0 : ℂ) 1))))) := by
        simp only [Function.iterate_succ', Set.image_comp]
      have hsub : pi0 h '' (pi1 h '' ((pi0 h)^[d' + 5] '' segment ℝ (0 : ℂ) 1)) ⊆
          evalWord h [false, true, false, false, false, false, false] '' evalKind h .iter d' := by
        rw [h3, evalWord_image_false, evalWord_image_true, evalWord_image_false,
          evalWord_image_false, evalWord_image_false, evalWord_image_false,
          evalWord_image_false, evalWord_image_nil]
        exact Set.image_mono (Set.image_mono (Set.image_mono (Set.image_mono
          (Set.image_mono (Set.image_mono (Set.image_mono h2))))))
      exact (hob (.iter, [false, true, false, false, false, false, false], .iter, [true, true, true])
        (by simp [obligations]) d' m2).mono_left hsub

private lemma avoidsEdges_edgeList {α : ℝ}
    (hlo : (98195 : ℝ) / 1000 * Real.pi / 180 ≤ α) (hhi : α ≤ 108 * Real.pi / 180) :
    ∀ n : ℕ, AvoidsEdges (edgeList α n) := by
  have hb := h_bounds hlo hhi
  have hob := all_obligs_hold hb.1 hb.2
  intro n
  induction n with
  | zero =>
      intro i j hij
      have hi := i.isLt; have hj := j.isLt
      simp [edgeList] at hi hj; omega
  | succ n ih =>
      cases n with
      | zero =>
          intro i j hij
          have hi_lt : i.val < 2 := by simpa [edgeList_length] using i.isLt
          have hj_lt : j.val < 2 := by simpa [edgeList_length] using j.isLt
          have hij_val : i.val < j.val := hij
          have hi0 : i.val = 0 := by omega
          have hj1 : j.val = 1 := by omega
          have h1 : edgeList α 1 = [(0, pOf (hOf α)), (pOf (hOf α), 1)] := by
            rw [edgeList_succ_ifs α 0]
            simp [edgeList, mapEdge, revEdges, revEdge, pi0, pi1]
          have he : (edgeList α 1).get i = (0, pOf (hOf α)) := by
            simp [List.get_eq_getElem, h1, hi0]
          have hf : (edgeList α 1).get j = (pOf (hOf α), 1) := by
            simp [List.get_eq_getElem, h1, hj1]
          dsimp only
          rw [he, hf, if_pos (by omega)]
          exact level1_inter (hOf α)
      | succ m =>
          rw [edgeList_succ_ifs α (m + 1)]
          have hpi0 : AvoidsEdges ((edgeList α (m + 1)).map (mapEdge (pi0 (hOf α)))) := by
            have hfn : (fun z => (0 : ℂ) + pOf (hOf α) * z) = pi0 (hOf α) := by ext z; simp [pi0]
            have hres := avoidsEdges_map_affine (a := 0) (b := pOf (hOf α)) (pOf_ne_zero (hOf α)) ih
            rwa [hfn] at hres
          have hpi1 : AvoidsEdges (revEdges ((edgeList α (m + 1)).map (mapEdge (pi1 (hOf α))))) :=
            avoidsEdges_revEdges (isChain_map (pi1 (hOf α)) (edgeList_isChain α (m + 1)))
              (avoidsEdges_map_affine (a := 1) (b := pOf (hOf α) - 1) (pOf_sub_one_ne_zero (hOf α)) ih)
          apply avoidsEdges_append hpi0 hpi1
          intro i j
          have hi_lt : i.val < (edgeList α (m + 1)).length := by simpa using i.isLt
          have hj_lt : j.val < (edgeList α (m + 1)).length := by
            simpa [revEdges_length, List.length_map] using j.isLt
          let i' : Fin (edgeList α (m + 1)).length := ⟨i.val, hi_lt⟩
          let j' : Fin (edgeList α (m + 1)).length :=
            ⟨(edgeList α (m + 1)).length - 1 - j.val, by omega⟩
          have he : ((edgeList α (m + 1)).map (mapEdge (pi0 (hOf α)))).get i =
              mapEdge (pi0 (hOf α)) ((edgeList α (m + 1)).get i') := by simp [i']
          have hf : (revEdges ((edgeList α (m + 1)).map (mapEdge (pi1 (hOf α))))).get j =
              revEdge (mapEdge (pi1 (hOf α)) ((edgeList α (m + 1)).get j')) := by
            rw [List.get_eq_getElem, revEdges_getElem]
            simp only [List.length_map, List.getElem_map, List.get_eq_getElem, j']
          dsimp only
          rw [he, hf]
          dsimp only [mapEdge, revEdge]
          rw [segment_pi0,
            segment_symm ℝ (pi1 (hOf α) ((edgeList α (m + 1)).get j').2)
              (pi1 (hOf α) ((edgeList α (m + 1)).get j').1),
            segment_pi1]
          have hpeelL := peel_from_right α m i'
          have hpeelR := peel_from_right α m j'
          dsimp only at hpeelL hpeelR
          by_cases hseam : i.val + 1 = ((edgeList α (m + 1)).map (mapEdge (pi0 (hOf α)))).length ∧ j.val = 0
          · rw [if_pos hseam]
            have hi_last : i'.val + 1 = (edgeList α (m + 1)).length := by simpa [i'] using hseam.1
            have hj_last : j'.val + 1 = (edgeList α (m + 1)).length := by
              show (edgeList α (m + 1)).length - 1 - j.val + 1 = (edgeList α (m + 1)).length
              have hpos : 0 < (edgeList α (m + 1)).length := by rw [edgeList_length]; positivity
              omega
            rw [hpeelL.1 hi_last, hpeelR.1 hj_last, seam_inter (hOf α) m]
            have hlast := (edgeList_first_last α (m + 1)).2
            have hi_eq : ((edgeList α (m + 1)).get i').2 =
                ((edgeList α (m + 1))[(edgeList α (m + 1)).length - 1]'(by
                  rw [edgeList_length]; exact Nat.sub_lt (by positivity) Nat.one_pos)).2 := by
              simp only [List.get_eq_getElem]
              congr 2; omega
            rw [hi_eq, hlast]
            simp [pi0]
          · rw [if_neg hseam]
            rw [← Set.disjoint_iff_inter_eq_empty]
            by_cases hi_last : i'.val + 1 = (edgeList α (m + 1)).length
            · have hj_not : j'.val + 1 ≠ (edgeList α (m + 1)).length := by
                intro hjl
                apply hseam
                refine ⟨by simpa [i'] using hi_last, ?_⟩
                have : j'.val = (edgeList α (m + 1)).length - 1 - j.val := rfl
                omega
              rw [hpeelL.1 hi_last]
              rcases hpeelR.2 hj_not with hR0 | ⟨l, hlm, hR1⟩
              · have h0 : (pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1 ⊆ U (hOf α) m := by
                  simpa [U] using pi0_iter_U_subset (hOf α) m 0
                have hLsub : pi0 (hOf α) '' (pi1 (hOf α) '' ((pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1)) ⊆
                    evalWord (hOf α) [false, true] '' evalKind (hOf α) .iter m := by
                  rw [evalWord_image_false, evalWord_image_true, evalWord_image_nil]
                  exact Set.image_mono (Set.image_mono h0)
                have hRsub : pi1 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get j').1
                    ((edgeList α (m + 1)).get j').2 ⊆
                    evalWord (hOf α) [true, false] '' evalKind (hOf α) .iter m := by
                  rw [evalWord_image_true, evalWord_image_false, evalWord_image_nil]
                  exact Set.image_mono hR0
                exact (hob (.iter, [false, true], .iter, [true, false])
                  (by simp [obligations]) m m).mono hLsub hRsub
              · exact (cross_disjoint_C_B hob hlm).mono_right (Set.image_mono hR1)
            · rcases hpeelL.2 hi_last with hL0 | ⟨k, hkm, hL1⟩
              · have hLsub : pi0 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get i').1
                    ((edgeList α (m + 1)).get i').2 ⊆
                    evalWord (hOf α) [false, false] '' evalKind (hOf α) .iter m := by
                  rw [evalWord_image_false, evalWord_image_false, evalWord_image_nil]
                  exact Set.image_mono hL0
                by_cases hj_last : j'.val + 1 = (edgeList α (m + 1)).length
                · rw [hpeelR.1 hj_last]
                  have h0 : (pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1 ⊆ U (hOf α) m := by
                    simpa [U] using pi0_iter_U_subset (hOf α) m 0
                  have hRsub : pi1 (hOf α) '' (pi1 (hOf α) '' ((pi0 (hOf α))^[m] '' segment ℝ (0 : ℂ) 1)) ⊆
                      evalWord (hOf α) [true, true] '' evalKind (hOf α) .iter m := by
                    rw [evalWord_image_true, evalWord_image_true, evalWord_image_nil]
                    exact Set.image_mono (Set.image_mono h0)
                  exact (hob (.iter, [false, false], .iter, [true, true])
                    (by simp [obligations]) m m).mono hLsub hRsub
                · rcases hpeelR.2 hj_last with hR0 | ⟨l, hlm, hR1⟩
                  · have hRsub : pi1 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get j').1
                        ((edgeList α (m + 1)).get j').2 ⊆
                        evalWord (hOf α) [true, false] '' evalKind (hOf α) .iter m := by
                      rw [evalWord_image_true, evalWord_image_false, evalWord_image_nil]
                      exact Set.image_mono hR0
                    exact (hob (.iter, [false, false], .iter, [true, false])
                      (by simp [obligations]) m m).mono hLsub hRsub
                  · have h1 : pi1 (hOf α) '' U (hOf α) (m - 1 - l) ⊆ U (hOf α) (m - 1 - l + 1) :=
                      Set.subset_union_right
                    have h2 : (pi0 (hOf α))^[l] '' (pi1 (hOf α) '' U (hOf α) (m - 1 - l)) ⊆
                        U (hOf α) (m - 1 - l + 1 + l) :=
                      (Set.image_mono h1).trans (pi0_iter_U_subset (hOf α) l (m - 1 - l + 1))
                    have hRsub : pi1 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get j').1
                        ((edgeList α (m + 1)).get j').2 ⊆
                        evalWord (hOf α) [true, true] '' evalKind (hOf α) .iter (m - 1 - l + 1 + l) := by
                      rw [evalWord_image_true, evalWord_image_true, evalWord_image_nil]
                      exact Set.image_mono (hR1.trans (Set.image_mono h2))
                    exact (hob (.iter, [false, false], .iter, [true, true])
                      (by simp [obligations]) m (m - 1 - l + 1 + l)).mono hLsub hRsub
              · by_cases hj_last : j'.val + 1 = (edgeList α (m + 1)).length
                · rw [hpeelR.1 hj_last]
                  exact (cross_disjoint_B_C hob hkm).mono_left (Set.image_mono hL1)
                · rcases hpeelR.2 hj_last with hR0 | ⟨l, hlm, hR1⟩
                  · have h1 : pi1 (hOf α) '' U (hOf α) (m - 1 - k) ⊆ U (hOf α) (m - 1 - k + 1) :=
                      Set.subset_union_right
                    have h2 : (pi0 (hOf α))^[k] '' (pi1 (hOf α) '' U (hOf α) (m - 1 - k)) ⊆
                        U (hOf α) (m - 1 - k + 1 + k) :=
                      (Set.image_mono h1).trans (pi0_iter_U_subset (hOf α) k (m - 1 - k + 1))
                    have hLsub : pi0 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get i').1
                        ((edgeList α (m + 1)).get i').2 ⊆
                        evalWord (hOf α) [false, true] '' evalKind (hOf α) .iter (m - 1 - k + 1 + k) := by
                      rw [evalWord_image_false, evalWord_image_true, evalWord_image_nil]
                      exact Set.image_mono (hL1.trans (Set.image_mono h2))
                    have hRsub : pi1 (hOf α) '' segment ℝ ((edgeList α (m + 1)).get j').1
                        ((edgeList α (m + 1)).get j').2 ⊆
                        evalWord (hOf α) [true, false] '' evalKind (hOf α) .iter m := by
                      rw [evalWord_image_true, evalWord_image_false, evalWord_image_nil]
                      exact Set.image_mono hR0
                    exact (hob (.iter, [false, true], .iter, [true, false])
                      (by simp [obligations]) (m - 1 - k + 1 + k) m).mono hLsub hRsub
                  · exact (cross_disjoint_B_B hob k l (m - 1 - k) (m - 1 - l)).mono
                      (Set.image_mono hL1) (Set.image_mono hR1)

theorem dragon_avoids_intersections :
    ∀ (α : ℝ) (n : ℕ),
      (98195 : ℝ) / 1000 * Real.pi / 180 ≤ α → α ≤ 108 * Real.pi / 180 →
      OMA.S_arxiv_2601_00727.AvoidsIntersections (OMA.S_arxiv_2601_00727.vertices α n) := by
  intro α n hlo hhi
  change AvoidsEdges (adjEdges (OMA.S_arxiv_2601_00727.vertices α n))
  rw [adjEdges_vertices α n]
  exact avoidsEdges_edgeList hlo hhi n

end DragonProof2601

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00727.main :=
  DragonProof2601.dragon_avoids_intersections
