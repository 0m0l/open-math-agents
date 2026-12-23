import OMAStatements.S_mo_514729
import Mathlib

-- Credit: @SantaDemolisher
-- Finite representative weights at each fixed stage and half of the bias interval.
namespace OMA.R_mo_514729_R2
open OMA.S_mo_514729
open scoped BigOperators

theorem mass_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) (i : ℕ) (hi : i < a n) :
    mass a p n i = mass a (1-p) n (a n - 1 - i) := by
  induction n generalizing i with
  | zero =>
    rw [h0] at hi ⊢
    interval_cases i <;> norm_num [mass] <;> ring
  | succ n ih =>
    let w := a n
    let N := a (n+1)
    let d := N-w
    let j := N-1-i
    change i<N at hi
    have hw : w ≤ N := ha (Nat.le_succ n)
    have hj : j<N := by dsimp [j]; omega
    have e₁ : (if i<w then mass a p n i else 0) =
        (if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0) := by
      by_cases h : i<w
      · have hjd : d ≤ j := by dsimp [d,j]; omega
        have hid : j-d=w-1-i := by dsimp [d,j]; omega
        simp only [h, hjd, hj, and_self, if_true, hid]
        exact ih _ h
      · have hjd : ¬ d ≤ j := by dsimp [d,j]; omega
        simp [h,hjd]
    have e₂ : (if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
        (if j<w then mass a (1-p) n j else 0) := by
      by_cases h : d ≤ i
      · have hwj : j<w := by dsimp [d,j] at *; omega
        have hwi : i-d<w := by dsimp [d] at *; omega
        have heq : w-1-(i-d)=j := by dsimp [d,j] at *; omega
        simp only [h,hi,hwj,and_self,if_true]
        simpa only [← heq] using ih (i-d) hwi
      · have hwj : ¬ j<w := by dsimp [d,j] at *; omega
        simp [h,hwj]
    change p*(if i<w then mass a p n i else 0) +
        (1-p)*(if d ≤ i ∧ i<N then mass a p n (i-d) else 0) =
      (1-p)*(if j<w then mass a (1-p) n j else 0) +
        (1-(1-p))*(if d ≤ j ∧ j<N then mass a (1-p) n (j-d) else 0)
    rw [e₁,e₂]
    ring

theorem entropy_reflection {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) (p : ℝ) : entropy a n p = entropy a n (1-p) := by
  unfold entropy
  congr 1
  let f (i : ℕ) := mass a (1-p) n i * Real.log (mass a (1-p) n i)
  calc
    _ = ∑ i ∈ Finset.range (a n), f (a n-1-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mass_reflection ha h0 n p i (Finset.mem_range.mp hi)]
    _ = _ := Finset.sum_range_reflect f (a n)

private theorem symmetric_concave_iff (f : ℝ → ℝ) (symm : ∀ p, f p = f (1-p)) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) f ↔
      ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) f ∧ MonotoneOn f (Set.Icc (0:ℝ) (1/2)) := by
  constructor
  · intro h
    refine ⟨h.subset (fun _ hx => ⟨hx.1, by linarith [hx.2]⟩) (convex_Icc _ _),?_⟩
    intro x hx y hy hxy
    have hmin := h.min_le_of_mem_Icc (x:=x) (y:=1-x) (z:=y)
      ⟨hx.1,by linarith [hx.2]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩
      ⟨hxy,by linarith [hx.2,hy.2]⟩
    simpa only [← symm x,min_self] using hmin
  · rintro ⟨hc,hm⟩
    let g (x : ℝ) := min x (1-x)
    have inhalf (x : ℝ) (hx : x ∈ Set.Icc 0 1) : g x ∈ Set.Icc 0 (1/2) := by
      constructor
      · exact le_min hx.1 (sub_nonneg.mpr hx.2)
      · dsimp [g]; by_cases h : x ≤ 1/2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
    have fg (x : ℝ) : f (g x)=f x := by
      dsimp [g]
      rcases le_total x (1-x) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, ← symm x]
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    let z := a*x+b*y
    have hz : z ∈ Set.Icc 0 1 := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
    have hq : a*g x+b*g y ∈ Set.Icc 0 (1/2) :=
      (convex_Icc (0:ℝ) (1/2)) (inhalf x hx) (inhalf y hy) ha hb hab
    have hh : a*g x+b*g y ≤ g z := by
      apply le_min
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      · have h' := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x (1-x)) ha)
          (mul_le_mul_of_nonneg_left (min_le_right y (1-y)) hb)
        dsimp only [g,z]
        nlinarith only [h',hab]
    calc
      _ = a*f (g x)+b*f (g y) := by rw [fg,fg]
      _ ≤ f (a*g x+b*g y) := hc.2 (inhalf x hx) (inhalf y hy) ha hb hab
      _ ≤ f (g z) := hm hq (inhalf z hz) hh
      _ = _ := fg z

/-- The full conjecture for any fixed stage is equivalent to concavity and
monotonic increase on the left half of the bias interval. -/
theorem entropy_concave_iff_left {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n : ℕ) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (entropy a n) ↔
      ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) (entropy a n) ∧
      MonotoneOn (entropy a n) (Set.Icc (0:ℝ) (1/2)) :=
  symmetric_concave_iff _ (entropy_reflection ha h0 n)

private theorem positive_or_absent_if (q : Prop) [Decidable q] {f : ℝ → ℝ}
    (hf : ((fun (g : ℝ → ℝ) => (∀ p, g p = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < g p)) f) : ((fun (g : ℝ → ℝ) => (∀ p, g p = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < g p)) (fun p => if q then f p else 0) := by
  by_cases h : q
  · simpa [h] using hf
  · left; simp [h]

private theorem positive_or_absent_merge {f g : ℝ → ℝ}
    (hf : ((fun (g : ℝ → ℝ) => (∀ p, g p = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < g p)) f) (hg : ((fun (g : ℝ → ℝ) => (∀ p, g p = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < g p)) g) :
    ((fun (g : ℝ → ℝ) => (∀ p, g p = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < g p)) (fun p => p * f p + (1-p) * g p) := by
  rcases hf with h₁ | h₁ <;> rcases hg with h₂ | h₂
  · left; intro p; simp [h₁,h₂]
  · right; intro p hp; simp [h₁]; exact mul_pos (sub_pos.mpr hp.2) (h₂ p hp)
  · right; intro p hp; simp [h₂]; exact mul_pos hp.1 (h₁ p hp)
  · right; intro p hp
    exact add_pos (mul_pos hp.1 (h₁ p hp)) (mul_pos (sub_pos.mpr hp.2) (h₂ p hp))

/-- A given output bin is either unreachable at every bias, or has positive
mass at every interior bias. -/
theorem mass_support_constant (a : ℕ → ℕ) (n i : ℕ) :
    (∀ p, mass a p n i = 0) ∨ ∀ p ∈ Set.Ioo 0 1, 0 < mass a p n i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=0
    · right; intro p hp; simpa [mass,h] using hp.1
    · by_cases h' : i=1
      · right; intro p hp; simpa [mass,h,h'] using sub_pos.mpr hp.2
      · left; intro p; simp [mass,h,h']
  | succ n ih =>
    apply positive_or_absent_merge
    · exact positive_or_absent_if _ (ih i)
    · exact positive_or_absent_if _ (ih _)

theorem mass_differentiable (a : ℕ → ℕ) (n i : ℕ) :
    Differentiable ℝ (fun p => mass a p n i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = 0 <;> by_cases h' : i = 1 <;> simp [mass,h,h'] <;> fun_prop
  | succ n ih =>
    by_cases h : i < a n <;> by_cases h' : a (n+1)-a n ≤ i ∧ i < a (n+1) <;>
      simp only [mass,h,h',and_self,if_true,if_false] <;> fun_prop (disch := exact ih _)

/-- The nonsmooth behavior of x log x at zero does not affect differentiability
for interior biases because unreachable cells vanish identically. -/
theorem entropy_differentiable_inside (a : ℕ → ℕ) (n : ℕ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : DifferentiableAt ℝ (entropy a n) p := by
  have term (i : ℕ) : DifferentiableAt ℝ
      (fun q => mass a q n i * Real.log (mass a q n i)) p := by
    rcases mass_support_constant a n i with absent | positive
    · simp [absent]
    · have h := (mass_differentiable a n i) p
      exact h.mul (h.log (positive p hp).ne')
  unfold entropy
  fun_prop (disch := exact term _)

theorem entropy_center_derivative {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2) (n : ℕ) :
    HasDerivAt (entropy a n) 0 (1/2) := by
  let c : ℝ := 1/2
  have hc : 1-c=c := by norm_num [c]
  have hf := (entropy_differentiable_inside a n (p:=c) (by norm_num [c])).hasDerivAt
  have hf' : HasDerivAt (entropy a n) (deriv (entropy a n) c) (1-c) := by rw [hc]; exact hf
  have hd := hf'.comp c ((hasDerivAt_id' c).const_sub 1)
  have heq : (entropy a n) ∘ (fun x : ℝ => 1-x) = entropy a n := by
    funext x
    exact (entropy_reflection ha h0 n x).symm
  change HasDerivAt ((entropy a n) ∘ (fun x : ℝ => 1-x)) (_ * _) c at hd
  rw [heq] at hd
  have hu := hf.unique hd
  have hz : deriv (entropy a n) c = 0 := by linarith only [hu]
  simpa only [hz] using hf

/-- It suffices to prove concavity on half the bias interval, with no
additional monotonicity or endpoint assumptions. -/
theorem entropy_concave_iff_half {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2) (n : ℕ) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (entropy a n) ↔
      ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) (entropy a n) := by
  rw [entropy_concave_iff_left ha h0 n]
  refine ⟨And.left, fun hc => ⟨hc,?_⟩⟩
  intro x hx y hy hxy
  have hc' : (1/2:ℝ) ∈ Set.Icc 0 (1/2) := by norm_num
  have hmax : entropy a n x ≤ entropy a n (1/2) := by
    rcases hx.2.eq_or_lt with he | hl
    · rw [he]
    · apply (slope_nonneg_iff_of_le hl.le).mp
      exact hc.le_slope_of_hasDerivAt hx hc' hl (entropy_center_derivative ha h0 n)
  have hmin := hc.min_le_of_mem_Icc hx hc' (show y ∈ Set.Icc x (1/2) from ⟨hxy,hy.2⟩)
  rwa [min_eq_left hmax] at hmin


/-- At a fixed stage the half-interval test needs only bounded weight lists. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
    a n ≤ 2 + 3*n*n.factorial →
    ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) (entropy a n)

/-- A bounded representative preserves every additive statistic of the nonzero
bin masses for every bias. It may permute the bins and remove unused bins. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
    ∃ b : ℕ → ℕ, StrictMono b ∧ b 0 = 2 ∧ b n ≤ 2 + 3*n*n.factorial ∧
      ∀ (p : ℝ) (f : ℝ → ℝ), f 0 = 0 →
        (∑ i ∈ Finset.range (a n), f (mass a p n i)) =
         ∑ i ∈ Finset.range (b n), f (mass b p n i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  intro finiteCases represent a inc start n
  obtain ⟨b,bi,b0,bound,stat⟩ := represent a inc start n
  have same : entropy a n = entropy b n := by
    funext p
    exact congrArg Neg.neg (stat p (fun t => t*Real.log t) (by simp))
  apply (entropy_concave_iff_half inc.monotone start n).mpr
  rw [same]
  exact finiteCases b bi b0 n bound

end OMA.R_mo_514729_R2
