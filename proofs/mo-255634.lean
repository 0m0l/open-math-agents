import OMAStatements.S_mo_255634

/-! A counterexample at p = 2. Signed factorial shifts control the row moduli of a Luxemburg norm. The finite input-to-output maps admit witness blocks, and their operator-norm limit fails each witness bound on a basis row. -/

noncomputable section


namespace OMA.P_mo_255634

open Filter Set Real OMA.S_mo_255634
open scoped Topology BigOperators

lemma ellPNorm_two (a : ℕ →₀ ℝ) :
    ellPNorm 2 a = Real.sqrt (a.sum fun _ c => c ^ (2 : ℕ)) := by
  rw [ellPNorm, Real.sqrt_eq_rpow]
  congr 1
  apply Finsupp.sum_congr
  intro n hn
  norm_num [Real.rpow_two, sq_abs]

lemma ellPNorm_two_smul (r : ℝ) (a : ℕ →₀ ℝ) :
    ellPNorm 2 (r • a) = |r| * ellPNorm 2 a := by
  rw [ellPNorm_two, ellPNorm_two]
  have hs : (r • a).sum (fun _ c => c ^ (2 : ℕ)) =
      r ^ (2 : ℕ) * a.sum (fun _ c => c ^ (2 : ℕ)) := by
    simp_rw [Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_subset Finsupp.support_smul]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finsupp.smul_apply, smul_eq_mul, mul_pow]
    · intro n hn hna
      rw [Finsupp.notMem_support_iff.mp hna, zero_pow (by decide : 2 ≠ 0)]
  rw [hs, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

def combine {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (a : ℕ →₀ ℝ) : E :=
  a.sum fun n c => c • x n

lemma combine_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ℕ → E) (r : ℝ) (a : ℕ →₀ ℝ) :
    combine x (r • a) = r • combine x a := by
  simp_rw [combine, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset Finsupp.support_smul]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Finsupp.smul_apply, ← mul_smul, smul_eq_mul]
  · intro n hn hna
    rw [Finsupp.notMem_support_iff.mp hna, zero_smul]

/-- A witness test using only coefficient vectors of Euclidean norm one. -/
lemma excluded_of_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E}
    (test : ∀ C : ℝ, 0 < C → ∃ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ a : ℕ →₀ ℝ, ellPNorm 2 a = 1 →
        ‖combine x a‖ ≤ C → η ≤ ‖combine (fun n => T (x n)) a‖) :
    T ∉ AInfty 2 E := by
  rintro ⟨C, hC, hT⟩
  obtain ⟨x, hx, η, hη, htest⟩ := test C hC
  obtain ⟨a, haT, haX⟩ := hT x hx η hη
  have hpos : 0 < ellPNorm 2 a :=
    pos_of_mul_pos_right (norm_nonneg _ |>.trans_lt haT) hη.le
  let b := (ellPNorm 2 a)⁻¹ • a
  have hinv : 0 < (ellPNorm 2 a)⁻¹ := inv_pos.mpr hpos
  have hb : ellPNorm 2 b = 1 := by
    simp [b, ellPNorm_two_smul, abs_of_pos hinv, hpos.ne']
  have hbX : ‖combine x b‖ ≤ C := by
    dsimp [b]
    rw [combine_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
    rw [inv_mul_le_iff₀ hpos]
    exact haX.trans_eq (mul_comm _ _)
  have hbT : ‖combine (fun n => T (x n)) b‖ < η := by
    dsimp [b]
    rw [combine_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
    rw [inv_mul_lt_iff₀ hpos]
    exact haT.trans_eq (mul_comm _ _)
  exact (not_lt_of_ge (htest b hb hbX)) hbT

lemma closure_counterexample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {S : ℕ → E →L[ℝ] E}
    (hS : ∀ n, S n ∈ AInfty 2 E) (hlim : Tendsto S atTop (𝓝 T))
    (hexcluded : T ∉ AInfty 2 E) :
    ¬ (type_of% @OMA.S_mo_255634.main) := by
  intro h
  have hclosed := h 2 (by norm_num : (1 : ℝ) < 2) (X := E)
  exact hexcluded (hclosed.mem_of_tendsto hlim (Eventually.of_forall hS))

end OMA.P_mo_255634

namespace OMA.P_mo_255634

open Real

section ConvexProfiles

/-- Convexify the positive weight at each positive scale using affine minorants. -/
noncomputable def profileTerm (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * exp (g (-log s)) * max (|t| - s) 0

noncomputable def profile (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun s : Set.Ioi (0 : ℝ) => profileTerm g t s)

variable {g : ℝ → ℝ}

def LogLipschitz (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, |g x - g y| ≤ |x - y|

lemma profileTerm_upper (hg : LogLipschitz g) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    profileTerm g t s ≤ |t| ^ 2 * exp (g (-log |t|)) := by
  by_cases h : |t| ≤ s
  · simp only [profileTerm, max_eq_right (sub_nonpos.mpr h), mul_zero]
    positivity
  have hst : s < |t| := lt_of_not_ge h
  have ht : 0 < |t| := hs.trans hst
  have hl := Real.strictMonoOn_log (Set.mem_Ioi.mpr hs) (Set.mem_Ioi.mpr ht) hst
  have hg' := (le_abs_self (g (-log s) - g (-log |t|))).trans (hg (-log s) (-log |t|))
  rw [abs_of_nonneg (by linarith : 0 ≤ -log s - -log |t|)] at hg'
  have hw : s * exp (g (-log s)) ≤ |t| * exp (g (-log |t|)) := by
    calc
      _ = exp (log s + g (-log s)) := by rw [exp_add, exp_log hs]
      _ ≤ exp (log |t| + g (-log |t|)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add, exp_log ht]
  calc
    _ ≤ (|t| * exp (g (-log |t|))) * |t| :=
      mul_le_mul hw (max_le (by linarith) (abs_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

lemma profile_bdd (hg : LogLipschitz g) (t : ℝ) :
    BddAbove (Set.range fun s : Set.Ioi (0 : ℝ) => profileTerm g t s) :=
  ⟨|t| ^ 2 * exp (g (-log |t|)), fun _ ⟨s, hs⟩ => hs ▸ profileTerm_upper hg t s.property⟩

lemma profile_upper (hg : LogLipschitz g) (t : ℝ) :
    profile g t ≤ |t| ^ 2 * exp (g (-log |t|)) :=
  csSup_le (Set.range_nonempty _) (fun _ ⟨s, hs⟩ => hs ▸ profileTerm_upper hg t s.property)

lemma term_le_profile (hg : LogLipschitz g) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    profileTerm g t s ≤ profile g t :=
  le_csSup (profile_bdd hg t) ⟨⟨s, hs⟩, rfl⟩

lemma profile_nonneg (hg : LogLipschitz g) (t : ℝ) : 0 ≤ profile g t := by
  have h := term_le_profile hg t (show (0 : ℝ) < 1 by norm_num)
  exact (show 0 ≤ profileTerm g t 1 by unfold profileTerm; positivity).trans h

lemma profile_zero (hg : LogLipschitz g) : profile g 0 = 0 := by
  apply le_antisymm _ (profile_nonneg hg 0)
  simpa using profile_upper hg 0

lemma profile_lower (hg : LogLipschitz g) (t : ℝ) :
    (1 / 8 : ℝ) * |t| ^ 2 * exp (g (-log |t|)) ≤ profile g t := by
  by_cases ht : t = 0
  · simp [ht, profile_zero hg]
  have hp : 0 < |t| := abs_pos.mpr ht
  have hlog : -log (|t| / 2) - -log |t| = log 2 := by
    rw [Real.log_div hp.ne' (by norm_num)]
    ring
  have hg' := (le_abs_self (g (-log |t|) - g (-log (|t| / 2)))).trans
    (hg (-log |t|) (-log (|t| / 2)))
  have hdist : -log |t| - -log (|t|/2) = -(log 2) := by linarith
  rw [hdist, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))] at hg' 
  have hw : exp (g (-log |t|)) ≤ 2 * exp (g (-log (|t| / 2))) := by
    calc
      _ ≤ exp (log 2 + g (-log (|t| / 2))) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (term_le_profile hg t (by positivity : 0 < |t| / 2))
  unfold profileTerm
  rw [max_eq_left (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg |t|)]

lemma profile_mono_abs (hg : LogLipschitz g) {t u : ℝ} (h : |t| ≤ |u|) :
    profile g t ≤ profile g u := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  refine le_trans ?_ (term_le_profile hg u s.property)
  apply mul_le_mul_of_nonneg_left
  · exact max_le_max_right _ (sub_le_sub_right h _)
  · exact mul_nonneg s.property.le (exp_nonneg _)

lemma profile_mono {h : ℝ → ℝ} (hh : LogLipschitz h)
    (hle : ∀ u, g u ≤ h u) (t : ℝ) :
    profile g t ≤ profile h t := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  refine le_trans ?_ (term_le_profile hh t s.property)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hle _)) s.property.le) (le_max_right _ _)

lemma profile_convex (hg : LogLipschitz g) : ConvexOn ℝ Set.univ (profile g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  have H : max (|a*x+b*y| - (s : ℝ)) 0 ≤
      a * max (|x| - s) 0 + b * max (|y| - s) 0 := by
    have h1 := abs_add_le (a*x) (b*y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (|x| - (s : ℝ)) 0) ha
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (|y| - (s : ℝ)) 0) hb
    have h4 : 0 ≤ a * max (|x| - (s : ℝ)) 0 + b * max (|y| - (s : ℝ)) 0 :=
      add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    exact max_le (by nlinarith [congrArg (fun z : ℝ => z * (s : ℝ)) hab]) h4
  have hprod : 0 ≤ (s : ℝ) * exp (g (-log s)) :=
    mul_nonneg s.property.le (exp_nonneg _)
  calc
    _ ≤ (s * exp (g (-log s))) *
        (a * max (|x| - s) 0 + b * max (|y| - s) 0) :=
      mul_le_mul_of_nonneg_left H hprod
    _ = a * profileTerm g x s + b * profileTerm g y s := by unfold profileTerm; ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (term_le_profile hg x s.property) ha)
      (mul_le_mul_of_nonneg_left (term_le_profile hg y s.property) hb)

lemma profile_continuous (hg : LogLipschitz g) : Continuous (profile g) :=
  continuousOn_univ.mp ((profile_convex hg).continuousOn isOpen_univ)

lemma profile_scale (hg : LogLipschitz g) {s : ℝ} (hs : 0 < s) {d : ℝ}
    (hd : ∀ u, g (u - log s) ≤ g u + d) (t : ℝ) :
    profile g (s*t) ≤ (8 * exp d * s^2) * profile g t := by
  by_cases ht : t = 0
  · simp [ht, profile_zero hg]
  have hp : 0 < |t| := abs_pos.mpr ht
  have hh := hd (-log |t|)
  calc
    _ ≤ |s*t| ^ 2 * exp (g (-log |s*t|)) := profile_upper hg _
    _ ≤ s^2 * (|t| ^ 2 * (exp (g (-log |t|)) * exp d)) := by
      rw [abs_mul, abs_of_pos hs, Real.log_mul hs.ne' hp.ne']
      have harg : - (log s + log |t|) = -log |t| - log s := by ring
      rw [harg, mul_pow, ← exp_add]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) (by positivity)
    _ = (8 * exp d * s^2) * ((1/8) * |t| ^ 2 * exp (g (-log |t|))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (profile_lower hg t) (by positivity)

end ConvexProfiles
end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Filter
open scoped BigOperators Topology

abbrev Digits := ℕ →₀ ℤ

def level (n : ℕ) : ℕ := (Nat.unpair n).1
def shift (n : ℕ) : ℝ := ((n+1).factorial : ℕ)
def Weight (a : Digits) : ℝ := a.sum fun _ z => |(z : ℝ)|
def Place (a : Digits) : ℝ := a.sum fun n z => (z : ℝ) * shift n

lemma shift_pos (n : ℕ) : 0 < shift n := by
  unfold shift
  exact_mod_cast Nat.factorial_pos (n+1)

lemma shift_succ (n : ℕ) : shift (n+1) = (n+2 : ℝ) * shift n := by
  unfold shift
  rw [Nat.factorial_succ (n+1), Nat.cast_mul]
  push_cast
  ring

lemma shift_mono : Monotone shift := by
  intro n m h
  unfold shift
  exact_mod_cast Nat.factorial_le (Nat.succ_le_succ h)

lemma shift_ge_one (n : ℕ) : 1 ≤ shift n := by
  simpa [shift] using shift_mono (Nat.zero_le n)

lemma weight_nonneg (a : Digits) : 0 ≤ Weight a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma weight_zero : Weight 0 = 0 := by simp [Weight]

@[simp] lemma weight_single (n : ℕ) (a : ℤ) :
    Weight (Finsupp.single n a) = |(a : ℝ)| := by simp [Weight, Finsupp.sum_single_index]

lemma weight_neg (a : Digits) : Weight (-a) = Weight a := by
  simp [Weight, Finsupp.sum_neg_index]

lemma weight_add_le (a b : Digits) : Weight (a+b) ≤ Weight a + Weight b := by
  unfold Weight
  rw [Finsupp.sum_of_support_subset (a+b) Finsupp.support_add (fun _ z => |(z : ℝ)|)
        (by simp),
      Finsupp.sum_of_support_subset a Finset.subset_union_left (fun _ z => |(z : ℝ)|)
        (by simp),
      Finsupp.sum_of_support_subset b Finset.subset_union_right (fun _ z => |(z : ℝ)|)
        (by simp),
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by
    simpa [Finsupp.add_apply] using abs_add_le (a n : ℝ) (b n : ℝ)

lemma weight_sub_le (a b : Digits) : Weight (a-b) ≤ Weight a + Weight b := by
  simpa [sub_eq_add_neg, weight_neg] using weight_add_le a (-b)

lemma abs_digits_le_weight {a : Digits} (F : Finset ℕ) :
    ∑ n ∈ F, |(a n : ℝ)| ≤ Weight a := by
  calc
    _ ≤ ∑ n ∈ F ∪ a.support, |(a n : ℝ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => abs_nonneg _)
    _ = _ := (Finsupp.sum_of_support_subset a (s := F ∪ a.support) Finset.subset_union_right
      (fun _ z => |(z : ℝ)|) (by simp)).symm

@[simp] lemma place_zero : Place 0 = 0 := by simp [Place]

@[simp] lemma place_single (n : ℕ) (a : ℤ) :
    Place (Finsupp.single n a) = (a : ℝ) * shift n := by
  simp [Place, Finsupp.sum_single_index]

@[simp] lemma place_add (a b : Digits) : Place (a+b) = Place a + Place b :=
  Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

@[simp] lemma place_neg (a : Digits) : Place (-a) = -Place a := by
  simp [Place, Finsupp.sum]

@[simp] lemma place_sub (a b : Digits) : Place (a-b) = Place a - Place b := by
  simp [sub_eq_add_neg]

def Admissible (i : ℕ) (a : Digits) : Prop := ∀ n, i ≤ level n → a n ≤ 0

lemma admissible_add {i : ℕ} {a b : Digits} (ha : Admissible i a)
    (hb : Admissible i b) : Admissible i (a+b) := by
  intro n hn
  simpa using add_nonpos (ha n hn) (hb n hn)

lemma admissible_neg_single (i n : ℕ) : Admissible i (Finsupp.single n (-1)) := by
  intro m hm
  by_cases h : n = m <;> simp [h]

lemma admissible_pos_single {i n : ℕ} (h : level n < i) :
    Admissible i (Finsupp.single n 1) := by
  intro m hm
  have hne : n ≠ m := by rintro rfl; omega
  simp [hne]

def costs (i : ℕ) (t : ℝ) : Set ℝ :=
  Set.range (fun a : {a : Digits // Admissible i a} => |t - Place a.val| + Weight a.val)

noncomputable def phase (i : ℕ) (t : ℝ) : ℝ := sInf (costs i t)

lemma costs_nonempty (i : ℕ) (t : ℝ) : (costs i t).Nonempty :=
  ⟨_, ⟨⟨0, by intro n hn; simp⟩, rfl⟩⟩

lemma costs_bdd (i : ℕ) (t : ℝ) : BddBelow (costs i t) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact add_nonneg (abs_nonneg _) (weight_nonneg _)

lemma phase_nonneg (i : ℕ) (t : ℝ) : 0 ≤ phase i t :=
  le_csInf (costs_nonempty i t) (by
    rintro _ ⟨a, rfl⟩
    exact add_nonneg (abs_nonneg _) (weight_nonneg _))

lemma phase_le_cost {i : ℕ} (t : ℝ) {a : Digits} (ha : Admissible i a) :
    phase i t ≤ |t - Place a| + Weight a :=
  csInf_le (costs_bdd i t) ⟨⟨a, ha⟩, rfl⟩

lemma phase_le_abs (i : ℕ) (t : ℝ) : phase i t ≤ |t| := by
  simpa using phase_le_cost t (a := 0) (i := i) (by intro n hn; simp)

@[simp] lemma phase_zero (i : ℕ) : phase i 0 = 0 :=
  le_antisymm (by simpa using phase_le_abs i 0) (phase_nonneg _ _)

lemma exists_cost_lt {i : ℕ} {t R : ℝ} (h : phase i t < R) :
    ∃ a : Digits, Admissible i a ∧ |t - Place a| + Weight a < R := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (costs_nonempty i t) h
  exact ⟨a, a.property, ha⟩

lemma phase_change_le (i : ℕ) (t u : ℝ) : phase i t - phase i u ≤ |t-u| := by
  by_contra! h
  obtain ⟨a, ha, hc⟩ := exists_cost_lt (i := i) (t := u)
    (show phase i u < phase i t - |t-u| by linarith)
  have ht := phase_le_cost t ha
  have habs := abs_add_le (t-u) (u - Place a)
  rw [show t - u + (u - Place a) = t - Place a by ring] at habs
  linarith

lemma phase_subadditive (i : ℕ) (t u : ℝ) :
    phase i (t+u) ≤ phase i t + phase i u := by
  by_contra! h
  let η := (phase i (t+u) - (phase i t + phase i u)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨a, ha, hca⟩ := exists_cost_lt (i := i) (t := t)
    (show phase i t < phase i t + η by linarith)
  obtain ⟨b, hb, hcb⟩ := exists_cost_lt (i := i) (t := u)
    (show phase i u < phase i u + η by linarith)
  have ht := phase_le_cost (t+u) (admissible_add ha hb)
  rw [place_add, show t+u-(Place a+Place b) = (t-Place a)+(u-Place b) by ring] at ht
  have habs := abs_add_le (t-Place a) (u-Place b)
  have hw := weight_add_le a b
  dsimp [η] at hca hcb
  linarith

lemma phase_add_shift_lower (i n : ℕ) (t : ℝ) :
    phase i t - 1 ≤ phase i (t + shift n) := by
  have h := phase_le_cost (-shift n) (admissible_neg_single i n)
  simp only [place_single, weight_single, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    sub_self, abs_zero, abs_neg, abs_one, zero_add] at h
  have hh := phase_subadditive i (t + shift n) (-shift n)
  rw [add_neg_cancel_right] at hh
  linarith

lemma phase_add_shift_upper {i n : ℕ} (h : level n < i) (t : ℝ) :
    phase i (t + shift n) ≤ phase i t + 1 := by
  have hh := phase_le_cost (shift n) (admissible_pos_single h)
  simp only [place_single, weight_single, Int.cast_one, one_mul,
    sub_self, abs_zero, abs_one, zero_add] at hh
  exact (phase_subadditive i t (shift n)).trans (add_le_add_right hh _)

lemma high_digits_zero {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ a : Digits, Weight a ≤ B → |Place a| ≤ R →
      ∀ n, N ≤ n → a n = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (B + R + 1)
  refine ⟨N, ?_⟩
  intro a haW haP n hn
  by_contra hne
  have hns : n ∈ a.support := Finsupp.mem_support_iff.mpr hne
  let m := a.support.max' ⟨n, hns⟩
  have hm : m ∈ a.support := Finset.max'_mem _ _
  have hnm : n ≤ m := Finset.le_max' _ _ hns
  have hmB : B + R + 1 < (m : ℝ) :=
    hN.trans_le (by exact_mod_cast hn.trans hnm)
  have hmpos : 0 < m := by
    by_contra! hh
    have : m = 0 := by omega
    rw [this, Nat.cast_zero] at hmB
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
  let v := ∑ x ∈ a.support.erase m, (a x : ℝ) * shift x
  have hsum : v + (a m : ℝ) * shift m = Place a := Finset.sum_erase_add _ _ hm
  have hv : |v| ≤ shift j * Weight a := by
    calc
      _ ≤ ∑ x ∈ a.support.erase m, |(a x : ℝ) * shift x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ a.support.erase m, shift j * |(a x : ℝ)| := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxj : x ≤ j := by
          have hxm := Finset.le_max' a.support x (Finset.mem_of_mem_erase hx)
          have hne := Finset.ne_of_mem_erase hx
          omega
        rw [abs_mul, abs_of_pos (shift_pos x), mul_comm]
        exact mul_le_mul_of_nonneg_right (shift_mono hxj) (abs_nonneg _)
      _ = shift j * (∑ x ∈ a.support.erase m, |(a x : ℝ)|) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_digits_le_weight _) (shift_pos _).le
  have ham : 1 ≤ |(a m : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hm)
  have hfront : shift m ≤ |(a m : ℝ) * shift m| := by
    rw [abs_mul, abs_of_pos (shift_pos m)]
    simpa using mul_le_mul_of_nonneg_right ham (shift_pos m).le
  have htri := abs_sub (Place a) v
  rw [← hsum, add_sub_cancel_left] at htri
  have hbound := mul_le_mul_of_nonneg_left haW (shift_pos j).le
  have hgap : R < ((j : ℝ) + 2 - B) * shift j := by
    have hJ : R < (j : ℝ)+2-B := by rw [hj, Nat.cast_succ] at hmB; linarith
    exact hJ.trans_le (le_mul_of_one_le_right (hR.trans hJ.le) (shift_ge_one _))
  have hshift : shift m = ((j : ℝ)+2)*shift j := by rw [hj]; exact shift_succ j
  rw [hsum] at htri
  have H := hfront.trans htri
  rw [hshift] at H
  nlinarith only [H, hgap, hv, hbound, haP]

lemma good_shift_card {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, ∀ (i k : ℕ) (t : ℝ) (F : Finset ℕ),
      i ≤ k → (∀ n ∈ F, N ≤ n ∧ level n = k) →
      ((F.filter fun n => phase i (t + shift n) < R).card : ℝ) ≤ R+1 := by
  classical
  obtain ⟨N, hN⟩ := high_digits_zero (B := 2*R+2) (R := 2*R) (by positivity) (by positivity)
  refine ⟨N, ?_⟩
  intro i k t F hik hF
  let G := F.filter fun n => phase i (t+shift n) < R
  change (G.card : ℝ) ≤ R+1
  by_cases hG : G.Nonempty
  · have exa (n : G) :
        ∃ a : Digits, Admissible i a ∧ |t+shift n.val - Place a| + Weight a < R :=
      exists_cost_lt (Finset.mem_filter.mp n.property).2
    choose a ha hc using exa
    obtain ⟨m, hm⟩ := hG
    let m' : G := ⟨m, hm⟩
    have hne (n : ℕ) (hn : n ∈ G.erase m) : 1 ≤ |(a m' n : ℝ)| := by
      let n' : G := ⟨n, Finset.mem_of_mem_erase hn⟩
      have hnm : n ≠ m := Finset.ne_of_mem_erase hn
      let b : Digits := a n' - a m' - Finsupp.single n 1 + Finsupp.single m 1
      have hbW : Weight b ≤ 2*R+2 := by
        have H := weight_add_le (a n' - a m' - Finsupp.single n 1) (Finsupp.single m 1)
        have H' := weight_sub_le (a n' - a m') (Finsupp.single n 1)
        have H'' := weight_sub_le (a n') (a m')
        simp only [weight_single, Int.cast_one, abs_one] at H H'
        have Hn := hc n'
        have Hm := hc m'
        linarith [abs_nonneg (t + shift n' - Place (a n')),
          abs_nonneg (t + shift m' - Place (a m'))]
      have hbP : |Place b| ≤ 2*R := by
        simp only [b, place_add, place_sub, place_single, Int.cast_one, one_mul]
        rw [show Place (a n') - Place (a m') - shift n + shift m =
          (t+shift m-Place (a m')) - (t+shift n-Place (a n')) by ring]
        exact (abs_sub _ _).trans (by
          have Hn := hc n'
          have Hm := hc m'
          change |t+shift n - Place (a n')| + Weight (a n') < R at Hn
          change |t+shift m - Place (a m')| + Weight (a m') < R at Hm
          linarith [weight_nonneg (a n'), weight_nonneg (a m')])
      have hhigh := hF n (Finset.mem_filter.mp n'.property).1
      have hb := hN b hbW hbP n hhigh.1
      have hnon := ha n' n (hhigh.2 ▸ hik)
      simp [b, Ne.symm hnm] at hb
      have hneg : a m' n ≤ -1 := by omega
      have hneg' : (a m' n : ℝ) ≤ -1 := by exact_mod_cast hneg
      rw [abs_of_nonpos (hneg'.trans (by norm_num))]
      linarith
    have hsum : ((G.erase m).card : ℝ) ≤ Weight (a m') := by
      calc
        _ = ∑ _n ∈ G.erase m, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ G.erase m, |(a m' n : ℝ)| := Finset.sum_le_sum hne
        _ ≤ _ := abs_digits_le_weight _
    have hcard : (G.erase m).card + 1 = G.card := Finset.card_erase_add_one hm
    have hmW : Weight (a m') < R :=
      lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hc m')
    have hh := congrArg (fun z : ℕ => (z : ℝ)) hcard
    push_cast at hh
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.card_empty, Nat.cast_zero]
    linarith


open Real in
lemma average_output_shift (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, level n = k) ∧
      ∀ i ≤ k, ∀ t : ℝ, ∑ n ∈ F, exp (-phase i (t+shift n)) < F.card * ε := by
  classical
  have hT : Tendsto (fun R : ℝ => exp (-R)) Filter.atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  obtain ⟨R, hR, heR⟩ : ∃ R : ℝ, 0 < R ∧ exp (-R) < ε/2 :=
    ((Filter.eventually_gt_atTop (0 : ℝ)).and
      (hT.eventually_lt_const (show 0 < ε/2 by positivity))).exists
  obtain ⟨N, hN⟩ := good_shift_card hR
  obtain ⟨J, hJ⟩ := exists_nat_gt ((R+1)/(ε/2))
  let jMap : ℕ ↪ ℕ := ⟨fun n => Nat.pair k (N+n), fun a b h => by
    have H := congrArg (fun r => (Nat.unpair r).2) h
    simp only [Nat.unpair_pair] at H
    omega⟩
  let F := (Finset.range J).map jMap
  have hJpos : 0 < J := by
    have hpos : 0 < (R+1)/(ε/2) := by positivity
    exact_mod_cast hpos.trans hJ
  have hF : ∀ n ∈ F, N ≤ n ∧ level n = k := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hn
    exact ⟨(Nat.le_add_right _ _).trans (Nat.right_le_pair _ _), by change (Nat.unpair (Nat.pair k (N+a))).1 = k; rw [Nat.unpair_pair]⟩
  have hFcard : F.card = J := by simp [F]
  refine ⟨F, Finset.card_pos.mp (hFcard ▸ hJpos), (fun _ hn => (hF _ hn).2), ?_⟩
  intro i hik t
  let G := F.filter fun n => phase i (t+shift n) < R
  let H := F.filter fun n => ¬phase i (t+shift n) < R
  have hG := hN i k t F hik hF
  have hH : H.card ≤ F.card := Finset.card_filter_le ..
  have hGsum : ∑ n ∈ G, exp (-phase i (t+shift n)) ≤ G.card := by
    calc
      _ ≤ ∑ _n ∈ G, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
        (exp_le_one_iff).mpr (neg_nonpos.mpr (phase_nonneg _ _))
      _ = _ := by simp
  have hHsum : ∑ n ∈ H, exp (-phase i (t+shift n)) ≤ (F.card : ℝ)*exp (-R) := by
    calc
      _ ≤ ∑ _n ∈ H, exp (-R) := Finset.sum_le_sum fun n hn =>
        exp_le_exp.mpr (neg_le_neg (le_of_not_gt (Finset.mem_filter.mp hn).2))
      _ = (H.card : ℝ)*exp (-R) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (exp_nonneg _)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun n => phase i (t+shift n) < R)]
  have hJh : R + 1 < (J : ℝ) * (ε/2) := (div_lt_iff₀ (by positivity)).mp hJ
  rw [hFcard] at hHsum ⊢
  have hProd := mul_lt_mul_of_pos_left heR (show 0 < (J : ℝ) by exact_mod_cast hJpos)
  change (G.card : ℝ) ≤ R+1 at hG
  change ∑ n ∈ G, exp (-phase i (t+shift n)) +
    ∑ n ∈ H, exp (-phase i (t+shift n)) < (J : ℝ)*ε
  linarith

end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Set Filter
open scoped Topology BigOperators Pointwise

structure Modulus where
  toFun : ℝ → ℝ
  convex : ConvexOn ℝ univ toFun
  zero : toFun 0 = 0
  nonneg : ∀ t, 0 ≤ toFun t
  pos_one : 0 < toFun 1
  mono_abs : ∀ ⦃x y⦄, |x| ≤ |y| → toFun x ≤ toFun y

instance : CoeFun Modulus (fun _ => ℝ → ℝ) := ⟨Modulus.toFun⟩

lemma Modulus.continuous (M : Modulus) : Continuous M :=
  continuousOn_univ.mp (M.convex.continuousOn isOpen_univ)

lemma Modulus.scale_down (M : Modulus) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    M (r*x) ≤ r * M x := by
  simpa [smul_eq_mul, M.zero] using
    M.convex.2 (mem_univ x) (mem_univ (0 : ℝ)) hr (sub_nonneg.mpr hr') (by ring)

lemma Modulus.lower_linear (M : Modulus) {x : ℝ} (hx : 1 ≤ |x|) :
    |x| * M 1 ≤ M x := by
  have hp : 0 < |x| := zero_lt_one.trans_le hx
  have h := M.scale_down |x| (inv_nonneg.mpr hp.le) ((inv_le_one₀ hp).mpr hx)
  rw [inv_mul_cancel₀ hp.ne', le_inv_mul_iff₀ hp] at h
  have hm : M |x| ≤ M x := M.mono_abs (by rw [abs_abs])
  exact (by simpa only [mul_comm] using h : |x| * M 1 ≤ M |x|).trans hm

variable {ι : Type*} (M : ι → Modulus)

def Vec (_M : ι → Modulus) := ι →₀ ℝ

noncomputable instance : AddCommGroup (Vec M) := inferInstanceAs (AddCommGroup (ι →₀ ℝ))
noncomputable instance : Module ℝ (Vec M) := inferInstanceAs (Module ℝ (ι →₀ ℝ))
instance : CoeFun (Vec M) (fun _ => ι → ℝ) := ⟨fun x => (show ι →₀ ℝ from x)⟩

def vecSupport (x : Vec M) : Finset ι := Finsupp.support (show ι →₀ ℝ from x)

def modular (x : Vec M) : ℝ :=
  (show ι →₀ ℝ from x).sum fun i t => (M i) t

@[simp] lemma modular_zero : modular M (0 : Vec M) = 0 := by
  simp [modular]; rfl

lemma modular_sum (x : Vec M) {F : Finset ι} (hF : vecSupport M x ⊆ F) :
    modular M x = ∑ i ∈ F, M i (x i) :=
  Finsupp.sum_of_support_subset _ hF _ (fun i _ => (M i).zero)

lemma modular_single_le (x : Vec M) (i : ι) : M i (x i) ≤ modular M x := by
  by_cases hi : i ∈ vecSupport M x
  · exact Finset.single_le_sum (f := fun j => M j (x j))
      (fun j _ => (M j).nonneg _) hi
  · have hi0 : x i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hi0, (M i).zero]
    exact Finset.sum_nonneg (fun j _ => (M j).nonneg _)

lemma modular_mono_abs {x y : Vec M} (h : ∀ i, |x i| ≤ |y i|) :
    modular M x ≤ modular M y := by
  classical
  rw [modular_sum M x Finset.subset_union_left, modular_sum M y Finset.subset_union_right]
  exact Finset.sum_le_sum fun i _ => (M i).mono_abs (h i)

lemma modular_convex {x y : Vec M} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    modular M (a • x + b • y) ≤ a * modular M x + b * modular M y := by
  classical
  let F := vecSupport M x ∪ vecSupport M y
  have hz : vecSupport M (a • x + b • y) ⊆ F :=
    Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
  rw [modular_sum M _ hz, modular_sum M x (F := F) Finset.subset_union_left,
    modular_sum M y (F := F) Finset.subset_union_right]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := (M i).convex.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  change M i (a * x i + b * y i) ≤ _
  simpa only [smul_eq_mul] using h

lemma modular_scale_down (x : Vec M) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    modular M (r • x) ≤ r * modular M x := by
  simpa using modular_convex M (x := x) (y := 0) hr (sub_nonneg.mpr hr') (by ring)

lemma modular_continuous_scale (x : Vec M) : Continuous fun r : ℝ => modular M (r • x) := by
  have hm (r : ℝ) := modular_sum M (r • x) (F := vecSupport M x) Finsupp.support_smul
  simp_rw [hm]
  apply continuous_finsetSum
  intro i hi
  change Continuous fun r : ℝ => M i (r * x i)
  exact (M i).continuous.comp (continuous_id.mul continuous_const)

def unitBody : Set (Vec M) := {x | modular M x ≤ 1}

lemma unitBody_balanced : Balanced ℝ (unitBody M) := by
  rw [balanced_iff_smul_mem]
  intro r hr x hx
  apply (modular_mono_abs M (x := r • x) (y := x) ?_).trans hx
  intro i
  change |r * x i| ≤ |x i|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hr)

lemma unitBody_convex : Convex ℝ (unitBody M) := by
  intro x hx y hy a b ha hb hab
  exact (modular_convex M ha hb hab).trans (by
    change modular M x ≤ 1 at hx
    change modular M y ≤ 1 at hy
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb])

lemma unitBody_absorbent : Absorbent ℝ (unitBody M) := by
  rw [absorbent_iff_eventually_nhdsNE_zero]
  intro x
  apply nhdsWithin_le_nhds
  have hcont := (modular_continuous_scale M x).continuousAt (x := (0 : ℝ))
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), modular M (r • x) < 1 :=
    hcont.eventually_lt_const (by simp)
  exact h.mono (fun r hr => hr.le)

noncomputable instance : Norm (Vec M) := ⟨gauge (unitBody M)⟩

lemma modular_le_of_norm_lt {x : Vec M} {r : ℝ} (h : ‖x‖ < r) :
    modular M (r⁻¹ • x) ≤ 1 := by
  obtain ⟨b, hb, hbr, hx⟩ := exists_lt_of_gauge_lt (unitBody_absorbent M) h
  have hr : 0 < r := hb.trans hbr
  rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne'] at hx
  have H := (balanced_iff_smul_mem.mp (unitBody_balanced M))
    (a := r⁻¹*b) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hr, mul_one]
      exact hbr.le) hx
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one] at H
  exact H

lemma norm_le_of_modular_le {x : Vec M} {r : ℝ} (hr : 0 < r)
    (h : modular M (r⁻¹ • x) ≤ 1) : ‖x‖ ≤ r := by
  apply gauge_le_of_mem hr.le
  rwa [mem_smul_set_iff_inv_smul_mem₀ hr.ne']

lemma gauge_eq_zero_iff (x : Vec M) : ‖x‖ = 0 ↔ x = 0 := by
  refine ⟨fun hn => ?_, fun h => h.symm ▸ gauge_zero⟩
  apply Finsupp.ext
  intro i
  by_contra hne
  change ¬x i = 0 at hne
  let r := |x i| * min (1 : ℝ) (M i 1) / 2
  have hpos : 0 < r := div_pos (mul_pos (abs_pos.mpr hne)
    (lt_min zero_lt_one (M i).pos_one)) zero_lt_two
  have hlt : ‖x‖ < r := hn.symm ▸ hpos
  have hm := (modular_single_le M (r⁻¹ • x) i).trans (modular_le_of_norm_lt M hlt)
  change M i (r⁻¹ * x i) ≤ 1 at hm
  have habs : |r⁻¹ * x i| = r⁻¹ * |x i| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hr : r ≤ |x i| / 2 := by
    unfold r
    have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (M i 1)) (abs_nonneg (x i))
    exact div_le_div_of_nonneg_right (by simpa using hle) (by norm_num)
  have hr' : r ≤ |x i| * M i 1 / 2 := by
    unfold r
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (M i 1)) (abs_nonneg (x i)))
      (by norm_num)
  have hbig : 1 ≤ |r⁻¹ * x i| := by
    rw [habs, le_inv_mul_iff₀ hpos, mul_one]
    linarith [abs_nonneg (x i)]
  have hh := ((M i).lower_linear hbig).trans hm
  rw [habs, mul_assoc, inv_mul_le_iff₀ hpos, mul_one] at hh
  linarith [mul_pos (abs_pos.mpr hne) (M i).pos_one]

lemma vecCore : NormedSpace.Core ℝ (Vec M) where
  norm_nonneg x := gauge_nonneg x
  norm_smul r x := gauge_smul (unitBody_balanced M) r x
  norm_triangle x y := gauge_add_le (unitBody_convex M) (unitBody_absorbent M) x y
  norm_eq_zero_iff := gauge_eq_zero_iff M

noncomputable instance : NormedAddCommGroup (Vec M) := NormedAddCommGroup.ofCore (vecCore M)
noncomputable instance : NormedSpace ℝ (Vec M) := NormedSpace.ofCore (vecCore M)

abbrev Space := UniformSpace.Completion (Vec M)


variable {M}

lemma norm_le_of_modular_map (f : Vec M →ₗ[ℝ] Vec M)
    (h : ∀ x, modular M (f x) ≤ modular M x) (x : Vec M) : ‖f x‖ ≤ ‖x‖ := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  let r := ‖x‖+ε/2
  have hr : ‖x‖ < r := by dsimp [r]; linarith
  have hrp : 0 < r := (norm_nonneg x).trans_lt hr
  have hm := (h (r⁻¹ • x)).trans (modular_le_of_norm_lt M hr)
  rw [map_smul] at hm
  have hn := norm_le_of_modular_le M hrp hm
  dsimp [r] at hn
  linarith

def liftMap (f : Vec M →ₗ[ℝ] Vec M) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    Space M →L[ℝ] Space M := (f.mkContinuous C h).completion

@[simp] lemma liftMap_on_vec (f : Vec M →ₗ[ℝ] Vec M) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : Vec M) :
    liftMap f C h x = ((f x : Vec M) : Space M) :=
  ContinuousLinearMap.completion_apply_coe _ _

lemma operator_bound_on_vec {S : Space M →L[ℝ] Space M} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : Vec M, ‖S x‖ ≤ C * ‖x‖) : ‖S‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  refine UniformSpace.Completion.induction_on x (isClosed_le ?_ ?_) ?_
  · exact S.continuous.norm
  · exact continuous_const.mul continuous_norm
  · intro x
    simpa using h x

def cut [DecidableEq ι] (F : Finset ι) : Vec M →ₗ[ℝ] Vec M where
  toFun x := Finsupp.filter (· ∈ F) (show ι →₀ ℝ from x)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

@[simp] lemma cut_apply [DecidableEq ι] (F : Finset ι) (x : Vec M) (i : ι) :
    cut F x i = if i ∈ F then x i else 0 :=
  Finsupp.filter_apply _ _ _

lemma cut_norm [DecidableEq ι] (F : Finset ι) (x : Vec M) : ‖cut F x‖ ≤ ‖x‖ := by
  apply norm_le_of_modular_map
  intro y
  apply modular_mono_abs M
  intro i
  by_cases hi : i ∈ F
  · simp [hi]
  · simp [hi]

lemma cut_supported [DecidableEq ι] (F : Finset ι) (x : Vec M) :
    vecSupport M (cut F x) ⊆ F := by
  intro i hi
  by_contra h
  exact Finsupp.mem_support_iff.mp hi (by simp [h])

instance cut_finite [DecidableEq ι] (F : Finset ι) :
    FiniteDimensional ℝ (LinearMap.range (cut F : Vec M →ₗ[ℝ] Vec M)) := by
  let toCoordinates : LinearMap.range (cut F : Vec M →ₗ[ℝ] Vec M) →ₗ[ℝ] F → ℝ :=
    { toFun := fun x i => x.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine FiniteDimensional.of_injective toCoordinates ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ F
  · exact congrFun h ⟨i, hi⟩
  · have hx' : x i = 0 := by
      obtain ⟨u, rfl⟩ := hx
      simp [hi]
    have hy' : y i = 0 := by
      obtain ⟨v, rfl⟩ := hy
      simp [hi]
    exact hx'.trans hy'.symm

lemma close_pair_of_bounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (u : ℕ → E) {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℕ, a ≠ b ∧ ‖u a - u b‖ < δ := by
  classical
  obtain ⟨K, hK, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) B).totallyBounded (δ/2) (by positivity)
  have hchoice (n : ℕ) : ∃ c : E, c ∈ K ∧ dist (u n) c < δ/2 := by
    have hn : u n ∈ Metric.closedBall (0 : E) B := by simpa using hu n
    simpa using hcover hn
  choose c hc hdist using hchoice
  obtain ⟨a, _, b, _, hab, hsame⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := c) (fun n _ => hc n) hK
  refine ⟨a, b, hab, ?_⟩
  rw [← dist_eq_norm]
  have hd := dist_triangle (u a) (c a) (u b)
  rw [dist_comm (c a) (u b)] at hd
  have hb := hdist b
  rw [← hsame] at hb
  linarith [hdist a]

lemma approx_pair [DecidableEq ι] (x : ℕ → Space M) (hx : ∀ n, ‖x n‖ ≤ 1)
    (F : Finset ι) (lo : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ a b : ℕ, ∃ z : Vec M, lo ≤ a ∧ lo ≤ b ∧ a ≠ b ∧
      Disjoint (vecSupport M z) F ∧ ‖z‖ ≤ 3 ∧
      ‖x a - x b - (z : Space M)‖ < δ := by
  have happ (n : ℕ) : ∃ u : Vec M, ‖x (lo+n) - (u : Space M)‖ < δ/4 := by
    simpa [dist_eq_norm] using (Metric.denseRange_iff.mp
      (UniformSpace.Completion.denseRange_coe : DenseRange (fun u : Vec M => (u : Space M))))
      (x (lo+n)) (δ/4) (by positivity)
  choose u hu using happ
  let v (n : ℕ) : LinearMap.range (cut F : Vec M →ₗ[ℝ] Vec M) :=
    ⟨cut F (u n), ⟨u n, rfl⟩⟩
  have hv : ∀ n, ‖v n‖ ≤ 2 := by
    intro n
    have hh : ‖(u n : Space M)‖ ≤ ‖x (lo+n)‖ + ‖x (lo+n) - (u n : Space M)‖ := by
      calc
        _ = ‖x (lo+n) - (x (lo+n) - (u n : Space M))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [UniformSpace.Completion.norm_coe] at hh
    change ‖cut F (u n)‖ ≤ 2
    have hcut := cut_norm F (u n)
    linarith [hu n, hx (lo+n)]
  let := FiniteDimensional.proper ℝ (LinearMap.range (cut F : Vec M →ₗ[ℝ] Vec M))
  obtain ⟨a, b, hab, hp⟩ := close_pair_of_bounded v hv (show 0 < δ/2 by positivity)
  let z := (u a - u b) - (cut F (u a) - cut F (u b))
  have hzp : Disjoint (vecSupport M z) F := by
    rw [Finset.disjoint_left]
    intro i hi hiF
    apply Finsupp.mem_support_iff.mp hi
    change u a i - u b i - (cut F (u a) i - cut F (u b) i) = 0
    simp [hiF]
  have herr : ‖x (lo+a) - x (lo+b) - (z : Space M)‖ < δ := by
    have hp' : ‖((cut F (u a) - cut F (u b) : Vec M) : Space M)‖ < δ/2 := by
      rw [UniformSpace.Completion.norm_coe]
      exact hp
    have hid : x (lo+a) - x (lo+b) - (z : Space M) =
        (x (lo+a) - (u a : Space M)) - (x (lo+b) - (u b : Space M)) +
          ((cut F (u a) - cut F (u b) : Vec M) : Space M) := by
      simp only [z, UniformSpace.Completion.coe_sub]
      abel
    rw [hid]
    have h1 := norm_sub_le (x (lo+a) - (u a : Space M)) (x (lo+b) - (u b : Space M))
    have h2 := norm_add_le ((x (lo+a) - (u a : Space M)) - (x (lo+b) - (u b : Space M)))
      ((cut F (u a) - cut F (u b) : Vec M) : Space M)
    linarith [hu a, hu b]
  refine ⟨lo+a, lo+b, z, Nat.le_add_right .., Nat.le_add_right ..,
    fun he => hab (Nat.add_left_cancel he), hzp, ?_, herr⟩
  have hb : ‖(z : Space M)‖ ≤ ‖x (lo+a) - x (lo+b)‖ +
      ‖x (lo+a) - x (lo+b) - (z : Space M)‖ := by
    exact (congrArg Norm.norm (sub_sub_cancel (x (lo+a) - x (lo+b)) (z : Space M))).symm.le.trans
      (norm_sub_le _ _)
  rw [UniformSpace.Completion.norm_coe] at hb
  linarith [norm_sub_le (x (lo+a)) (x (lo+b)), hx (lo+a), hx (lo+b)]

end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Real Filter Set
open scoped BigOperators Topology

lemma phase_lipschitz (i : ℕ) : LogLipschitz (phase i) := by
  intro t u
  apply abs_le.mpr
  have h := phase_change_le i u t
  rw [abs_sub_comm] at h
  exact ⟨by linarith, phase_change_le i t u⟩

def cap (i : ℕ) : ℝ := 4 * (i+1)

def inputProfile (i : ℕ) (t : ℝ) : ℝ := min (phase i t) (cap i)
def outputProfile (i : ℕ) (t : ℝ) : ℝ := -phase i t

lemma cap_pos (i : ℕ) : 0 < cap i := by unfold cap; positivity

lemma input_nonneg (i : ℕ) (t : ℝ) : 0 ≤ inputProfile i t :=
  le_min (phase_nonneg _ _) (cap_pos _).le

lemma input_lipschitz (i : ℕ) : LogLipschitz (inputProfile i) := by
  intro t u
  unfold inputProfile
  have h := abs_le.mp (phase_lipschitz i t u)
  apply abs_le.mpr
  constructor
  · have hx : min (phase i u) (cap i) ≤ min (phase i t) (cap i) + |t-u| := by
      rw [← min_add_add_right]
      exact le_min ((min_le_left ..).trans (by linarith [h.1]))
        ((min_le_right ..).trans (le_add_of_nonneg_right (abs_nonneg _)))
    linarith
  · have hx : min (phase i t) (cap i) ≤ min (phase i u) (cap i) + |t-u| := by
      rw [← min_add_add_right]
      exact le_min ((min_le_left ..).trans (by linarith [h.2]))
        ((min_le_right ..).trans (le_add_of_nonneg_right (abs_nonneg _)))
    linarith

lemma output_lipschitz (i : ℕ) : LogLipschitz (outputProfile i) := by
  intro t u
  unfold outputProfile
  rw [show -phase i t - -phase i u = -(phase i t - phase i u) by ring, abs_neg]
  exact phase_lipschitz i t u

def fromProfile (g : ℝ → ℝ) (hg : LogLipschitz g) : Modulus where
  toFun := profile g
  convex := profile_convex hg
  zero := profile_zero hg
  nonneg := profile_nonneg hg
  pos_one := lt_of_lt_of_le (by positivity) (profile_lower hg 1)
  mono_abs := fun _ _ h => profile_mono_abs hg h

abbrev Coord := Bool × ℕ × ℕ

def rows (c : Coord) : Modulus :=
  if c.1 then fromProfile _ (output_lipschitz c.2.1)
  else fromProfile _ (input_lipschitz c.2.1)

@[simp] lemma input_row (i n : ℕ) (t : ℝ) : rows (false, i, n) t =
    profile (inputProfile i) t := rfl

@[simp] lemma output_row (i n : ℕ) (t : ℝ) : rows (true, i, n) t =
    profile (outputProfile i) t := rfl

abbrev V := Vec rows
abbrev E := Space rows

def flipSide : Coord ↪ Coord :=
  ⟨fun c => (!c.1, c.2), by rintro ⟨a, x⟩ ⟨b, y⟩ h; simpa using h⟩

noncomputable def moveVec (w : ℕ → ℝ) (x : V) : V := by
  refine Finsupp.onFinset ((vecSupport rows x).map flipSide)
    (fun c => if c.1 then w c.2.1 * x (false, c.2) else 0) ?_
  rintro ⟨side, c⟩ hc
  cases side
  · exact (hc rfl).elim
  · apply Finset.mem_map.mpr
    refine ⟨(false, c), Finsupp.mem_support_iff.mpr ?_, rfl⟩
    intro h
    exact hc (by simp [h])

@[simp] lemma moveVec_apply (w : ℕ → ℝ) (x : V) (c : Coord) :
    moveVec w x c = if c.1 then w c.2.1 * x (false, c.2) else 0 := rfl

def moveLinear (w : ℕ → ℝ) : V →ₗ[ℝ] V where
  toFun := moveVec w
  map_add' x y := by
    apply Finsupp.ext
    rintro ⟨side, c⟩
    change moveVec w (x+y) (side,c) = moveVec w x (side,c) + moveVec w y (side,c)
    cases side
    · simp
    · simp only [moveVec_apply, ↓reduceIte]
      change w c.1 * (x (false,c) + y (false,c)) = _
      exact mul_add ..
  map_smul' r x := by
    apply Finsupp.ext
    rintro ⟨side, c⟩
    change moveVec w (r • x) (side,c) = r * moveVec w x (side,c)
    cases side
    · simp
    · simp only [moveVec_apply, ↓reduceIte]
      change w c.1 * (r * x (false,c)) = _
      ring

lemma move_modular (w : ℕ → ℝ) (x : V) :
    modular rows (moveVec w x) = ∑ c ∈ vecSupport rows x,
      if c.1 then 0 else profile (outputProfile c.2.1) (w c.2.1 * x c) := by
  have hsub : vecSupport rows (moveVec w x) ⊆ (vecSupport rows x).map flipSide := by
    exact Finsupp.support_onFinset_subset
  rw [modular_sum rows _ hsub, Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨side, c⟩ hc
  cases side
  · change rows (true,c) (moveVec w x (true,c)) = _
    rfl
  · change rows (false,c) (moveVec w x (false,c)) = 0
    exact (rows (false,c)).zero

lemma move_contraction (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : V) :
    ‖moveLinear w x‖ ≤ ‖x‖ := by
  apply norm_le_of_modular_map
  intro z
  change modular rows (moveVec w z) ≤ modular rows z
  rw [move_modular, modular_sum rows z (subset_refl _)]
  refine Finset.sum_le_sum ?_
  rintro ⟨side, i, n⟩ _
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, input_row]
    exact (profile_mono_abs (output_lipschitz i)
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw i))).trans
      (profile_mono (input_lipschitz i)
        (fun t => (neg_nonpos.mpr (phase_nonneg _ _)).trans (input_nonneg _ _)) _)
  · simpa only [↓reduceIte, output_row] using profile_nonneg (output_lipschitz i) (z (true,i,n))

def moveOperator (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) : E →L[ℝ] E :=
  liftMap (moveLinear w) 1 (by simpa only [one_mul] using move_contraction w hw)

@[simp] lemma moveOperator_coe (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : V) :
    moveOperator w hw x = (moveVec w x : E) :=
  liftMap_on_vec _ _ _ _

lemma move_operator_norm (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ‖moveOperator w hw‖ ≤ 1 :=
  operator_bound_on_vec zero_le_one (by
    intro x
    rw [moveOperator_coe, UniformSpace.Completion.norm_coe, one_mul]
    exact move_contraction w hw x)

def weight (i : ℕ) : ℝ := (i + 1 : ℝ)⁻¹

lemma weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

lemma weight_le_one (i : ℕ) : |weight i| ≤ 1 := by
  rw [abs_of_pos (weight_pos i), weight, inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg i)

def prefixWeight (k i : ℕ) : ℝ := if i ≤ k then weight i else 0

lemma prefixWeight_le_one (k i : ℕ) : |prefixWeight k i| ≤ 1 := by
  unfold prefixWeight
  split <;> simp [weight_le_one]

def prefixOperator (k : ℕ) : E →L[ℝ] E := moveOperator (prefixWeight k) (prefixWeight_le_one k)

def limitOperator : E →L[ℝ] E := moveOperator weight weight_le_one

lemma norm_prefix_le_one (k : ℕ) : ‖prefixOperator k‖ ≤ 1 := move_operator_norm .. 

lemma norm_prefix_sub (k : ℕ) : ‖limitOperator - prefixOperator k‖ ≤ weight k := by
  let w := fun i => if i ≤ k then 0 else weight i / weight k
  have hw : ∀ i, |w i| ≤ 1 := by
    intro i
    dsimp [w]
    split
    · simp
    · rename_i h
      rw [abs_of_nonneg (div_nonneg (weight_pos i).le (weight_pos k).le),
        div_le_iff₀ (weight_pos k), one_mul,
        weight, weight]
      apply (inv_le_inv₀ (by positivity : 0 < (i : ℝ)+1)
        (by positivity : 0 < (k : ℝ)+1)).mpr
      have hki : (k : ℝ) ≤ i := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge h)
      exact add_le_add_left hki _
  apply operator_bound_on_vec (weight_pos k).le
  intro x
  have heq : moveVec weight x - moveVec (prefixWeight k) x = weight k • moveVec w x := by
    apply Finsupp.ext
    rintro ⟨side,i,n⟩
    change moveVec weight x (side,i,n) - moveVec (prefixWeight k) x (side,i,n) =
      weight k * moveVec w x (side,i,n)
    cases side
    · simp
    · simp only [moveVec_apply, ↓reduceIte]
      by_cases h : i ≤ k
      · simp [prefixWeight, w, h]
      · simp only [prefixWeight, w, h, ↓reduceIte, zero_mul, sub_zero]
        field_simp [(weight_pos k).ne']
  simp only [sub_apply, limitOperator, prefixOperator, moveOperator_coe,
    ← UniformSpace.Completion.coe_sub, heq, UniformSpace.Completion.norm_coe, norm_smul,
    Real.norm_eq_abs, abs_of_pos (weight_pos k)]
  exact mul_le_mul_of_nonneg_left (move_contraction w hw x) (weight_pos k).le

lemma prefix_tendsto : Tendsto prefixOperator atTop (𝓝 limitOperator) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hW : Tendsto weight atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    convert ht using 1
    funext n
    simp [weight, Nat.cast_add]
  apply squeeze_zero (fun _ => dist_nonneg) _ hW
  intro k
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_prefix_sub k

end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Filter Set Real
open scoped BigOperators Topology

variable {ι : Type*} {M : ι → Modulus}

lemma disjoint_modular_add [DecidableEq ι] (u v : Vec M)
    (h : Disjoint (vecSupport M u) (vecSupport M v)) :
    modular M (u+v) = modular M u + modular M v := by
  have hz : vecSupport M (u+v) ⊆ vecSupport M u ∪ vecSupport M v :=
    Finsupp.support_add
  rw [modular_sum M _ hz, Finset.sum_union h, modular_sum M u (subset_refl _),
    modular_sum M v (subset_refl _)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hv : v i = 0 := Finsupp.notMem_support_iff.mp
      (fun hj => Finset.disjoint_left.mp h hi hj)
    change M i (u i + v i) = M i (u i)
    rw [hv, add_zero]
  · apply Finset.sum_congr rfl
    intro i hi
    have hu : u i = 0 := Finsupp.notMem_support_iff.mp
      (fun hj => Finset.disjoint_left.mp h hj hi)
    change M i (u i + v i) = M i (v i)
    rw [hu, zero_add]

lemma disjoint_support_sum {J : Type*} [DecidableEq ι] (F : Finset J) (z : J → Vec M)
    {x : Vec M} (h : ∀ j ∈ F, Disjoint (vecSupport M x) (vecSupport M (z j))) :
    Disjoint (vecSupport M x) (vecSupport M (∑ j ∈ F, z j)) := by
  classical
  rw [Finset.disjoint_left]
  intro c hc hsum
  have hzc : (∑ j ∈ F, z j) c = 0 := by
    change (∑ j ∈ F, (show ι →₀ ℝ from z j)) c = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj =>
      Finsupp.notMem_support_iff.mp (fun H => Finset.disjoint_left.mp (h j hj) hc H)
  exact Finsupp.mem_support_iff.mp hsum hzc

lemma disjoint_modular_sum {J : Type*} [DecidableEq ι] (F : Finset J) (z : J → Vec M)
    (h : ∀ j ∈ F, ∀ l ∈ F, j ≠ l →
      Disjoint (vecSupport M (z j)) (vecSupport M (z l))) :
    modular M (∑ j ∈ F, z j) = ∑ j ∈ F, modular M (z j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, disjoint_modular_add]
    · rw [ih]
      exact fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    · apply disjoint_support_sum
      intro l hl
      exact h j (Finset.mem_insert_self j F) l (Finset.mem_insert_of_mem hl)
        (fun he => hj (he ▸ hl))

lemma support_smul_subset (r : ℝ) (z : Vec M) :
    vecSupport M (r • z) ⊆ vecSupport M z := Finsupp.support_smul

lemma norm_bounded_of_modular (z : Vec M) {R : ℝ} (hR : 1 ≤ R) (h : modular M z ≤ R) :
    ‖z‖ ≤ R := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  apply norm_le_of_modular_le M hp
  calc
    _ ≤ R⁻¹ * modular M z := modular_scale_down M z (by positivity) ((inv_le_one₀ hp).mpr hR)
    _ ≤ 1 := by simpa [hp.ne'] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R⁻¹)

lemma separated_blocks [DecidableEq ι] (x : ℕ → Space M) (hx : ∀ n, ‖x n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ a b : ℕ → ℕ, ∃ z : ℕ → Vec M,
      (∀ j, a j ≠ b j) ∧
      (∀ j l, j < l → max (a j) (b j) < min (a l) (b l)) ∧
      (∀ j l, j ≠ l → Disjoint (vecSupport M (z j)) (vecSupport M (z l))) ∧
      (∀ j, ‖z j‖ ≤ 3 ∧ ‖x (a j) - x (b j) - (z j : Space M)‖ < δ) := by
  classical
  choose a' b' z' ha' hb' hne hdis hnorm herr using
    (fun (F : Finset ι) (lo : ℕ) => approx_pair x hx F lo hδ hδ₁)
  let step : ℕ × Finset ι → ℕ × Finset ι := fun p =>
    (max (a' p.2 p.1) (b' p.2 p.1)+1, p.2 ∪ vecSupport M (z' p.2 p.1))
  let st : ℕ → ℕ × Finset ι := Nat.rec (0, ∅) (fun _ v => step v)
  let a := fun j => a' (st j).2 (st j).1
  let b := fun j => b' (st j).2 (st j).1
  let z := fun j => z' (st j).2 (st j).1
  have hnext1 (j : ℕ) : (st (j+1)).1 = max (a j) (b j)+1 := rfl
  have hnext2 (j : ℕ) : (st (j+1)).2 = (st j).2 ∪ vecSupport M (z j) := rfl
  have ha (j : ℕ) : (st j).1 ≤ a j := ha' .. 
  have hb (j : ℕ) : (st j).1 ≤ b j := hb' ..
  have hmono1 : Monotone (fun j => (st j).1) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [hnext1]
    exact (ha j).trans ((le_max_left ..).trans (Nat.le_succ _))
  have hmono2 : Monotone (fun j => (st j).2) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [hnext2]
    exact Finset.subset_union_left
  have hd (j l : ℕ) (h : j < l) :
      Disjoint (vecSupport M (z j)) (vecSupport M (z l)) := by
    have hj : vecSupport M (z j) ⊆ (st (j+1)).2 := by
      rw [hnext2]
      exact Finset.subset_union_right
    exact (hdis (st l).2 (st l).1).symm.mono_left (hj.trans (hmono2 h))
  refine ⟨a,b,z, (fun j => hne (st j).2 (st j).1), ?_, ?_,
    (fun j => ⟨hnorm (st j).2 (st j).1, herr (st j).2 (st j).1⟩)⟩
  · intro j l hjl
    have h : (st (j+1)).1 ≤ (st l).1 := hmono1 hjl
    rw [hnext1] at h
    exact lt_of_lt_of_le (Nat.lt_of_succ_le h) (le_min (ha l) (hb l))
  · intro j l h
    obtain h | h := lt_or_gt_of_ne h
    · exact hd j l h
    · exact (hd l j h).symm

noncomputable def flat (I : Finset ℕ) (a b : ℕ ↪ ℕ) (s : ℝ) : ℕ →₀ ℝ := by
  refine Finsupp.onFinset (I.map a ∪ I.map b)
    (fun n => if n ∈ I.map a then s else if n ∈ I.map b then -s else 0) ?_
  intro n hn
  by_contra h
  simp only [Finset.mem_union, not_or] at h
  exact hn (by simp [h.1, h.2])

lemma flat_sum {W : Type*} [AddCommMonoid W] (I : Finset ℕ) (a b : ℕ ↪ ℕ)
    (hab : Disjoint (I.map a) (I.map b)) (s : ℝ) (G : ℕ → ℝ → W)
    (hG : ∀ n, G n 0 = 0) :
    (flat I a b s).sum G = ∑ j ∈ I, (G (a j) s + G (b j) (-s)) := by
  have hsub : (flat I a b s).support ⊆ I.map a ∪ I.map b :=
    Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hsub _ (by simp [hG]), Finset.sum_union hab,
    Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hAj : a j ∈ I.map a := Finset.mem_map.mpr ⟨j,hj,rfl⟩
  have hBj : b j ∈ I.map b := Finset.mem_map.mpr ⟨j,hj,rfl⟩
  have hBn : b j ∉ I.map a := fun h => Finset.disjoint_left.mp hab h hBj
  change G (a j) (if a j ∈ I.map a then s else _) +
    G (b j) (if b j ∈ I.map a then s else if b j ∈ I.map b then -s else 0) = _
  rw [if_pos hAj, if_neg hBn, if_pos hBj]

lemma flat_norm_ge_one (I : Finset ℕ) (a b : ℕ ↪ ℕ)
    (hab : Disjoint (I.map a) (I.map b)) {s : ℝ} (hs : 1 ≤ (I.card : ℝ)*s^2) :
    1 ≤ OMA.S_mo_255634.ellPNorm 2 (flat I a b s) := by
  rw [ellPNorm_two, flat_sum I a b hab s _ (by simp), Real.le_sqrt (by norm_num) (by positivity)]
  simp only [neg_sq, Finset.sum_const, nsmul_eq_mul]
  nlinarith [hs]

lemma flat_combine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ℕ → E) (I : Finset ℕ) (a b : ℕ ↪ ℕ) (hab : Disjoint (I.map a) (I.map b)) (s : ℝ) :
    combine x (flat I a b s) = ∑ j ∈ I, s • (x (a j) - x (b j)) := by
  rw [combine, flat_sum I a b hab s _ (by simp)]
  simp [sub_eq_add_neg]

end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Real Filter Set OMA.S_mo_255634
open scoped Topology BigOperators

def flatScale (n : ℕ) : ℝ := exp (-shift n)
def blockCount (n : ℕ) : ℕ := ⌈(flatScale n ^ 2)⁻¹⌉₊
def fixedBound (k : ℕ) : ℝ := 8 * exp (cap k)

lemma flatScale_pos (n : ℕ) : 0 < flatScale n := exp_pos _
lemma flatScale_le_one (n : ℕ) : flatScale n ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (shift_pos n).le)

lemma fixedBound_ge_one (k : ℕ) : 1 ≤ fixedBound k := by
  unfold fixedBound
  have h := one_le_exp_iff.mpr (cap_pos k).le
  linarith

lemma blockCount_bounds (n : ℕ) :
    1 ≤ (blockCount n : ℝ) * flatScale n ^ 2 ∧
    (blockCount n : ℝ) * flatScale n ^ 2 ≤ 2 := by
  have hS := pow_pos (flatScale_pos n) 2
  have h1 := Nat.le_ceil (flatScale n ^ 2)⁻¹
  have h2 := Nat.ceil_lt_add_one (inv_nonneg.mpr hS.le)
  have h3 := mul_le_mul_of_nonneg_right h1 hS.le
  have h4 := mul_le_mul_of_nonneg_right h2.le hS.le
  rw [inv_mul_cancel₀ hS.ne'] at h3
  rw [add_mul, inv_mul_cancel₀ hS.ne', one_mul] at h4
  have h5 := pow_le_one₀ (flatScale_pos n).le (flatScale_le_one n) (n := 2)
  exact ⟨h3,h4.trans (by linarith)⟩

lemma weight_shift_le (k n : ℕ) (hn : level n = k) (c : Coord) (t : ℝ) :
    rows c (flatScale n * t) ≤ (fixedBound k * flatScale n ^ 2) * rows c t := by
  have hh : log (flatScale n) = -shift n := log_exp _
  have hc : 1 ≤ cap k := by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨side,i,j⟩ := c
  cases side
  · simp only [input_row, fixedBound]
    apply profile_scale (input_lipschitz i) (flatScale_pos n)
    intro u
    rw [hh, sub_neg_eq_add]
    by_cases h : i ≤ k
    · have hm : cap i ≤ cap k := by
        have hh : (i : ℝ) ≤ k := by exact_mod_cast h
        unfold cap
        linarith
      exact (min_le_right _ _).trans (by linarith [input_nonneg i u])
    · have hm := phase_add_shift_upper (i := i) (n := n) (by omega) u
      unfold inputProfile
      rw [← min_add_add_right]
      exact le_min ((min_le_left ..).trans (by linarith))
        ((min_le_right ..).trans (by linarith))
  · simp only [output_row, fixedBound]
    apply profile_scale (output_lipschitz i) (flatScale_pos n)
    intro u
    rw [hh, sub_neg_eq_add]
    unfold outputProfile
    linarith [phase_add_shift_lower i n u]

lemma shifted_modular_le (k n : ℕ) (hn : level n = k) (z : V) :
    modular rows (flatScale n • z) ≤
      (fixedBound k * flatScale n ^ 2) * modular rows z := by
  rw [modular_sum rows _ (support_smul_subset _ _),
    modular_sum rows z (subset_refl _), Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => weight_shift_le k n hn c (z c)

lemma inverse_scale_le (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) (c : Coord) (t : ℝ) :
    rows c (r⁻¹ * t) ≤ (8 * (r^3)⁻¹) * rows c t := by
  have hp : 0 < r⁻¹ := inv_pos.mpr hr
  have hlog : 0 ≤ log r⁻¹ := log_nonneg ((one_le_inv₀ hr).mpr hr₁)
  have heq : 8 * exp (log r⁻¹) * (r⁻¹)^2 = 8 * (r^3)⁻¹ := by
    rw [exp_log hp, inv_pow]
    ring
  have hg (g : ℝ → ℝ) (hg : LogLipschitz g) :
      profile g (r⁻¹ * t) ≤ (8 * (r^3)⁻¹) * profile g t := by
    rw [← heq]
    apply profile_scale hg hp
    intro u
    have h := (abs_le.mp (hg (u - log r⁻¹) u)).2
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hlog] at h
    linarith
  obtain ⟨side,i,j⟩ := c
  cases side
  · simpa only [input_row] using hg _ (input_lipschitz i)
  · simpa only [output_row] using hg _ (output_lipschitz i)

lemma small_modular_small_norm (z : V) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : modular rows z ≤ r^3 / 8) : ‖z‖ ≤ r := by
  apply norm_le_of_modular_le rows hr
  rw [modular_sum rows _ (support_smul_subset _ _)]
  have hh : ∑ c ∈ vecSupport rows z, rows c ((r⁻¹ • z) c) ≤
      ∑ c ∈ vecSupport rows z, (8 * (r^3)⁻¹) * rows c (z c) :=
    Finset.sum_le_sum fun c _ => inverse_scale_le r hr hr₁ c (z c)
  rw [← Finset.mul_sum, ← modular_sum rows z (subset_refl _)] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  field_simp [hr.ne']

def outputCharge (k n : ℕ) (z : V) : ℝ :=
  ∑ c ∈ vecSupport rows z, if c.1 = false ∧ c.2.1 ≤ k then
    |z c|^2 * exp (-phase c.2.1 (-log |z c| + shift n)) else 0

lemma input_mass_le (k : ℕ) (z : V) (hz : modular rows z ≤ 1) :
    ∑ c ∈ vecSupport rows z, (if c.1 = false ∧ c.2.1 ≤ k then |z c|^2 else 0) ≤ 8 := by
  calc
    _ ≤ ∑ c ∈ vecSupport rows z, 8 * rows c (z c) := by
      refine Finset.sum_le_sum ?_
      rintro ⟨side,i,j⟩ _
      split
      · rename_i h
        obtain rfl := h.1
        have hl := profile_lower (input_lipschitz i) (z (false,i,j))
        have he := one_le_exp_iff.mpr (input_nonneg i (-log |z (false,i,j)|))
        have hv := mul_le_mul_of_nonneg_left he (sq_nonneg |z (false,i,j)|)
        rw [input_row]
        nlinarith
      · exact mul_nonneg (by norm_num) ((rows (side,i,j)).nonneg _)
    _ = 8 * modular rows z := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 := by linarith

lemma some_small_charge {k : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ n ∈ F, level n = k) ∧
      ∀ z : V, modular rows z ≤ 1 → ∃ n ∈ F, outputCharge k n z ≤ τ := by
  obtain ⟨F, hF, hlevel, hA⟩ := average_output_shift k (show 0 < τ/8 by positivity)
  refine ⟨F, hF, hlevel, ?_⟩
  intro z hz
  by_contra! h
  have hsum : ∑ n ∈ F, outputCharge k n z ≤ F.card * τ := by
    unfold outputCharge
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ c ∈ vecSupport rows z,
          (F.card * (τ/8)) * (if c.1 = false ∧ c.2.1 ≤ k then |z c|^2 else 0) := by
        refine Finset.sum_le_sum fun c hc => ?_
        by_cases hh : c.1 = false ∧ c.2.1 ≤ k
        · simp only [if_pos hh, ← Finset.mul_sum]
          rw [mul_comm (F.card * (τ/8))]
          exact mul_le_mul_of_nonneg_left (hA _ hh.2 _).le (sq_nonneg _)
        · simp [hh]
      _ = (F.card * (τ/8)) *
          (∑ c ∈ vecSupport rows z, (if c.1 = false ∧ c.2.1 ≤ k then |z c|^2 else 0)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (input_mass_le k z hz)
          (by positivity : 0 ≤ (F.card : ℝ)*(τ/8))
        exact hh.trans_eq (by ring)
  have hcontra := Finset.sum_lt_sum_of_nonempty hF (fun n hn => h n hn)
  exact hcontra.not_ge (by simpa using hsum)

lemma prefix_modular_le_charge (k n : ℕ) (z : V) :
    modular rows (moveVec (prefixWeight k) (flatScale n • z)) ≤
      flatScale n ^ 2 * outputCharge k n z := by
  rw [move_modular]
  unfold outputCharge
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (support_smul_subset _ _) ?_).trans ?_
  · intro c _ _
    split
    · exact le_rfl
    · exact profile_nonneg (output_lipschitz _) _
  · apply Finset.sum_le_sum
    rintro ⟨side,i,j⟩ hc
    cases side
    · by_cases hi : i ≤ k
      · simp only [Bool.false_eq_true, ↓reduceIte, true_and, hi, prefixWeight]
        change profile (outputProfile i) (weight i * (flatScale n * z (false,i,j))) ≤ _
        have hsmall : |weight i * (flatScale n * z (false,i,j))| ≤ |flatScale n * z (false,i,j)| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (weight_le_one _)
        refine (profile_mono_abs (output_lipschitz i) hsmall).trans ((profile_upper (output_lipschitz i) _).trans ?_)
        have hzne : |z (false,i,j)| ≠ 0 := abs_ne_zero.mpr (Finsupp.mem_support_iff.mp hc)
        rw [abs_mul, abs_of_pos (flatScale_pos n), log_mul (flatScale_pos n).ne' hzne]
        unfold outputProfile flatScale
        rw [log_exp]
        ring_nf
        exact le_rfl
      · simp [hi, prefixWeight, profile_zero (output_lipschitz i)]
    · simp

end OMA.P_mo_255634

namespace OMA.P_mo_255634

open Real Filter Set OMA.S_mo_255634
open scoped Topology BigOperators

lemma map_combine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : E →L[ℝ] F) (x : ℕ → E) (a : ℕ →₀ ℝ) :
    S (combine x a) = combine (fun n => S (x n)) a := by
  simp [combine, Finsupp.sum, map_sum]

lemma support_move_subset (w : ℕ → ℝ) (z : V) :
    vecSupport rows (moveVec w z) ⊆ (vecSupport rows z).map flipSide :=
  Finsupp.support_onFinset_subset

lemma move_disjoint (w : ℕ → ℝ) {u v : V}
    (h : Disjoint (vecSupport rows u) (vecSupport rows v)) :
    Disjoint (vecSupport rows (moveVec w u)) (vecSupport rows (moveVec w v)) := by
  apply Finset.disjoint_left.mpr
  intro i hu hv
  obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp (support_move_subset w u hu)
  obtain ⟨l,hl,hli⟩ := Finset.mem_map.mp (support_move_subset w v hv)
  have heq := flipSide.injective (hji.trans hli.symm)
  subst l
  exact Finset.disjoint_left.mp h hj hl

lemma prefixes_mem (k : ℕ) : prefixOperator k ∈ AInfty 2 E := by
  classical
  refine ⟨8*fixedBound k + 1, by linarith [fixedBound_ge_one k], ?_⟩
  intro x hx ε hε
  let r := min 1 (ε/16)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr₁ : r ≤ 1 := min_le_left ..
  have hrε : r ≤ ε/16 := min_le_right ..
  let τ := r^3/16
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨F, hF, hlevels, hcharge⟩ := some_small_charge (k := k) hτ
  let N := F.sup blockCount
  let δ := min (((N : ℝ)+1)⁻¹) (ε/(8*(N+1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδN : δ ≤ ((N : ℝ)+1)⁻¹ := min_le_left ..
  have hδ₁ : δ ≤ 1 := hδN.trans ((inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have hδε : δ ≤ ε/(8*((N : ℝ)+1)) := min_le_right ..
  obtain ⟨a,b,z,hab,hordered,hdis,hz⟩ := separated_blocks x hx hδ hδ₁
  let z₀ (j : ℕ) := (4 : ℝ)⁻¹ • z j
  have hmod0 (j : ℕ) : modular rows (z₀ j) ≤ 1 :=
    modular_le_of_norm_lt rows ((hz j).1.trans_lt (by norm_num : (3 : ℝ) < 4))
  have H (j : ℕ) : ∃ n : F, outputCharge k n (z₀ j) ≤ τ := by
    obtain ⟨n, hn, hgood⟩ := hcharge (z₀ j) (hmod0 j)
    exact ⟨⟨n,hn⟩,hgood⟩
  choose f hf using H
  obtain ⟨n, hn⟩ := Finite.exists_infinite_fiber f
  have hset : (f ⁻¹' {n}).Infinite := Set.infinite_coe_iff.mp hn
  obtain ⟨I, hI, hIcard⟩ := hset.exists_subset_card_eq (blockCount n)
  let s := flatScale (n : ℕ)
  have hs : 0 < s := flatScale_pos _
  have hs₁ : s ≤ 1 := flatScale_le_one _
  have hm : 1 ≤ (I.card : ℝ)*s^2 ∧ (I.card : ℝ)*s^2 ≤ 2 := by
    rw [hIcard]
    exact blockCount_bounds _
  have hgood (j : ℕ) (hj : j ∈ I) : outputCharge k n (z₀ j) ≤ τ := by
    have he : f j = n := hI hj
    rw [← he]
    exact hf j
  let q (j : ℕ) := s • z₀ j
  have hqdis (j l : ℕ) (h : j ≠ l) :
      Disjoint (vecSupport rows (q j)) (vecSupport rows (q l)) :=
    (hdis j l h).mono (subset_trans (support_smul_subset _ _) (support_smul_subset _ _))
      (subset_trans (support_smul_subset _ _) (support_smul_subset _ _))
  let y : V := ∑ j ∈ I, q j
  have hy_mod : modular rows y ≤ 2*fixedBound k := by
    change modular rows (∑ j ∈ I, q j) ≤ _
    rw [disjoint_modular_sum I q (fun j _ l _ h => hqdis j l h)]
    calc
      _ ≤ ∑ _j ∈ I, fixedBound k * s^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hnon : 0 ≤ fixedBound k * s^2 := by unfold fixedBound; positivity
        have hh := mul_le_mul_of_nonneg_left (hmod0 j) hnon
        exact (shifted_modular_le k n (hlevels _ n.property) (z₀ j)).trans (by simpa using hh)
      _ = ((I.card : ℝ)*s^2) * fixedBound k := by simp [mul_left_comm, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.2 (zero_le_one.trans (fixedBound_ge_one _))
  have hy : ‖y‖ ≤ 2*fixedBound k :=
    norm_bounded_of_modular y (by linarith [fixedBound_ge_one k]) hy_mod
  have hmodS : modular rows (moveVec (prefixWeight k) y) ≤ r^3/8 := by
    change modular rows (moveLinear (prefixWeight k) (∑ j ∈ I, q j)) ≤ _
    rw [map_sum]
    change modular rows (∑ j ∈ I, moveVec (prefixWeight k) (q j)) ≤ _
    rw [disjoint_modular_sum _ _ (fun j _ l _ h => move_disjoint _ (hqdis j l h))]
    calc
      _ ≤ ∑ _j ∈ I, s^2*τ := Finset.sum_le_sum fun j hj =>
        (prefix_modular_le_charge k n (z₀ j)).trans
          (mul_le_mul_of_nonneg_left (hgood j hj) (sq_nonneg _))
      _ = ((I.card : ℝ)*s^2)*τ := by simp [mul_assoc]
      _ ≤ 2*τ := mul_le_mul_of_nonneg_right hm.2 hτ.le
      _ = _ := by unfold τ; ring
  have hSy : ‖prefixOperator k (y : E)‖ ≤ r := by
    rw [prefixOperator, moveOperator_coe, UniformSpace.Completion.norm_coe]
    exact small_modular_small_norm _ hr hr₁ hmodS
  have haMono : StrictMono a := fun _ _ h =>
    (le_max_left ..).trans_lt ((hordered _ _ h).trans_le (min_le_left ..))
  have hbMono : StrictMono b := fun _ _ h =>
    (le_max_right ..).trans_lt ((hordered _ _ h).trans_le (min_le_right ..))
  let aE : ℕ ↪ ℕ := ⟨a, haMono.injective⟩
  let bE : ℕ ↪ ℕ := ⟨b, hbMono.injective⟩
  have habI : Disjoint (I.map aE) (I.map bE) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨l,_,he⟩ := Finset.mem_map.mp hq
    change b l = a j at he
    rcases lt_trichotomy j l with h | rfl | h
    · have hh := hordered j l h
      exact (ne_of_lt ((le_max_left ..).trans_lt (hh.trans_le (min_le_right ..)))) he.symm
    · exact hab j he.symm
    · have hh := hordered l j h
      exact (ne_of_lt ((le_max_right ..).trans_lt (hh.trans_le (min_le_left ..)))) he
  let c := flat I aE bE s
  have hc : 1 ≤ ellPNorm 2 c := flat_norm_ge_one _ _ _ habI hm.1
  have hcombine : combine x c = ∑ j ∈ I, s • (x (a j) - x (b j)) :=
    flat_combine x I aE bE habI s
  have hy4 : (4 : ℝ) • (y : E) = ∑ j ∈ I, s • (z j : E) := by
    change (4 : ℝ) • (UniformSpace.Completion.toComplL (𝕜 := ℝ) (∑ j ∈ I, q j) : E) = _
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [q, z₀, map_smul, smul_smul, UniformSpace.Completion.coe_toComplL]
    congr 1
    ring
  have herr : ‖combine x c - (4 : ℝ) • (y : E)‖ ≤ (I.card : ℝ)*δ := by
    rw [hcombine, hy4, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ I, δ := Finset.sum_le_sum fun j hj => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans (hz j).2.le
      _ = _ := by simp
  have hIcap : (I.card : ℝ) ≤ N := by
    rw [hIcard]
    exact_mod_cast Finset.le_sup (f := blockCount) n.property
  have he1 : ‖combine x c - (4 : ℝ) • (y : E)‖ ≤ 1 := by
    refine herr.trans ?_
    calc
      _ ≤ ((N : ℝ)+1)*((N : ℝ)+1)⁻¹ :=
        mul_le_mul (hIcap.trans (by linarith)) hδN hδ.le (by positivity)
      _ = _ := mul_inv_cancel₀ (by positivity)
  have heε : ‖combine x c - (4 : ℝ) • (y : E)‖ ≤ ε/8 := by
    refine herr.trans ?_
    have hn' : (I.card : ℝ) ≤ (N : ℝ)+1 := hIcap.trans (by linarith)
    calc
      _ ≤ ((N : ℝ)+1)*(ε/(8*((N : ℝ)+1))) :=
        mul_le_mul hn' hδε hδ.le (by positivity)
      _ = _ := by field_simp
  have hn4 : ‖(4 : ℝ) • (y : E)‖ ≤ 8*fixedBound k := by
    rw [norm_smul, UniformSpace.Completion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith
  have hv : ‖combine x c‖ ≤ 8*fixedBound k + 1 := by
    have h := norm_add_le (combine x c - (4 : ℝ) • (y : E)) ((4 : ℝ) • (y : E))
    rw [sub_add_cancel] at h
    linarith
  have hj : ‖prefixOperator k (combine x c)‖ < ε := by
    have hS := (prefixOperator k).le_opNorm (combine x c - (4 : ℝ) • (y : E))
    have hSe : ‖prefixOperator k (combine x c - (4 : ℝ) • (y : E))‖ ≤ ε/8 := by
      refine hS.trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_prefix_le_one k)).trans heε)
    have htri := norm_add_le (prefixOperator k (combine x c - (4 : ℝ) • (y : E)))
      ((4 : ℝ) • prefixOperator k (y : E))
    rw [← map_smul, ← map_add, sub_add_cancel, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at htri
    linarith
  refine ⟨c, ?_, ?_⟩
  · change ‖combine (fun n => prefixOperator k (x n)) c‖ < _
    rw [← map_combine]
    exact hj.trans_le (by simpa using mul_le_mul_of_nonneg_left hc hε.le)
  · exact hv.trans (by
      simpa using mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*fixedBound k+1 by linarith [fixedBound_ge_one k]))

end OMA.P_mo_255634


namespace OMA.P_mo_255634

open Real Filter Set OMA.S_mo_255634
open scoped Topology BigOperators

def rowEmbed (side : Bool) (i : ℕ) : ℕ ↪ Coord :=
  ⟨fun n => (side,i,n), fun _ _ h => congrArg (fun x : Coord => x.2.2) h⟩

def rowVec (side : Bool) (i : ℕ) (a : ℕ →₀ ℝ) : V := a.embDomain (rowEmbed side i)

@[simp] lemma rowVec_at (side : Bool) (i : ℕ) (a : ℕ →₀ ℝ) (n : ℕ) :
    rowVec side i a (side,i,n) = a n := Finsupp.embDomain_apply_self .. 

lemma rowVec_off {side side' : Bool} {i i' : ℕ} (a : ℕ →₀ ℝ) (n : ℕ)
    (h : side' ≠ side ∨ i' ≠ i) : rowVec side i a (side',i',n) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  have h₁ := congrArg Prod.fst hm
  have h₂ := congrArg (fun x : Coord => x.2.1) hm
  exact h.elim (fun hn => hn h₁.symm) (fun hn => hn h₂.symm)

lemma row_modular (side : Bool) (i : ℕ) (a : ℕ →₀ ℝ) :
    modular rows (rowVec side i a) = ∑ n ∈ a.support, rows (side,i,n) (a n) := by
  have h : vecSupport rows (rowVec side i a) = a.support.map (rowEmbed side i) :=
    Finsupp.support_embDomain _ _
  rw [modular_sum rows _ h.le, Finset.sum_map]
  exact Finset.sum_congr rfl (fun n _ => by change rows (side,i,n) (rowVec side i a (side,i,n)) = _; rw [rowVec_at])

lemma row_move (w : ℕ → ℝ) (i : ℕ) (a : ℕ →₀ ℝ) :
    moveVec w (rowVec false i a) = w i • rowVec true i a := by
  apply Finsupp.ext
  rintro ⟨side,j,n⟩
  change moveVec w (rowVec false i a) (side,j,n) = w i * rowVec true i a (side,j,n)
  cases side
  · rw [rowVec_off a n (Or.inl (by decide : false ≠ true)), mul_zero, moveVec_apply]
    rfl
  · by_cases h : j = i
    · subst j
      simp
    · rw [rowVec_off a n (Or.inr h), mul_zero]
      rw [moveVec_apply, if_pos rfl, rowVec_off a n (Or.inr h), mul_zero]

def rowLinear (side : Bool) (i : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] V :=
  Finsupp.lmapDomain ℝ ℝ (rowEmbed side i)

lemma rowLinear_apply (side : Bool) (i : ℕ) (a : ℕ →₀ ℝ) :
    rowLinear side i a = rowVec side i a := (Finsupp.embDomain_eq_mapDomain (rowEmbed side i) a).symm

def basisVec (i n : ℕ) : E :=
    (1/2 : ℝ) • (rowVec false i (Finsupp.single n 1) : E)

lemma basis_norm (i n : ℕ) : ‖basisVec i n‖ ≤ 1 := by
  rw [basisVec, ← UniformSpace.Completion.coe_smul, UniformSpace.Completion.norm_coe]
  apply norm_le_of_modular_le rows (by norm_num : (0 : ℝ) < 1)
  simp only [inv_one, one_smul]
  rw [← rowLinear_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
    rowLinear_apply, row_modular, Finsupp.support_single _ (by norm_num : (1/2 : ℝ) ≠ 0),
    Finset.sum_singleton, Finsupp.single_eq_same, input_row]
  refine (profile_upper (input_lipschitz i) _).trans ?_
  have hh : -log |(1/2 : ℝ)| = log 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2), log_div (by norm_num) (by norm_num), log_one]
    ring
  have h := (min_le_left (phase i (log 2)) (cap i)).trans (phase_le_abs i _)
  rw [abs_of_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (sq_nonneg _)).trans ?_
  rw [exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma combine_basis (i : ℕ) (a : ℕ →₀ ℝ) :
    combine (basisVec i) a = (1/2 : ℝ) • (rowVec false i a : E) := by
  let L : (ℕ →₀ ℝ) →ₗ[ℝ] E :=
    (UniformSpace.Completion.toComplL : V →L[ℝ] E).toLinearMap.comp (rowLinear false i)
  have hL (b : ℕ →₀ ℝ) : L b = (rowVec false i b : E) := by
    change (UniformSpace.Completion.toComplL : V →L[ℝ] E) (rowLinear false i b) = _
    rw [rowLinear_apply, UniformSpace.Completion.coe_toComplL]
  have hterm (n : ℕ) (t : ℝ) : t • basisVec i n = (1/2 : ℝ) • L (Finsupp.single n t) := by
    rw [basisVec, ← hL, smul_comm t (1/2 : ℝ), ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp_rw [combine, Finsupp.sum, hterm, ← Finset.smul_sum, ← map_sum]
  rw [show ∑ n ∈ a.support, Finsupp.single n (a n) = a from Finsupp.sum_single a, hL]

lemma modular_of_small_norm {z : V} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (h : ‖z‖ < τ) : modular rows z ≤ τ := by
  have h1 := modular_le_of_norm_lt rows h
  have h2 := modular_scale_down rows (τ⁻¹ • z) hτ.le hτ₁
  rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h2
  exact h2.trans (by simpa using mul_le_mul_of_nonneg_left h1 hτ.le)

lemma coefficient_test (i : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : 1 ≤ r) (t : ℝ) :
    |t|^2 ≤ (8*r^2*exp (-cap i)) * profile (inputProfile i) (r⁻¹*t) +
      (8*exp (cap i + log r)) * profile (outputProfile i) t := by
  by_cases ht : t = 0
  · simp [ht, profile_zero, input_lipschitz, output_lipschitz]
  have hp : 0 < |t| := abs_pos.mpr ht
  have hlog : 0 ≤ log r := log_nonneg hr₁
  by_cases h : cap i + log r ≤ phase i (-log |t|)
  · have habs : |r⁻¹ * t| = r⁻¹ * |t| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    have hshift : -log |r⁻¹*t| = -log |t| + log r := by
      rw [habs, log_mul (inv_ne_zero hr.ne') hp.ne', log_inv]
      ring
    have hphase := phase_change_le i (-log |t|) (-log |t| + log r)
    rw [show -log |t| - (-log |t| + log r) = -log r by ring, abs_neg, abs_of_nonneg hlog] at hphase
    have hcap : inputProfile i (-log |r⁻¹*t|) = cap i := by
      rw [hshift]
      exact min_eq_right (by linarith)
    have hl := profile_lower (input_lipschitz i) (r⁻¹*t)
    rw [hcap, habs] at hl
    have hscaled := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 8*r^2*exp (-cap i))
    have hcalc : (8*r^2*exp (-cap i)) * (1/8* (r⁻¹*|t|)^2 * exp (cap i)) = |t|^2 := by
      rw [exp_neg]; field_simp [hr.ne']
    rw [hcalc] at hscaled
    exact hscaled.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (profile_nonneg (output_lipschitz i) _)))
  · have hl := profile_lower (output_lipschitz i) t
    have he : (exp (-(cap i + log r))) ≤ exp (outputProfile i (-log |t|)) :=
      exp_le_exp.mpr (by unfold outputProfile; linarith)
    have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/8 * |t|^2)
    have hs := mul_le_mul_of_nonneg_left (he'.trans hl) (by positivity : 0 ≤ 8 * exp (cap i+log r))
    have hcalc : (8*exp (cap i+log r))*(1/8 * |t|^2 * exp (-(cap i+log r))) = |t|^2 := by
      rw [exp_neg]; field_simp
    rw [hcalc] at hs
    exact hs.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (profile_nonneg (input_lipschitz i) _)))

lemma limit_excluded : limitOperator ∉ AInfty 2 E := by
  apply excluded_of_test
  intro C hC
  obtain ⟨i, hi⟩ := exists_nat_gt (2*C+2)
  let r := exp ((i : ℝ)+1)
  let B := 8 * exp (cap i + log r)
  let τ := (2*B)⁻¹
  let η := weight i / 2 * τ
  have ir : (1 : ℝ) ≤ i := by linarith
  have hrε : 2*C < r :=
    (by linarith : 2*C < ((i : ℝ)+1)+1).trans_le (add_one_le_exp _)
  have hr₁ : 1 ≤ r := one_le_exp_iff.mpr (by positivity)
  have hr : 0 < r := exp_pos _
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ 2*B := by
    have he := one_le_exp_iff.mpr (add_nonneg (cap_pos i).le (log_nonneg hr₁))
    dsimp [B]
    linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hB₁
  have hη : 0 < η := mul_pos (div_pos (weight_pos _) zero_lt_two) hτ
  refine ⟨basisVec i, basis_norm i, η, hη, ?_⟩
  intro a ha hX
  by_contra! hT
  rw [← map_combine, combine_basis, map_smul, limitOperator, moveOperator_coe,
    row_move, ← UniformSpace.Completion.coe_smul, smul_smul,
    UniformSpace.Completion.norm_coe, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1/2) (weight_pos i))] at hT
  have hOut : ‖rowVec true i a‖ < τ := by
    have heq : (1/2 : ℝ)*weight i = weight i/2 := by ring
    rw [heq] at hT
    exact lt_of_mul_lt_mul_left hT (div_nonneg (weight_pos i).le zero_le_two)
  have hOutQ := modular_of_small_norm hτ hτ₁ hOut
  have hIn : ‖rowVec false i a‖ < r := by
    rw [combine_basis, norm_smul, UniformSpace.Completion.norm_coe, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hX
    linarith
  have hInQ := modular_le_of_norm_lt rows hIn
  have hAbs : ∑ n ∈ a.support, |a n|^2 = 1 := by
    rw [ellPNorm_two, Finsupp.sum] at ha
    have hn : 0 ≤ ∑ n ∈ a.support, (a n)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := Real.sq_sqrt hn
    rw [ha] at h
    simpa [sq_abs] using h.symm
  let A := 8*r^2*exp (-cap i)
  have hsum : 1 ≤ A * modular rows (r⁻¹ • rowVec false i a) + B * modular rows (rowVec true i a) := by
    rw [← hAbs, ← rowLinear_apply, ← map_smul, rowLinear_apply, row_modular, row_modular]
    have hS : ∑ n ∈ a.support, rows (false,i,n) (r⁻¹*a n) =
        ∑ n ∈ (r⁻¹ • a).support, rows (false,i,n) ((r⁻¹ • a) n) := by
      simpa only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul] using
        (Finsupp.sum_of_support_subset (r⁻¹ • a) Finsupp.support_smul
          (fun n c => rows (false,i,n) c) (fun n _ => (rows (false,i,n)).zero)).symm
    rw [← hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    simpa only [input_row, output_row] using coefficient_test i hr hr₁ (a n)
  have hA : A < 1/2 := by
    have h₁ : 2 < exp (1 : ℝ) := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have h₃ : 16 < exp (4 : ℝ) := by
      have hh := pow_lt_pow_left₀ h₁ (by norm_num : (0 : ℝ) ≤ 2) (by decide : (4 : ℕ) ≠ 0)
      rw [← exp_nat_mul] at hh
      norm_num at hh ⊢
      exact hh
    have h₄ : exp 4 ≤ exp (2*((i : ℝ)+1)) := exp_le_exp.mpr (by linarith)
    have he : A = 8 * (exp (2*((i : ℝ)+1)))⁻¹ := by
      unfold A r cap
      have hE : exp ((i : ℝ)+1) ^ 2 = exp (2*((i : ℝ)+1)) := by
        rw [pow_two, ← exp_add]
        congr 1
        ring
      rw [hE, exp_neg, show 4*((i : ℝ)+1) = 2*((i : ℝ)+1) + 2*((i : ℝ)+1) by ring, exp_add]
      field_simp
    rw [he, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith [h₃.trans_le h₄]
  have hscale : B*τ = 1/2 := by
    dsimp [τ]
    field_simp [hB.ne']
  have hApos : 0 ≤ A := by dsimp [A]; positivity
  have hQ1 := mul_le_mul_of_nonneg_left hInQ hApos
  have hQ2 := mul_le_mul_of_nonneg_left hOutQ hB.le
  rw [mul_one] at hQ1
  linarith

end OMA.P_mo_255634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255634.main) := by
  exact OMA.P_mo_255634.closure_counterexample OMA.P_mo_255634.prefixes_mem
    OMA.P_mo_255634.prefix_tendsto OMA.P_mo_255634.limit_excluded
