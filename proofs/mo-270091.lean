-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_270091

open scoped Topology Cardinal
open Filter Set Metric UniformSpace TopologicalSpace

namespace MO270091Proof

/-! ### Section 1: Dyadic step functions with the L^(1/2) metric -/

def DependsOn (n : ℕ) (f : (ℕ → Bool) → ℂ) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → f x = f y

lemma dependsOn_mono {n m : ℕ} {f : (ℕ → Bool) → ℂ} (hnm : n ≤ m) (hf : DependsOn n f) :
    DependsOn m f :=
  fun x y hxy => hf x y fun i hi => hxy i (lt_of_lt_of_le hi hnm)

def dyadicSubmodule : Submodule ℂ ((ℕ → Bool) → ℂ) where
  carrier := { f | ∃ n : ℕ, DependsOn n f }
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun x y hxy => ?_⟩
    have h1 := dependsOn_mono (le_max_left n m) hn x y hxy
    have h2 := dependsOn_mono (le_max_right n m) hm x y hxy
    simp [h1, h2]
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨n, hn⟩
    refine ⟨n, fun x y hxy => ?_⟩
    simp [hn x y hxy]

def Dyadic : Type := ↥dyadicSubmodule

instance : AddCommGroup Dyadic := inferInstanceAs (AddCommGroup ↥dyadicSubmodule)
instance : Module ℂ Dyadic := inferInstanceAs (Module ℂ ↥dyadicSubmodule)

def Dyadic.val (f : Dyadic) : (ℕ → Bool) → ℂ := Subtype.val f
lemma Dyadic.prop (f : Dyadic) : ∃ n : ℕ, DependsOn n f.val := Subtype.property f
def Dyadic.mk (f : (ℕ → Bool) → ℂ) (hf : ∃ n : ℕ, DependsOn n f) : Dyadic := ⟨f, hf⟩

lemma Dyadic.ext {f g : Dyadic} (h : ∀ ω, f.val ω = g.val ω) : f = g :=
  Subtype.ext (funext h)

@[simp] lemma Dyadic.val_zero (ω : ℕ → Bool) : (0 : Dyadic).val ω = 0 := rfl
@[simp] lemma Dyadic.val_add (f g : Dyadic) (ω : ℕ → Bool) :
    (f + g).val ω = f.val ω + g.val ω := rfl
@[simp] lemma Dyadic.val_sub (f g : Dyadic) (ω : ℕ → Bool) :
    (f - g).val ω = f.val ω - g.val ω := rfl
@[simp] lemma Dyadic.val_neg (f : Dyadic) (ω : ℕ → Bool) :
    (-f).val ω = -(f.val ω) := rfl
@[simp] lemma Dyadic.val_smul (c : ℂ) (f : Dyadic) (ω : ℕ → Bool) :
    (c • f).val ω = c * f.val ω := rfl
@[simp] lemma Dyadic.val_mk (f : (ℕ → Bool) → ℂ) (hf : ∃ n : ℕ, DependsOn n f) (ω : ℕ → Bool) :
    (Dyadic.mk f hf).val ω = f ω := rfl

lemma Dyadic.val_sum {ι : Type*} (s : Finset ι) (f : ι → Dyadic) (ω : ℕ → Bool) :
    (∑ i ∈ s, f i).val ω = ∑ i ∈ s, (f i).val ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [Finset.sum_cons, ih]

def snocBool {n : ℕ} (b : Fin n → Bool) (t : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.1 < n then b ⟨i.1, h⟩ else t

lemma snocBool_castSucc {n : ℕ} (b : Fin n → Bool) (t : Bool) (i : Fin n) :
    snocBool b t i.castSucc = b i := by
  simp [snocBool, i.2]

lemma snocBool_last {n : ℕ} (b : Fin n → Bool) (t : Bool) :
    snocBool b t (Fin.last n) = t := by
  simp [snocBool]

def pad {n : ℕ} (b : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then b ⟨i, h⟩ else false

lemma pad_lt {n : ℕ} (b : Fin n → Bool) {i : ℕ} (hi : i < n) :
    pad b i = b ⟨i, hi⟩ := by
  simp [pad, hi]

lemma pad_snocBool_lt {n : ℕ} (b : Fin n → Bool) (t : Bool) {i : ℕ} (hi : i < n) :
    pad (snocBool b t) i = pad b i := by
  have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
  rw [pad_lt _ hi', pad_lt _ hi]
  simp [snocBool, hi]

def finSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun b := (fun i => b i.castSucc, b (Fin.last n))
  invFun p := snocBool p.1 p.2
  left_inv b := by
    funext i
    dsimp only
    by_cases h : i.1 < n
    · have hi : i = (⟨i.1, h⟩ : Fin n).castSucc := by ext; rfl
      rw [hi, snocBool_castSucc]
    · have hi : i = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := i.2
        omega
      rw [hi, snocBool_last]
  right_inv p := by
    ext i
    · exact snocBool_castSucc p.1 p.2 i
    · exact snocBool_last p.1 p.2

noncomputable def avg (n : ℕ) (f : (ℕ → Bool) → ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ b : Fin n → Bool, Real.sqrt ‖f (pad b)‖

lemma avg_succ_of_dependsOn {n : ℕ} {f : (ℕ → Bool) → ℂ} (hf : DependsOn n f) :
    avg (n + 1) f = avg n f := by
  unfold avg
  have hsum :
      (∑ b : Fin (n + 1) → Bool, Real.sqrt ‖f (pad b)‖) =
        2 * ∑ b : Fin n → Bool, Real.sqrt ‖f (pad b)‖ := by
    rw [← Equiv.sum_comp (finSuccBoolEquiv n).symm]
    simp only [finSuccBoolEquiv, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ b : Fin n → Bool,
        (∑ t : Bool, Real.sqrt ‖f (pad (snocBool b t))‖) = 2 * Real.sqrt ‖f (pad b)‖ := by
      intro b
      rw [Fintype.sum_bool]
      have h1 : f (pad (snocBool b true)) = f (pad b) :=
        hf _ _ fun i hi => pad_snocBool_lt b true hi
      have h2 : f (pad (snocBool b false)) = f (pad b) :=
        hf _ _ fun i hi => pad_snocBool_lt b false hi
      rw [h1, h2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hsum, pow_succ]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2]

lemma avg_eq_of_dependsOn_le {n m : ℕ} {f : (ℕ → Bool) → ℂ} (hf : DependsOn n f) (hnm : n ≤ m) :
    avg m f = avg n f := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [avg_succ_of_dependsOn (dependsOn_mono hnk hf), ih]

lemma avg_eq_of_dependsOn {n m : ℕ} {f : (ℕ → Bool) → ℂ}
    (hn : DependsOn n f) (hm : DependsOn m f) : avg n f = avg m f := by
  rw [← avg_eq_of_dependsOn_le hn (le_max_left n m),
      ← avg_eq_of_dependsOn_le hm (le_max_right n m)]

noncomputable def qnorm (f : Dyadic) : ℝ :=
  avg (Classical.choose f.prop) f.val

lemma qnorm_eq (f : Dyadic) {n : ℕ} (hn : DependsOn n f.val) : qnorm f = avg n f.val :=
  avg_eq_of_dependsOn (Classical.choose_spec f.prop) hn

lemma qnorm_nonneg (f : Dyadic) : 0 ≤ qnorm f := by
  rcases f.prop with ⟨n, hn⟩
  rw [qnorm_eq f hn, avg]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma qnorm_zero : qnorm 0 = 0 := by
  rw [qnorm_eq 0 (n := 0) (fun _ _ _ => rfl), avg]
  simp

lemma qnorm_neg (f : Dyadic) : qnorm (-f) = qnorm f := by
  rcases f.prop with ⟨n, hn⟩
  have hn' : DependsOn n (-f).val := fun x y hxy => by
    simp [hn x y hxy]
  rw [qnorm_eq (-f) hn', qnorm_eq f hn, avg, avg]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

lemma sqrt_norm_add_le (a b : ℂ) : Real.sqrt ‖a + b‖ ≤ Real.sqrt ‖a‖ + Real.sqrt ‖b‖ := by
  have h1 : 0 ≤ Real.sqrt ‖a‖ + Real.sqrt ‖b‖ := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨h1, ?_⟩
  have hsq : (Real.sqrt ‖a‖ + Real.sqrt ‖b‖) ^ 2 =
      ‖a‖ + ‖b‖ + 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by
    calc (Real.sqrt ‖a‖ + Real.sqrt ‖b‖) ^ 2
        = Real.sqrt ‖a‖ ^ 2 + Real.sqrt ‖b‖ ^ 2 + 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by ring
      _ = ‖a‖ + ‖b‖ + 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by
          rw [Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b)]
  rw [hsq]
  have h2 : 0 ≤ 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by positivity
  linarith [norm_add_le a b]

lemma qnorm_add_le (f g : Dyadic) : qnorm (f + g) ≤ qnorm f + qnorm g := by
  rcases f.prop with ⟨n, hn⟩
  rcases g.prop with ⟨m, hm⟩
  let k := max n m
  have hnk : DependsOn k f.val := dependsOn_mono (le_max_left n m) hn
  have hmk : DependsOn k g.val := dependsOn_mono (le_max_right n m) hm
  have hfg : DependsOn k (f + g).val := fun x y hxy => by
    simp [hnk x y hxy, hmk x y hxy]
  rw [qnorm_eq (f + g) hfg, qnorm_eq f hnk, qnorm_eq g hmk, avg, avg, avg, ← mul_add,
      ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
  exact sqrt_norm_add_le (f.val (pad b)) (g.val (pad b))

lemma qnorm_smul (c : ℂ) (f : Dyadic) : qnorm (c • f) = Real.sqrt ‖c‖ * qnorm f := by
  rcases f.prop with ⟨n, hn⟩
  have hcf : DependsOn n (c • f).val := fun x y hxy => by
    simp [hn x y hxy]
  rw [qnorm_eq (c • f) hcf, qnorm_eq f hn, avg, avg]
  have hsum :
      (∑ b : Fin n → Bool, Real.sqrt ‖(c • f).val (pad b)‖) =
        Real.sqrt ‖c‖ * ∑ b : Fin n → Bool, Real.sqrt ‖f.val (pad b)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Real.sqrt_mul (norm_nonneg c)]
  rw [hsum]
  ring

lemma eq_zero_of_qnorm_eq_zero (f : Dyadic) (h : qnorm f = 0) : f = 0 := by
  rcases f.prop with ⟨n, hn⟩
  rw [qnorm_eq f hn, avg] at h
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
  have hsum : ∑ b : Fin n → Bool, Real.sqrt ‖f.val (pad b)‖ = 0 := by
    rcases mul_eq_zero.mp h with h0 | h0
    · linarith
    · exact h0
  have hterm : ∀ b : Fin n → Bool, f.val (pad b) = 0 := by
    intro b
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.sqrt_nonneg _)).mp hsum b
      (Finset.mem_univ b)
    have hnorm : ‖f.val (pad b)‖ = 0 := by
      have := congrArg (fun r => r ^ 2) h0
      simpa [Real.sq_sqrt (norm_nonneg _)] using this
    exact norm_eq_zero.mp hnorm
  apply Dyadic.ext
  intro ω
  let b : Fin n → Bool := fun i => ω i.1
  have hagree : f.val ω = f.val (pad b) := hn ω (pad b) fun i hi => by
    rw [pad_lt b hi]
  rw [hagree, hterm b, Dyadic.val_zero]

noncomputable instance instMetricSpaceDyadic : MetricSpace Dyadic where
  dist f g := qnorm (f - g)
  dist_self f := by simp [qnorm_zero]
  dist_comm f g := by
    rw [← qnorm_neg (g - f), neg_sub]
  dist_triangle f g h := by
    have heq : f - h = (f - g) + (g - h) := by abel
    rw [heq]
    exact qnorm_add_le (f - g) (g - h)
  eq_of_dist_eq_zero {f g} h := sub_eq_zero.mp (eq_zero_of_qnorm_eq_zero (f - g) h)

lemma dist_dyadic_def (f g : Dyadic) : dist f g = qnorm (f - g) := rfl

lemma dist_dyadic_add_right (f g h : Dyadic) : dist (f + h) (g + h) = dist f g := by
  simp [dist_dyadic_def]

lemma dist_dyadic_smul (c : ℂ) (f g : Dyadic) :
    dist (c • f) (c • g) = Real.sqrt ‖c‖ * dist f g := by
  rw [dist_dyadic_def, dist_dyadic_def, ← smul_sub, qnorm_smul]

instance instIsUniformAddGroupDyadic : IsUniformAddGroup Dyadic where
  uniformContinuous_sub := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Prod.dist_eq, max_lt_iff] at h
    rw [dist_dyadic_def]
    have heq : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) + (-(b₁ - b₂)) := by abel
    rw [heq]
    calc qnorm ((a₁ - a₂) + (-(b₁ - b₂)))
        ≤ qnorm (a₁ - a₂) + qnorm (-(b₁ - b₂)) := qnorm_add_le _ _
      _ = dist a₁ a₂ + dist b₁ b₂ := by rw [qnorm_neg]; rfl
      _ < ε / 2 + ε / 2 := add_lt_add h.1 h.2
      _ = ε := add_halves ε

instance instUniformContinuousConstSMulDyadic : UniformContinuousConstSMul ℂ Dyadic where
  uniformContinuous_const_smul c := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / (Real.sqrt ‖c‖ + 1), by positivity, fun {f g} hfg => ?_⟩
    rw [dist_dyadic_smul]
    have h1 : Real.sqrt ‖c‖ < Real.sqrt ‖c‖ + 1 := lt_add_one _
    have h2 : 0 ≤ dist f g := dist_nonneg
    calc Real.sqrt ‖c‖ * dist f g
        ≤ (Real.sqrt ‖c‖ + 1) * dist f g := mul_le_mul_of_nonneg_right h1.le h2
      _ < (Real.sqrt ‖c‖ + 1) * (ε / (Real.sqrt ‖c‖ + 1)) :=
          mul_lt_mul_of_pos_left hfg (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

def cylInd (n : ℕ) (b : Fin n → Bool) : Dyadic :=
  Dyadic.mk (fun ω => if ∀ i : Fin n, ω i.1 = b i then (1 : ℂ) else 0)
    ⟨n, fun x y hxy => by
      have hiff : (∀ i : Fin n, x i.1 = b i) ↔ (∀ i : Fin n, y i.1 = b i) :=
        forall_congr' fun i => by rw [hxy i.1 i.2]
      simp [hiff]⟩

lemma cylInd_apply_pad {n : ℕ} (b b' : Fin n → Bool) :
    (cylInd n b).val (pad b') = if b' = b then (1 : ℂ) else 0 := by
  have hiff : (∀ i : Fin n, pad b' i.1 = b i) ↔ b' = b := by
    constructor
    · intro h
      funext i
      have hi := h i
      rwa [pad_lt b' i.2] at hi
    · rintro rfl i
      exact pad_lt b' i.2
  simp [cylInd, hiff]

lemma qnorm_cylInd (n : ℕ) (b : Fin n → Bool) : qnorm (cylInd n b) = 1 / (2 : ℝ) ^ n := by
  have hn : DependsOn n (cylInd n b).val := fun x y hxy => by
    have hiff : (∀ i : Fin n, x i.1 = b i) ↔ (∀ i : Fin n, y i.1 = b i) :=
      forall_congr' fun i => by rw [hxy i.1 i.2]
    simp [cylInd, hiff]
  rw [qnorm_eq (cylInd n b) hn, avg]
  have hsum : (∑ b' : Fin n → Bool, Real.sqrt ‖(cylInd n b).val (pad b')‖) = 1 := by
    have hterm : ∀ b' : Fin n → Bool,
        Real.sqrt ‖(cylInd n b).val (pad b')‖ = if b' = b then 1 else 0 := by
      intro b'
      rw [cylInd_apply_pad]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  rw [hsum, mul_one]

lemma cylInd_split (n : ℕ) (b : Fin n → Bool) :
    cylInd n b = cylInd (n + 1) (snocBool b false) + cylInd (n + 1) (snocBool b true) := by
  apply Dyadic.ext
  intro ω
  rw [Dyadic.val_add]
  simp only [cylInd, Dyadic.val_mk]
  by_cases h : ∀ i : Fin n, ω i.1 = b i
  · cases hωn : ω n
    · have hfalse : ∀ i : Fin (n + 1), ω i.1 = snocBool b false i := by
        intro i
        by_cases hi : i.1 < n
        · simp [snocBool, hi, h ⟨i.1, hi⟩]
        · have heq : i.1 = n := by omega
          simp [snocBool, heq, hωn]
      have htrue : ¬ ∀ i : Fin (n + 1), ω i.1 = snocBool b true i := by
        intro ht
        have := ht (Fin.last n)
        simp [snocBool_last, hωn] at this
      rw [if_pos h, if_pos hfalse, if_neg htrue, add_zero]
    · have htrue : ∀ i : Fin (n + 1), ω i.1 = snocBool b true i := by
        intro i
        by_cases hi : i.1 < n
        · simp [snocBool, hi, h ⟨i.1, hi⟩]
        · have heq : i.1 = n := by omega
          simp [snocBool, heq, hωn]
      have hfalse : ¬ ∀ i : Fin (n + 1), ω i.1 = snocBool b false i := by
        intro hf
        have := hf (Fin.last n)
        simp [snocBool_last, hωn] at this
      rw [if_pos h, if_neg hfalse, if_pos htrue, zero_add]
  · have hfalse : ¬ ∀ i : Fin (n + 1), ω i.1 = snocBool b false i := by
      intro hf
      apply h
      intro j
      simpa [snocBool_castSucc] using hf j.castSucc
    have htrue : ¬ ∀ i : Fin (n + 1), ω i.1 = snocBool b true i := by
      intro ht
      apply h
      intro j
      simpa [snocBool_castSucc] using ht j.castSucc
    rw [if_neg h, if_neg hfalse, if_neg htrue, add_zero]

lemma dyadic_eq_sum_cylInd (f : Dyadic) {n : ℕ} (hn : DependsOn n f.val) :
    f = ∑ b : Fin n → Bool, f.val (pad b) • cylInd n b := by
  apply Dyadic.ext
  intro ω
  let b₀ : Fin n → Bool := fun i => ω i.1
  have h1 : f.val ω = f.val (pad b₀) := hn ω (pad b₀) fun i hi => by rw [pad_lt b₀ hi]
  rw [h1, Dyadic.val_sum]
  have hcyl : ∀ b : Fin n → Bool, (cylInd n b).val ω = if b = b₀ then 1 else 0 := by
    intro b
    have hiff : (∀ i : Fin n, ω i.1 = b i) ↔ b = b₀ := by
      constructor
      · intro h
        funext i
        exact (h i).symm
      · rintro rfl i
        rfl
    simp [cylInd, hiff]
  simp_rw [Dyadic.val_smul, hcyl, mul_ite, mul_one, mul_zero]
  simp

noncomputable def ratDyadic (p : Σ n : ℕ, (Fin n → Bool) → ℚ × ℚ) : Dyadic :=
  ∑ b : Fin p.1 → Bool, (((p.2 b).1 : ℂ) + ((p.2 b).2 : ℂ) * Complex.I) • cylInd p.1 b

lemma denseRange_ratDyadic : DenseRange ratDyadic := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  rcases f.prop with ⟨n, hn⟩
  have hchoose : ∀ b : Fin n → Bool,
      ∃ q : ℚ × ℚ, ‖f.val (pad b) - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ < ε ^ 2 := by
    intro b
    obtain ⟨r₁, hr₁⟩ := exists_rat_near (f.val (pad b)).re (by positivity : 0 < ε ^ 2 / 2)
    obtain ⟨r₂, hr₂⟩ := exists_rat_near (f.val (pad b)).im (by positivity : 0 < ε ^ 2 / 2)
    refine ⟨(r₁, r₂), ?_⟩
    have hsub : f.val (pad b) - ((r₁ : ℂ) + (r₂ : ℂ) * Complex.I) =
        (((f.val (pad b)).re - (r₁ : ℝ) : ℝ) : ℂ) +
        (((f.val (pad b)).im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub]
    calc ‖(((f.val (pad b)).re - (r₁ : ℝ) : ℝ) : ℂ) +
            (((f.val (pad b)).im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((f.val (pad b)).re - (r₁ : ℝ) : ℝ) : ℂ)‖ +
          ‖(((f.val (pad b)).im - (r₂ : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(f.val (pad b)).re - (r₁ : ℝ)| + |(f.val (pad b)).im - (r₂ : ℝ)| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := add_lt_add hr₁ hr₂
      _ = ε ^ 2 := add_halves _
  choose g hg using hchoose
  refine ⟨⟨n, g⟩, ?_⟩
  rw [dist_dyadic_def]
  have hgn : DependsOn n (ratDyadic ⟨n, g⟩).val := by
    intro x y hxy
    simp only [ratDyadic, Dyadic.val_sum, Dyadic.val_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hiff : (∀ i : Fin n, x i.1 = b i) ↔ (∀ i : Fin n, y i.1 = b i) :=
      forall_congr' fun i => by rw [hxy i.1 i.2]
    simp [cylInd, hiff]
  have hdiff : DependsOn n (f - ratDyadic ⟨n, g⟩).val := fun x y hxy => by
    simp [hn x y hxy, hgn x y hxy]
  rw [qnorm_eq (f - ratDyadic ⟨n, g⟩) hdiff, avg]
  have hval : ∀ b : Fin n → Bool,
      (ratDyadic ⟨n, g⟩).val (pad b) = ((g b).1 : ℂ) + ((g b).2 : ℂ) * Complex.I := by
    intro b
    simp only [ratDyadic, Dyadic.val_sum, Dyadic.val_smul, cylInd_apply_pad, mul_ite, mul_one,
      mul_zero]
    simp
  have hterm : ∀ b : Fin n → Bool, Real.sqrt ‖(f - ratDyadic ⟨n, g⟩).val (pad b)‖ < ε := by
    intro b
    rw [Dyadic.val_sub, hval b]
    exact (Real.sqrt_lt' hε).mpr (hg b)
  have hsum : (∑ b : Fin n → Bool, Real.sqrt ‖(f - ratDyadic ⟨n, g⟩).val (pad b)‖) <
      (2 : ℝ) ^ n * ε := by
    calc (∑ b : Fin n → Bool, Real.sqrt ‖(f - ratDyadic ⟨n, g⟩).val (pad b)‖)
        < ∑ _b : Fin n → Bool, ε :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hterm b
      _ = (Fintype.card (Fin n → Bool) : ℝ) * ε := by simp
      _ = (2 : ℝ) ^ n * ε := by simp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (1 / (2 : ℝ) ^ n) * ∑ b : Fin n → Bool, Real.sqrt ‖(f - ratDyadic ⟨n, g⟩).val (pad b)‖
      < (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * ε) := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = ε := by field_simp [h2pos.ne']

instance instSeparableSpaceDyadic : SeparableSpace Dyadic :=
  ⟨⟨Set.range ratDyadic, Set.countable_range ratDyadic, denseRange_ratDyadic⟩⟩

/-! ### Section 2: Completion LHalf -/

abbrev LHalf := UniformSpace.Completion Dyadic

lemma dist_add_right_lhalf (x y z : LHalf) : dist (x + z) (y + z) = dist x y := by
  refine Completion.induction_on₃ x y z ?_ ?_
  · exact isClosed_eq
      (continuous_dist.comp ((continuous_fst.add (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))))
      (continuous_dist.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  · intro a b c
    rw [← Completion.coe_add, ← Completion.coe_add, Completion.dist_eq, Completion.dist_eq]
    exact dist_dyadic_add_right a b c

lemma dist_sub_zero_lhalf (x y : LHalf) : dist (x - y) 0 = dist x y := by
  have h := dist_add_right_lhalf (x - y) 0 y
  simpa using h.symm

lemma dist_neg_zero_lhalf (x : LHalf) : dist (-x) 0 = dist x 0 := by
  have h := dist_sub_zero_lhalf 0 x
  simpa [dist_comm] using h

lemma dist_add_zero_le_lhalf (x y : LHalf) : dist (x + y) 0 ≤ dist x 0 + dist y 0 := by
  calc dist (x + y) 0
      ≤ dist (x + y) y + dist y 0 := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by
        have h := dist_add_right_lhalf x 0 y
        simpa using h

lemma dist_finset_sum_zero_le {ι : Type*} (s : Finset ι) (f : ι → LHalf) :
    dist (∑ i ∈ s, f i) 0 ≤ ∑ i ∈ s, dist (f i) 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (dist_add_zero_le_lhalf (f a) _).trans (add_le_add le_rfl ih)

lemma dist_smul_lhalf (c : ℂ) (x y : LHalf) :
    dist (c • x) (c • y) = Real.sqrt ‖c‖ * dist x y := by
  refine Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_eq
      (continuous_dist.comp (((continuous_const_smul c).comp continuous_fst).prodMk
        ((continuous_const_smul c).comp continuous_snd)))
      (continuous_const.mul continuous_dist)
  · intro a b
    rw [← Completion.coe_smul, ← Completion.coe_smul, Completion.dist_eq, Completion.dist_eq]
    exact dist_dyadic_smul c a b

lemma dist_smul_zero_lhalf (c : ℂ) (x : LHalf) :
    dist (c • x) 0 = Real.sqrt ‖c‖ * dist x 0 := by
  simpa [smul_zero] using dist_smul_lhalf c x 0

lemma dist_smul_pair_lhalf (c₁ c₂ : ℂ) (x : LHalf) :
    dist (c₁ • x) (c₂ • x) = Real.sqrt ‖c₁ - c₂‖ * dist x 0 := by
  rw [← dist_sub_zero_lhalf, ← sub_smul, dist_smul_zero_lhalf]

instance instContinuousSMulLHalf : ContinuousSMul ℂ LHalf where
  continuous_smul := by
    rw [Metric.continuous_iff]
    rintro ⟨c₀, x₀⟩ ε hε
    let A : ℝ := Real.sqrt (‖c₀‖ + 1) + 1
    let B : ℝ := dist x₀ 0 + 1
    have hA : 0 < A := by positivity
    have hB : 0 < B := by positivity
    let δ : ℝ := min 1 (min (ε / (2 * A)) ((ε / (2 * B)) ^ 2))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨c, x⟩ hcx
    rw [Prod.dist_eq, max_lt_iff] at hcx
    have hc1 : dist c c₀ < 1 := lt_of_lt_of_le hcx.1 (min_le_left _ _)
    have hxA : dist x x₀ < ε / (2 * A) :=
      lt_of_lt_of_le hcx.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hcB : dist c c₀ < (ε / (2 * B)) ^ 2 :=
      lt_of_lt_of_le hcx.1 ((min_le_right _ _).trans (min_le_right _ _))
    have hcnorm : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have hsub : ‖c - c₀‖ < 1 := by simpa [Complex.dist_eq] using hc1
      calc ‖c‖ = ‖(c - c₀) + c₀‖ := by ring_nf
        _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖c₀‖ := by linarith
        _ = ‖c₀‖ + 1 := add_comm _ _
    have hsqrtc : Real.sqrt ‖c‖ ≤ A :=
      (Real.sqrt_le_sqrt hcnorm).trans (le_add_of_nonneg_right zero_le_one)
    have hterm1 : Real.sqrt ‖c‖ * dist x x₀ < ε / 2 := by
      calc Real.sqrt ‖c‖ * dist x x₀
          ≤ A * dist x x₀ := mul_le_mul_of_nonneg_right hsqrtc dist_nonneg
        _ < A * (ε / (2 * A)) := mul_lt_mul_of_pos_left hxA hA
        _ = ε / 2 := by field_simp [hA.ne']
    have hsqrtcc : Real.sqrt ‖c - c₀‖ < ε / (2 * B) := by
      rw [Real.sqrt_lt' (by positivity)]
      simpa [Complex.dist_eq] using hcB
    have hterm2 : Real.sqrt ‖c - c₀‖ * dist x₀ 0 < ε / 2 := by
      calc Real.sqrt ‖c - c₀‖ * dist x₀ 0
          ≤ Real.sqrt ‖c - c₀‖ * B :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
        _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hsqrtcc hB
        _ = ε / 2 := by field_simp [hB.ne']
    calc dist (c • x) (c₀ • x₀)
        ≤ dist (c • x) (c • x₀) + dist (c • x₀) (c₀ • x₀) := dist_triangle _ _ _
      _ = Real.sqrt ‖c‖ * dist x x₀ + Real.sqrt ‖c - c₀‖ * dist x₀ 0 := by
          rw [dist_smul_lhalf, dist_smul_pair_lhalf]
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε

/-! ### Section 3: Day theorem and finite-dimensional subspaces -/

lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih]

lemma dual_cylInd_eq_zero (φ : LHalf →L[ℂ] ℂ) (n : ℕ) (b : Fin n → Bool) :
    φ (cylInd n b : LHalf) = 0 := by
  have hstep : ∀ k : ℕ, ∃ b' : Fin (n + k) → Bool,
      ‖φ (cylInd n b : LHalf)‖ ≤ (2 : ℝ) ^ k * ‖φ (cylInd (n + k) b' : LHalf)‖ := by
    intro k
    induction k with
    | zero =>
      exact ⟨b, by simp⟩
    | succ k ih =>
      rcases ih with ⟨b', hb'⟩
      have hsplit : (cylInd (n + k) b' : LHalf) =
          (cylInd (n + k + 1) (snocBool b' false) : LHalf) +
          (cylInd (n + k + 1) (snocBool b' true) : LHalf) := by
        rw [← Completion.coe_add, ← cylInd_split]
      have hle : ‖φ (cylInd (n + k) b' : LHalf)‖ ≤
          ‖φ (cylInd (n + k + 1) (snocBool b' false) : LHalf)‖ +
          ‖φ (cylInd (n + k + 1) (snocBool b' true) : LHalf)‖ := by
        rw [hsplit, map_add]
        exact norm_add_le _ _
      by_cases hcmp :
          ‖φ (cylInd (n + k + 1) (snocBool b' false) : LHalf)‖ ≤
          ‖φ (cylInd (n + k + 1) (snocBool b' true) : LHalf)‖
      · refine ⟨snocBool b' true, ?_⟩
        calc ‖φ (cylInd n b : LHalf)‖
            ≤ (2 : ℝ) ^ k * ‖φ (cylInd (n + k) b' : LHalf)‖ := hb'
          _ ≤ (2 : ℝ) ^ k * (2 * ‖φ (cylInd (n + k + 1) (snocBool b' true) : LHalf)‖) := by
              gcongr; linarith
          _ = (2 : ℝ) ^ (k + 1) * ‖φ (cylInd (n + k + 1) (snocBool b' true) : LHalf)‖ := by
              ring
      · refine ⟨snocBool b' false, ?_⟩
        calc ‖φ (cylInd n b : LHalf)‖
            ≤ (2 : ℝ) ^ k * ‖φ (cylInd (n + k) b' : LHalf)‖ := hb'
          _ ≤ (2 : ℝ) ^ k * (2 * ‖φ (cylInd (n + k + 1) (snocBool b' false) : LHalf)‖) := by
              gcongr; linarith
          _ = (2 : ℝ) ^ (k + 1) * ‖φ (cylInd (n + k + 1) (snocBool b' false) : LHalf)‖ := by
              ring
  choose bseq hbseq using hstep
  let u : ℕ → LHalf := fun k => ((2 : ℂ) ^ k) • (cylInd (n + k) (bseq k) : LHalf)
  have hdist : ∀ k : ℕ, dist (u k) 0 = (1 / (2 : ℝ) ^ n) * (1 / Real.sqrt 2) ^ k := by
    intro k
    simp only [u, dist_smul_zero_lhalf]
    have hnorm : ‖(2 : ℂ) ^ k‖ = (2 : ℝ) ^ k := by simp
    have hcoe : dist (cylInd (n + k) (bseq k) : LHalf) 0 = 1 / (2 : ℝ) ^ (n + k) := by
      rw [← Completion.coe_zero, Completion.dist_eq, dist_dyadic_def, sub_zero, qnorm_cylInd]
    rw [hnorm, hcoe, real_sqrt_pow (by positivity : (0 : ℝ) ≤ 2), pow_add, one_div_pow]
    have hsq : (Real.sqrt 2) ^ k ≠ 0 := pow_ne_zero k (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    rw [h2]
    field_simp [hsq, h2n]
  have hlt1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    have h1 : (1 : ℝ) < 2 := one_lt_two
    simpa using Real.sqrt_lt_sqrt zero_le_one h1
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [hdist]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
    simpa using hpow.const_mul (1 / (2 : ℝ) ^ n)
  have hφu : Tendsto (fun k => ‖φ (u k)‖) atTop (𝓝 0) := by
    have := ((continuous_norm.comp φ.continuous).tendsto 0).comp hu0
    simpa only [Function.comp_def, map_zero, norm_zero] using this
  have hle : ∀ k : ℕ, ‖φ (cylInd n b : LHalf)‖ ≤ ‖φ (u k)‖ := by
    intro k
    simpa [u, map_smul, norm_smul] using hbseq k
  have hle0 : ‖φ (cylInd n b : LHalf)‖ ≤ 0 :=
    ge_of_tendsto' hφu hle
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

theorem dual_eq_zero (φ : LHalf →L[ℂ] ℂ) : φ = 0 := by
  ext x
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq φ.continuous continuous_const
  · intro f
    rcases f.prop with ⟨n, hn⟩
    rw [dyadic_eq_sum_cylInd f hn]
    have hcoe : ((∑ b : Fin n → Bool, f.val (pad b) • cylInd n b : Dyadic) : LHalf) =
        ∑ b : Fin n → Bool, f.val (pad b) • (cylInd n b : LHalf) := by
      induction (Finset.univ : Finset (Fin n → Bool)) using Finset.cons_induction with
      | empty => simp [Completion.coe_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Completion.coe_add, Completion.coe_smul, ih]
    rw [hcoe, map_sum]
    simp [map_smul, dual_cylInd_eq_zero]

lemma fin_linearEquiv_lower_bound {n : ℕ} (y : Fin n → LHalf) (hy : LinearIndependent ℂ y) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : Fin n → ℂ, m * Real.sqrt ‖c‖ ≤ dist (∑ i, c i • y i) 0 := by
  cases n with
  | zero =>
    refine ⟨1, zero_lt_one, fun c => ?_⟩
    have hc : c = 0 := Subsingleton.elim c 0
    rw [hc, norm_zero, Real.sqrt_zero, mul_zero]
    exact dist_nonneg
  | succ k =>
    let S : Set (Fin (k + 1) → ℂ) := Metric.sphere 0 1
    have hScomp : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      refine ⟨fun _ => 1, ?_⟩
      simp [S, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    let g : (Fin (k + 1) → ℂ) → ℝ := fun c => dist (∑ i, c i • y i) 0
    have hgcont : Continuous g :=
      Continuous.dist
        (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
        continuous_const
    obtain ⟨c₀, hc₀S, hc₀min⟩ := hScomp.exists_isMinOn hSne hgcont.continuousOn
    have hc₀ne : c₀ ≠ 0 := by
      intro h0
      simp [S, h0] at hc₀S
    have hsumne : (∑ i, c₀ i • y i) ≠ 0 := by
      intro h0
      have := Fintype.linearIndependent_iff.mp hy c₀ h0
      exact hc₀ne (funext this)
    have hmpos : 0 < g c₀ := dist_pos.mpr hsumne
    refine ⟨g c₀, hmpos, fun c => ?_⟩
    by_cases hc : c = 0
    · simp [hc]
    · have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let u : Fin (k + 1) → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcnorm)]
        exact inv_mul_cancel₀ hcnorm.ne'
      have hgu : g c₀ ≤ g u := hc₀min huS
      have hgu_eq : g u = (Real.sqrt ‖c‖)⁻¹ * dist (∑ i, c i • y i) 0 := by
        have hsum : (∑ i, u i • y i) = ((‖c‖⁻¹ : ℝ) : ℂ) • (∑ i, c i • y i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [u, smul_smul]
        change dist (∑ i, u i • y i) 0 = _
        rw [hsum, dist_smul_zero_lhalf, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hcnorm), Real.sqrt_inv]
      rw [hgu_eq] at hgu
      have hsqrtpos : 0 < Real.sqrt ‖c‖ := Real.sqrt_pos.mpr hcnorm
      calc g c₀ * Real.sqrt ‖c‖
          ≤ ((Real.sqrt ‖c‖)⁻¹ * dist (∑ i, c i • y i) 0) * Real.sqrt ‖c‖ :=
            mul_le_mul_of_nonneg_right hgu hsqrtpos.le
        _ = dist (∑ i, c i • y i) 0 := by field_simp [hsqrtpos.ne']

lemma isClosed_of_finiteDimensional (E : Submodule ℂ LHalf) [FiniteDimensional ℂ E] :
    IsClosed (E : Set LHalf) := by
  let b := Module.finBasis ℂ E
  let y : Fin (Module.finrank ℂ E) → LHalf := fun i => (b i).1
  have hy : LinearIndependent ℂ y := b.linearIndependent.map' E.subtype E.ker_subtype
  obtain ⟨m, hmpos, hm⟩ := fin_linearEquiv_lower_bound y hy
  rw [← isSeqClosed_iff_isClosed]
  intro u w hu hw
  let c : ℕ → Fin (Module.finrank ℂ E) → ℂ := fun k => b.repr ⟨u k, hu k⟩
  have hrep : ∀ k : ℕ, u k = ∑ i, c k i • y i := by
    intro k
    have h : (⟨u k, hu k⟩ : E) = ∑ i, c k i • b i := (b.sum_repr ⟨u k, hu k⟩).symm
    have hval := congrArg Subtype.val h
    simpa only [y, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
  have hcauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (m * Real.sqrt ε) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hdist := hN k hk l hl
    have hdiff : u k - u l = ∑ i, (c k i - c l i) • y i := by
      rw [hrep k, hrep l, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul]
    have hlb : m * Real.sqrt ‖c k - c l‖ ≤ dist (u k) (u l) := by
      rw [← dist_sub_zero_lhalf, hdiff]
      exact hm (c k - c l)
    have hlt : Real.sqrt ‖c k - c l‖ < Real.sqrt ε := by
      have := lt_of_le_of_lt hlb hdist
      exact lt_of_mul_lt_mul_left this hmpos.le
    have hnorm : ‖c k - c l‖ < ε := by
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
      rwa [Real.mul_self_sqrt (norm_nonneg _), Real.mul_self_sqrt hε.le] at hsq
    rwa [dist_eq_norm]
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu' : Tendsto u atTop (𝓝 (∑ i, c₀ i • y i)) := by
    have hu_eq : u = fun k => ∑ i, c k i • y i := funext hrep
    rw [hu_eq]
    exact tendsto_finsetSum _ fun i _ => ((continuous_apply i).tendsto c₀ |>.comp hc₀).smul
      tendsto_const_nhds
  rw [tendsto_nhds_unique hw hu']
  exact Submodule.sum_mem E fun i _ => Submodule.smul_mem E _ (b i).2

lemma continuous_linearMap_of_finiteDimensional {E : Submodule ℂ LHalf} [FiniteDimensional ℂ E]
    (ψ : E →ₗ[ℂ] ℂ) : Continuous ψ := by
  let b := Module.finBasis ℂ E
  let y : Fin (Module.finrank ℂ E) → LHalf := fun i => (b i).1
  have hy : LinearIndependent ℂ y := b.linearIndependent.map' E.subtype E.ker_subtype
  obtain ⟨m, hmpos, hm⟩ := fin_linearEquiv_lower_bound y hy
  let C : ℝ := ∑ i, ‖ψ (b i)‖
  have hCnonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound : ∀ x : E, ‖ψ x‖ ≤ C * (dist x.1 0 / m) ^ 2 := by
    intro x
    let c : Fin (Module.finrank ℂ E) → ℂ := b.repr x
    have hx : x = ∑ i, c i • b i := (b.sum_repr x).symm
    have hx1 : x.1 = ∑ i, c i • y i := by
      simpa [y] using congrArg Subtype.val hx
    have hψ : ‖ψ x‖ ≤ C * ‖c‖ := by
      conv_lhs => rw [hx]
      rw [map_sum]
      calc ‖∑ i, ψ (c i • b i)‖
          ≤ ∑ i, ‖ψ (c i • b i)‖ := norm_sum_le _ _
        _ = ∑ i, ‖c i‖ * ‖ψ (b i)‖ := by simp [map_smul]
        _ ≤ ∑ i, ‖c‖ * ‖ψ (b i)‖ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
        _ = C * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
    have hlb : Real.sqrt ‖c‖ ≤ dist x.1 0 / m := by
      rw [le_div_iff₀ hmpos, mul_comm, hx1]
      exact hm c
    have hcnorm : ‖c‖ ≤ (dist x.1 0 / m) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlb 2
      rwa [Real.sq_sqrt (norm_nonneg _)] at this
    exact hψ.trans (mul_le_mul_of_nonneg_left hcnorm hCnonneg)
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let δ : ℝ := m * Real.sqrt (ε / (C + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hsub : dist (x - x₀).1 0 < δ := by
    change dist (x.1 - x₀.1) 0 < δ
    rwa [dist_sub_zero_lhalf]
  have hdiv : dist (x - x₀).1 0 / m < Real.sqrt (ε / (C + 1)) := by
    rw [div_lt_iff₀ hmpos]
    simpa [δ, mul_comm] using hsub
  have hsq : (dist (x - x₀).1 0 / m) ^ 2 < ε / (C + 1) := by
    have := pow_lt_pow_left₀ hdiv (by positivity) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  have hdiff : dist (ψ x) (ψ x₀) = ‖ψ (x - x₀)‖ := by
    rw [dist_eq_norm, ← map_sub]
  rw [hdiff]
  calc ‖ψ (x - x₀)‖
      ≤ C * (dist (x - x₀).1 0 / m) ^ 2 := hbound (x - x₀)
    _ ≤ (C + 1) * (dist (x - x₀).1 0 / m) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hsq (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma range_not_finiteDimensional (S : LHalf →L[ℂ] LHalf) (hS : S ≠ 0) :
    ¬ FiniteDimensional ℂ (LinearMap.range S.toLinearMap) := by
  intro hfin
  have hx : ∃ x₀ : LHalf, S x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hS (ContinuousLinearMap.ext h)
  rcases hx with ⟨x₀, hx₀⟩
  let E := LinearMap.range S.toLinearMap
  let y₀ : E := ⟨S x₀, x₀, rfl⟩
  have hy₀ : y₀ ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
  let b := Module.finBasis ℂ E
  have hrepr : b.repr y₀ ≠ 0 := fun h => hy₀ (b.repr.injective (by simpa using h))
  have hex : ∃ i, b.repr y₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  rcases hex with ⟨i, hi⟩
  let ψ : E →ₗ[ℂ] ℂ := b.coord i
  have hψcont : Continuous ψ := continuous_linearMap_of_finiteDimensional ψ
  let φ : LHalf →L[ℂ] ℂ :=
    { toLinearMap := ψ.comp S.toLinearMap.rangeRestrict
      cont := hψcont.comp (S.continuous.subtype_mk _) }
  have hφ0 : φ = 0 := dual_eq_zero φ
  have hval : φ x₀ = 0 := congrArg (fun f : LHalf →L[ℂ] ℂ => f x₀) hφ0
  exact hi hval

/-! ### Section 4: Continuum-rank range theorem -/

lemma sum_half_pow_succ_le_one (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
  have h : (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem continuum_le_rank_range (S : LHalf →L[ℂ] LHalf) (hS : S ≠ 0) :
    Cardinal.continuum ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) := by
  have hnotfin := range_not_finiteDimensional S hS
  -- Step 1: inductively build x : ℕ → LHalf with S (x n) ∉ span {S (x k) | k < n}
  have hexStep : ∀ (n : ℕ) (prev : ∀ k < n, LHalf),
      ∃ z : LHalf, S z ∉ Submodule.span ℂ (Set.range fun k : Fin n => S (prev k.1 k.2)) := by
    intro n prev
    let En := Submodule.span ℂ (Set.range fun k : Fin n => S (prev k.1 k.2))
    have hEnFin : FiniteDimensional ℂ En := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    by_contra h
    push Not at h
    have hle : LinearMap.range S.toLinearMap ≤ En := by
      rintro _ ⟨z, rfl⟩
      exact h z
    exact hnotfin (Submodule.finiteDimensional_of_le hle)
  let x : ℕ → LHalf :=
    WellFounded.fix Nat.lt_wfRel.wf fun n prev => Classical.choose (hexStep n prev)
  let y : ℕ → LHalf := fun n => S (x n)
  let E : ℕ → Submodule ℂ LHalf := fun n => Submodule.span ℂ (Set.range fun k : Fin n => y k.1)
  have hy_not_mem : ∀ n : ℕ, y n ∉ E n := by
    intro n
    have hfix : x n = Classical.choose (hexStep n fun k _ => x k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf _ n
    have hspec := Classical.choose_spec (hexStep n fun k _ => x k)
    change S (x n) ∉ Submodule.span ℂ (Set.range fun k : Fin n => S (x k.1))
    rwa [hfix]
  have hE_closed : ∀ n : ℕ, IsClosed (E n : Set LHalf) := by
    intro n
    have : FiniteDimensional ℂ (E n) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact isClosed_of_finiteDimensional (E n)
  have hdist_E : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ e ∈ E n, r ≤ dist (y n) e := by
    intro n
    have hopen : IsOpen (E n : Set LHalf)ᶜ := (hE_closed n).isOpen_compl
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen (y n) (hy_not_mem n)
    refine ⟨r, hrpos, fun e he => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : e ∈ Metric.ball (y n) r := by
      simpa [Metric.mem_ball, dist_comm] using hlt
    exact hrball hmem he
  choose r hrpos hrle using hdist_E
  have hy_pos : ∀ n : ℕ, 0 < dist (y n) 0 := by
    intro n
    exact lt_of_lt_of_le (hrpos n) (hrle n 0 (Submodule.zero_mem (E n)))
  -- Step 2: inductively choose positive scales ε : ℕ → ℝ
  let εStep : ∀ j : ℕ, (∀ k < j, { t : ℝ // 0 < t }) → { t : ℝ // 0 < t } := fun j prev =>
    let a₁ : ℝ := (1 / 2 : ℝ) ^ j / (dist (x j) 0 + 1)
    let B : Fin j → ℝ := fun k =>
      (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (prev k.1 k.2).1 * r k.1) /
        dist (y j) 0
    let s : Finset ℝ := insert a₁ (Finset.univ.image B)
    let M : ℝ := s.min' (Finset.insert_nonempty _ _)
    have hMpos : 0 < M := by
      rw [Finset.lt_min'_iff]
      intro val hval
      rcases Finset.mem_insert.mp hval with rfl | hmem
      · have : 0 ≤ dist (x j) 0 := dist_nonneg
        positivity
      · rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
        have h1 : 0 < (prev k.1 k.2).1 := (prev k.1 k.2).2
        have h2 : 0 < r k.1 := hrpos k.1
        have h3 : 0 < dist (y j) 0 := hy_pos j
        positivity
    ⟨M ^ 2, sq_pos_of_pos hMpos⟩
  let εSub : ℕ → { t : ℝ // 0 < t } := WellFounded.fix Nat.lt_wfRel.wf εStep
  let ε : ℕ → ℝ := fun j => (εSub j).1
  have hεpos : ∀ j : ℕ, 0 < ε j := fun j => (εSub j).2
  have hε_x : ∀ j : ℕ, Real.sqrt (ε j) * dist (x j) 0 ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hfix : εSub j = εStep j (fun k _ => εSub k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf εStep j
    let a₁ : ℝ := (1 / 2 : ℝ) ^ j / (dist (x j) 0 + 1)
    let B : Fin j → ℝ := fun k =>
      (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k.1) * r k.1) / dist (y j) 0
    let s : Finset ℝ := insert a₁ (Finset.univ.image B)
    let M : ℝ := s.min' (Finset.insert_nonempty _ _)
    have hεeq : ε j = M ^ 2 := congrArg Subtype.val hfix
    have hMnonneg : 0 ≤ M := by
      rw [Finset.le_min'_iff]
      intro val hval
      rcases Finset.mem_insert.mp hval with rfl | hmem
      · have : 0 ≤ dist (x j) 0 := dist_nonneg; positivity
      · rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
        have h1 : 0 ≤ r k.1 := (hrpos k.1).le
        have h2 : 0 ≤ dist (y j) 0 := (hy_pos j).le
        positivity
    have hMa₁ : M ≤ a₁ := Finset.min'_le s a₁ (Finset.mem_insert_self _ _)
    rw [hεeq, Real.sqrt_sq hMnonneg]
    have hd : 0 ≤ dist (x j) 0 := dist_nonneg
    calc M * dist (x j) 0
        ≤ a₁ * dist (x j) 0 := mul_le_mul_of_nonneg_right hMa₁ hd
      _ ≤ a₁ * (dist (x j) 0 + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = (1 / 2 : ℝ) ^ j := div_mul_cancel₀ _ (by positivity)
  have hε_y : ∀ k j : ℕ, k < j →
      Real.sqrt (ε j) * dist (y j) 0 ≤
        (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k) * r k) := by
    intro k j hkj
    have hfix : εSub j = εStep j (fun k _ => εSub k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf εStep j
    let a₁ : ℝ := (1 / 2 : ℝ) ^ j / (dist (x j) 0 + 1)
    let B : Fin j → ℝ := fun k =>
      (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k.1) * r k.1) / dist (y j) 0
    let s : Finset ℝ := insert a₁ (Finset.univ.image B)
    let M : ℝ := s.min' (Finset.insert_nonempty _ _)
    have hεeq : ε j = M ^ 2 := congrArg Subtype.val hfix
    have hMnonneg : 0 ≤ M := by
      rw [Finset.le_min'_iff]
      intro val hval
      rcases Finset.mem_insert.mp hval with rfl | hmem
      · have : 0 ≤ dist (x j) 0 := dist_nonneg; positivity
      · rcases Finset.mem_image.mp hmem with ⟨k', _, rfl⟩
        have h1 : 0 ≤ r k'.1 := (hrpos k'.1).le
        have h2 : 0 ≤ dist (y j) 0 := (hy_pos j).le
        positivity
    have hMB : M ≤ B ⟨k, hkj⟩ :=
      Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem B (Finset.mem_univ _)))
    rw [hεeq, Real.sqrt_sq hMnonneg]
    calc M * dist (y j) 0
        ≤ B ⟨k, hkj⟩ * dist (y j) 0 := mul_le_mul_of_nonneg_right hMB (hy_pos j).le
      _ = (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k) * r k) :=
          div_mul_cancel₀ _ (hy_pos j).ne'
  -- Step 3: scaled vectors u and v
  let u : ℕ → LHalf := fun j => ((ε j : ℝ) : ℂ) • x j
  let v : ℕ → LHalf := fun j => S (u j)
  have hv_eq : ∀ j : ℕ, v j = ((ε j : ℝ) : ℂ) • y j := fun j => by
    simp [v, u, y]
  have hu_dist : ∀ j : ℕ, dist (u j) 0 ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    rw [dist_smul_zero_lhalf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hεpos j)]
    exact hε_x j
  have hv_dist : ∀ k j : ℕ, k < j →
      dist (v j) 0 ≤ (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k) * r k) := by
    intro k j hkj
    rw [hv_eq j, dist_smul_zero_lhalf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hεpos j)]
    exact hε_y k j hkj
  have hv_mem_E : ∀ k j : ℕ, k < j → v k ∈ E j := by
    intro k j hkj
    rw [hv_eq k]
    refine Submodule.smul_mem (E j) _ ?_
    exact Submodule.subset_span ⟨⟨k, hkj⟩, rfl⟩
  have hv_lb : ∀ (j : ℕ) (c : ℂ) (e : LHalf), e ∈ E j →
      Real.sqrt ‖c‖ * (Real.sqrt (ε j) * r j) ≤ dist (c • v j) e := by
    intro j c e he
    by_cases hc : c = 0
    · simp [hc]
    · let d : ℂ := c * ((ε j : ℝ) : ℂ)
      have hd : d ≠ 0 := mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (hεpos j).ne')
      have hdnorm : ‖d‖ = ‖c‖ * ε j := by
        simp [d, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hεpos j)]
      have hde : d⁻¹ • e ∈ E j := Submodule.smul_mem (E j) d⁻¹ he
      have hr : r j ≤ dist (y j) (d⁻¹ • e) := hrle j _ hde
      have hcv : c • v j = d • y j := by rw [hv_eq j, smul_smul]
      rw [hcv]
      calc Real.sqrt ‖c‖ * (Real.sqrt (ε j) * r j)
          = Real.sqrt ‖d‖ * r j := by
            rw [hdnorm, Real.sqrt_mul (norm_nonneg c), mul_assoc]
        _ ≤ Real.sqrt ‖d‖ * dist (y j) (d⁻¹ • e) :=
            mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
        _ = dist (d • y j) (d • (d⁻¹ • e)) := (dist_smul_lhalf d (y j) (d⁻¹ • e)).symm
        _ = dist (d • y j) e := by rw [smul_inv_smul₀ hd]
  -- Step 4: power series z(t) = ∑ t^j u_j for t ∈ (0, 1)
  let sSum : Set.Ioo (0 : ℝ) 1 → ℕ → LHalf :=
    fun t N => ∑ j ∈ Finset.range N, ((t.1 : ℂ) ^ j) • u j
  have hsCauchy : ∀ t : Set.Ioo (0 : ℝ) 1, CauchySeq (sSum t) := by
    intro t
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_
    rw [one_mul, dist_comm, ← dist_sub_zero_lhalf]
    have hsub : sSum t (n + 1) - sSum t n = ((t.1 : ℂ) ^ n) • u n := by
      simp [sSum, Finset.sum_range_succ]
    rw [hsub, dist_smul_zero_lhalf]
    have htn : ‖(t.1 : ℂ) ^ n‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t.2.1]
      exact pow_le_one₀ t.2.1.le t.2.2.le
    calc Real.sqrt ‖(t.1 : ℂ) ^ n‖ * dist (u n) 0
        ≤ Real.sqrt 1 * dist (u n) 0 :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htn) dist_nonneg
      _ = dist (u n) 0 := by simp
      _ ≤ (1 / 2 : ℝ) ^ n := hu_dist n
  have hexZ : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ w : LHalf, Tendsto (sSum t) atTop (𝓝 w) :=
    fun t => cauchySeq_tendsto_of_complete (hsCauchy t)
  choose z hz using hexZ
  -- Step 5: linear independence of {S (z t) | t ∈ (0, 1)}
  let f : Set.Ioo (0 : ℝ) 1 → LinearMap.range S.toLinearMap :=
    fun t => ⟨S (z t), z t, rfl⟩
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s a hsum t₀ ht₀
    by_contra ha₀
    let s' := s.filter (fun t => a t ≠ 0)
    have ht₀' : t₀ ∈ s' := Finset.mem_filter.mpr ⟨ht₀, ha₀⟩
    have hs'ne : s'.Nonempty := ⟨t₀, ht₀'⟩
    have hsum' : (∑ t ∈ s', a t • S (z t)) = 0 := by
      have h1 : (∑ t ∈ s, a t • S (z t)) = 0 := by
        simpa [f] using congrArg Subtype.val hsum
      have h2 : (∑ t ∈ s', a t • S (z t)) = ∑ t ∈ s, a t • S (z t) := by
        refine Finset.sum_subset (Finset.filter_subset _ s) fun t ht hnot => ?_
        have hat : a t = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
        simp [hat]
      rw [h2, h1]
    let tmax := s'.max' hs'ne
    have htmax_mem : tmax ∈ s' := Finset.max'_mem s' hs'ne
    have hatmax : a tmax ≠ 0 := (Finset.mem_filter.mp htmax_mem).2
    have hle_tmax : ∀ t ∈ s', t.1 ≤ tmax.1 := fun t ht => Finset.le_max' s' t ht
    let c : ℕ → ℂ := fun j => ∑ t ∈ s', a t * (t.1 : ℂ) ^ j
    let M : ℝ := ∑ t ∈ s', ‖a t‖
    have hMnonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hc_upper : ∀ j : ℕ, ‖c j‖ ≤ M * tmax.1 ^ j := by
      intro j
      calc ‖∑ t ∈ s', a t * (t.1 : ℂ) ^ j‖
          ≤ ∑ t ∈ s', ‖a t * (t.1 : ℂ) ^ j‖ := norm_sum_le _ _
        _ = ∑ t ∈ s', ‖a t‖ * t.1 ^ j := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t.2.1]
        _ ≤ ∑ t ∈ s', ‖a t‖ * tmax.1 ^ j := Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.2.1.le (hle_tmax t ht) j) (norm_nonneg _)
        _ = M * tmax.1 ^ j := (Finset.sum_mul s' _ _).symm
    -- Show c k / tmax^k → a tmax
    have hratio_tendsto :
        Tendsto (fun k : ℕ => c k / (tmax.1 : ℂ) ^ k) atTop (𝓝 (a tmax)) := by
      have heq : ∀ k : ℕ, c k / (tmax.1 : ℂ) ^ k =
          a tmax + ∑ t ∈ s'.erase tmax, a t * (((t.1 / tmax.1 : ℝ) : ℂ) ^ k) := by
        intro k
        have htm0 : (tmax.1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr tmax.2.1.ne')
        rw [show c k = a tmax * (tmax.1 : ℂ) ^ k + ∑ t ∈ s'.erase tmax, a t * (t.1 : ℂ) ^ k from
          (Finset.add_sum_erase s' (fun t => a t * (t.1 : ℂ) ^ k) htmax_mem).symm]
        rw [add_div, mul_div_cancel_right₀ _ htm0, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_div_assoc, ← div_pow, Complex.ofReal_div]
      simp_rw [heq]
      have htail : Tendsto
          (fun k : ℕ => ∑ t ∈ s'.erase tmax, a t * (((t.1 / tmax.1 : ℝ) : ℂ) ^ k))
          atTop (𝓝 0) := by
        have hzero : (0 : ℂ) = ∑ _t ∈ s'.erase tmax, (0 : ℂ) := by simp
        rw [hzero]
        refine tendsto_finsetSum _ fun t ht => ?_
        have hmem := Finset.mem_erase.mp ht
        have hlt : t.1 < tmax.1 := lt_of_le_of_ne (hle_tmax t hmem.2) (fun h =>
          hmem.1 (Subtype.ext h))
        have hdiv_lt : t.1 / tmax.1 < 1 := (div_lt_one tmax.2.1).mpr hlt
        have hpow_real : Tendsto (fun k : ℕ => (t.1 / tmax.1) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg t.2.1.le tmax.2.1.le) hdiv_lt
        have hpow_c : Tendsto (fun k : ℕ => (((t.1 / tmax.1 : ℝ) : ℂ) ^ k)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).comp hpow_real
          simpa [Function.comp_def] using this
        simpa using hpow_c.const_mul (a t)
      simpa using htail.const_add (a tmax)
    have hnorm_tendsto :
        Tendsto (fun k : ℕ => ‖c k / (tmax.1 : ℂ) ^ k‖) atTop (𝓝 ‖a tmax‖) :=
      (continuous_norm.tendsto _).comp hratio_tendsto
    have hpos_a : 0 < ‖a tmax‖ := norm_pos_iff.mpr hatmax
    have hev_lb : ∀ᶠ k in atTop, ‖a tmax‖ / 2 * tmax.1 ^ k ≤ ‖c k‖ := by
      have hmem : Set.Ioi (‖a tmax‖ / 2) ∈ 𝓝 ‖a tmax‖ := Ioi_mem_nhds (half_lt_self hpos_a)
      filter_upwards [hnorm_tendsto.eventually hmem] with k hk
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos tmax.2.1] at hk
      have htmpos : 0 < tmax.1 ^ k := pow_pos tmax.2.1 k
      exact ((lt_div_iff₀ htmpos).mp hk).le
    -- Show ∑_{j < N} c j • v j → 0
    have hpartial_eq : ∀ N : ℕ,
        (∑ j ∈ Finset.range N, c j • v j) = ∑ t ∈ s', a t • S (sSum t N) := by
      intro N
      have h1 : ∀ t ∈ s', a t • S (sSum t N) =
          ∑ j ∈ Finset.range N, (a t * (t.1 : ℂ) ^ j) • v j := by
        intro t _
        simp only [sSum, map_sum, map_smul, Finset.smul_sum, smul_smul, v]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
    have hpartial_tendsto :
        Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, c j • v j) atTop (𝓝 0) := by
      simp_rw [hpartial_eq]
      rw [← hsum']
      refine tendsto_finsetSum _ fun t _ => ?_
      exact ((S.continuous.tendsto (z t)).comp (hz t)).const_smul (a t)
    -- Main inequality for every k
    have hmain : ∀ k : ℕ,
        Real.sqrt ‖c k‖ * (Real.sqrt (ε k) * r k) ≤
          Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) * (Real.sqrt (ε k) * r k) := by
      intro k
      have hforN : ∀ N : ℕ, k + 1 ≤ N →
          Real.sqrt ‖c k‖ * (Real.sqrt (ε k) * r k) ≤
            dist (∑ j ∈ Finset.range N, c j • v j) 0 +
              Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
                (Real.sqrt (ε k) * r k) := by
        intro N hN
        let e_k : LHalf := -(∑ j ∈ Finset.range k, c j • v j)
        have he_k : e_k ∈ E k := by
          refine Submodule.neg_mem (E k) (Submodule.sum_mem (E k) fun j hj => ?_)
          exact Submodule.smul_mem (E k) _ (hv_mem_E j k (Finset.mem_range.mp hj))
        have hstep1 : Real.sqrt ‖c k‖ * (Real.sqrt (ε k) * r k) ≤ dist (c k • v k) e_k :=
          hv_lb k (c k) e_k he_k
        have hsplit1 : dist (c k • v k) e_k = dist (∑ j ∈ Finset.range (k + 1), c j • v j) 0 := by
          rw [← dist_sub_zero_lhalf]
          simp [e_k, Finset.sum_range_succ, add_comm]
        have hsplit2 :
            (∑ j ∈ Finset.range N, c j • v j) =
              (∑ j ∈ Finset.range (k + 1), c j • v j) +
              (∑ j ∈ Finset.Ico (k + 1) N, c j • v j) :=
          (Finset.sum_range_add_sum_Ico _ hN).symm
        have hstep2 :
            dist (∑ j ∈ Finset.range (k + 1), c j • v j) 0 ≤
              dist (∑ j ∈ Finset.range N, c j • v j) 0 +
              dist (∑ j ∈ Finset.Ico (k + 1) N, c j • v j) 0 := by
          have heq : (∑ j ∈ Finset.range (k + 1), c j • v j) =
              (∑ j ∈ Finset.range N, c j • v j) + (-(∑ j ∈ Finset.Ico (k + 1) N, c j • v j)) := by
            rw [hsplit2]; abel
          rw [heq]
          exact (dist_add_zero_le_lhalf _ _).trans (by rw [dist_neg_zero_lhalf])
        have htail_bound :
            dist (∑ j ∈ Finset.Ico (k + 1) N, c j • v j) 0 ≤
              Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
                (Real.sqrt (ε k) * r k) := by
          let K : ℝ := Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
            (Real.sqrt (ε k) * r k)
          have hKnonneg : 0 ≤ K := by
            have := (hrpos k).le
            positivity
          calc dist (∑ j ∈ Finset.Ico (k + 1) N, c j • v j) 0
              ≤ ∑ j ∈ Finset.Ico (k + 1) N, dist (c j • v j) 0 := dist_finset_sum_zero_le _ _
            _ ≤ ∑ j ∈ Finset.Ico (k + 1) N, K * (1 / 2 : ℝ) ^ (j + 1) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hkj : k < j := Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1
                rw [dist_smul_zero_lhalf]
                have h1 : Real.sqrt ‖c j‖ ≤ Real.sqrt M * Real.sqrt (tmax.1 ^ k) := by
                  have hpow : tmax.1 ^ j ≤ tmax.1 ^ k :=
                    pow_le_pow_of_le_one tmax.2.1.le tmax.2.2.le hkj.le
                  calc Real.sqrt ‖c j‖
                      ≤ Real.sqrt (M * tmax.1 ^ j) := Real.sqrt_le_sqrt (hc_upper j)
                    _ ≤ Real.sqrt (M * tmax.1 ^ k) :=
                        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow hMnonneg)
                    _ = Real.sqrt M * Real.sqrt (tmax.1 ^ k) := Real.sqrt_mul hMnonneg _
                have h2 : dist (v j) 0 ≤
                    (1 / 2 : ℝ) ^ (j + 1) * (1 / ((k : ℝ) + 1)) * (Real.sqrt (ε k) * r k) := by
                  have hdiv : (1 / ((j : ℝ) + 1)) ≤ (1 / ((k : ℝ) + 1)) := by
                    have hkj' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by
                      have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj.le
                      linarith
                    exact one_div_le_one_div_of_le (by positivity) hkj'
                  calc dist (v j) 0
                      ≤ (1 / 2 : ℝ) ^ (j + 1) * (1 / ((j : ℝ) + 1)) * (Real.sqrt (ε k) * r k) :=
                        hv_dist k j hkj
                    _ ≤ (1 / 2 : ℝ) ^ (j + 1) * (1 / ((k : ℝ) + 1)) * (Real.sqrt (ε k) * r k) := by
                        have hpos1 : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
                        have hpos2 : 0 ≤ Real.sqrt (ε k) * r k :=
                          mul_nonneg (Real.sqrt_nonneg _) (hrpos k).le
                        gcongr
                calc Real.sqrt ‖c j‖ * dist (v j) 0
                    ≤ (Real.sqrt M * Real.sqrt (tmax.1 ^ k)) *
                        ((1 / 2 : ℝ) ^ (j + 1) * (1 / ((k : ℝ) + 1)) * (Real.sqrt (ε k) * r k)) :=
                      mul_le_mul h1 h2 dist_nonneg (by positivity)
                  _ = K * (1 / 2 : ℝ) ^ (j + 1) := by simp [K]; ring
            _ = K * ∑ j ∈ Finset.Ico (k + 1) N, (1 / 2 : ℝ) ^ (j + 1) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ K * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hKnonneg
                · intro j hj
                  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
                · intro j _ _; positivity
            _ ≤ K * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_succ_le_one N) hKnonneg
            _ = K := mul_one K
        calc Real.sqrt ‖c k‖ * (Real.sqrt (ε k) * r k)
            ≤ dist (∑ j ∈ Finset.range (k + 1), c j • v j) 0 := hsplit1 ▸ hstep1
          _ ≤ dist (∑ j ∈ Finset.range N, c j • v j) 0 +
              dist (∑ j ∈ Finset.Ico (k + 1) N, c j • v j) 0 := hstep2
          _ ≤ dist (∑ j ∈ Finset.range N, c j • v j) 0 +
              Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
                (Real.sqrt (ε k) * r k) := add_le_add le_rfl htail_bound
      have htend : Tendsto
          (fun N : ℕ => dist (∑ j ∈ Finset.range N, c j • v j) 0 +
            Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
              (Real.sqrt (ε k) * r k))
          atTop
          (𝓝 (0 + Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
            (Real.sqrt (ε k) * r k))) := by
        have h0 : Tendsto (fun N : ℕ => dist (∑ j ∈ Finset.range N, c j • v j) 0) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hpartial_tendsto
        exact h0.add tendsto_const_nhds
      rw [zero_add] at htend
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨k + 1, hforN⟩)
    -- Contradiction from ev_lb + hmain
    have hcontra_ev : ∀ᶠ k : ℕ in atTop,
        Real.sqrt (‖a tmax‖ / 2) ≤ Real.sqrt M / ((k : ℝ) + 1) := by
      filter_upwards [hev_lb] with k hk
      have h1 : Real.sqrt (‖a tmax‖ / 2) * Real.sqrt (tmax.1 ^ k) ≤ Real.sqrt ‖c k‖ := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hk
      have hpos1 : 0 < Real.sqrt (ε k) * r k := mul_pos (Real.sqrt_pos.mpr (hεpos k)) (hrpos k)
      have hpos2 : 0 < Real.sqrt (tmax.1 ^ k) := Real.sqrt_pos.mpr (pow_pos tmax.2.1 k)
      have hle1 : Real.sqrt (‖a tmax‖ / 2) * Real.sqrt (tmax.1 ^ k) * (Real.sqrt (ε k) * r k) ≤
          Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) *
            (Real.sqrt (ε k) * r k) :=
        (mul_le_mul_of_nonneg_right h1 hpos1.le).trans (hmain k)
      have hle2 : Real.sqrt (‖a tmax‖ / 2) * Real.sqrt (tmax.1 ^ k) ≤
          Real.sqrt M * Real.sqrt (tmax.1 ^ k) * (1 / ((k : ℝ) + 1)) :=
        le_of_mul_le_mul_right hle1 hpos1
      have hle3 : Real.sqrt (‖a tmax‖ / 2) * Real.sqrt (tmax.1 ^ k) ≤
          (Real.sqrt M / ((k : ℝ) + 1)) * Real.sqrt (tmax.1 ^ k) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hle2
      exact le_of_mul_le_mul_right hle3 hpos2
    rcases eventually_atTop.mp hcontra_ev with ⟨K₀, hK₀⟩
    have hsqrt_pos : 0 < Real.sqrt (‖a tmax‖ / 2) := Real.sqrt_pos.mpr (half_pos hpos_a)
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Real.sqrt M / Real.sqrt (‖a tmax‖ / 2))
    let k := max K₀ K₁
    have hk_le := hK₀ k (le_max_left K₀ K₁)
    have hk_gt : Real.sqrt M / Real.sqrt (‖a tmax‖ / 2) < (k : ℝ) + 1 := by
      have : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right K₀ K₁
      linarith
    have hlt : Real.sqrt M / ((k : ℝ) + 1) < Real.sqrt (‖a tmax‖ / 2) := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hsqrt_pos).mp hk_gt
      linarith
    linarith
  have hcard : #(Set.Ioo (0 : ℝ) 1) ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) := by
    simpa using hli.cardinal_le_rank
  rwa [Cardinal.mk_Ioo_real zero_lt_one] at hcard

/-! ### Section 5: Cardinality bounds and transfinite construction of rigidV -/

lemma lhalf_rank_ge_continuum : Cardinal.continuum ≤ Module.rank ℂ LHalf := by
  have hid : (ContinuousLinearMap.id ℂ LHalf) ≠ 0 := by
    intro h0
    have hcyl : (cylInd 0 Fin.elim0 : LHalf) ≠ 0 := by
      intro hc
      have hd : dist (cylInd 0 Fin.elim0 : LHalf) 0 = 0 := by simp [hc]
      rw [← Completion.coe_zero, Completion.dist_eq, dist_dyadic_def, sub_zero, qnorm_cylInd] at hd
      norm_num at hd
    have := congrArg (fun f : LHalf →L[ℂ] LHalf => f (cylInd 0 Fin.elim0 : LHalf)) h0
    exact hcyl (by simpa using this)
  have h := continuum_le_rank_range (ContinuousLinearMap.id ℂ LHalf) hid
  have htop : LinearMap.range (ContinuousLinearMap.id ℂ LHalf).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr Function.surjective_id
  rw [htop, rank_top] at h
  exact h

noncomputable def denseSubset : Set LHalf :=
  Classical.choose (TopologicalSpace.exists_countable_dense LHalf)

lemma denseSubset_countable : denseSubset.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense LHalf)).1

lemma denseSubset_dense : Dense denseSubset :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense LHalf)).2

lemma mk_lhalf_le_continuum : #LHalf ≤ Cardinal.continuum := by
  have hseq : ∀ x : LHalf, ∃ f : ℕ → denseSubset, Tendsto (fun n => (f n).1) atTop (𝓝 x) := by
    intro x
    have hstep : ∀ n : ℕ, ∃ d : denseSubset, dist d.1 x < 1 / ((n : ℝ) + 1) := by
      intro n
      have hcl : x ∈ closure denseSubset := denseSubset_dense x
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨y, hy⟩, by rwa [dist_comm]⟩
    choose f hf using hstep
    refine ⟨f, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hf n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  choose seq hseq_lim using hseq
  have hinj : Function.Injective seq := fun x y hxy => by
    have hx := hseq_lim x
    have hy := hseq_lim y
    rw [hxy] at hx
    exact tendsto_nhds_unique hx hy
  have h1 : #LHalf ≤ #(ℕ → denseSubset) := Cardinal.mk_le_of_injective hinj
  have hd_le : #denseSubset ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr denseSubset_countable
  calc #LHalf
      ≤ #(ℕ → denseSubset) := h1
    _ = (#denseSubset) ^ Cardinal.aleph0 := by simp
    _ ≤ Cardinal.aleph0 ^ Cardinal.aleph0 := Cardinal.power_le_power_right hd_le
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

lemma mk_clm_lhalf_le_continuum : #(LHalf →L[ℂ] LHalf) ≤ Cardinal.continuum := by
  let restr : (LHalf →L[ℂ] LHalf) → (denseSubset → LHalf) := fun T d => T d.1
  have hinj : Function.Injective restr := by
    intro T₁ T₂ h
    apply ContinuousLinearMap.ext
    have hfun : (T₁ : LHalf → LHalf) = (T₂ : LHalf → LHalf) :=
      Continuous.ext_on denseSubset_dense T₁.continuous T₂.continuous
        (fun x hx => congrFun h ⟨x, hx⟩)
    exact congrFun hfun
  have h1 : #(LHalf →L[ℂ] LHalf) ≤ #(denseSubset → LHalf) := Cardinal.mk_le_of_injective hinj
  have hd_le : #denseSubset ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr denseSubset_countable
  have hcont_pos : (0 : Cardinal) < Cardinal.continuum :=
    lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_continuum
  calc #(LHalf →L[ℂ] LHalf)
      ≤ #(denseSubset → LHalf) := h1
    _ = (#LHalf) ^ (#denseSubset) := by simp
    _ ≤ Cardinal.continuum ^ (#denseSubset) := Cardinal.power_le_power_right mk_lhalf_le_continuum
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left hcont_pos.ne' hd_le
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

def NonScalarOp : Type :=
  { T : LHalf →L[ℂ] LHalf // ∀ c : ℂ, T ≠ c • ContinuousLinearMap.id ℂ LHalf }

lemma mk_nonScalarOp_le_continuum : #NonScalarOp ≤ Cardinal.continuum :=
  (Cardinal.mk_subtype_le _).trans mk_clm_lhalf_le_continuum

abbrev Idx : Type := (#NonScalarOp).ord.ToType

noncomputable def enumOp : Idx ≃ NonScalarOp :=
  (Cardinal.eq.mp (Cardinal.mk_ord_toType #NonScalarOp)).some

lemma mk_Iio_idx_lt_continuum (α : Idx) : #(Set.Iio α) < Cardinal.continuum := by
  have h : #(Set.Iio α) < #NonScalarOp := by
    simpa using Cardinal.mk_Iio_lt α
  exact lt_of_lt_of_le h mk_nonScalarOp_le_continuum

lemma cardinal_add_lt_continuum {a b : Cardinal} (ha : a < Cardinal.continuum)
    (hb : b < Cardinal.continuum) : a + b < Cardinal.continuum :=
  Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum ha hb

lemma exists_step_vector (T : NonScalarOp) (V_prev : Submodule ℂ LHalf)
    (G : Set LHalf) (hG : #G < Cardinal.continuum)
    (hVW : V_prev ≤ Submodule.span ℂ G) :
    ∃ x : LHalf, x ∉ Submodule.span ℂ G ∧ T.1 x ∉ V_prev ⊔ Submodule.span ℂ {x} := by
  let W := Submodule.span ℂ G
  have hWrank : Module.rank ℂ W < Cardinal.continuum :=
    lt_of_le_of_lt (rank_span_le G) hG
  have hex1 : ∃ x₁ : LHalf, x₁ ∉ W := by
    by_contra h
    push Not at h
    have htop : W = ⊤ := eq_top_iff.mpr fun x _ => h x
    have hge : Cardinal.continuum ≤ Module.rank ℂ W := by
      rw [htop, rank_top]
      exact lhalf_rank_ge_continuum
    exact not_lt_of_ge hge hWrank
  rcases hex1 with ⟨x₁, hx₁⟩
  have hW1rank : Module.rank ℂ (Submodule.span ℂ (insert x₁ G)) < Cardinal.continuum := by
    have hcard : #(insert x₁ G : Set LHalf) < Cardinal.continuum := by
      calc #(insert x₁ G : Set LHalf)
          ≤ #G + 1 := Cardinal.mk_insert_le
        _ < Cardinal.continuum :=
            cardinal_add_lt_continuum hG
              (lt_trans (Cardinal.natCast_lt_aleph0 (n := 1)) Cardinal.aleph0_lt_continuum)
    exact lt_of_le_of_lt (rank_span_le _) hcard
  have hex2 : ∃ x₂ : LHalf, x₂ ∉ W ⊔ Submodule.span ℂ {x₁} := by
    by_contra h
    push Not at h
    have hsup : W ⊔ Submodule.span ℂ {x₁} = Submodule.span ℂ (insert x₁ G) := by
      rw [Submodule.span_insert, sup_comm]
    have htop : Submodule.span ℂ (insert x₁ G) = ⊤ := eq_top_iff.mpr fun x _ => hsup ▸ h x
    have hge : Cardinal.continuum ≤ Module.rank ℂ (Submodule.span ℂ (insert x₁ G)) := by
      rw [htop, rank_top]
      exact lhalf_rank_ge_continuum
    exact not_lt_of_ge hge hW1rank
  rcases hex2 with ⟨x₂, hx₂⟩
  have hlin12 : ∀ a b : ℂ, a • x₁ + b • x₂ ∈ W → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb0
      have hx₂mem : x₂ ∈ W ⊔ Submodule.span ℂ {x₁} := by
        have heq : x₂ = b⁻¹ • (a • x₁ + b • x₂) + (-(b⁻¹ * a)) • x₁ := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul, neg_smul]
          abel
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem W _ hab))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      exact hx₂ hx₂mem
    subst hb
    simp only [zero_smul, add_zero] at hab
    have ha : a = 0 := by
      by_contra ha0
      have hx₁mem : x₁ ∈ W := by
        have := Submodule.smul_mem W a⁻¹ hab
        rwa [inv_smul_smul₀ ha0] at this
      exact hx₁ hx₁mem
    exact ⟨ha, rfl⟩
  by_contra hcontra
  push Not at hcontra
  have hcoeff : ∀ x : LHalf, x ∉ W → ∃ c : ℂ, T.1 x - c • x ∈ V_prev := by
    intro x hx
    have hmem := hcontra x hx
    rcases Submodule.mem_sup.mp hmem with ⟨v, hv, y, hy, hvy⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    have : T.1 x - c • x = v := by rw [← hvy]; abel
    rwa [this]
  classical
  let c : LHalf → ℂ := fun x => if hx : x ∉ W then Classical.choose (hcoeff x hx) else 0
  have hc_spec : ∀ x : LHalf, x ∉ W → T.1 x - c x • x ∈ V_prev := by
    intro x hx
    simp only [c, dif_pos hx]
    exact Classical.choose_spec (hcoeff x hx)
  have hc_eq_of_indep : ∀ x y : LHalf,
      (∀ a b : ℂ, a • x + b • y ∈ W → a = 0 ∧ b = 0) → c x = c y := by
    intro x y hind
    have hx : x ∉ W := fun h =>
      one_ne_zero (hind 1 0 (by simpa using h)).1
    have hy : y ∉ W := fun h =>
      one_ne_zero (hind 0 1 (by simpa using h)).2
    have hxy : x + y ∉ W := fun h =>
      one_ne_zero (hind 1 1 (by simpa using h)).1
    have h1 := hc_spec x hx
    have h2 := hc_spec y hy
    have h3 := hc_spec (x + y) hxy
    have hcomb : (c x - c (x + y)) • x + (c y - c (x + y)) • y ∈ V_prev := by
      have heq : (c x - c (x + y)) • x + (c y - c (x + y)) • y =
          (T.1 (x + y) - c (x + y) • (x + y)) - (T.1 x - c x • x) - (T.1 y - c y • y) := by
        rw [map_add, smul_add, sub_smul, sub_smul]
        abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ h3 h1) h2
    have h0 := hind (c x - c (x + y)) (c y - c (x + y)) (hVW hcomb)
    have hcx : c x = c (x + y) := sub_eq_zero.mp h0.1
    have hcy : c y = c (x + y) := sub_eq_zero.mp h0.2
    rw [hcx, hcy]
  let lam : ℂ := c x₁
  have hcx₂ : c x₂ = lam := (hc_eq_of_indep x₁ x₂ hlin12).symm
  have hc_all : ∀ x : LHalf, x ∉ W → c x = lam := by
    intro x hx
    by_cases hxspan : x ∈ W ⊔ Submodule.span ℂ {x₁}
    · rcases Submodule.mem_sup.mp hxspan with ⟨w, hw, y, hy, hwy⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
      have ha : a ≠ 0 := by
        rintro rfl
        simp only [zero_smul, add_zero] at hwy
        exact hx (hwy ▸ hw)
      have hind : ∀ p q : ℂ, p • x + q • x₂ ∈ W → p = 0 ∧ q = 0 := by
        intro p q hpq
        have h1 : (p * a) • x₁ + q • x₂ ∈ W := by
          have heq : (p * a) • x₁ + q • x₂ = (p • x + q • x₂) - p • w := by
            rw [← hwy, smul_add, smul_smul]
            abel
          rw [heq]
          exact Submodule.sub_mem W hpq (Submodule.smul_mem W p hw)
        have h0 := hlin12 (p * a) q h1
        exact ⟨(mul_eq_zero.mp h0.1).resolve_right ha, h0.2⟩
      rw [hc_eq_of_indep x x₂ hind, hcx₂]
    · have hind : ∀ p q : ℂ, p • x₁ + q • x ∈ W → p = 0 ∧ q = 0 := by
        intro p q hpq
        have hq : q = 0 := by
          by_contra hq0
          have hxmem : x ∈ W ⊔ Submodule.span ℂ {x₁} := by
            have heq : x = q⁻¹ • (p • x₁ + q • x) + (-(q⁻¹ * p)) • x₁ := by
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, neg_smul]
              abel
            rw [heq]
            exact Submodule.add_mem _
              (Submodule.mem_sup_left (Submodule.smul_mem W _ hpq))
              (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          exact hxspan hxmem
        subst hq
        simp only [zero_smul, add_zero] at hpq
        have hp : p = 0 := by
          by_contra hp0
          have := Submodule.smul_mem W p⁻¹ hpq
          rw [inv_smul_smul₀ hp0] at this
          exact hx₁ this
        exact ⟨hp, rfl⟩
      exact (hc_eq_of_indep x₁ x hind).symm
  let S : LHalf →L[ℂ] LHalf := T.1 - lam • ContinuousLinearMap.id ℂ LHalf
  have hSne : S ≠ 0 := fun h0 => T.2 lam (sub_eq_zero.mp h0)
  have hrange : LinearMap.range S.toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∉ W
    · have h1 := hc_spec x hx
      rw [hc_all x hx] at h1
      exact hVW h1
    · push Not at hx
      have hx1x : x₁ + x ∉ W := fun h => by
        have : x₁ = (x₁ + x) - x := by abel
        exact hx₁ (this ▸ Submodule.sub_mem W h hx)
      have h1 := hc_spec (x₁ + x) hx1x
      rw [hc_all (x₁ + x) hx1x] at h1
      have h2 := hc_spec x₁ hx₁
      have heq : S x = (T.1 (x₁ + x) - lam • (x₁ + x)) - (T.1 x₁ - lam • x₁) := by
        change T.1 x - lam • x = (T.1 (x₁ + x) - lam • (x₁ + x)) - (T.1 x₁ - lam • x₁)
        rw [map_add, smul_add]
        abel
      change S x ∈ W
      rw [heq]
      exact hVW (Submodule.sub_mem V_prev h1 h2)
  have hge := continuum_le_rank_range S hSne
  have hle : Module.rank ℂ (LinearMap.range S.toLinearMap) ≤ Module.rank ℂ W :=
    Submodule.rank_mono hrange
  exact not_lt_of_ge (hge.trans hle) hWrank

noncomputable def V₀ : Submodule ℂ LHalf := Submodule.span ℂ denseSubset

lemma stepPairF_hG (α : Idx) (prev : ∀ β, β < α → LHalf × LHalf) :
    #(denseSubset ∪ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1) ∪
      (Set.range fun β : Set.Iio α => (prev β.1 β.2).2) : Set LHalf) < Cardinal.continuum := by
  have hd : #denseSubset < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.mpr denseSubset_countable)
      Cardinal.aleph0_lt_continuum
  have hxs : #(Set.range fun β : Set.Iio α => (prev β.1 β.2).1) < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_range_le) (mk_Iio_idx_lt_continuum α)
  have hys : #(Set.range fun β : Set.Iio α => (prev β.1 β.2).2) < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_range_le) (mk_Iio_idx_lt_continuum α)
  have h1 : #(denseSubset ∪ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1) : Set LHalf) <
      Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_union_le _ _) (cardinal_add_lt_continuum hd hxs)
  exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (cardinal_add_lt_continuum h1 hys)

lemma stepPairF_hVW (α : Idx) (prev : ∀ β, β < α → LHalf × LHalf) :
    V₀ ⊔ Submodule.span ℂ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1) ≤
      Submodule.span ℂ (denseSubset ∪ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1) ∪
        (Set.range fun β : Set.Iio α => (prev β.1 β.2).2)) :=
  sup_le
    (Submodule.span_mono (Set.subset_union_left.trans Set.subset_union_left))
    (Submodule.span_mono (Set.subset_union_right.trans Set.subset_union_left))

noncomputable def stepPairF (α : Idx) (prev : ∀ β, β < α → LHalf × LHalf) : LHalf × LHalf :=
  let x := Classical.choose
    (exists_step_vector (enumOp α)
      (V₀ ⊔ Submodule.span ℂ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1))
      (denseSubset ∪ (Set.range fun β : Set.Iio α => (prev β.1 β.2).1) ∪
        (Set.range fun β : Set.Iio α => (prev β.1 β.2).2))
      (stepPairF_hG α prev) (stepPairF_hVW α prev))
  (x, (enumOp α).1 x)

noncomputable def stepPair : Idx → LHalf × LHalf :=
  WellFounded.fix (wellFounded_lt (α := Idx)) stepPairF

lemma stepPair_eq (α : Idx) : stepPair α = stepPairF α (fun β _ => stepPair β) :=
  WellFounded.fix_eq (wellFounded_lt (α := Idx)) stepPairF α

lemma stepPair_snd (α : Idx) : (stepPair α).2 = (enumOp α).1 (stepPair α).1 := by
  have h := stepPair_eq α
  dsimp only [stepPairF] at h
  rw [h]

lemma stepPair_spec (α : Idx) :
    (stepPair α).1 ∉ Submodule.span ℂ
      (denseSubset ∪ (Set.range fun β : Set.Iio α => (stepPair β.1).1) ∪
        (Set.range fun β : Set.Iio α => (stepPair β.1).2)) ∧
    (stepPair α).2 ∉
      (V₀ ⊔ Submodule.span ℂ (Set.range fun β : Set.Iio α => (stepPair β.1).1)) ⊔
        Submodule.span ℂ {(stepPair α).1} := by
  have h := stepPair_eq α
  dsimp only [stepPairF] at h
  rw [h]
  exact Classical.choose_spec
    (exists_step_vector (enumOp α)
      (V₀ ⊔ Submodule.span ℂ (Set.range fun β : Set.Iio α => (stepPair β.1).1))
      (denseSubset ∪ (Set.range fun β : Set.Iio α => (stepPair β.1).1) ∪
        (Set.range fun β : Set.Iio α => (stepPair β.1).2))
      (stepPairF_hG α (fun β _ => stepPair β)) (stepPairF_hVW α (fun β _ => stepPair β)))

noncomputable def rigidV : Submodule ℂ LHalf :=
  V₀ ⊔ Submodule.span ℂ (Set.range fun α : Idx => (stepPair α).1)

lemma rigidV_dense : Dense (rigidV : Set LHalf) := by
  refine denseSubset_dense.mono ?_
  intro x hx
  exact Submodule.mem_sup_left (Submodule.subset_span hx)

lemma stepPair_snd_not_mem_rigidV (α : Idx) : (stepPair α).2 ∉ rigidV := by
  intro hmem
  rcases Submodule.mem_sup.mp hmem with ⟨v₀, hv₀, z, hz, hvz⟩
  rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp hz with ⟨c, hc⟩
  by_cases hgt : ∃ β ∈ c.support, α < β
  · have hne : c.support.Nonempty := by
      rcases hgt with ⟨β, hβ, _⟩
      exact ⟨β, hβ⟩
    let γ := c.support.max' hne
    have hγmem : γ ∈ c.support := Finset.max'_mem c.support hne
    have hαγ : α < γ := by
      rcases hgt with ⟨β, hβ, hαβ⟩
      exact lt_of_lt_of_le hαβ (Finset.le_max' c.support β hβ)
    have hcγ : c γ ≠ 0 := Finsupp.mem_support_iff.mp hγmem
    let Gγ : Set LHalf := denseSubset ∪ (Set.range fun β : Set.Iio γ => (stepPair β.1).1) ∪
      (Set.range fun β : Set.Iio γ => (stepPair β.1).2)
    have hsum : z = c γ • (stepPair γ).1 +
        ∑ β ∈ c.support.erase γ, c β • (stepPair β).1 := by
      rw [← hc, Finsupp.sum]
      exact (Finset.add_sum_erase c.support (fun β => c β • (stepPair β).1) hγmem).symm
    have hxγ_eq : (stepPair γ).1 =
        (c γ)⁻¹ • ((stepPair α).2 - v₀ - ∑ β ∈ c.support.erase γ, c β • (stepPair β).1) := by
      have h1 : c γ • (stepPair γ).1 =
          (stepPair α).2 - v₀ - ∑ β ∈ c.support.erase γ, c β • (stepPair β).1 := by
        rw [← hvz, hsum]
        abel
      rw [← h1, inv_smul_smul₀ hcγ]
    have hmem_Gγ : (stepPair γ).1 ∈ Submodule.span ℂ Gγ := by
      rw [hxγ_eq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
      · exact Submodule.subset_span (Set.mem_union_right _ ⟨⟨α, hαγ⟩, rfl⟩)
      · exact Submodule.span_mono (Set.subset_union_left.trans Set.subset_union_left) hv₀
      · refine Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ ?_
        have hβ' := Finset.mem_erase.mp hβ
        have hβlt : β < γ := lt_of_le_of_ne (Finset.le_max' c.support β hβ'.2) hβ'.1
        exact Submodule.subset_span
          (Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨β, hβlt⟩, rfl⟩))
    exact (stepPair_spec γ).1 hmem_Gγ
  · push Not at hgt
    let Wα := (V₀ ⊔ Submodule.span ℂ (Set.range fun β : Set.Iio α => (stepPair β.1).1)) ⊔
      Submodule.span ℂ {(stepPair α).1}
    have hmemWα : (stepPair α).2 ∈ Wα := by
      rw [← hvz]
      refine Submodule.add_mem Wα
        (Submodule.mem_sup_left (Submodule.mem_sup_left hv₀)) ?_
      rw [← hc, Finsupp.sum]
      refine Submodule.sum_mem Wα fun β hβ => Submodule.smul_mem Wα _ ?_
      rcases lt_or_eq_of_le (hgt β hβ) with hlt | rfl
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨β, hlt⟩, rfl⟩))
      · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    exact (stepPair_spec α).2 hmemWα

lemma rigidV_clm_is_scalar (T : LHalf →L[ℂ] LHalf) (hT : ∀ v ∈ rigidV, T v ∈ rigidV) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ LHalf := by
  by_contra h
  push Not at h
  let T' : NonScalarOp := ⟨T, h⟩
  let α : Idx := enumOp.symm T'
  have hα : enumOp α = T' := enumOp.apply_symm_apply T'
  have hxmem : (stepPair α).1 ∈ rigidV :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨α, rfl⟩)
  have hTx : T (stepPair α).1 ∈ rigidV := hT _ hxmem
  have heq : (stepPair α).2 = T (stepPair α).1 := by
    rw [stepPair_snd α, hα]
  exact stepPair_snd_not_mem_rigidV α (heq ▸ hTx)

lemma rigidV_equiv_is_scalar (T : ↥rigidV ≃L[ℂ] ↥rigidV) :
    ∃ c : ℂ, ∀ v : ↥rigidV, T v = c • v := by
  let fHom : ↥rigidV →+ LHalf :=
    { toFun := fun v => (T v).1
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hf_cont : Continuous fHom := continuous_subtype_val.comp T.continuous
  have hf_unif : UniformContinuous (fHom : ↥rigidV → LHalf) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hf_cont 0 ε hε
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    have hsub : dist (x - y) 0 < δ := by
      change dist (x.1 - y.1) 0 < δ
      rwa [dist_sub_zero_lhalf]
    have h0 := hball (x - y) hsub
    rw [map_zero] at h0
    rw [← dist_sub_zero_lhalf, ← map_sub]
    exact h0
  let g : LHalf → LHalf := rigidV_dense.extend fHom
  have hg_cont : Continuous g := (rigidV_dense.uniformContinuous_extend hf_unif).continuous
  have hg_val : ∀ v : ↥rigidV, g v.1 = (T v).1 := fun v =>
    rigidV_dense.extend_of_ind hf_unif v
  have hg_add_right : ∀ (v : ↥rigidV) (x : LHalf), g (x + v.1) = g x + g v.1 := by
    intro v
    have hfun : (fun x : LHalf => g (x + v.1)) = (fun x : LHalf => g x + g v.1) := by
      refine Continuous.ext_on rigidV_dense (hg_cont.comp (continuous_id.add continuous_const))
        (hg_cont.add continuous_const) fun u hu => ?_
      let u' : ↥rigidV := ⟨u, hu⟩
      change g (u' + v).1 = g u'.1 + g v.1
      rw [hg_val (u' + v), hg_val u', hg_val v, map_add, Submodule.coe_add]
    exact congrFun hfun
  have hg_add : ∀ x y : LHalf, g (x + y) = g x + g y := by
    intro x
    have hfun : (fun y : LHalf => g (x + y)) = (fun y : LHalf => g x + g y) := by
      refine Continuous.ext_on rigidV_dense (hg_cont.comp (continuous_const.add continuous_id))
        (continuous_const.add hg_cont) fun v hv => ?_
      exact hg_add_right ⟨v, hv⟩ x
    exact congrFun hfun
  have hg_smul : ∀ (c : ℂ) (x : LHalf), g (c • x) = c • g x := by
    intro c
    have hfun : (fun x : LHalf => g (c • x)) = (fun x : LHalf => c • g x) := by
      refine Continuous.ext_on rigidV_dense (hg_cont.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp hg_cont) fun v hv => ?_
      let v' : ↥rigidV := ⟨v, hv⟩
      change g (c • v').1 = c • g v'.1
      rw [hg_val (c • v'), hg_val v', map_smul, Submodule.coe_smul]
    exact congrFun hfun
  let Ttil : LHalf →L[ℂ] LHalf :=
    { toFun := g
      map_add' := hg_add
      map_smul' := hg_smul
      cont := hg_cont }
  have hTtil_inv : ∀ v ∈ rigidV, Ttil v ∈ rigidV := by
    intro v hv
    change g (⟨v, hv⟩ : ↥rigidV).1 ∈ rigidV
    rw [hg_val ⟨v, hv⟩]
    exact (T ⟨v, hv⟩).2
  obtain ⟨c, hc⟩ := rigidV_clm_is_scalar Ttil hTtil_inv
  refine ⟨c, fun v => ?_⟩
  apply Subtype.ext
  have h1 : Ttil v.1 = c • v.1 := by
    rw [hc]
    simp
  have h2 : Ttil v.1 = (T v).1 := hg_val v
  rw [← h2, h1]
  rfl

lemma rigidV_not_finiteDimensional : ¬ FiniteDimensional ℂ ↥rigidV := by
  intro hfin
  have hcl : IsClosed (rigidV : Set LHalf) := isClosed_of_finiteDimensional rigidV
  have huniv : (rigidV : Set LHalf) = Set.univ := by
    rw [← hcl.closure_eq, rigidV_dense.closure_eq]
  have htop : rigidV = ⊤ := SetLike.ext' huniv
  have hfinL : FiniteDimensional ℂ LHalf := by
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ LHalf) := htop ▸ hfin
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := LHalf))
  have hlt : Module.rank ℂ LHalf < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ LHalf
  exact not_lt_of_ge lhalf_rank_ge_continuum (lt_trans hlt Cardinal.aleph0_lt_continuum)

/-! ### Section 6: Disproof check -/

lemma disproof_core :
    ¬ (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [SeparableSpace V],
      ¬ FiniteDimensional ℂ V →
      ∃ A : Subgroup (V ≃L[ℂ] V),
        (∀ S T : A, S * T = T * S) ∧
        @DiscreteTopology A
          (TopologicalSpace.induced (fun T : A => fun v : V => (T : V ≃L[ℂ] V) v) inferInstance) ∧
        ∃ v : V, Dense (Submodule.span ℂ (Set.range fun T : A => (T : V ≃L[ℂ] V) v) : Set V)) := by
  intro hmain
  have hsep : SeparableSpace ↥rigidV := inferInstance
  obtain ⟨A, _, _, v, hdense⟩ := hmain ↥rigidV rigidV_not_finiteDimensional
  have hsub : Submodule.span ℂ (Set.range fun T : A => (T : ↥rigidV ≃L[ℂ] ↥rigidV) v) ≤
      Submodule.span ℂ {v} := by
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    obtain ⟨c, hc⟩ := rigidV_equiv_is_scalar (T : ↥rigidV ≃L[ℂ] ↥rigidV)
    dsimp only
    rw [hc v]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have hdense1 : Dense (Submodule.span ℂ {v} : Set ↥rigidV) :=
    hdense.mono hsub
  have hclosed1 : IsClosed (Submodule.span ℂ {v} : Set ↥rigidV) := by
    have hpre : (Submodule.span ℂ {v} : Set ↥rigidV) =
        Subtype.val ⁻¹' (Submodule.span ℂ {v.1} : Set LHalf) := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_preimage, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c, rfl⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, Subtype.ext hc⟩
    rw [hpre]
    have hfin1 : FiniteDimensional ℂ (Submodule.span ℂ ({v.1} : Set LHalf)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v.1)
    exact (isClosed_of_finiteDimensional (Submodule.span ℂ {v.1})).preimage continuous_subtype_val
  have huniv : (Submodule.span ℂ {v} : Set ↥rigidV) = Set.univ := by
    rw [← hclosed1.closure_eq, hdense1.closure_eq]
  have htop : Submodule.span ℂ ({v} : Set ↥rigidV) = ⊤ := SetLike.ext' huniv
  have hfinV : FiniteDimensional ℂ ↥rigidV := by
    have h1 : FiniteDimensional ℂ (Submodule.span ℂ ({v} : Set ↥rigidV)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
    have h2 : FiniteDimensional ℂ (⊤ : Submodule ℂ ↥rigidV) := htop ▸ h1
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := ↥rigidV))
  exact rigidV_not_finiteDimensional hfinV

end MO270091Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270091.main) :=
  MO270091Proof.disproof_core
