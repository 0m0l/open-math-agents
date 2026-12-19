import OMAStatements.S_mo_444316
import Mathlib

namespace OMA.Sol
open OMA.S_mo_444316
open scoped ContDiff Matrix

noncomputable section

def nsq {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i, u i ^ 2

lemma nsq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (u i))

lemma contDiff_nsq {n : ℕ} : ContDiff ℝ ∞ (fun u : Fin n → ℝ => nsq u) := by
  unfold nsq
  exact ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

def stereo {k : ℕ} (ε : ℝ) (u : Fin k → ℝ) : Fin (k+1) → ℝ :=
  fun i => Fin.lastCases (ε * (nsq u - 1) / (1 + nsq u)) (fun j => 2 * u j / (1 + nsq u)) i

def stereoInv {k : ℕ} (ε : ℝ) (x : Fin (k+1) → ℝ) : Fin k → ℝ :=
  fun i => x (Fin.castSucc i) / (1 - ε * x (Fin.last k))

@[simp] lemma stereo_last {k : ℕ} (ε : ℝ) (u : Fin k → ℝ) :
    stereo ε u (Fin.last k) = ε * (nsq u - 1) / (1 + nsq u) := by
  simp [stereo]

@[simp] lemma stereo_castSucc {k : ℕ} (ε : ℝ) (u : Fin k → ℝ) (j : Fin k) :
    stereo ε u (Fin.castSucc j) = 2 * u j / (1 + nsq u) := by
  simp [stereo]

lemma nsq_stereo {k : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1) (u : Fin k → ℝ) :
    nsq (stereo ε u) = 1 := by
  have hr := nsq_nonneg u
  have hpos : (0:ℝ) < 1 + nsq u := by linarith
  unfold nsq
  rw [Fin.sum_univ_castSucc]
  simp only [stereo_last, stereo_castSucc]
  have : ∑ i : Fin k, (2 * u i / (1 + nsq u)) ^ 2 = 4 * nsq u / (1 + nsq u) ^ 2 := by
    simp_rw [div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    unfold nsq; norm_num
  rw [this]
  field_simp
  linear_combination (nsq u - 1) ^ 2 * hε

lemma stereo_last_lt {k : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1) (u : Fin k → ℝ) :
    ε * stereo ε u (Fin.last k) < 1 := by
  have hr := nsq_nonneg u
  have hpos : (0:ℝ) < 1 + nsq u := by linarith
  rw [stereo_last, mul_div_assoc', ← mul_assoc, ← sq, hε, one_mul, div_lt_one hpos]
  linarith

lemma stereoInv_stereo {k : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1) (u : Fin k → ℝ) :
    stereoInv ε (stereo ε u) = u := by
  have hr := nsq_nonneg u
  have hpos : (0:ℝ) < 1 + nsq u := by linarith
  funext i
  simp only [stereoInv, stereo_last, stereo_castSucc]
  have h2 : 1 - ε * (ε * (nsq u - 1) / (1 + nsq u)) = 2 / (1 + nsq u) := by
    field_simp
    linear_combination (1 - nsq u) * hε
  rw [h2]
  field_simp

lemma stereo_stereoInv {k : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1) (x : Fin (k+1) → ℝ)
    (hx : nsq x = 1) (hlt : ε * x (Fin.last k) < 1) :
    stereo ε (stereoInv ε x) = x := by
  set t := x (Fin.last k)
  have hd : 0 < 1 - ε * t := by linarith
  have hsum : ∑ i : Fin k, x (Fin.castSucc i) ^ 2 = 1 - t ^ 2 := by
    unfold nsq at hx; rw [Fin.sum_univ_castSucc] at hx; linarith
  have hr : nsq (stereoInv ε x) = (1 + ε * t) / (1 - ε * t) := by
    unfold nsq stereoInv
    simp_rw [div_pow]
    rw [← Finset.sum_div, hsum, div_eq_div_iff (by positivity) hd.ne']
    linear_combination (1 - ε * t) * t^2 * hε
  have h1 : 1 + nsq (stereoInv ε x) = 2 / (1 - ε * t) := by
    rw [hr]; field_simp; ring
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [stereo_last, h1, hr]
    field_simp
    linear_combination (2 * t) * hε
  · rw [stereo_castSucc, h1]
    simp only [stereoInv]
    have : x (Fin.last k) = t := rfl
    rw [this]
    field_simp

lemma contDiff_stereo {k : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (stereo (k := k) ε) := by
  have hpos : ∀ u : Fin k → ℝ, 1 + nsq u ≠ 0 := fun u => by
    have := nsq_nonneg u; positivity
  refine contDiff_pi.2 (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [stereo_last]
    exact ((contDiff_const.mul (contDiff_nsq.sub contDiff_const))).div
      (contDiff_const.add contDiff_nsq) hpos
  · simp only [stereo_castSucc]
    exact (contDiff_const.mul (contDiff_apply ℝ ℝ j)).div
      (contDiff_const.add contDiff_nsq) hpos

lemma contDiffOn_stereoInv {k : ℕ} (ε : ℝ) :
    ContDiffOn ℝ ∞ (stereoInv (k := k) ε) {x | ε * x (Fin.last k) < 1} := by
  refine contDiffOn_pi.2 (fun i => ?_)
  simp only [stereoInv]
  refine ContDiffOn.div (contDiff_apply ℝ ℝ _).contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.mul (contDiff_apply ℝ ℝ _).contDiffOn)) ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  linarith

/-! ## Products of two spheres -/

def b1 {a b : ℕ} (x : Fin (a+b) → ℝ) : Fin a → ℝ := fun i => x (Fin.castAdd b i)
def b2 {a b : ℕ} (x : Fin (a+b) → ℝ) : Fin b → ℝ := fun i => x (Fin.natAdd a i)

@[simp] lemma b1_append {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ) : b1 (Fin.append f g) = f := by
  funext i; simp [b1]
@[simp] lemma b2_append {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ) : b2 (Fin.append f g) = g := by
  funext i; simp [b2]
lemma append_b1_b2 {a b : ℕ} (x : Fin (a+b) → ℝ) : Fin.append (b1 x) (b2 x) = x :=
  Fin.append_castAdd_natAdd

def eps (s : Fin 2) : ℝ := if s = 0 then 1 else -1
lemma eps_sq (s : Fin 2) : eps s ^ 2 = 1 := by unfold eps; split_ifs <;> norm_num

def s1 (α : Fin 4) : Fin 2 := ⟨α.val % 2, Nat.mod_lt _ (by norm_num)⟩
def s2 (α : Fin 4) : Fin 2 := ⟨α.val / 2, by omega⟩

def pchart (k : ℕ) (α : Fin 4) (u : Fin (k+k) → ℝ) : Fin ((k+1)+(k+1)) → ℝ :=
  Fin.append (stereo (eps (s1 α)) (b1 u)) (stereo (eps (s2 α)) (b2 u))

def pinv (k : ℕ) (α : Fin 4) (x : Fin ((k+1)+(k+1)) → ℝ) : Fin (k+k) → ℝ :=
  Fin.append (stereoInv (eps (s1 α)) (b1 x)) (stereoInv (eps (s2 α)) (b2 x))

def pcarrier (k : ℕ) : Set (Fin ((k+1)+(k+1)) → ℝ) := {x | nsq (b1 x) = 1 ∧ nsq (b2 x) = 1}

def pamb (k : ℕ) (α : Fin 4) : Set (Fin ((k+1)+(k+1)) → ℝ) :=
  {x | eps (s1 α) * b1 x (Fin.last k) < 1 ∧ eps (s2 α) * b2 x (Fin.last k) < 1}

lemma contDiff_b1 {a b : ℕ} : ContDiff ℝ ∞ (fun x : Fin (a+b) → ℝ => b1 x) :=
  contDiff_pi.2 (fun i => contDiff_apply ℝ ℝ _)
lemma contDiff_b2 {a b : ℕ} : ContDiff ℝ ∞ (fun x : Fin (a+b) → ℝ => b2 x) :=
  contDiff_pi.2 (fun i => contDiff_apply ℝ ℝ _)

lemma contDiff_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℕ}
    {f : E → Fin a → ℝ} {g : E → Fin b → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => Fin.append (f x) (g x)) s := by
  refine contDiffOn_pi.2 (fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact contDiffOn_pi.1 hf j
  · simp only [Fin.append_right]; exact contDiffOn_pi.1 hg j

lemma contDiff_pchart (k : ℕ) (α : Fin 4) : ContDiff ℝ ∞ (pchart k α) := by
  rw [← contDiffOn_univ]
  exact contDiff_append ((contDiff_stereo _).comp contDiff_b1).contDiffOn
    ((contDiff_stereo _).comp contDiff_b2).contDiffOn

lemma contDiffOn_pinv (k : ℕ) (α : Fin 4) : ContDiffOn ℝ ∞ (pinv k α) (pamb k α) := by
  refine contDiff_append ?_ ?_
  · exact (contDiffOn_stereoInv _).comp contDiff_b1.contDiffOn (fun x hx => hx.1)
  · exact (contDiffOn_stereoInv _).comp contDiff_b2.contDiffOn (fun x hx => hx.2)

lemma isOpen_pamb (k : ℕ) (α : Fin 4) : IsOpen (pamb k α) := by
  apply IsOpen.inter
  · exact isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const
  · exact isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const

lemma pchart_mem (k : ℕ) (α : Fin 4) (u : Fin (k+k) → ℝ) :
    pchart k α u ∈ pamb k α ∩ pcarrier k := by
  simp only [pchart, pamb, pcarrier, Set.mem_inter_iff, Set.mem_ofPred_eq, b1_append, b2_append]
  exact ⟨⟨stereo_last_lt _ (eps_sq _) _, stereo_last_lt _ (eps_sq _) _⟩,
    nsq_stereo _ (eps_sq _) _, nsq_stereo _ (eps_sq _) _⟩

lemma pinv_pchart (k : ℕ) (α : Fin 4) (u : Fin (k+k) → ℝ) : pinv k α (pchart k α u) = u := by
  simp only [pinv, pchart, b1_append, b2_append, stereoInv_stereo _ (eps_sq _)]
  exact append_b1_b2 u

lemma pchart_pinv (k : ℕ) (α : Fin 4) (x) (hx : x ∈ pamb k α ∩ pcarrier k) :
    pchart k α (pinv k α x) = x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  simp only [pchart, pinv, b1_append, b2_append]
  rw [stereo_stereoInv _ (eps_sq _) _ h3 h1, stereo_stereoInv _ (eps_sq _) _ h4 h2]
  exact append_b1_b2 x

lemma pchart_image (k : ℕ) (α : Fin 4) : pchart k α '' Set.univ = pamb k α ∩ pcarrier k := by
  ext x; constructor
  · rintro ⟨u, -, rfl⟩; exact pchart_mem k α u
  · intro hx; exact ⟨pinv k α x, trivial, pchart_pinv k α x hx⟩

lemma pcover (k : ℕ) : (⋃ α, pchart k α '' Set.univ) = pcarrier k := by
  ext x; constructor
  · rintro hx
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hx
    rw [pchart_image] at hα; exact hα.2
  · intro hx
    rw [Set.mem_iUnion]
    have key : ∀ y : Fin (k+1) → ℝ, nsq y = 1 → ∃ s : Fin 2, eps s * y (Fin.last k) < 1 := by
      intro y hy
      by_cases h : y (Fin.last k) < 1
      · exact ⟨0, by simp [eps]; linarith⟩
      · refine ⟨1, ?_⟩
        have : y (Fin.last k) ^ 2 ≤ 1 := by
          rw [← hy]; unfold nsq
          exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ _)
        simp [eps]; nlinarith
    obtain ⟨t1, ht1⟩ := key _ hx.1
    obtain ⟨t2, ht2⟩ := key _ hx.2
    refine ⟨⟨t1.val + 2 * t2.val, by omega⟩, ?_⟩
    rw [pchart_image]
    refine ⟨⟨?_, ?_⟩, hx⟩
    · have : s1 ⟨t1.val + 2 * t2.val, by omega⟩ = t1 := by
        ext; simp [s1]; omega
      rw [this]; exact ht1
    · have : s2 ⟨t1.val + 2 * t2.val, by omega⟩ = t2 := by
        ext; simp [s2]; omega
      rw [this]; exact ht2

lemma nsq_le_of_mem {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : y i ^ 2 ≤ nsq y :=
  Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)

lemma pcarrier_compact (k : ℕ) : IsCompact (pcarrier k) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.inter
    · exact isClosed_eq (contDiff_nsq.continuous.comp contDiff_b1.continuous) continuous_const
    · exact isClosed_eq (contDiff_nsq.continuous.comp contDiff_b2.continuous) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin ((k+1)+(k+1)) → ℝ)) (r := 1)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := nsq_le_of_mem (b1 x) j; rw [hx.1] at this; exact this
    · have := nsq_le_of_mem (b2 x) j; rw [hx.2] at this; exact this

def estar (k : ℕ) (hk : 0 < k) : Fin (k+k) → ℝ :=
  Fin.append (Pi.single ⟨0, hk⟩ 1) (Pi.single ⟨0, hk⟩ 1)

lemma nsq_single {k : ℕ} (i : Fin k) : nsq (Pi.single i (1:ℝ) : Fin k → ℝ) = 1 := by
  unfold nsq
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma stereo_indep {k : ℕ} (ε ε' : ℝ) (u : Fin k → ℝ) (hu : nsq u = 1) :
    stereo ε u = stereo ε' u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hu]
  · simp

lemma pchart_estar (k : ℕ) (hk : 0 < k) (α : Fin 4) :
    pchart k α (estar k hk) = pchart k 0 (estar k hk) := by
  simp only [pchart, estar, b1_append, b2_append]
  congr 1 <;> exact stereo_indep _ _ _ (nsq_single _)

lemma pcarrier_connected (k : ℕ) (hk : 0 < k) : IsConnected (pcarrier k) := by
  rw [← pcover]
  refine ⟨⟨pchart k 0 (estar k hk), Set.mem_iUnion.2 ⟨0, ⟨_, trivial, rfl⟩⟩⟩, ?_⟩
  apply isPreconnected_iUnion
  · refine ⟨pchart k 0 (estar k hk), Set.mem_iInter.2 (fun α => ?_)⟩
    exact ⟨estar k hk, trivial, pchart_estar k hk α⟩
  · intro α
    exact isPreconnected_univ.image _ (contDiff_pchart k α).continuous.continuousOn

/-! partition of unity -/

def ps {k : ℕ} (s : Fin 2) (y : Fin (k+1) → ℝ) : ℝ :=
  if s = 0 then Real.smoothTransition (1/2 - y (Fin.last k))
  else 1 - Real.smoothTransition (1/2 - y (Fin.last k))

def ppou (k : ℕ) (α : Fin 4) (x : Fin ((k+1)+(k+1)) → ℝ) : ℝ :=
  ps (s1 α) (b1 x) * ps (s2 α) (b2 x)

lemma ps_nonneg {k : ℕ} (s : Fin 2) (y : Fin (k+1) → ℝ) : 0 ≤ ps s y := by
  unfold ps; split_ifs
  · exact Real.smoothTransition.nonneg _
  · linarith [Real.smoothTransition.le_one (1/2 - y (Fin.last k))]

lemma contDiff_ps {k : ℕ} (s : Fin 2) : ContDiff ℝ ∞ (fun y : Fin (k+1) → ℝ => ps s y) := by
  unfold ps
  split_ifs
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ _))
  · exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ _)))

lemma contDiff_ppou (k : ℕ) (α : Fin 4) : ContDiff ℝ ∞ (ppou k α) := by
  unfold ppou
  exact ((contDiff_ps _).comp contDiff_b1).mul ((contDiff_ps _).comp contDiff_b2)

lemma ppou_sum (k : ℕ) (x : Fin ((k+1)+(k+1)) → ℝ) : ∑ α, ppou k α x = 1 := by
  simp only [Fin.sum_univ_four, ppou]
  have e0 : s1 0 = 0 := rfl
  have e1 : s1 1 = 1 := rfl
  have e2 : s1 2 = 0 := rfl
  have e3 : s1 3 = 1 := rfl
  have f0 : s2 0 = 0 := rfl
  have f1 : s2 1 = 0 := rfl
  have f2 : s2 2 = 1 := rfl
  have f3 : s2 3 = 1 := rfl
  simp only [e0, e1, e2, e3, f0, f1, f2, f3, ps]
  simp
  ring

lemma ps_stereo_zero {k : ℕ} (s : Fin 2) (y : Fin k → ℝ) (hy : 3 ≤ nsq y) :
    ps s (stereo (eps s) y) = 0 := by
  have hpos : (0:ℝ) < 1 + nsq y := by linarith
  unfold ps; rw [stereo_last]
  by_cases hs : s = 0
  · rw [if_pos hs]
    apply Real.smoothTransition.zero_of_nonpos
    simp only [eps, if_pos hs, one_mul]
    rw [sub_nonpos, le_div_iff₀ hpos]; linarith
  · rw [if_neg hs]
    rw [Real.smoothTransition.one_of_one_le]; · ring
    simp only [eps, if_neg hs]
    rw [neg_one_mul, neg_div, sub_neg_eq_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    linarith

lemma ppou_support (k : ℕ) (α : Fin 4) :
    IsCompact (tsupport (fun u => if u ∈ (Set.univ : Set (Fin (k+k) → ℝ))
        then ppou k α (pchart k α u) else 0)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin (k+k) → ℝ) 2)
  intro u hu
  simp only [Set.mem_univ, if_true, ppou, pchart, b1_append, b2_append]
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hu
  push Not at hu
  obtain ⟨j, hj⟩ := hu
  rw [Real.norm_eq_abs] at hj
  have hj2 : 4 < u j ^ 2 := by nlinarith [abs_nonneg (u j), sq_abs (u j)]
  revert hj2
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · intro h
    have : 3 ≤ nsq (b1 u) := by have := nsq_le_of_mem (b1 u) i; simp only [b1] at this; linarith
    rw [ps_stereo_zero _ _ this, zero_mul]
  · intro h
    have : 3 ≤ nsq (b2 u) := by have := nsq_le_of_mem (b2 u) i; simp only [b2] at this; linarith
    rw [ps_stereo_zero _ _ this, mul_zero]

/-! tangent spaces -/

lemma fderiv_injective_of_leftInv {d K : ℕ} {σ : (Fin d → ℝ) → (Fin K → ℝ)}
    {π : (Fin K → ℝ) → (Fin d → ℝ)} {u : Fin d → ℝ}
    (hσ : DifferentiableAt ℝ σ u) (hπ : DifferentiableAt ℝ π (σ u)) (h : ∀ v, π (σ v) = v) :
    Function.Injective (fderiv ℝ σ u) := by
  have hc : (fderiv ℝ π (σ u)).comp (fderiv ℝ σ u) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp u hπ hσ]
    have : π ∘ σ = id := funext h
    rw [this, fderiv_id]
  intro a b hab
  have h1 := DFunLike.congr_fun hc a
  have h2 := DFunLike.congr_fun hc b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hab]

lemma range_eq_ker_of {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ U]
    (T : V →ₗ[ℝ] W) (φ : W →ₗ[ℝ] U) (hT : Function.Injective T) (hφ : Function.Surjective φ)
    (hc : ∀ v, φ (T v) = 0) (hd : Module.finrank ℝ V + Module.finrank ℝ U = Module.finrank ℝ W) :
    LinearMap.range T = LinearMap.ker φ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩; exact hc v
  · rw [LinearMap.finrank_range_of_inj hT]
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hφ, finrank_top] at h1
    omega

def tanMap (k : ℕ) (p : Fin ((k+1)+(k+1)) → ℝ) : (Fin ((k+1)+(k+1)) → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (∑ i, b1 v i * b1 p i, ∑ i, b2 v i * b2 p i)
  map_add' v w := by
    ext <;> simp [b1, b2, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [b1, b2, mul_assoc, Finset.mul_sum]

lemma tanMap_apply (k : ℕ) (p v : Fin ((k+1)+(k+1)) → ℝ) :
    tanMap k p v = (∑ i, b1 v i * b1 p i, ∑ i, b2 v i * b2 p i) := rfl

lemma tanMap_surj (k : ℕ) (p) (hp : p ∈ pcarrier k) : Function.Surjective (tanMap k p) := by
  rintro ⟨a, b⟩
  refine ⟨Fin.append (a • b1 p) (b • b2 p), ?_⟩
  simp only [tanMap_apply, b1_append, b2_append, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have h1 : ∑ i, b1 p i * b1 p i = 1 := by rw [← hp.1]; unfold nsq; simp [sq]
  have h2 : ∑ i, b2 p i * b2 p i = 1 := by rw [← hp.2]; unfold nsq; simp [sq]
  rw [h1, h2]; simp

lemma line_hasDerivAt {d K : ℕ} {σ : (Fin d → ℝ) → (Fin K → ℝ)} (hσ : ContDiff ℝ ∞ σ)
    (u w : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => σ (u + t • w)) (fderiv ℝ σ u w) 0 := by
  have hl : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add u
    simpa using this
  have hd : HasFDerivAt σ (fderiv ℝ σ u) (u + (0:ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (hσ.differentiable (by simp) u).hasFDerivAt
  exact hd.comp_hasDerivAt (f := fun t : ℝ => u + t • w) 0 hl

lemma sphere_tangent {n : ℕ} (g : ℝ → Fin n → ℝ) (g' : Fin n → ℝ) (hg : ∀ i, HasDerivAt (fun t => g t i) (g' i) 0)
    (h1 : ∀ t, nsq (g t) = 1) : ∑ i, g' i * g 0 i = 0 := by
  have hs : HasDerivAt (fun t => ∑ i, g t i * g t i) (∑ i, (g' i * g 0 i + g 0 i * g' i)) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hg i).mul (hg i))
  have hc : (fun t => ∑ i, g t i * g t i) = fun _ => (1:ℝ) := by
    funext t; rw [← h1 t]; unfold nsq; simp [sq]
  rw [hc] at hs
  have := hs.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  have e : ∑ i, (g' i * g 0 i + g 0 i * g' i) = 2 * ∑ i, g' i * g 0 i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  linarith

lemma pchart_tangent (k : ℕ) (α : Fin 4) (u w : Fin (k+k) → ℝ) :
    tanMap k (pchart k α u) (fderiv ℝ (pchart k α) u w) = 0 := by
  have hd := line_hasDerivAt (contDiff_pchart k α) u w
  have hpi := hasDerivAt_pi.1 hd
  rw [tanMap_apply, Prod.mk_eq_zero]
  constructor
  · have := sphere_tangent (fun t => b1 (pchart k α (u + t • w))) (b1 (fderiv ℝ (pchart k α) u w))
      (fun i => hpi _) (fun t => by simp only [pchart, b1_append]; exact nsq_stereo _ (eps_sq _) _)
    simpa using this
  · have := sphere_tangent (fun t => b2 (pchart k α (u + t • w))) (b2 (fderiv ℝ (pchart k α) u w))
      (fun i => hpi _) (fun t => by simp only [pchart, b2_append]; exact nsq_stereo _ (eps_sq _) _)
    simpa using this

lemma pchart_fderiv_inj (k : ℕ) (α : Fin 4) (u : Fin (k+k) → ℝ) :
    Function.Injective (fderiv ℝ (pchart k α) u) := by
  apply fderiv_injective_of_leftInv (π := pinv k α)
  · exact (contDiff_pchart k α).differentiable (by simp) u
  · have hm := pchart_mem k α u
    exact ((contDiffOn_pinv k α).contDiffAt ((isOpen_pamb k α).mem_nhds hm.1)).differentiableAt
      (by simp)
  · exact pinv_pchart k α

lemma pchart_range (k : ℕ) (α : Fin 4) (u : Fin (k+k) → ℝ) :
    LinearMap.range (fderiv ℝ (pchart k α) u : (Fin (k+k) → ℝ) →ₗ[ℝ] _) =
      LinearMap.ker (tanMap k (pchart k α u)) := by
  apply range_eq_ker_of
  · exact pchart_fderiv_inj k α u
  · exact tanMap_surj k _ (pchart_mem k α u).2
  · intro v; exact pchart_tangent k α u v
  · simp; omega

lemma metricInner_one {K : ℕ} (v w : Fin K → ℝ) : metricInner 1 v w = ∑ i, v i * w i := by
  unfold metricInner
  simp [Matrix.one_apply]

def mkSP (k : ℕ) (hk : 0 < k)
    (J : (Fin ((k+1)+(k+1)) → ℝ) → Matrix (Fin ((k+1)+(k+1))) (Fin ((k+1)+(k+1))) ℝ)
    (hJs : ∀ i j, ContDiff ℝ ∞ (fun x => J x i j))
    (hJt : ∀ p ∈ pcarrier k, ∀ v, tanMap k p v = 0 → tanMap k p (J p *ᵥ v) = 0)
    (hJsq : ∀ p ∈ pcarrier k, ∀ v, tanMap k p v = 0 → J p *ᵥ (J p *ᵥ v) = -v)
    (hJh : ∀ p ∈ pcarrier k, ∀ v w, tanMap k p v = 0 → tanMap k p w = 0 →
      ∑ i, (J p *ᵥ v) i * (J p *ᵥ w) i = ∑ i, v i * w i) :
    CompactAlmostHermitian ((k+1)+(k+1)) (k+k) where
  carrier := pcarrier k
  compact := pcarrier_compact k
  connected := pcarrier_connected k hk
  nbhd := Set.univ
  nbhd_open := isOpen_univ
  carrier_sub_nbhd := Set.subset_univ _
  numCharts := 4
  dom := fun _ => Set.univ
  dom_open := fun _ => isOpen_univ
  chart := pchart k
  chart_smooth := fun α => (contDiff_pchart k α).contDiffOn
  chart_mapsTo := fun α u _ => (pchart_mem k α u).2
  chart_cover := pcover k
  ambientOpen := pamb k
  ambientOpen_open := isOpen_pamb k
  chart_image := pchart_image k
  invChart := pinv k
  invChart_smooth := contDiffOn_pinv k
  left_inv := fun α u _ => pinv_pchart k α u
  right_inv := fun α x hx => pchart_pinv k α x hx
  metric := fun _ => 1
  metric_smooth := fun _ _ => contDiffOn_const
  metric_symm := fun x _ i j => by simp [Matrix.one_apply, eq_comm]
  metric_pos := by
    intro α u _ w hw
    rw [metricInner_one]
    have hv : fderiv ℝ (pchart k α) u w ≠ 0 := by
      intro h
      apply hw
      apply pchart_fderiv_inj k α u
      rw [h, map_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  J := J
  J_smooth := fun i j => (hJs i j).contDiffOn
  J_maps_tangent := by
    intro α u _ w
    have h := hJt _ (pchart_mem k α u).2 _ (pchart_tangent k α u w)
    have h' : J (pchart k α u) *ᵥ (fderiv ℝ (pchart k α) u w) ∈
        LinearMap.ker (tanMap k (pchart k α u)) := h
    rw [← pchart_range] at h'
    obtain ⟨w', hw'⟩ := h'
    exact ⟨w', hw'.symm⟩
  J_sq := fun α u _ w => hJsq _ (pchart_mem k α u).2 _ (pchart_tangent k α u w)
  J_hermitian := by
    intro α u _ w₁ w₂
    simp only [metricInner_one]
    exact hJh _ (pchart_mem k α u).2 _ _ (pchart_tangent k α u w₁) (pchart_tangent k α u w₂)
  pou := ppou k
  pou_smooth := fun α => (contDiff_ppou k α).contDiffOn
  pou_nonneg := fun _ _ _ => mul_nonneg (ps_nonneg _ _) (ps_nonneg _ _)
  pou_sum := fun x _ => ppou_sum k x
  pou_support := fun α => ⟨by convert ppou_support k α, Set.subset_univ _⟩

/-! ## The almost complex structure -/

section Jblock
variable {n : ℕ} (I : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

def Jb1 (P Q A B : Fin n → ℝ) : Fin n → ℝ :=
  I A + (A ⬝ᵥ I P) • P - (B ⬝ᵥ I Q) • I P
def Jb2 (P Q A B : Fin n → ℝ) : Fin n → ℝ :=
  I B + (B ⬝ᵥ I Q) • Q + (A ⬝ᵥ I P) • I Q

variable (hI1 : ∀ a b, I a ⬝ᵥ b = -(a ⬝ᵥ I b)) (hI2 : ∀ a, I (I a) = -a)
include hI1 hI2

omit hI2 in
lemma dot_I_self (a : Fin n → ℝ) : a ⬝ᵥ I a = 0 := by
  have h := hI1 a a
  rw [dotProduct_comm] at h
  linarith

lemma dot_II (a b : Fin n → ℝ) : I a ⬝ᵥ I b = a ⬝ᵥ b := by
  rw [hI1, hI2, dotProduct_neg, neg_neg]

omit hI2 in
lemma Jb1_tan (P Q A B : Fin n → ℝ) (hP : P ⬝ᵥ P = 1) (hA : A ⬝ᵥ P = 0) :
    Jb1 I P Q A B ⬝ᵥ P = 0 := by
  unfold Jb1
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hI1, hP,
    dot_I_self I hI1]
  ring

omit hI2 in
lemma Jb2_tan (P Q A B : Fin n → ℝ) (hQ : Q ⬝ᵥ Q = 1) (hB : B ⬝ᵥ Q = 0) :
    Jb2 I P Q A B ⬝ᵥ Q = 0 := by
  unfold Jb2
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hI1, hQ, dot_I_self I hI1]
  ring

lemma Jb_sq (P Q A B : Fin n → ℝ) (hP : P ⬝ᵥ P = 1) (hQ : Q ⬝ᵥ Q = 1)
    (hA : A ⬝ᵥ P = 0) (hB : B ⬝ᵥ Q = 0) :
    Jb1 I P Q (Jb1 I P Q A B) (Jb2 I P Q A B) = -A ∧
    Jb2 I P Q (Jb1 I P Q A B) (Jb2 I P Q A B) = -B := by
  have hX : Jb1 I P Q A B ⬝ᵥ I P = -(B ⬝ᵥ I Q) := by
    unfold Jb1
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, dot_II I hI1 hI2,
      hA, hP, dot_I_self I hI1]
    ring
  have hY : Jb2 I P Q A B ⬝ᵥ I Q = A ⬝ᵥ I P := by
    unfold Jb2
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dot_II I hI1 hI2,
      hB, hQ, dot_I_self I hI1]
    ring
  constructor
  · rw [show Jb1 I P Q (Jb1 I P Q A B) (Jb2 I P Q A B) = I (Jb1 I P Q A B) +
      (Jb1 I P Q A B ⬝ᵥ I P) • P - (Jb2 I P Q A B ⬝ᵥ I Q) • I P from rfl, hX, hY]
    unfold Jb1
    simp only [map_sub, map_add, map_smul, hI2]
    module
  · rw [show Jb2 I P Q (Jb1 I P Q A B) (Jb2 I P Q A B) = I (Jb2 I P Q A B) +
      (Jb2 I P Q A B ⬝ᵥ I Q) • Q + (Jb1 I P Q A B ⬝ᵥ I P) • I Q from rfl, hX, hY]
    unfold Jb2
    simp only [map_sub, map_add, map_smul, hI2]
    module

lemma Jb_herm (P Q A B A' B' : Fin n → ℝ) (hP : P ⬝ᵥ P = 1) (hQ : Q ⬝ᵥ Q = 1)
    (hA : A ⬝ᵥ P = 0) (hB : B ⬝ᵥ Q = 0) (hA' : A' ⬝ᵥ P = 0) (hB' : B' ⬝ᵥ Q = 0) :
    Jb1 I P Q A B ⬝ᵥ Jb1 I P Q A' B' + Jb2 I P Q A B ⬝ᵥ Jb2 I P Q A' B' =
      A ⬝ᵥ A' + B ⬝ᵥ B' := by
  have e1 : P ⬝ᵥ I A' = -(A' ⬝ᵥ I P) := by rw [dotProduct_comm, hI1]
  have e2 : Q ⬝ᵥ I B' = -(B' ⬝ᵥ I Q) := by rw [dotProduct_comm, hI1]
  have e3 : P ⬝ᵥ A' = 0 := by rw [dotProduct_comm, hA']
  have e4 : Q ⬝ᵥ B' = 0 := by rw [dotProduct_comm, hB']
  have e5 : I P ⬝ᵥ P = 0 := by rw [hI1, dot_I_self I hI1]; simp
  have e6 : I Q ⬝ᵥ Q = 0 := by rw [hI1, dot_I_self I hI1]; simp
  unfold Jb1 Jb2
  simp only [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dot_II I hI1 hI2, hA, hB, hP, hQ, dot_I_self I hI1, e1, e2,
    e3, e4, e5, e6, hI1 A, hI1 B]
  ring

end Jblock

lemma append_add {a b : ℕ} (f f' : Fin a → ℝ) (g g' : Fin b → ℝ) :
    Fin.append (f + f') (g + g') = Fin.append f g + Fin.append f' g' := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma append_smul {a b : ℕ} (c : ℝ) (f : Fin a → ℝ) (g : Fin b → ℝ) :
    Fin.append (c • f) (c • g) = c • Fin.append f g := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma append_neg {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ) :
    Fin.append (-f) (-g) = -Fin.append f g := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma append_dot {a b : ℕ} (f f' : Fin a → ℝ) (g g' : Fin b → ℝ) :
    Fin.append f g ⬝ᵥ Fin.append f' g' = f ⬝ᵥ f' + g ⬝ᵥ g' := by
  unfold dotProduct; rw [Fin.sum_univ_add]; simp

lemma dot_split {a b : ℕ} (v w : Fin (a+b) → ℝ) : v ⬝ᵥ w = b1 v ⬝ᵥ b1 w + b2 v ⬝ᵥ b2 w := by
  rw [← append_b1_b2 v, ← append_b1_b2 w, append_dot]; simp

@[simp] lemma b1_add {a b : ℕ} (v w : Fin (a+b) → ℝ) : b1 (v + w) = b1 v + b1 w := rfl
@[simp] lemma b2_add {a b : ℕ} (v w : Fin (a+b) → ℝ) : b2 (v + w) = b2 v + b2 w := rfl
@[simp] lemma b1_smul {a b : ℕ} (c : ℝ) (v : Fin (a+b) → ℝ) : b1 (c • v) = c • b1 v := rfl
@[simp] lemma b2_smul {a b : ℕ} (c : ℝ) (v : Fin (a+b) → ℝ) : b2 (c • v) = c • b2 v := rfl

lemma nsq_eq_dot {n : ℕ} (u : Fin n → ℝ) : nsq u = u ⬝ᵥ u := by
  unfold nsq dotProduct; simp [sq]

lemma tanMap_apply' (k : ℕ) (p v : Fin ((k+1)+(k+1)) → ℝ) :
    tanMap k p v = (b1 v ⬝ᵥ b1 p, b2 v ⬝ᵥ b2 p) := rfl

section Jglob
variable (k : ℕ) (I : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ))

def Jfun (p v : Fin ((k+1)+(k+1)) → ℝ) : Fin ((k+1)+(k+1)) → ℝ :=
  Fin.append (Jb1 I (b1 p) (b2 p) (b1 v) (b2 v)) (Jb2 I (b1 p) (b2 p) (b1 v) (b2 v))

def Jlin (p : Fin ((k+1)+(k+1)) → ℝ) :
    (Fin ((k+1)+(k+1)) → ℝ) →ₗ[ℝ] (Fin ((k+1)+(k+1)) → ℝ) where
  toFun := Jfun k I p
  map_add' v w := by
    unfold Jfun
    rw [← append_add]
    congr 1
    · unfold Jb1; simp only [b1_add, b2_add, map_add, add_dotProduct, add_smul]; abel
    · unfold Jb2; simp only [b1_add, b2_add, map_add, add_dotProduct, add_smul]; abel
  map_smul' c v := by
    unfold Jfun
    simp only [RingHom.id_apply]
    rw [← append_smul]
    congr 1
    · unfold Jb1; simp only [b1_smul, b2_smul, map_smul, smul_dotProduct, smul_eq_mul]; module
    · unfold Jb2; simp only [b1_smul, b2_smul, map_smul, smul_dotProduct, smul_eq_mul]; module

def Jmat (p : Fin ((k+1)+(k+1)) → ℝ) : Matrix (Fin ((k+1)+(k+1))) (Fin ((k+1)+(k+1))) ℝ :=
  LinearMap.toMatrix' (Jlin k I p)

lemma Jmat_mulVec (p v : Fin ((k+1)+(k+1)) → ℝ) : Jmat k I p *ᵥ v = Jfun k I p v := by
  unfold Jmat; rw [LinearMap.toMatrix'_mulVec]; rfl

lemma contDiff_dot_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (a : Fin n → ℝ) {g : E → Fin n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => a ⬝ᵥ g x) := by
  unfold dotProduct
  exact ContDiff.sum (fun i _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp hg))

lemma contDiff_I : ContDiff ℝ ∞ (fun a : Fin (k+1) → ℝ => I a) :=
  (LinearMap.toContinuousLinearMap I).contDiff

lemma contDiff_Jfun (v : Fin ((k+1)+(k+1)) → ℝ) : ContDiff ℝ ∞ (fun p => Jfun k I p v) := by
  rw [← contDiffOn_univ]
  unfold Jfun Jb1 Jb2
  have h1 : ContDiff ℝ ∞ (fun p : Fin ((k+1)+(k+1)) → ℝ => I (b1 p)) :=
    (contDiff_I k I).comp contDiff_b1
  have h2 : ContDiff ℝ ∞ (fun p : Fin ((k+1)+(k+1)) → ℝ => I (b2 p)) :=
    (contDiff_I k I).comp contDiff_b2
  apply contDiff_append
  · exact ((contDiff_const.add ((contDiff_dot_left _ h1).smul contDiff_b1)).sub
      ((contDiff_dot_left _ h2).smul h1)).contDiffOn
  · exact ((contDiff_const.add ((contDiff_dot_left _ h2).smul contDiff_b2)).add
      ((contDiff_dot_left _ h1).smul h2)).contDiffOn

lemma contDiff_Jmat (i j : Fin ((k+1)+(k+1))) : ContDiff ℝ ∞ (fun x => Jmat k I x i j) := by
  unfold Jmat
  simp only [LinearMap.toMatrix'_apply]
  exact (contDiff_pi.1 (contDiff_Jfun k I _)) i

variable (hI1 : ∀ a b, I a ⬝ᵥ b = -(a ⬝ᵥ I b)) (hI2 : ∀ a, I (I a) = -a)
include hI1 hI2

lemma Jmat_tan (p) (hp : p ∈ pcarrier k) (v) (hv : tanMap k p v = 0) :
    tanMap k p (Jmat k I p *ᵥ v) = 0 := by
  rw [tanMap_apply', Prod.mk_eq_zero] at hv
  rw [Jmat_mulVec, tanMap_apply', Jfun, b1_append, b2_append, Prod.mk_eq_zero]
  replace hp : b1 p ⬝ᵥ b1 p = 1 ∧ b2 p ⬝ᵥ b2 p = 1 :=
    ⟨by rw [← nsq_eq_dot]; exact hp.1, by rw [← nsq_eq_dot]; exact hp.2⟩
  exact ⟨Jb1_tan I hI1 _ _ _ _ hp.1 hv.1, Jb2_tan I hI1 _ _ _ _ hp.2 hv.2⟩

lemma Jmat_sq (p) (hp : p ∈ pcarrier k) (v) (hv : tanMap k p v = 0) :
    Jmat k I p *ᵥ (Jmat k I p *ᵥ v) = -v := by
  rw [tanMap_apply', Prod.mk_eq_zero] at hv
  replace hp : b1 p ⬝ᵥ b1 p = 1 ∧ b2 p ⬝ᵥ b2 p = 1 :=
    ⟨by rw [← nsq_eq_dot]; exact hp.1, by rw [← nsq_eq_dot]; exact hp.2⟩
  rw [Jmat_mulVec, Jmat_mulVec]
  conv_lhs => rw [Jfun]
  simp only [Jfun, b1_append, b2_append]
  obtain ⟨e1, e2⟩ := Jb_sq I hI1 hI2 _ _ _ _ hp.1 hp.2 hv.1 hv.2
  rw [e1, e2, append_neg, append_b1_b2]

lemma Jmat_herm (p) (hp : p ∈ pcarrier k) (v w) (hv : tanMap k p v = 0)
    (hw : tanMap k p w = 0) :
    ∑ i, (Jmat k I p *ᵥ v) i * (Jmat k I p *ᵥ w) i = ∑ i, v i * w i := by
  rw [tanMap_apply', Prod.mk_eq_zero] at hv hw
  replace hp : b1 p ⬝ᵥ b1 p = 1 ∧ b2 p ⬝ᵥ b2 p = 1 :=
    ⟨by rw [← nsq_eq_dot]; exact hp.1, by rw [← nsq_eq_dot]; exact hp.2⟩
  change (Jmat k I p *ᵥ v) ⬝ᵥ (Jmat k I p *ᵥ w) = v ⬝ᵥ w
  rw [Jmat_mulVec, Jmat_mulVec, Jfun, Jfun, append_dot, dot_split v w]
  exact Jb_herm I hI1 hI2 _ _ _ _ _ _ hp.1 hp.2 hv.1 hv.2 hw.1 hw.2

end Jglob

def Imat1 : Matrix (Fin (1+1)) (Fin (1+1)) ℝ := !![0, -1; 1, 0]
def Imat3 : Matrix (Fin (3+1)) (Fin (3+1)) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def I1 : (Fin (1+1) → ℝ) →ₗ[ℝ] (Fin (1+1) → ℝ) := Matrix.mulVecLin Imat1
def I3 : (Fin (3+1) → ℝ) →ₗ[ℝ] (Fin (3+1) → ℝ) := Matrix.mulVecLin Imat3

lemma I1_apply (a : Fin (1+1) → ℝ) : I1 a = ![-a 1, a 0] := by
  funext i; fin_cases i <;> simp [I1, Imat1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma I3_apply (a : Fin (3+1) → ℝ) : I3 a = ![-a 1, a 0, -a 3, a 2] := by
  funext i; fin_cases i <;> simp [I3, Imat3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma I1_h1 (a b : Fin (1+1) → ℝ) : I1 a ⬝ᵥ b = -(a ⬝ᵥ I1 b) := by
  rw [I1_apply, I1_apply]; simp [dotProduct, Fin.sum_univ_succ]
lemma I1_h2 (a : Fin (1+1) → ℝ) : I1 (I1 a) = -a := by
  rw [I1_apply, I1_apply]; funext i; fin_cases i <;> simp
lemma I3_h1 (a b : Fin (3+1) → ℝ) : I3 a ⬝ᵥ b = -(a ⬝ᵥ I3 b) := by
  rw [I3_apply, I3_apply]; simp [dotProduct, Fin.sum_univ_succ]; ring
lemma I3_h2 (a : Fin (3+1) → ℝ) : I3 (I3 a) = -a := by
  rw [I3_apply, I3_apply]; funext i; fin_cases i <;> simp

def SS : CompactAlmostHermitian ((1+1)+(1+1)) (1+1) :=
  mkSP 1 (by norm_num) (Jmat 1 I1) (contDiff_Jmat 1 I1) (Jmat_tan 1 I1 I1_h1 I1_h2)
    (Jmat_sq 1 I1 I1_h1 I1_h2) (Jmat_herm 1 I1 I1_h1 I1_h2)

def NN : CompactAlmostHermitian ((3+1)+(3+1)) (3+3) :=
  mkSP 3 (by norm_num) (Jmat 3 I3) (contDiff_Jmat 3 I3) (Jmat_tan 3 I3 I3_h1 I3_h2)
    (Jmat_sq 3 I3 I3_h1 I3_h2) (Jmat_herm 3 I3 I3_h1 I3_h2)

/-! ## The maps -/

def cz (y : Fin (1+1) → ℝ) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

@[simp] lemma cz_re (y : Fin (1+1) → ℝ) : (cz y).re = y 0 := by simp [cz]
@[simp] lemma cz_im (y : Fin (1+1) → ℝ) : (cz y).im = y 1 := by simp [cz]

def embL : ℂ →ₗ[ℝ] (Fin (3+1) → ℝ) where
  toFun z := ![z.re, z.im, 0, 0]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' c a := by funext i; fin_cases i <;> simp

lemma embL_apply (z : ℂ) : embL z = ![z.re, z.im, 0, 0] := rfl

def Fm (n : ℕ) (x : Fin ((1+1)+(1+1)) → ℝ) : Fin ((3+1)+(3+1)) → ℝ :=
  Fin.append (embL (cz (b1 x) ^ n)) (embL (cz (b2 x) ^ n))

def DF (n : ℕ) (x v : Fin ((1+1)+(1+1)) → ℝ) : Fin ((3+1)+(3+1)) → ℝ :=
  Fin.append (embL ((n : ℂ) * cz (b1 x) ^ (n - 1) * cz (b1 v)))
    (embL ((n : ℂ) * cz (b2 x) ^ (n - 1) * cz (b2 v)))

lemma contDiff_cz : ContDiff ℝ ∞ cz := by
  unfold cz
  have h0 : ContDiff ℝ ∞ (fun y : Fin (1+1) → ℝ => ((y 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have h1 : ContDiff ℝ ∞ (fun y : Fin (1+1) → ℝ => ((y 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)
  exact h0.add (h1.mul contDiff_const)

lemma contDiff_embL : ContDiff ℝ ∞ embL :=
  (LinearMap.toContinuousLinearMap embL).contDiff

lemma contDiff_Fm (n : ℕ) : ContDiff ℝ ∞ (Fm n) := by
  rw [← contDiffOn_univ]
  apply contDiff_append
  · exact (contDiff_embL.comp ((contDiff_cz.comp contDiff_b1).pow n)).contDiffOn
  · exact (contDiff_embL.comp ((contDiff_cz.comp contDiff_b2).pow n)).contDiffOn

lemma cz_line (y a : Fin (1+1) → ℝ) (t : ℝ) : cz (y + t • a) = cz y + (t : ℂ) * cz a := by
  simp only [cz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

lemma hasDerivAt_powline (n : ℕ) (c d : ℂ) :
    HasDerivAt (fun t : ℝ => embL ((c + (t : ℂ) * d) ^ n)) (embL ((n : ℂ) * c ^ (n - 1) * d)) 0 := by
  have hg : HasDerivAt (fun t : ℝ => c + (t : ℂ) * d) d 0 := by
    have := (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const d).const_add c
    simpa using this
  have hp := hg.pow n
  have h2 := (LinearMap.toContinuousLinearMap embL).hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  simpa [Function.comp_def] using h2

lemma hasDerivAt_append {a b : ℕ} {f : ℝ → Fin a → ℝ} {g : ℝ → Fin b → ℝ} {f' g'}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => Fin.append (f t) (g t)) (Fin.append f' g') 0 := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact hasDerivAt_pi.1 hf j
  · simp only [Fin.append_right]; exact hasDerivAt_pi.1 hg j

lemma fderiv_Fm (n : ℕ) (x v : Fin ((1+1)+(1+1)) → ℝ) : fderiv ℝ (Fm n) x v = DF n x v := by
  have h1 := line_hasDerivAt (contDiff_Fm n) x v
  have h2 : HasDerivAt (fun t : ℝ => Fm n (x + t • v)) (DF n x v) 0 := by
    unfold Fm DF
    simp only [b1_add, b2_add, b1_smul, b2_smul, cz_line]
    exact hasDerivAt_append (hasDerivAt_powline n _ _) (hasDerivAt_powline n _ _)
  exact h1.unique h2

def cpt : Fin ((3+1)+(3+1)) → ℝ := Fin.append ![0, 0, 1, 0] ![0, 0, 1, 0]

def fmap (n : ℕ) : (Fin ((1+1)+(1+1)) → ℝ) → (Fin ((3+1)+(3+1)) → ℝ) :=
  if n = 0 then fun _ => cpt else Fm n

lemma nsq_two (y : Fin (1+1) → ℝ) : nsq y = y 0 ^ 2 + y 1 ^ 2 := by
  simp [nsq, Fin.sum_univ_succ]

lemma dot_two (y z : Fin (1+1) → ℝ) : y ⬝ᵥ z = y 0 * z 0 + y 1 * z 1 := by
  simp [dotProduct, Fin.sum_univ_succ]

lemma normSq_cz (y : Fin (1+1) → ℝ) : Complex.normSq (cz y) = nsq y := by
  rw [nsq_two, Complex.normSq_apply]; simp; ring

lemma tan2 (y z : Fin (1+1) → ℝ) (hz : z ⬝ᵥ z = 1) (hy : y ⬝ᵥ z = 0) :
    y = (y ⬝ᵥ I1 z) • I1 z := by
  rw [dot_two] at hz hy
  rw [I1_apply, dot_two]
  funext i; fin_cases i
  · simp; linear_combination (z 0) * hy - (y 0) * hz
  · simp; linear_combination (z 1) * hy - (y 1) * hz

lemma Jb_hopf {n : ℕ} (I : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hI1 : ∀ a b, I a ⬝ᵥ b = -(a ⬝ᵥ I b)) (hI2 : ∀ a, I (I a) = -a)
    (P Q : Fin n → ℝ) (hP : P ⬝ᵥ P = 1) (hQ : Q ⬝ᵥ Q = 1) (a b : ℝ) :
    Jb1 I P Q (a • I P) (b • I Q) = (-b) • I P ∧ Jb2 I P Q (a • I P) (b • I Q) = a • I Q := by
  have hPP : I P ⬝ᵥ I P = 1 := by rw [dot_II I hI1 hI2, hP]
  have hQQ : I Q ⬝ᵥ I Q = 1 := by rw [dot_II I hI1 hI2, hQ]
  constructor
  · unfold Jb1
    simp only [map_smul, hI2, smul_dotProduct, hPP, hQQ, smul_eq_mul, mul_one]
    module
  · unfold Jb2
    simp only [map_smul, hI2, smul_dotProduct, hPP, hQQ, smul_eq_mul, mul_one]
    module

lemma I3_embL (ζ : ℂ) : I3 (embL ζ) = embL (Complex.I * ζ) := by
  rw [I3_apply, embL_apply, embL_apply]
  funext i; fin_cases i <;> simp

lemma cz_I1 (c : ℝ) (y : Fin (1+1) → ℝ) : cz (c • I1 y) = (c : ℂ) * (Complex.I * cz y) := by
  rw [I1_apply]
  apply Complex.ext <;> simp [cz] <;> ring

lemma DF_block (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (y : Fin (1+1) → ℝ) :
    embL ((n : ℂ) * cz y ^ (n - 1) * cz (c • I1 y)) = ((n : ℝ) * c) • I3 (embL (cz y ^ n)) := by
  rw [cz_I1, I3_embL, ← map_smul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Complex.real_smul]
  push_cast
  ring

lemma DF_hopf (n : ℕ) (hn : 1 ≤ n) (x u : Fin ((1+1)+(1+1)) → ℝ) (c d : ℝ)
    (hu1 : b1 u = c • I1 (b1 x)) (hu2 : b2 u = d • I1 (b2 x)) :
    DF n x u = Fin.append (((n:ℝ) * c) • I3 (b1 (Fm n x))) (((n:ℝ) * d) • I3 (b2 (Fm n x))) := by
  unfold DF
  rw [hu1, hu2, DF_block n hn, DF_block n hn]
  simp [Fm]

lemma nsq_embL_pow (n : ℕ) (y : Fin (1+1) → ℝ) (hy : nsq y = 1) :
    embL (cz y ^ n) ⬝ᵥ embL (cz y ^ n) = 1 := by
  have h : Complex.normSq (cz y ^ n) = 1 := by rw [map_pow, normSq_cz, hy, one_pow]
  rw [Complex.normSq_apply] at h
  rw [embL_apply]
  simp [dotProduct, Fin.sum_univ_succ]
  linarith

lemma Fm_mem (n : ℕ) (x) (hx : x ∈ pcarrier 1) : Fm n x ∈ pcarrier 3 := by
  constructor
  · rw [nsq_eq_dot]; simp only [Fm, b1_append]; exact nsq_embL_pow n _ hx.1
  · rw [nsq_eq_dot]; simp only [Fm, b2_append]; exact nsq_embL_pow n _ hx.2

/-- The key holomorphicity identity. -/
lemma holo (n : ℕ) (hn : 1 ≤ n) (x) (hx : x ∈ pcarrier 1) (v) (hv : tanMap 1 x v = 0) :
    DF n x v + Jmat 3 I3 (Fm n x) *ᵥ DF n x (Jmat 1 I1 x *ᵥ v) = 0 := by
  rw [tanMap_apply', Prod.mk_eq_zero] at hv
  have hP : b1 x ⬝ᵥ b1 x = 1 := by rw [← nsq_eq_dot]; exact hx.1
  have hQ : b2 x ⬝ᵥ b2 x = 1 := by rw [← nsq_eq_dot]; exact hx.2
  set l := b1 v ⬝ᵥ I1 (b1 x)
  set m := b2 v ⬝ᵥ I1 (b2 x)
  have hv1 : b1 v = l • I1 (b1 x) := tan2 _ _ hP hv.1
  have hv2 : b2 v = m • I1 (b2 x) := tan2 _ _ hQ hv.2
  have hy := Fm_mem n x hx
  have hP' : b1 (Fm n x) ⬝ᵥ b1 (Fm n x) = 1 := by rw [← nsq_eq_dot]; exact hy.1
  have hQ' : b2 (Fm n x) ⬝ᵥ b2 (Fm n x) = 1 := by rw [← nsq_eq_dot]; exact hy.2
  -- J_S v
  have hJS : Jmat 1 I1 x *ᵥ v = Fin.append ((-m) • I1 (b1 x)) (l • I1 (b2 x)) := by
    rw [Jmat_mulVec, Jfun, hv1, hv2]
    obtain ⟨e1, e2⟩ := Jb_hopf I1 I1_h1 I1_h2 _ _ hP hQ l m
    rw [e1, e2]
  rw [hJS, DF_hopf n hn x v l m hv1 hv2,
    DF_hopf n hn x (Fin.append ((-m) • I1 (b1 x)) (l • I1 (b2 x))) (-m) l (by simp) (by simp),
    Jmat_mulVec, Jfun]
  simp only [b1_append, b2_append]
  obtain ⟨e1, e2⟩ := Jb_hopf I3 I3_h1 I3_h2 _ _ hP' hQ' ((n:ℝ) * -m) ((n:ℝ) * l)
  rw [e1, e2, ← append_add]
  rw [show (0 : Fin ((3+1)+(3+1)) → ℝ) = Fin.append (0 : Fin (3+1) → ℝ) 0 from
    (append_b1_b2 0).symm]
  congr 1
  · module
  · module

lemma DF_dot (n : ℕ) (x) (hx : x ∈ pcarrier 1) (a b : Fin ((1+1)+(1+1)) → ℝ) :
    DF n x a ⬝ᵥ DF n x b = (n:ℝ)^2 * (a ⬝ᵥ b) := by
  have key : ∀ (y : Fin (1+1) → ℝ), nsq y = 1 → ∀ a b : Fin (1+1) → ℝ,
      embL ((n : ℂ) * cz y ^ (n - 1) * cz a) ⬝ᵥ embL ((n : ℂ) * cz y ^ (n - 1) * cz b) =
        (n:ℝ)^2 * (a ⬝ᵥ b) := by
    intro y hy a b
    have h : Complex.normSq (cz y ^ (n-1)) = 1 := by rw [map_pow, normSq_cz, hy, one_pow]
    rw [Complex.normSq_apply] at h
    generalize cz y ^ (n - 1) = w at h ⊢
    rw [embL_apply, embL_apply, dot_two]
    simp [dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (n:ℝ)^2 * (a 0 * b 0 + a 1 * b 1) * h
  unfold DF
  rw [append_dot, key _ hx.1, key _ hx.2, dot_split a b]
  ring

/-! ## Energies -/

lemma SS_metric (x) : SS.metric x = 1 := rfl
lemma NN_metric (x) : NN.metric x = 1 := rfl
lemma SS_chart (α : Fin SS.numCharts) : SS.chart α = pchart 1 α := rfl
lemma SS_J (x) : SS.J x = Jmat 1 I1 x := rfl
lemma NN_J (x) : NN.J x = Jmat 3 I3 x := rfl
lemma SS_dom (α : Fin SS.numCharts) : SS.dom α = Set.univ := rfl
lemma SS_pou (α : Fin SS.numCharts) : SS.pou α = ppou 1 α := rfl

lemma dot_self_pos {n : ℕ} (y : Fin n → ℝ) (hy : y ≠ 0) : 0 < y ⬝ᵥ y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

lemma G_eq (α : Fin SS.numCharts) (u : Fin (1+1) → ℝ) (i j : Fin 2) :
    pullbackMetric SS α u i j = chartBasis SS α u i ⬝ᵥ chartBasis SS α u j := by
  simp only [pullbackMetric, Matrix.of_apply, SS_metric, metricInner_one]
  rfl

lemma det_pos (α : Fin SS.numCharts) (u : Fin (1+1) → ℝ) : 0 < pullbackDet SS α u := by
  have hdet : pullbackDet SS α u = pullbackMetric SS α u 0 0 * pullbackMetric SS α u 1 1 -
      pullbackMetric SS α u 0 1 * pullbackMetric SS α u 1 0 := rfl
  rw [hdet, G_eq, G_eq, G_eq, G_eq]
  set L := fderiv ℝ (pchart 1 α) u
  have hinj : Function.Injective L := pchart_fderiv_inj 1 α u
  have he : ∀ i, chartBasis SS α u i = L (Pi.single i 1) := fun i => rfl
  rw [he, he]
  set e0 := L (Pi.single 0 1)
  set e1 := L (Pi.single 1 1)
  have h0 : e0 ≠ 0 := by
    intro h
    have : (Pi.single 0 1 : Fin (1+1) → ℝ) = 0 := hinj (by rw [map_zero]; exact h)
    have := congrFun this 0
    simp at this
  have hg : 0 < e0 ⬝ᵥ e0 := dot_self_pos _ h0
  set a := e0 ⬝ᵥ e1
  have hy : a • e0 - (e0 ⬝ᵥ e0) • e1 ≠ 0 := by
    intro h
    have h' : L (a • Pi.single 0 1 - (e0 ⬝ᵥ e0) • Pi.single 1 1) = L 0 := by
      rw [map_sub, map_smul, map_smul, map_zero]; exact h
    have := congrFun (hinj h') 1
    simp at this
    exact h0 this
  have hyy := dot_self_pos _ hy
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hyy
  rw [dotProduct_comm e1 e0] at hyy ⊢
  have : 0 < (e0 ⬝ᵥ e0) * ((e0 ⬝ᵥ e0) * (e1 ⬝ᵥ e1) - a * a) := by nlinarith
  exact (pos_iff_pos_of_mul_pos this).1 hg

lemma ginv_sum (α : Fin SS.numCharts) (u : Fin (1+1) → ℝ) (c : ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, pullbackInv SS α u i j * (c * pullbackMetric SS α u i j) = 2 * c := by
  have hD := det_pos α u
  have hdet : pullbackDet SS α u = pullbackMetric SS α u 0 0 * pullbackMetric SS α u 1 1 -
      pullbackMetric SS α u 0 1 * pullbackMetric SS α u 1 0 := rfl
  have hsym : pullbackMetric SS α u 1 0 = pullbackMetric SS α u 0 1 := by
    rw [G_eq, G_eq, dotProduct_comm]
  simp only [Fin.sum_univ_two, pullbackInv, Matrix.of_apply]
  rw [hdet] at hD ⊢
  rw [hsym] at hD ⊢
  generalize pullbackMetric SS α u 0 0 = a at *
  generalize pullbackMetric SS α u 1 1 = b at *
  generalize pullbackMetric SS α u 0 1 = d at *
  have hD' : b * a - d ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring_nf

lemma fmap_pos (n : ℕ) (hn : 1 ≤ n) : fmap n = Fm n := by
  simp [fmap, show n ≠ 0 by omega]

lemma fmap_zero : fmap 0 = fun _ => cpt := by simp [fmap]

lemma hs_zero {K L dN : ℕ} (S : CompactAlmostHermitian K 2) (N : CompactAlmostHermitian L dN)
    (f : (Fin K → ℝ) → (Fin L → ℝ)) (α : Fin S.numCharts) (u : Fin 2 → ℝ)
    (A : Fin 2 → Fin L → ℝ) (hA : ∀ i, A i = 0) : hsNormSq S N f α u A = 0 := by
  unfold hsNormSq metricInner
  simp [hA]

lemma pseudo_zero (n : ℕ) : pseudoHolomorphicEnergy SS NN (fmap n) = 0 := by
  unfold pseudoHolomorphicEnergy
  rw [Finset.sum_eq_zero, mul_zero]
  intro α _
  apply MeasureTheory.integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall (fun u => ?_)
  simp only [Pi.zero_apply]
  rw [hs_zero, mul_zero, zero_mul]
  intro i
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [fmap_zero]; simp
  · rw [fmap_pos n h, fderiv_Fm, fderiv_Fm, SS_J, NN_J, SS_chart]
    exact holo n h _ (pchart_mem 1 α u).2 _ (pchart_tangent 1 α u _)

noncomputable def Atot : ℝ :=
  ∑ α : Fin SS.numCharts, ∫ u in SS.dom α, SS.pou α (SS.chart α u) * Real.sqrt (pullbackDet SS α u)

lemma dir_eq (n : ℕ) (hn : 1 ≤ n) : dirichletEnergy SS NN (fmap n) = (n:ℝ)^2 * Atot := by
  unfold dirichletEnergy Atot
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  congr 1
  funext u
  have hs : hsNormSq SS NN (fmap n) α u
      (fun i => fderiv ℝ (fmap n) (SS.chart α u) (chartBasis SS α u i)) = 2 * (n:ℝ)^2 := by
    unfold hsNormSq
    simp only [NN_metric, metricInner_one]
    rw [← ginv_sum α u ((n:ℝ)^2)]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1
    rw [fmap_pos n hn, fderiv_Fm, fderiv_Fm, G_eq]
    exact DF_dot n _ (pchart_mem 1 α u).2 _ _
  rw [hs]
  ring

lemma ps_val (y : Fin (1+1) → ℝ) (hy : y (Fin.last 1) = -1) : ps 0 y = 1 := by
  simp only [ps, hy]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

lemma Atot_pos : 0 < Atot := by
  unfold Atot
  have hnn : ∀ α : Fin SS.numCharts, 0 ≤
      ∫ u in SS.dom α, SS.pou α (SS.chart α u) * Real.sqrt (pullbackDet SS α u) := by
    intro α
    apply MeasureTheory.integral_nonneg
    intro u
    exact mul_nonneg (mul_nonneg (ps_nonneg _ _) (ps_nonneg _ _)) (Real.sqrt_nonneg _)
  let a0 : Fin SS.numCharts := ⟨0, by show 0 < 4; norm_num⟩
  refine Finset.sum_pos' (fun α _ => hnn α) ⟨a0, Finset.mem_univ _, ?_⟩
  rw [SS_dom, MeasureTheory.Measure.restrict_univ]
  have hcont : Continuous (fun u : Fin (1+1) → ℝ => pullbackDet SS a0 u) := by
    have hL : Continuous (fun u => fderiv ℝ (pchart 1 a0) u) :=
      (contDiff_pchart 1 a0).continuous_fderiv (by simp)
    have he : ∀ i, Continuous (fun u => chartBasis SS a0 u i) := fun i =>
      hL.clm_apply continuous_const
    have : (fun u => pullbackDet SS a0 u) = fun u =>
        (chartBasis SS a0 u 0 ⬝ᵥ chartBasis SS a0 u 0) * (chartBasis SS a0 u 1 ⬝ᵥ chartBasis SS a0 u 1)
        - (chartBasis SS a0 u 0 ⬝ᵥ chartBasis SS a0 u 1) * (chartBasis SS a0 u 1 ⬝ᵥ chartBasis SS a0 u 0) := by
      funext u
      show pullbackMetric SS a0 u 0 0 * pullbackMetric SS a0 u 1 1 -
        pullbackMetric SS a0 u 0 1 * pullbackMetric SS a0 u 1 0 = _
      rw [G_eq, G_eq, G_eq, G_eq]
    rw [this]
    exact (((he 0).dotProduct (he 0)).mul ((he 1).dotProduct (he 1))).sub
      (((he 0).dotProduct (he 1)).mul ((he 1).dotProduct (he 0)))
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact (((contDiff_ppou 1 a0).continuous.comp (contDiff_pchart 1 a0).continuous)).mul
      (Real.continuous_sqrt.comp hcont)
  · apply HasCompactSupport.mul_right
    have := ppou_support 1 a0
    simp only [Set.mem_univ, if_true] at this
    exact this
  · intro u
    exact mul_nonneg (mul_nonneg (ps_nonneg _ _) (ps_nonneg _ _)) (Real.sqrt_nonneg _)
  · apply mul_ne_zero
    · show ppou 1 a0 (pchart 1 a0 0) ≠ 0
      have e1 : s1 a0 = 0 := rfl
      have e2 : s2 a0 = 0 := Fin.ext (by simp [s2, a0])
      simp only [ppou, pchart, b1_append, b2_append, e1, e2]
      rw [ps_val, ps_val]
      · norm_num
      · show stereo (eps 0) (b2 (0 : Fin (1+1) → ℝ)) (Fin.last 1) = -1
        rw [stereo_last]; simp [eps, nsq, b2]
      · show stereo (eps 0) (b1 (0 : Fin (1+1) → ℝ)) (Fin.last 1) = -1
        rw [stereo_last]; simp [eps, nsq, b1]
    · exact (Real.sqrt_pos.2 (det_pos a0 0)).ne'


/-! ## Homotopies -/

def Hb (τ : ℝ) (ζ : ℂ) : Fin (3+1) → ℝ :=
  ![Real.cos (Real.pi * τ / 2) * ζ.re, Real.cos (Real.pi * τ / 2) * ζ.im,
    Real.sin (Real.pi * τ / 2), 0]

def Hmap (n : ℕ) (q : ℝ × (Fin ((1+1)+(1+1)) → ℝ)) : Fin ((3+1)+(3+1)) → ℝ :=
  Fin.append (Hb q.1 (cz (b1 q.2) ^ n)) (Hb q.1 (cz (b2 q.2) ^ n))

lemma continuous_Hb {X : Type*} [TopologicalSpace X] {τ : X → ℝ} {g : X → ℂ}
    (hτ : Continuous τ) (hg : Continuous g) : Continuous (fun x => Hb (τ x) (g x)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Hb] <;> fun_prop

lemma continuous_Hmap (n : ℕ) : Continuous (Hmap n) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Hmap, Fin.append_left]
    exact continuous_apply j |>.comp (continuous_Hb continuous_fst
      ((contDiff_cz.continuous.comp (contDiff_b1.continuous.comp continuous_snd)).pow n))
  · simp only [Hmap, Fin.append_right]
    exact continuous_apply j |>.comp (continuous_Hb continuous_fst
      ((contDiff_cz.continuous.comp (contDiff_b2.continuous.comp continuous_snd)).pow n))

lemma Hb_mem (τ : ℝ) (ζ : ℂ) (hζ : Complex.normSq ζ = 1) : nsq (Hb τ ζ) = 1 := by
  rw [Complex.normSq_apply] at hζ
  simp [nsq, Hb, Fin.sum_univ_succ]
  have := Real.sin_sq_add_cos_sq (Real.pi * τ / 2)
  nlinarith [this]

lemma normSq_czpow (n : ℕ) (y : Fin (1+1) → ℝ) (hy : nsq y = 1) :
    Complex.normSq (cz y ^ n) = 1 := by rw [map_pow, normSq_cz, hy, one_pow]

lemma Hb_zero (ζ : ℂ) : Hb 0 ζ = embL ζ := by
  funext i; fin_cases i <;> simp [Hb, embL_apply]

lemma Hb_one (ζ : ℂ) : Hb 1 ζ = ![0, 0, 1, 0] := by
  funext i; fin_cases i <;> simp [Hb]

lemma cpt_mem : cpt ∈ pcarrier 3 := by
  constructor <;> simp [cpt, nsq, Fin.sum_univ_succ]

lemma homot (n : ℕ) :
    AreHomotopicOn SS.carrier NN.carrier (fmap n) (fmap 0) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    refine ⟨fun _ => cpt, continuousOn_const, fun _ _ _ _ => cpt_mem, ?_, ?_⟩ <;>
      intro x _ <;> simp [fmap_zero]
  · refine ⟨Hmap n, (continuous_Hmap n).continuousOn, ?_, ?_, ?_⟩
    · intro t _ x hx
      exact ⟨by simp only [Hmap, b1_append]; exact Hb_mem _ _ (normSq_czpow n _ hx.1),
        by simp only [Hmap, b2_append]; exact Hb_mem _ _ (normSq_czpow n _ hx.2)⟩
    · intro x _
      rw [fmap_pos n h]
      simp only [Hmap, Hb_zero, Fm]
    · intro x _
      rw [fmap_zero]
      simp only [Hmap, Hb_one, cpt]

end
end OMA.Sol

open OMA.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_444316.main := by
  refine ⟨_, _, 3, by norm_num, SS, NN, fmap, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [fmap_zero]; exact contDiffOn_const
    · rw [fmap_pos n h]; exact (contDiff_Fm n).contDiffOn
  · intro n x hx
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [fmap_zero]; exact cpt_mem
    · rw [fmap_pos n h]; exact Fm_mem n x hx
  · exact homot
  · exact ⟨0, fun n => (pseudo_zero n).le⟩
  · have h1 : Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 * Atot) Filter.atTop Filter.atTop := by
      apply (Filter.tendsto_mul_const_atTop_of_pos Atot_pos).2
      exact (Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨1, fun n hn => (dir_eq n hn).symm⟩
