import OMAStatements.S_mo_140143
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms
open OMA.S_mo_140143

namespace OMA.BSProof
universe u

/-- dyadic rationals -/
def Dy (b : ℚ) : Prop := ∃ n : ℕ, ∃ m : ℤ, b * 2 ^ n = m

lemma Dy.add {b c : ℚ} (hb : Dy b) (hc : Dy c) : Dy (b + c) := by
  obtain ⟨n, m, h⟩ := hb
  obtain ⟨n', m', h'⟩ := hc
  refine ⟨n + n', m * 2 ^ n' + m' * 2 ^ n, ?_⟩
  push_cast
  rw [← h, ← h']; ring

lemma Dy.neg {b : ℚ} (hb : Dy b) : Dy (-b) := by
  obtain ⟨n, m, h⟩ := hb
  exact ⟨n, -m, by push_cast; rw [← h]; ring⟩

lemma Dy.int (m : ℤ) : Dy (m : ℚ) := ⟨0, m, by simp⟩

lemma Dy.zero : Dy 0 := ⟨0, 0, by simp⟩

lemma Dy.zpow_mul {b : ℚ} (hb : Dy b) (k : ℤ) : Dy ((2 : ℚ) ^ k * b) := by
  obtain ⟨n, m, h⟩ := hb
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine ⟨n, 2 ^ j * m, ?_⟩
    push_cast
    rw [← h, zpow_natCast]; ring
  · refine ⟨n + j, m, ?_⟩
    rw [← h, zpow_neg, zpow_natCast, pow_add]
    field_simp

/-- The Baumslag-Solitar group BS(1,2), acting on the line by x ↦ 2^k x + b. -/
structure BS : Type u where
  b : ℚ
  k : ℤ
  dy : Dy b

namespace BS

lemma ext' {g h : BS.{u}} (h1 : g.b = h.b) (h2 : g.k = h.k) : g = h := by
  cases g; cases h; cases h1; cases h2; rfl

instance : Mul BS.{u} := ⟨fun g h => ⟨g.b + 2 ^ g.k * h.b, g.k + h.k, g.dy.add (h.dy.zpow_mul _)⟩⟩
instance : One BS.{u} := ⟨⟨0, 0, Dy.zero⟩⟩
instance : Inv BS.{u} := ⟨fun g => ⟨2 ^ (-g.k) * (-g.b), -g.k, (g.dy.neg).zpow_mul _⟩⟩

@[simp] lemma mul_b (g h : BS.{u}) : (g * h).b = g.b + 2 ^ g.k * h.b := rfl
@[simp] lemma mul_k (g h : BS.{u}) : (g * h).k = g.k + h.k := rfl
@[simp] lemma one_b : (1 : BS.{u}).b = 0 := rfl
@[simp] lemma one_k : (1 : BS.{u}).k = 0 := rfl
@[simp] lemma inv_b (g : BS.{u}) : (g⁻¹).b = 2 ^ (-g.k) * (-g.b) := rfl
@[simp] lemma inv_k (g : BS.{u}) : (g⁻¹).k = -g.k := rfl

instance : Group BS.{u} := Group.ofLeftAxioms
  (by
    intro a b c
    apply ext'
    · simp only [mul_b, mul_k]
      rw [zpow_add₀ (by norm_num)]; ring
    · simp only [mul_k]; ring)
  (by intro a; apply ext' <;> simp)
  (by
    intro a
    apply ext'
    · simp only [mul_b, inv_b, inv_k, one_b]; ring
    · simp)

@[simp] lemma one_b' : (1 : BS.{u}).b = 0 := rfl
@[simp] lemma one_k' : (1 : BS.{u}).k = 0 := rfl
@[simp] lemma mul_b' (g h : BS.{u}) : (g * h).b = g.b + 2 ^ g.k * h.b := rfl
@[simp] lemma mul_k' (g h : BS.{u}) : (g * h).k = g.k + h.k := rfl
@[simp] lemma inv_b' (g : BS.{u}) : (g⁻¹).b = 2 ^ (-g.k) * (-g.b) := rfl
@[simp] lemma inv_k' (g : BS.{u}) : (g⁻¹).k = -g.k := rfl

lemma pow_k (g : BS.{u}) (n : ℕ) : (g ^ n).k = n * g.k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_k', ih]; push_cast; ring

lemma pow_b (g : BS.{u}) (h : g.k = 0) (n : ℕ) : (g ^ n).b = n * g.b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_b', ih, pow_k, h]; push_cast; simp; ring

/-- first coordinate of a power, in general -/
lemma pow_b' (g : BS.{u}) (n : ℕ) : (g ^ n).b * (2 ^ g.k - 1) = g.b * (2 ^ (n * g.k) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_b', add_mul, ih, pow_k]
    push_cast
    rw [add_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring

instance : IsMulTorsionFree BS.{u} where
  pow_left_injective := by
    intro n hn g h hgh
    have hgh : g ^ n = h ^ n := hgh
    have hk : g.k = h.k := by
      have := congrArg BS.k hgh
      rw [pow_k, pow_k] at this
      exact mul_left_cancel₀ (by exact_mod_cast hn) this
    have hb := congrArg BS.b hgh
    apply ext'
    · by_cases h0 : g.k = 0
      · rw [pow_b g h0, pow_b h (hk ▸ h0)] at hb
        exact mul_left_cancel₀ (by exact_mod_cast hn) hb
      · have h1 := pow_b' g n
        have h2 := pow_b' h n
        rw [hb, hk, h2] at h1
        have h3 : (2 : ℚ) ^ ((n : ℤ) * h.k) - 1 ≠ 0 := by
          rw [sub_ne_zero]
          intro h4
          have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).1 h4
          rcases mul_eq_zero.1 this with h5 | h5
          · exact hn (by exact_mod_cast h5)
          · exact h0 (hk.trans h5)
        exact (mul_right_cancel₀ h3 h1).symm
    · exact hk

/-- the translation by one -/
def a : BS.{u} := ⟨1, 0, by simpa using Dy.int 1⟩
/-- the doubling -/
def t : BS.{u} := ⟨0, 1, Dy.zero⟩
@[simp] lemma a_b : (a : BS.{u}).b = 1 := rfl
@[simp] lemma a_k : (a : BS.{u}).k = 0 := rfl
@[simp] lemma t_b : (t : BS.{u}).b = 0 := rfl
@[simp] lemma t_k : (t : BS.{u}).k = 1 := rfl

end BS

/-- 2-adic norm as a real number -/
noncomputable def nm (q : ℚ) : ℝ := (padicNorm 2 q : ℚ)

lemma nm_nonneg (q : ℚ) : 0 ≤ nm q := by
  unfold nm; exact_mod_cast padicNorm.nonneg (p := 2) q
@[simp] lemma nm_zero : nm 0 = 0 := by simp [nm]
lemma nm_neg (q : ℚ) : nm (-q) = nm q := by simp [nm]
lemma nm_sub_comm (p q : ℚ) : nm (p - q) = nm (q - p) := by rw [← nm_neg, neg_sub]
lemma nm_add (p q : ℚ) : nm (p + q) ≤ max (nm p) (nm q) := by
  unfold nm; exact_mod_cast padicNorm.nonarchimedean (p := 2) (q := p) (r := q)
lemma nm_mul (p q : ℚ) : nm (p * q) = nm p * nm q := by
  unfold nm; rw [padicNorm.mul]; push_cast; rfl
lemma nm_zpow (k : ℤ) : nm ((2 : ℚ) ^ k) = (2 : ℝ) ^ (-k) := by
  unfold nm
  have : padicNorm 2 ((2 : ℚ) ^ k) = 2 ^ (-k) := by
    rw [padicNorm.eq_zpow_of_nonzero (by positivity), padicValRat.zpow]
    have := padicValRat.self (p := 2) (by norm_num)
    push_cast at this ⊢
    rw [this, mul_one]
  rw [this]; push_cast; rfl
lemma nm_int_le (m : ℤ) : nm (m : ℚ) ≤ 1 := by
  unfold nm; exact_mod_cast padicNorm.of_int (p := 2) m

/-- The universal cover: a line times the horocyclic tree of the dyadic numbers.
The tree coordinate is the ball of radius r about q, stored as q' ↦ max r |q - q'|. -/
structure E : Type u where
  x : ℝ
  r : ℝ
  f : ℚ → ℝ
  hr : 0 < r
  hf : ∃ q : ℚ, Dy q ∧ ∀ q', f q' = max r (nm (q - q'))

namespace E

lemma ext' {e e' : E.{u}} (h1 : e.x = e'.x) (h2 : e.r = e'.r) (h3 : ∀ q, e.f q = e'.f q) :
    e = e' := by
  have h3 := funext h3
  cases e; cases e'; cases h1; cases h2; cases h3; rfl

def toProd (e : E.{u}) : ℝ × ℝ × (ℚ → ℝ) := (e.x, e.r, e.f)

lemma toProd_inj : Function.Injective toProd.{u} := by
  intro e e' h
  simp only [toProd, Prod.mk.injEq] at h
  exact ext' h.1 h.2.1 (congrFun h.2.2)

instance : TopologicalSpace E.{u} := TopologicalSpace.induced toProd inferInstance

lemma isEmbedding_toProd : Topology.IsEmbedding toProd.{u} := ⟨⟨rfl⟩, toProd_inj⟩

instance : T2Space E.{u} := isEmbedding_toProd.t2Space

lemma continuous_x : Continuous E.x.{u} := continuous_fst.comp isEmbedding_toProd.continuous
lemma continuous_r : Continuous E.r.{u} :=
  (continuous_fst.comp continuous_snd).comp isEmbedding_toProd.continuous
lemma continuous_f (q : ℚ) : Continuous (fun e : E.{u} => e.f q) :=
  (continuous_apply q).comp ((continuous_snd.comp continuous_snd).comp isEmbedding_toProd.continuous)

lemma continuous_iff {Y : Type*} [TopologicalSpace Y] {φ : Y → E.{u}} :
    Continuous φ ↔ Continuous (fun y => (φ y).x) ∧ Continuous (fun y => (φ y).r) ∧
      ∀ q, Continuous (fun y => (φ y).f q) := by
  constructor
  · intro h
    exact ⟨continuous_x.comp h, continuous_r.comp h, fun q => (continuous_f q).comp h⟩
  · rintro ⟨h1, h2, h3⟩
    rw [isEmbedding_toProd.continuous_iff]
    exact h1.prodMk (h2.prodMk (continuous_pi h3))

/-- the point with horizontal coordinate x and tree coordinate the ball of radius r about q -/
noncomputable def mk' (x r : ℝ) (hr : 0 < r) (q : ℚ) (hq : Dy q) : E.{u} :=
  ⟨x, r, fun q' => max r (nm (q - q')), hr, q, hq, fun _ => rfl⟩

noncomputable instance : SMul BS.{u} E.{u} where
  smul g e :=
    { x := 2 ^ g.k * e.x + g.b
      r := 2 ^ (-g.k) * e.r
      f := fun q' => 2 ^ (-g.k) * e.f (2 ^ (-g.k) * (q' - g.b))
      hr := mul_pos (by positivity) e.hr
      hf := by
        obtain ⟨q, hq, h⟩ := e.hf
        refine ⟨2 ^ g.k * q + g.b, (hq.zpow_mul _).add g.dy, fun q' => ?_⟩
        rw [h, mul_max_of_nonneg _ _ (by positivity), ← nm_zpow, ← nm_mul]
        congr 2
        rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num)]
        simp; ring }

@[simp] lemma smul_x (g : BS.{u}) (e : E.{u}) : (g • e).x = 2 ^ g.k * e.x + g.b := rfl
@[simp] lemma smul_r (g : BS.{u}) (e : E.{u}) : (g • e).r = 2 ^ (-g.k) * e.r := rfl
lemma smul_f (g : BS.{u}) (e : E.{u}) (q : ℚ) :
    (g • e).f q = 2 ^ (-g.k) * e.f (2 ^ (-g.k) * (q - g.b)) := rfl

noncomputable instance : MulAction BS.{u} E.{u} where
  one_smul e := by
    apply ext' <;> simp [smul_f]
  mul_smul g h e := by
    apply ext'
    · simp only [smul_x, BS.mul_k', BS.mul_b']
      rw [zpow_add₀ (by norm_num)]; push_cast; ring
    · simp only [smul_r, BS.mul_k']
      rw [neg_add, zpow_add₀ (by norm_num)]; ring
    · intro q
      simp only [smul_f, BS.mul_k', BS.mul_b']
      rw [neg_add, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), mul_assoc]
      congr 3
      have : (2 : ℚ) ^ (-g.k) * 2 ^ g.k = 1 := by
        rw [← zpow_add₀ (by norm_num)]; simp
      linear_combination (-(2 : ℚ) ^ (-h.k) * h.b) * this

lemma smul_mk' (g : BS.{u}) (x r : ℝ) (hr : 0 < r) (q : ℚ) (hq : Dy q) :
    g • mk'.{u} x r hr q hq = mk' (2 ^ g.k * x + g.b) (2 ^ (-g.k) * r)
      (mul_pos (by positivity) hr) (2 ^ g.k * q + g.b) ((hq.zpow_mul _).add g.dy) := by
  apply ext'
  · rfl
  · rfl
  · intro q'
    simp only [smul_f, mk']
    rw [mul_max_of_nonneg _ _ (by positivity), ← nm_zpow, ← nm_mul]
    congr 2
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num)]
    simp; ring

instance : ContinuousConstSMul BS.{u} E.{u} where
  continuous_const_smul g := by
    rw [continuous_iff]
    refine ⟨?_, ?_, fun q => ?_⟩
    · exact (continuous_const.mul continuous_x).add continuous_const
    · exact continuous_const.mul continuous_r
    · exact continuous_const.mul (continuous_f _)

/-- the action is free -/
lemma free (g : BS.{u}) (e : E.{u}) (h : g • e = e) : g = 1 := by
  have h1 := congrArg E.r h
  have h2 := congrArg E.x h
  simp only [smul_r, smul_x] at h1 h2
  have h3 : (2 : ℝ) ^ (-g.k) = 1 := mul_right_cancel₀ e.hr.ne' (by rw [h1, one_mul])
  have h4 : g.k = 0 := by
    have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).1 h3
    omega
  rw [h4] at h2
  apply BS.ext'
  · have : (g.b : ℝ) = 0 := by simpa using h2
    simpa using this
  · simpa using h4

end E




/-! ## helper 1, part A -/
section h1A

theorem h1_fin {G X : Type u} [Group G] [MetricSpace X] [ProperSpace X] (ρ : G →* (X ≃ᵢ X))
    (hP : ProperCocompact ρ) (x0 : X) (C : ℝ) : {g : G | dist x0 (ρ g x0) ≤ C}.Finite := by
  refine (hP.1 (Metric.closedBall x0 (max C 0)) (isCompact_closedBall _ _)).subset ?_
  intro g hg
  refine ⟨ρ g x0, ⟨x0, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact le_trans hg (le_max_left _ _)

theorem h1_cov {G X : Type u} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X))
    (hP : ProperCocompact ρ) (x0 : X) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x : X, ∃ g : G, dist x (ρ g x0) < R := by
  obtain ⟨K, hK, hc⟩ := hP.2
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball x0
  refine ⟨max R 1, le_max_right _ _, fun x => ?_⟩
  have hx : x ∈ ⋃ g : G, ρ g '' K := by rw [hc]; trivial
  obtain ⟨g, k, hk, rfl⟩ := Set.mem_iUnion.1 hx
  refine ⟨g, ?_⟩
  rw [(ρ g).dist_eq]
  exact lt_of_lt_of_le (hR hk) (le_max_left _ _)

lemma h1_local {G X : Type u} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X))
    (hP : ProperCocompact ρ) (x : X) : ∃ ε > 0, IsCompact (Metric.closedBall x ε) := by
  obtain ⟨K, hK, hc⟩ := hP.2
  by_contra hcon
  push Not at hcon
  have hinf : ∀ n : ℕ, {g : G | (ρ g '' K ∩ Metric.closedBall x (1 / ((n : ℝ) + 1))).Nonempty}.Infinite := by
    intro n hfin
    refine hcon (1 / ((n : ℝ) + 1)) (by positivity) ?_
    refine (hfin.isCompact_biUnion (fun g _ => hK.image (ρ g).continuous)).of_isClosed_subset
      Metric.isClosed_closedBall ?_
    intro z hz
    have hz' : z ∈ ⋃ g : G, ρ g '' K := by rw [hc]; trivial
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hz'
    exact Set.mem_biUnion (show g ∈ {g : G | _} from ⟨z, hg, hz⟩) hg
  obtain ⟨F, hF1, hF2⟩ := exists_seq_of_forall_finset_exists
    (fun p : ℕ × G => (ρ p.2 '' K ∩ Metric.closedBall x (1 / ((p.1 : ℝ) + 1))).Nonempty)
    (fun p q => p.1 < q.1 ∧ p.2 ≠ q.2) (by
      classical
      intro s _
      obtain ⟨g, hg, hgs⟩ := (hinf (s.sup Prod.fst + 1)).exists_notMem_finset (s.image Prod.snd)
      refine ⟨(s.sup Prod.fst + 1, g), hg, fun p hp => ⟨Nat.lt_succ_of_le (Finset.le_sup hp), ?_⟩⟩
      rintro rfl
      exact hgs (Finset.mem_image_of_mem _ hp))
  have hmono : StrictMono (fun n => (F n).1) := fun m n h => (hF2 m n h).1
  have hinj : Function.Injective (fun n => (F n).2) := by
    intro m n h
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd h (hF2 m n h1).2
    · exact h1
    · exact absurd h.symm (hF2 n m h1).2
  choose y hy using hF1
  have hlim : Filter.Tendsto y Filter.atTop (nhds x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).2) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hmono.tendsto_atTop
  have hL := hK.union hlim.isCompact_insert_range
  refine Set.infinite_range_of_injective hinj ((hP.1 _ hL).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk, hk2⟩ := (hy n).1
  exact ⟨y n, ⟨k, Or.inl hk, hk2⟩, Or.inr (Or.inr ⟨n, rfl⟩)⟩

lemma h1_uniform {G X : Type u} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X))
    (hP : ProperCocompact ρ) : ∃ δ > 0, ∀ x : X, IsCompact (Metric.closedBall x δ) := by
  obtain ⟨K, hK, hc⟩ := hP.2
  choose ε hε hcomp using h1_local ρ hP
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hK
    (fun i : X => (Metric.isOpen_ball : IsOpen (Metric.ball i (ε i))))
    (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (hε x)⟩)
  refine ⟨δ / 2, by positivity, fun x => ?_⟩
  have hx : x ∈ ⋃ g : G, ρ g '' K := by rw [hc]; trivial
  obtain ⟨g, k, hk, rfl⟩ := Set.mem_iUnion.1 hx
  rw [← (ρ g).image_closedBall]
  refine IsCompact.image ?_ (ρ g).continuous
  obtain ⟨i, hi⟩ := h k hk
  exact (hcomp i).of_isClosed_subset Metric.isClosed_closedBall
    ((Metric.closedBall_subset_ball (by linarith)).trans (hi.trans Metric.ball_subset_closedBall))

/-- geodesics as maps on the line -/
lemma h1_geo {X : Type u} [MetricSpace X] (hU : UniquelyGeodesic X) (x y : X) :
    ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
        dist (c s) (c t) = |s - t| := by
  obtain ⟨γ, ⟨h1, h2, h3⟩, -⟩ := hU x y
  refine ⟨fun s => γ (Set.projIcc 0 (dist x y) dist_nonneg s), ?_, ?_, ?_⟩
  · simp only [Set.projIcc_left]; exact h2
  · simp only [Set.projIcc_right]; exact h3
  · intro s hs t ht
    simp only [Set.projIcc_of_mem _ hs, Set.projIcc_of_mem _ ht]
    rw [h1.dist_eq]; rfl

theorem h1_proper {G X : Type u} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X))
    (hU : UniquelyGeodesic X) (hP : ProperCocompact ρ) : ProperSpace X := by
  obtain ⟨δ, hδ, hcomp⟩ := h1_uniform ρ hP
  have step : ∀ (x : X) (n : ℕ), IsCompact (Metric.closedBall x (n * (δ / 2))) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      set r : ℝ := n * (δ / 2) with hr
      have hr0 : 0 ≤ r := by positivity
      obtain ⟨t, -, ht⟩ := ih.elim_nhds_subcover (fun y => Metric.ball y (δ / 4))
        (fun y _ => Metric.ball_mem_nhds y (by positivity))
      refine (t.finite_toSet.isCompact_biUnion (fun y _ => hcomp y)).of_isClosed_subset
        Metric.isClosed_closedBall ?_
      intro z hz
      have key : ∃ w ∈ Metric.closedBall x r, dist w z ≤ δ / 2 := by
        rw [Metric.mem_closedBall, dist_comm] at hz
        push_cast at hz
        by_cases h : dist x z ≤ r
        · exact ⟨z, by rwa [Metric.mem_closedBall, dist_comm], by simp; positivity⟩
        · push Not at h
          obtain ⟨c, c0, c1, hc⟩ := h1_geo hU x z
          refine ⟨c r, ?_, ?_⟩
          · have := hc 0 ⟨le_rfl, dist_nonneg⟩ r ⟨hr0, h.le⟩
            rw [c0, zero_sub, abs_neg, abs_of_nonneg hr0] at this
            rw [Metric.mem_closedBall, dist_comm, this]
          · have := hc r ⟨hr0, h.le⟩ _ ⟨dist_nonneg, le_rfl⟩
            rw [c1, abs_sub_comm, abs_of_nonneg (by linarith)] at this
            rw [this]
            linarith
      obtain ⟨w, hw, hwz⟩ := key
      obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.1 (ht hw)
      refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
      rw [Metric.mem_ball] at hwy
      rw [Metric.mem_closedBall]
      have := dist_triangle z w y
      rw [dist_comm z w] at this
      linarith
  refine ⟨fun x r => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (δ / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (step x n).of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall hn.le)

/-- a point splitting the distance lies on the geodesic -/
lemma h1_through {X : Type u} [MetricSpace X] (hU : UniquelyGeodesic X) (x y p : X)
    (h : dist x p + dist p y = dist x y) :
    ∃ γ : Set.Icc (0 : ℝ) (dist x y) → X, Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y ∧
      ∀ u : Set.Icc (0 : ℝ) (dist x y), (u : ℝ) = dist x p → γ u = p := by
  obtain ⟨α, α0, α1, hα⟩ := h1_geo hU x p
  obtain ⟨β, β0, β1, hβ⟩ := h1_geo hU p y
  have hb0 : 0 ≤ dist p y := dist_nonneg
  have ha0 : 0 ≤ dist x p := dist_nonneg
  let c : ℝ → X := fun u => if u ≤ dist x p then α u else β (u - dist x p)
  have hc1 : ∀ u, u ≤ dist x p → c u = α u := fun u hu => if_pos hu
  have hc2 : ∀ u, dist x p < u → c u = β (u - dist x p) := fun u hu => if_neg (not_le.2 hu)
  have hmix : ∀ u v, 0 ≤ u → u ≤ dist x p → dist x p < v → v ≤ dist x y →
      dist (c u) (c v) = v - u := by
    intro u v h0 h1 h2 h3
    rw [hc1 u h1, hc2 v h2]
    have e1 := hα u ⟨h0, h1⟩ _ ⟨ha0, le_rfl⟩
    have e2 := hβ 0 ⟨le_rfl, hb0⟩ (v - dist x p) ⟨by linarith, by linarith⟩
    have e3 := hα 0 ⟨le_rfl, ha0⟩ u ⟨h0, h1⟩
    have e4 := hβ (v - dist x p) ⟨by linarith, by linarith⟩ _ ⟨hb0, le_rfl⟩
    rw [α1, abs_sub_comm, abs_of_nonneg (by linarith)] at e1
    rw [β0, abs_sub_comm, abs_of_nonneg (by linarith)] at e2
    rw [α0, abs_sub_comm, abs_of_nonneg (by linarith)] at e3
    rw [β1, abs_sub_comm, abs_of_nonneg (by linarith)] at e4
    have t1 := dist_triangle (α u) p (β (v - dist x p))
    have t2 := dist_triangle x (α u) y
    have t3 := dist_triangle (α u) (β (v - dist x p)) y
    linarith
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) (dist x y), ∀ v ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (c u) (c v) = |u - v| := by
    intro u hu v hv
    rcases le_or_gt u (dist x p) with h1 | h1 <;> rcases le_or_gt v (dist x p) with h2 | h2
    · rw [hc1 u h1, hc1 v h2]; exact hα _ ⟨hu.1, h1⟩ _ ⟨hv.1, h2⟩
    · rw [hmix u v hu.1 h1 h2 hv.2, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [dist_comm, hmix v u hv.1 h2 h1 hu.2, abs_of_nonneg (by linarith)]
    · rw [hc2 u h1, hc2 v h2,
        hβ _ ⟨by linarith, by linarith [hu.2]⟩ _ ⟨by linarith, by linarith [hv.2]⟩]
      congr 1; ring
  refine ⟨fun u => c u, Isometry.of_dist_eq fun u v => ?_, ?_, ?_, ?_⟩
  · rw [hc _ u.2 _ v.2]; rfl
  · change c 0 = x
    rw [hc1 0 ha0, α0]
  · change c (dist x y) = y
    rcases eq_or_lt_of_le hb0 with h1 | h1
    · have : dist x y = dist x p := by linarith
      rw [this, hc1 _ le_rfl, α1]
      exact dist_eq_zero.1 h1.symm
    · rw [hc2 _ (by linarith), show dist x y - dist x p = dist p y by linarith, β1]
  · intro u hu
    change c u = p
    rw [hu, hc1 _ le_rfl, α1]

/-- the point at proportion t between x and y is unique -/
lemma h1_uniq {X : Type u} [MetricSpace X] (hU : UniquelyGeodesic X) {x y p q : X}
    (hp : dist x p + dist p y = dist x y) (hq : dist x q + dist q y = dist x y)
    (h : dist x p = dist x q) : p = q := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h1_through hU x y p hp
  obtain ⟨γ', h1', h2', h3', h4'⟩ := h1_through hU x y q hq
  have he : γ = γ' := (hU x y).unique ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  have hm : dist x p ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  rw [← h4 ⟨_, hm⟩ rfl, he]
  exact h4' ⟨_, hm⟩ h

theorem h1_sigma {X : Type u} [MetricSpace X] [ProperSpace X] (hU : UniquelyGeodesic X) :
    ∃ σ : X → X → ℝ → X,
      (ContinuousOn (fun p : X × X × ℝ => σ p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 1)) ∧
      (∀ x y, σ x y 0 = x) ∧ (∀ x y, σ x y 1 = y) ∧
      (∀ x y, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
        dist (σ x y s) (σ x y t) = |s - t| * dist x y) ∧
      (∀ (φ : X ≃ᵢ X) x y, ∀ t ∈ Set.Icc (0:ℝ) 1, φ (σ x y t) = σ (φ x) (φ y) t) := by
  choose c c0 c1 hc using h1_geo hU
  have hd : ∀ x y, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      dist (c x y (s * dist x y)) (c x y (t * dist x y)) = |s - t| * dist x y := by
    intro x y s hs t ht
    have hm : ∀ s ∈ Set.Icc (0:ℝ) 1, s * dist x y ∈ Set.Icc (0:ℝ) (dist x y) := fun s hs =>
      ⟨mul_nonneg hs.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hs.2⟩
    rw [hc x y _ (hm s hs) _ (hm t ht), ← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := x))]
  have h0 : ∀ x y, c x y (0 * dist x y) = x := fun x y => by rw [zero_mul, c0]
  have h1 : ∀ x y, c x y (1 * dist x y) = y := fun x y => by rw [one_mul, c1]
  have hl : ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, dist x (c x y (t * dist x y)) = t * dist x y := by
    intro x y t ht
    have := hd x y 0 ⟨le_rfl, zero_le_one⟩ t ht
    rwa [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
  have hr : ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (c x y (t * dist x y)) y = (1 - t) * dist x y := by
    intro x y t ht
    have := hd x y t ht 1 ⟨zero_le_one, le_rfl⟩
    rwa [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at this
  have huniq : ∀ x y p, ∀ t ∈ Set.Icc (0:ℝ) 1, dist x p = t * dist x y →
      dist p y = (1 - t) * dist x y → p = c x y (t * dist x y) := by
    intro x y p t ht h2 h3
    apply h1_uniq hU (x := x) (y := y)
    · rw [h2, h3]; ring
    · rw [hl x y t ht, hr x y t ht]; ring
    · rw [h2, hl x y t ht]
  refine ⟨fun x y t => c x y (t * dist x y), ?_, h0, h1, hd, ?_⟩
  · rintro ⟨x, y, t⟩ ⟨-, -, ht⟩
    rw [ContinuousWithinAt, Filter.tendsto_iff_ultrafilter]
    intro g hg
    have hg1 : (g : Filter (X × X × ℝ)) ≤ nhds (x, y, t) := hg.trans inf_le_left
    have hgS : ∀ᶠ p in (g : Filter (X × X × ℝ)), p.2.2 ∈ Set.Icc (0:ℝ) 1 := by
      have : Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 1 ∈ (g : Filter (X × X × ℝ)) :=
        hg (self_mem_nhdsWithin)
      exact Filter.mem_of_superset this fun p hp => hp.2.2
    have tx : Filter.Tendsto (fun p : X × X × ℝ => p.1) g (nhds x) :=
      (continuous_fst.tendsto (x, y, t)).mono_left hg1
    have ty : Filter.Tendsto (fun p : X × X × ℝ => p.2.1) g (nhds y) :=
      ((continuous_fst.comp continuous_snd).tendsto (x, y, t)).mono_left hg1
    have tt : Filter.Tendsto (fun p : X × X × ℝ => p.2.2) g (nhds t) :=
      ((continuous_snd.comp continuous_snd).tendsto (x, y, t)).mono_left hg1
    have td := tx.dist ty
    set S : X × X × ℝ → X := fun p => c p.1 p.2.1 (p.2.2 * dist p.1 p.2.1) with hS
    have hball : ∀ᶠ p in (g : Filter (X × X × ℝ)), S p ∈ Metric.closedBall x (1 + (dist x y + 1)) := by
      filter_upwards [hgS, td.eventually (gt_mem_nhds (lt_add_one _)),
        tx.eventually (Metric.ball_mem_nhds x one_pos)] with p h2 h3 h4
      have e1 := hl p.1 p.2.1 p.2.2 h2
      have e2 := mul_le_of_le_one_left (dist_nonneg (x := p.1) (y := p.2.1)) h2.2
      have e3 := dist_triangle x p.1 (S p)
      rw [dist_comm] at h4
      rw [Metric.mem_closedBall, dist_comm]
      have e1' : dist p.1 (S p) = p.2.2 * dist p.1 p.2.1 := e1
      linarith
    obtain ⟨q, -, hq⟩ := (isCompact_closedBall x (1 + (dist x y + 1))).ultrafilter_le_nhds'
      (g.map S) hball
    have hq' : Filter.Tendsto S g (nhds q) := hq
    have e1 : dist x q = t * dist x y := by
      refine tendsto_nhds_unique (tx.dist hq') ((tt.mul td).congr' ?_)
      filter_upwards [hgS] with p hp
      exact (hl p.1 p.2.1 p.2.2 hp).symm
    have e2 : dist q y = (1 - t) * dist x y := by
      refine tendsto_nhds_unique (hq'.dist ty) (((tendsto_const_nhds.sub tt).mul td).congr' ?_)
      filter_upwards [hgS] with p hp
      exact (hr p.1 p.2.1 p.2.2 hp).symm
    have := huniq x y q t ht e1 e2
    rw [this] at hq'
    exact hq'
  · intro φ x y t ht
    refine huniq (φ x) (φ y) _ t ht ?_ ?_
    · rw [φ.dist_eq, φ.dist_eq, hl x y t ht]
    · rw [φ.dist_eq, φ.dist_eq, hr x y t ht]

end h1A

/-! ## helper 1, part B -/
section h1B
open unitInterval

lemma h1_r_le (e : E.{u}) (q : ℚ) : e.r ≤ e.f q := by
  obtain ⟨c, -, h⟩ := e.hf
  rw [h]; exact le_max_left _ _

/-- the retraction on the ray of balls about 0 -/
noncomputable def h1_ray (e : E.{u}) : E.{u} :=
  E.mk' 0 (max (e.f 0) 1) (lt_max_of_lt_right one_pos) 0 Dy.zero

/-- first homotopy: join with growing balls about 0 -/
noncomputable def h1_H1 (p : I × E.{u}) : E.{u} where
  x := (1 - (p.1 : ℝ)) * p.2.x
  r := max p.2.r ((p.1 : ℝ) * max (p.2.f 0) 1)
  f := fun q => max (p.2.f q) ((p.1 : ℝ) * max (p.2.f 0) 1)
  hr := lt_max_of_lt_left p.2.hr
  hf := by
    obtain ⟨c, hc, h⟩ := p.2.hf
    refine ⟨c, hc, fun q => ?_⟩
    rw [h q, max_right_comm]

/-- second homotopy: shrink the ball about 0 to radius one -/
noncomputable def h1_H2 (p : I × E.{u}) : E.{u} :=
  E.mk' 0 ((1 - (p.1 : ℝ)) * max (p.2.f 0) 1 + p.1) (by
    have h1 : (1 : ℝ) ≤ max (p.2.f 0) 1 := le_max_right _ _
    have h2 := p.1.2.1
    have h3 := p.1.2.2
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)]) 0 Dy.zero

lemma h1_m_cont : Continuous (fun p : I × E.{u} => max (p.2.f 0) 1) :=
  ((E.continuous_f 0).comp continuous_snd).max continuous_const

lemma h1_H1_cont : Continuous h1_H1.{u} := by
  have ht : Continuous (fun p : I × E.{u} => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  rw [E.continuous_iff]
  refine ⟨?_, ?_, fun q => ?_⟩
  · exact (continuous_const.sub ht).mul (E.continuous_x.comp continuous_snd)
  · exact (E.continuous_r.comp continuous_snd).max (ht.mul h1_m_cont)
  · exact ((E.continuous_f q).comp continuous_snd).max (ht.mul h1_m_cont)

lemma h1_H2_cont : Continuous h1_H2.{u} := by
  have ht : Continuous (fun p : I × E.{u} => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun p : I × E.{u} => (1 - (p.1 : ℝ)) * max (p.2.f 0) 1 + p.1) :=
    ((continuous_const.sub ht).mul h1_m_cont).add ht
  rw [E.continuous_iff]
  exact ⟨continuous_const, hc, fun q => hc.max continuous_const⟩

lemma h1_ray_cont : Continuous h1_ray.{u} := by
  have hc : Continuous (fun e : E.{u} => max (e.f 0) 1) := (E.continuous_f 0).max continuous_const
  rw [E.continuous_iff]
  exact ⟨continuous_const, hc, fun q => hc.max continuous_const⟩

lemma h1_H1_zero (e : E.{u}) : h1_H1 (0, e) = e := by
  apply E.ext'
  · simp [h1_H1]
  · simp [h1_H1, e.hr.le]
  · intro q
    simp [h1_H1, e.hr.le.trans (h1_r_le e q)]

lemma h1_H1_one (e : E.{u}) : h1_H1 (1, e) = h1_ray e := by
  apply E.ext'
  · simp [h1_H1, h1_ray, E.mk']
  · simp [h1_H1, h1_ray, E.mk', h1_r_le e 0]
  · intro q
    obtain ⟨c, -, h⟩ := e.hf
    have h0 : nm c ≤ max (e.f 0) 1 := by
      rw [h 0, sub_zero]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hr : e.r ≤ max (e.f 0) 1 := (h1_r_le e 0).trans (le_max_left _ _)
    simp only [h1_H1, h1_ray, E.mk', Set.Icc.coe_one, one_mul, zero_sub, nm_neg]
    rw [h q]
    have t1 : nm (c - q) ≤ max (nm c) (nm q) := by
      have := nm_add c (-q)
      rwa [nm_neg, ← sub_eq_add_neg] at this
    have t2 : nm q ≤ max (nm c) (nm (c - q)) := by
      have := nm_add c (-(c - q))
      rwa [nm_neg, ← sub_eq_add_neg, sub_sub_cancel] at this
    generalize max (e.f 0) 1 = m at h0 hr
    apply le_antisymm
    · refine max_le (max_le (hr.trans (le_max_left _ _)) (t1.trans ?_)) (le_max_left _ _)
      exact max_le_max_right _ h0
    · refine max_le (le_max_right _ _) (t2.trans (max_le (h0.trans (le_max_right _ _)) ?_))
      exact (le_max_right _ _).trans (le_max_left _ _)

theorem h1_contractible : ContractibleSpace E.{u} := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨E.mk' 0 1 one_pos 0 Dy.zero, ?_⟩
  refine ContinuousMap.Homotopic.trans (g := ⟨h1_ray, h1_ray_cont⟩) ⟨?_⟩ ⟨?_⟩
  · exact { toFun := h1_H1, continuous_toFun := h1_H1_cont, map_zero_left := h1_H1_zero,
            map_one_left := h1_H1_one }
  · refine { toFun := h1_H2, continuous_toFun := h1_H2_cont, map_zero_left := ?_,
             map_one_left := ?_ }
    · intro e
      apply E.ext' <;> simp [h1_H2, h1_ray, E.mk']
    · intro e
      apply E.ext' <;> simp [h1_H2, E.mk']

lemma h1_quot_gen {G Y : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] [T2Space Y] (hfree : ∀ (g : G) (e : Y), g • e = e → g = 1)
    (hprop : ∀ e1 e2 : Y, ∃ U1 ∈ nhds e1, ∃ U2 ∈ nhds e2,
      {g : G | (((g • ·) '' U1) ∩ U2).Nonempty}.Finite) :
    T2Space (Quotient (MulAction.orbitRel G Y)) ∧
      IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G Y)) G := by
  have sep : ∀ e1 e2 : Y, ∃ V1 ∈ nhds e1, ∃ V2 ∈ nhds e2,
      ∀ g : G, (((g • ·) '' V1) ∩ V2).Nonempty → g • e1 = e2 := by
    intro e1 e2
    obtain ⟨U1, hU1, U2, hU2, hfin⟩ := hprop e1 e2
    have h1 : ∀ g : G, ∃ P ∈ nhds e1, ∃ Q ∈ nhds e2, g • e1 ≠ e2 → ∀ e ∈ P, g • e ∉ Q := by
      intro g
      by_cases h : g • e1 = e2
      · exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun h' => absurd h h'⟩
      · obtain ⟨A, B, hA, hB, hA1, hB1, hAB⟩ := t2_separation h
        refine ⟨(g • ·) ⁻¹' A, (continuous_const_smul g).continuousAt.preimage_mem_nhds
          (hA.mem_nhds hA1), B, hB.mem_nhds hB1, fun _ e he heB => ?_⟩
        exact Set.disjoint_left.1 hAB he heB
    choose P hP Q hQ hPQ using h1
    refine ⟨U1 ∩ ⋂ g ∈ {g : G | (((g • ·) '' U1) ∩ U2).Nonempty}, P g,
      Filter.inter_mem hU1 ((Filter.biInter_mem hfin).2 fun g _ => hP g),
      U2 ∩ ⋂ g ∈ {g : G | (((g • ·) '' U1) ∩ U2).Nonempty}, Q g,
      Filter.inter_mem hU2 ((Filter.biInter_mem hfin).2 fun g _ => hQ g), ?_⟩
    rintro g ⟨_, ⟨e, he, rfl⟩, he2⟩
    have hg : g ∈ {g : G | (((g • ·) '' U1) ∩ U2).Nonempty} := ⟨g • e, ⟨e, he.1, rfl⟩, he2.1⟩
    by_contra hne
    exact hPQ g hne e (Set.mem_iInter₂.1 he.2 g hg) (Set.mem_iInter₂.1 he2.2 g hg)
  constructor
  · refine ⟨fun x y => Quotient.inductionOn₂ x y fun e1 e2 hne => ?_⟩
    obtain ⟨V1, hV1, V2, hV2, h⟩ := sep e1 e2
    have ho : IsOpenMap (Quotient.mk (MulAction.orbitRel G Y)) := isOpenMap_quotient_mk'_mul
    refine ⟨_, _, ho _ (isOpen_interior (s := V1)), ho _ (isOpen_interior (s := V2)),
      ⟨e1, mem_interior_iff_mem_nhds.2 hV1, rfl⟩, ⟨e2, mem_interior_iff_mem_nhds.2 hV2, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, h12⟩
    obtain ⟨g, hg⟩ : z2 ∈ MulAction.orbit G z1 := Quotient.exact h12
    apply hne
    have := h g ⟨z2, ⟨z1, interior_subset hz1, hg⟩, interior_subset hz2⟩
    exact (Quotient.sound (show e2 ∈ MulAction.orbit G e1 from ⟨g, this⟩)).symm
  · refine { toIsQuotientMap := isQuotientMap_quotient_mk', continuous_const_smul := fun g => continuous_const_smul g,
             apply_eq_iff_mem_orbit := Quotient.eq'', disjoint := fun e => ?_ }
    obtain ⟨V1, hV1, V2, hV2, h⟩ := sep e e
    refine ⟨V1 ∩ V2, Filter.inter_mem hV1 hV2, fun g hg => hfree g e (h g (hg.mono ?_))⟩
    exact Set.inter_subset_inter (Set.image_mono Set.inter_subset_left) Set.inter_subset_right

lemma h1_dy_int (j : ℕ) : ∀ (c : ℚ) (m : ℤ), c * 2 ^ j = m → nm c ≤ 1 → ∃ m' : ℤ, c = m' := by
  induction j with
  | zero => intro c m h _; exact ⟨m, by simpa using h⟩
  | succ j ih =>
    intro c m h hc
    have h2 : nm (m : ℚ) < 1 := by
      rw [← h, nm_mul, ← zpow_natCast, nm_zpow]
      have : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) < 1 := by
        apply zpow_lt_one_of_neg₀ (by norm_num); push_cast; omega
      have h0 : (0 : ℝ) < 2 ^ (-((j + 1 : ℕ) : ℤ)) := by positivity
      nlinarith
    have h3 : padicNorm 2 (m : ℚ) < 1 := by unfold nm at h2; exact_mod_cast h2
    obtain ⟨m', rfl⟩ := (padicNorm.int_lt_one_iff (p := 2) m).1 h3
    refine ih c m' ?_ hc
    push_cast at h
    rw [pow_succ, ← mul_assoc] at h
    linarith

lemma h1_dy_finite (A B : ℝ) : {b : ℚ | Dy b ∧ |(b : ℝ)| ≤ A ∧ nm b ≤ B}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1 : ℝ) < 2)
  refine ((Set.finite_Icc (-⌈A * 2 ^ n⌉) ⌈A * 2 ^ n⌉).image (fun m : ℤ => (m : ℚ) / 2 ^ n)).subset ?_
  rintro b ⟨⟨j, m, hb⟩, h1, h2⟩
  obtain ⟨m', hm'⟩ := h1_dy_int j (b * 2 ^ n) (m * 2 ^ n) (by push_cast; rw [← hb]; ring) (by
    rw [nm_mul, ← zpow_natCast, nm_zpow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    rw [div_le_one (by positivity)]
    exact h2.trans hn.le)
  refine ⟨m', ?_, ?_⟩
  · have h3 : ((m' : ℤ) : ℝ) = b * 2 ^ n := by exact_mod_cast hm'.symm
    have h4 : |(m' : ℝ)| ≤ A * 2 ^ n := by
      rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 := (abs_le.1 (h4.trans (Int.le_ceil _)))
    exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  · change (m' : ℚ) / 2 ^ n = b
    rw [← hm']; field_simp

lemma h1_prop (e1 e2 : E.{u}) : ∃ U1 ∈ nhds e1, ∃ U2 ∈ nhds e2,
    {g : BS.{u} | (((g • ·) '' U1) ∩ U2).Nonempty}.Finite := by
  have nb : ∀ e : E.{u}, ∃ c : ℚ, {e' : E.{u} | |e'.x - e.x| < 1 ∧ e.r / 2 < e'.r ∧ e'.r < 2 * e.r ∧
      e'.f c < 2 * e.r} ∈ nhds e := by
    intro e
    obtain ⟨c, -, hc⟩ := e.hf
    have hr := e.hr
    refine ⟨c, IsOpen.mem_nhds ?_ ⟨by simp, by linarith, by linarith, ?_⟩⟩
    · exact (isOpen_lt ((E.continuous_x.sub continuous_const).abs) continuous_const).inter
        ((isOpen_lt continuous_const E.continuous_r).inter
        ((isOpen_lt E.continuous_r continuous_const).inter
          (isOpen_lt (E.continuous_f c) continuous_const)))
    · rw [hc]; simp [hr.le, hr]
  obtain ⟨q1, h1⟩ := nb e1
  obtain ⟨q2, h2⟩ := nb e2
  refine ⟨_, h1, _, h2, ?_⟩
  have r1 := e1.hr
  have r2 := e2.hr
  set M : ℝ := max (4 * e2.r / e1.r) (4 * e1.r / e2.r) with hM
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M (one_lt_two : (1 : ℝ) < 2)
  have hM0 : 0 < M := lt_max_of_lt_left (by positivity)
  set A : ℝ := |e2.x| + 1 + M * (|e1.x| + 1) with hA
  set A2 : ℝ := max (max (2 * e1.r) (2 * e2.r * M)) (nm q1) with hA2
  set A3 : ℝ := max (M * A2) (nm q2) with hA3
  have hfin := (h1_dy_finite A A3).prod (Set.finite_Icc (-(N : ℤ)) N)
  refine Set.Finite.subset (hfin.preimage (f := fun g : BS.{u} => (g.b, g.k)) ?_) ?_
  · intro g _ h _ hgh
    exact BS.ext' (congrArg Prod.fst hgh) (congrArg Prod.snd hgh)
  rintro g ⟨_, ⟨e, ⟨hx, hr1, hr2, hf⟩, rfl⟩, ⟨hx', hr1', hr2', hf'⟩⟩
  simp only [E.smul_x, E.smul_r, E.smul_f] at hx' hr1' hr2' hf'
  have p0 : (0 : ℝ) < 2 ^ g.k := by positivity
  have p1 : (0 : ℝ) < 2 ^ (-g.k) := by positivity
  have pp : (2 : ℝ) ^ g.k * 2 ^ (-g.k) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  have k1 : (2 : ℝ) ^ (-g.k) ≤ M := by
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ r1]
    nlinarith
  have k2 : (2 : ℝ) ^ g.k ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ r2]
    have : e2.r / 2 * 2 ^ g.k < e.r := by
      calc e2.r / 2 * 2 ^ g.k < 2 ^ (-g.k) * e.r * 2 ^ g.k := mul_lt_mul_of_pos_right hr1' p0
        _ = (2 ^ g.k * 2 ^ (-g.k)) * e.r := by ring
        _ = e.r := by rw [pp, one_mul]
    nlinarith
  refine ⟨⟨g.dy, ?_, ?_⟩, ?_, ?_⟩
  · have t1 : (g.b : ℝ) = (2 ^ g.k * e.x + g.b - e2.x) + e2.x - 2 ^ g.k * ((e.x - e1.x) + e1.x) := by ring
    change |(g.b : ℝ)| ≤ A
    rw [t1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos p0]
    have t2 := abs_add_le (2 ^ g.k * e.x + g.b - e2.x) e2.x
    have t3 := abs_add_le (e.x - e1.x) e1.x
    have t4 : 2 ^ g.k * |e.x - e1.x + e1.x| ≤ M * (|e1.x| + 1) :=
      mul_le_mul k2 (by linarith) (abs_nonneg _) hM0.le
    linarith
  · change nm g.b ≤ A3
    obtain ⟨c, -, hc⟩ := e.hf
    rw [hc] at hf hf'
    set y : ℚ := 2 ^ (-g.k) * (q2 - g.b) with hy
    have s1 : nm (c - q1) ≤ 2 * e1.r := (le_max_right _ _).trans hf.le
    have s2 : nm (c - y) ≤ 2 * e2.r * M := by
      have s3 : max e.r (nm (c - y)) < 2 * e2.r * 2 ^ g.k := by
        calc max e.r (nm (c - y)) = 2 ^ (-g.k) * max e.r (nm (c - y)) * 2 ^ g.k := by
              rw [mul_right_comm, mul_comm ((2:ℝ) ^ (-g.k)), pp, one_mul]
          _ < _ := mul_lt_mul_of_pos_right hf' p0
      exact (le_max_right _ _).trans (s3.le.trans (mul_le_mul_of_nonneg_left k2 (by positivity)))
    have s4 : nm y ≤ A2 := by
      have e1' := nm_add (y - c) ((c - q1) + q1)
      have e2' := nm_add (c - q1) q1
      rw [show y - c + (c - q1 + q1) = y by ring, nm_sub_comm y c] at e1'
      refine e1'.trans (max_le (s2.trans ((le_max_right _ _).trans (le_max_left _ _))) (e2'.trans
        (max_le (s1.trans ((le_max_left _ _).trans (le_max_left _ _))) (le_max_right _ _))))
    have s5 : nm (q2 - g.b) ≤ M * A2 := by
      have : q2 - g.b = 2 ^ g.k * y := by
        rw [hy, ← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      rw [this, nm_mul, nm_zpow]
      exact mul_le_mul k1 s4 (nm_nonneg _) hM0.le
    have s6 := nm_add (g.b - q2) q2
    rw [sub_add_cancel, nm_sub_comm] at s6
    exact s6.trans (max_le_max_right _ s5)
  · have : (2 : ℝ) ^ (-g.k) < 2 ^ (N : ℤ) := by rw [zpow_natCast]; exact k1.trans_lt hN
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    change -(N : ℤ) ≤ g.k
    omega
  · have : (2 : ℝ) ^ g.k < 2 ^ (N : ℤ) := by rw [zpow_natCast]; exact k2.trans_lt hN
    exact ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this).le

theorem h1_quot : T2Space (Quotient (MulAction.orbitRel BS.{u} E.{u})) ∧
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel BS.{u} E.{u})) BS.{u} :=
  h1_quot_gen E.free h1_prop

theorem h1_pathConnected : PathConnectedSpace (Quotient (MulAction.orbitRel BS.{u} E.{u})) := by
  have := h1_contractible.{u}
  infer_instance

theorem h1_pi1 : ∃ b : Quotient (MulAction.orbitRel BS.{u} E.{u}),
    Nonempty (FundamentalGroup (Quotient (MulAction.orbitRel BS.{u} E.{u})) b ≃* BS.{u}) := by
  have := h1_contractible.{u}
  let e : E.{u} := E.mk' 0 1 one_pos 0 Dy.zero
  exact ⟨Quotient.mk _ e, ⟨(h1_quot.2.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' BS.{u}).symm⟩⟩

end h1B



/-! ## helper 2 : the core contradiction -/

/-- a bounded step -/
def h2_St (N : ℕ) (φ : BS.{u}) : Prop :=
  |φ.k| ≤ (N : ℤ) ∧ |φ.b| ≤ (N : ℚ) ∧ ∃ m : ℤ, φ.b * 2 ^ N = m

/-- even integers -/
def h2_Ev (q : ℚ) : Prop := ∃ m : ℤ, q = 2 * m

lemma h2_Ev_add {p q : ℚ} (hp : h2_Ev p) (hq : h2_Ev q) : h2_Ev (p + q) := by
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ := hq
  exact ⟨m + n, by push_cast; ring⟩

lemma h2_Ev_neg {p : ℚ} (hp : h2_Ev p) : h2_Ev (-p) := by
  obtain ⟨m, rfl⟩ := hp
  exact ⟨-m, by push_cast; ring⟩

lemma h2_not_Ev_one : ¬ h2_Ev 1 := by
  rintro ⟨m, h⟩
  have : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

lemma h2_St_mono {N M : ℕ} (h : N ≤ M) {φ : BS.{u}} (hφ : h2_St N φ) : h2_St M φ := by
  obtain ⟨h1, h2, m, h3⟩ := hφ
  refine ⟨h1.trans (by exact_mod_cast h), h2.trans (by exact_mod_cast h), m * 2 ^ (M - N), ?_⟩
  push_cast
  rw [← h3, mul_assoc, ← pow_add]
  congr 2
  omega

lemma h2_St_ex (φ : BS.{u}) : ∃ N : ℕ, h2_St N φ := by
  obtain ⟨n, m, h⟩ := φ.dy
  obtain ⟨l, hl⟩ := exists_nat_ge |φ.b|
  have h0 : h2_St (max (max φ.k.natAbs l) n) φ := by
    refine ⟨?_, hl.trans ?_, m * 2 ^ (max (max φ.k.natAbs l) n - n), ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    · exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    · push_cast
      rw [← h, mul_assoc, ← pow_add]
      congr 2
      omega
  exact ⟨_, h0⟩

lemma h2_St_fin {S : Set BS.{u}} (hS : S.Finite) : ∃ N : ℕ, 1 ≤ N ∧ ∀ φ ∈ S, h2_St N φ := by
  choose f hf using h2_St_ex.{u}
  obtain ⟨M, hM⟩ := (hS.image f).bddAbove
  refine ⟨M + 1, by omega, fun φ hφ => h2_St_mono ?_ (hf φ)⟩
  exact (hM (Set.mem_image_of_mem f hφ)).trans (by omega)

lemma h2_step_k (g h : BS.{u}) : (g⁻¹ * h).k = h.k - g.k := by simp; ring

lemma h2_step_b (g h : BS.{u}) : h.b - g.b = 2 ^ g.k * (g⁻¹ * h).b := by
  have h1 : (2 : ℚ) ^ g.k * 2 ^ (-g.k) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  simp only [BS.mul_b', BS.inv_b', BS.inv_k']
  linear_combination (-(h.b - g.b)) * h1

/-- 2(a) for sequences -/
lemma h2_seq_k {N : ℕ} {G : ℕ → BS.{u}} {n : ℕ} (hG : ∀ i < n, h2_St N ((G i)⁻¹ * G (i + 1))) :
    ∀ i ≤ n, |(G i).k - (G 0).k| ≤ (N : ℤ) * i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := (hG i (by omega)).1
    rw [h2_step_k] at h2
    have h3 := abs_add_le ((G (i + 1)).k - (G i).k) ((G i).k - (G 0).k)
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith

/-- 2(b) for sequences -/
lemma h2_seq_b {N D : ℕ} {G : ℕ → BS.{u}} {n : ℕ} (hG : ∀ i < n, h2_St N ((G i)⁻¹ * G (i + 1)))
    (hD : ∀ i ≤ n, (G i).k < D) :
    ∀ i ≤ n, |(G i).b - (G 0).b| ≤ i * (2 ^ D * N) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := (hG i (by omega)).2.1
    have h4 : |(G (i + 1)).b - (G i).b| ≤ 2 ^ D * N := by
      rw [h2_step_b, abs_mul]
      refine mul_le_mul ?_ h2 (abs_nonneg _) (by positivity)
      rw [abs_of_pos (by positivity), ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (hD i (by omega)).le
    have h3 := abs_add_le ((G (i + 1)).b - (G i).b) ((G i).b - (G 0).b)
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith

/-- 2(c) for sequences -/
lemma h2_seq_ev {N : ℕ} {G : ℕ → BS.{u}} {n : ℕ} (hG : ∀ i < n, h2_St N ((G i)⁻¹ * G (i + 1)))
    (h0 : (N : ℤ) + 1 ≤ (G 0).k) (hne : ¬ h2_Ev ((G n).b - (G 0).b)) :
    ∃ i ≤ n, 0 ≤ (G i).k ∧ (G i).k ≤ N := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i ≤ n, (N : ℤ) + 1 ≤ (G i).k ∧ h2_Ev ((G i).b - (G 0).b) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨h0, 0, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, -, m, h4⟩ := hG i (by omega)
      rw [h2_step_k] at h3
      have h5 := (abs_le.1 h3).1
      have h6 := hcon (i + 1) hi (by omega)
      refine ⟨by omega, ?_⟩
      have h7 : h2_Ev ((G (i + 1)).b - (G i).b) := by
        rw [h2_step_b]
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (G i).k - N - 1 by omega)
        refine ⟨2 ^ j * m, ?_⟩
        have h8 : (G i).k = ((1 + j + N : ℕ) : ℤ) := by push_cast; omega
        rw [h8, zpow_natCast, pow_add, pow_add]
        push_cast
        rw [← h4]; ring
      have := h2_Ev_add h7 h2
      rwa [sub_add_sub_cancel] at this
  exact hne (key n le_rfl).2

section
variable {X : Type u} [MetricSpace X] (ρ : BS.{u} →* (X ≃ᵢ X)) (x0 : X)

lemma h2_act (g h : BS.{u}) (x : X) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

lemma h2_dist (g h : BS.{u}) : dist (ρ g x0) (ρ h x0) = dist x0 (ρ (g⁻¹ * h) x0) := by
  conv_lhs => rw [show h = g * (g⁻¹ * h) by group, h2_act]
  exact (ρ g).dist_eq _ _

lemma h2_mul (g h : BS.{u}) :
    dist x0 (ρ (g * h) x0) ≤ dist x0 (ρ g x0) + dist x0 (ρ h x0) := by
  refine (dist_triangle _ (ρ g x0) _).trans ?_
  rw [h2_act, (ρ g).dist_eq]

lemma h2_inv (g : BS.{u}) : dist x0 (ρ g⁻¹ x0) = dist x0 (ρ g x0) := by
  have := h2_dist ρ x0 g 1
  rw [mul_one] at this
  rw [← this, dist_comm]; simp

lemma h2_tz (n : ℤ) : (BS.t.{u} ^ n).k = n ∧ (BS.t.{u} ^ n).b = 0 := by
  have hN : ∀ n : ℕ, (BS.t.{u} ^ n).k = n ∧ (BS.t.{u} ^ n).b = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; simp [ih.1, ih.2]
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hN j
  · rw [zpow_neg, zpow_natCast]; simp [hN j]

lemma h2_tpow (n : ℕ) : dist x0 (ρ (BS.t ^ n) x0) ≤ n * dist x0 (ρ BS.t x0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (h2_mul ρ x0 _ _).trans ?_
    push_cast
    linarith

lemma h2_tzpow (n : ℤ) : dist x0 (ρ (BS.t ^ n) x0) ≤ |(n : ℝ)| * dist x0 (ρ BS.t x0) := by
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; simpa using h2_tpow ρ x0 j
  · rw [zpow_neg, zpow_natCast, h2_inv]; simpa using h2_tpow ρ x0 j

/-- step 4: the nearly minimal long translation -/
lemma h2_long (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃ g : BS.{u}, g.k = 0 ∧ (dist x0 (ρ g x0) + Q) * P < |(g.b : ℝ)| ∧
      ∀ h : BS.{u}, h.k = 0 → |(g.b : ℝ)| / 2 ≤ |(h.b : ℝ)| →
        dist x0 (ρ g x0) - 2 * dist x0 (ρ BS.t x0) - 1 ≤ dist x0 (ρ h x0) := by
  set T := dist x0 (ρ BS.t x0) with hT
  set A := dist x0 (ρ BS.a x0) with hA
  have hT0 : 0 ≤ T := dist_nonneg
  have hA0 : 0 ≤ A := dist_nonneg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 * n * T + A + 1 + Q) * P < 2 ^ n := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((4 * T + A + 1 + Q) * P)
    have h1 : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    refine ⟨2 * m, ?_⟩
    have h2 : (2 * ((2 * m : ℕ) : ℝ) * T + A + 1 + Q) * P ≤ ((4 * T + A + 1 + Q) * P) * (m + 1) := by
      push_cast
      have h3 : (0 : ℝ) ≤ m * ((A + 1 + Q) * P) := by positivity
      have h4 : (0 : ℝ) ≤ T * P := by positivity
      nlinarith
    have h5 : ((4 * T + A + 1 + Q) * P) * (m + 1) ≤ m * (m + 1) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have h6 : (m : ℝ) * (m + 1) < (m + 1) * (m + 1) := by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h7 : ((m : ℝ) + 1) * (m + 1) ≤ 2 ^ (2 * m) := by
      rw [two_mul, pow_add]
      exact mul_le_mul h1 h1 (by positivity) (by positivity)
    linarith
  set S : Set ℝ := {l | ∃ g : BS.{u}, g.k = 0 ∧ (2 : ℝ) ^ n ≤ |(g.b : ℝ)| ∧ l = dist x0 (ρ g x0)}
    with hS
  have hbd : BddBelow S := ⟨0, by rintro l ⟨g, -, -, rfl⟩; exact dist_nonneg⟩
  set g1 : BS.{u} := BS.t ^ n * BS.a * (BS.t ^ n)⁻¹ with hg1
  have htn := h2_tz.{u} n
  rw [zpow_natCast] at htn
  have hg1S : dist x0 (ρ g1 x0) ∈ S := by
    refine ⟨g1, by simp [hg1], ?_, rfl⟩
    have : g1.b = 2 ^ n := by simp [hg1, htn.1, htn.2]
    rw [this]; push_cast; rw [abs_of_pos (by positivity)]
  have hg1l : dist x0 (ρ g1 x0) ≤ 2 * n * T + A := by
    have h1 := h2_mul ρ x0 (BS.t ^ n * BS.a) (BS.t ^ n)⁻¹
    have h2 := h2_mul ρ x0 (BS.t ^ n) BS.a
    have h3 := h2_tpow ρ x0 n
    rw [h2_inv] at h1
    linarith
  obtain ⟨l, ⟨g, hgk, hgb, rfl⟩, hgl⟩ := exists_lt_of_csInf_lt ⟨_, hg1S⟩ (lt_add_one (sInf S))
  have hmin : ∀ h : BS.{u}, h.k = 0 → (2 : ℝ) ^ n ≤ |(h.b : ℝ)| →
      dist x0 (ρ g x0) ≤ dist x0 (ρ h x0) + 1 := by
    intro h h1 h2
    have := csInf_le hbd (show dist x0 (ρ h x0) ∈ S from ⟨h, h1, h2, rfl⟩)
    linarith
  refine ⟨g, hgk, ?_, ?_⟩
  · have h1 := csInf_le hbd hg1S
    have h2 : (dist x0 (ρ g x0) + Q) * P ≤ (2 * n * T + A + 1 + Q) * P :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    linarith
  · intro h h1 h2
    have h3 := hmin (BS.t * h * BS.t⁻¹) (by simp [h1]) (by
      have : (BS.t * h * BS.t⁻¹).b = 2 * h.b := by simp
      rw [this]; push_cast; rw [abs_mul, abs_two]; linarith)
    have h4 := h2_mul ρ x0 (BS.t * h) BS.t⁻¹
    have h5 := h2_mul ρ x0 BS.t h
    rw [h2_inv] at h4
    linarith

/-- the chain lemma -/
lemma h2_chain {R : ℝ} {N : ℕ}
    (hN : ∀ φ : BS.{u}, dist x0 (ρ φ x0) ≤ 2 * R + 1 → h2_St N φ)
    (hcov : ∀ x, ∃ g : BS.{u}, dist x (ρ g x0) < R)
    (c : ℝ → X) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (c s) (c t) = |s - t| * L)
    {τ1 τ2 : ℝ} (h1 : 0 ≤ τ1) (h12 : τ1 ≤ τ2) (h2 : τ2 ≤ 1) {g h : BS.{u}}
    (hg : dist (c τ1) (ρ g x0) < R) (hh : dist (c τ2) (ρ h x0) < R) :
    ∃ (n : ℕ) (G : ℕ → BS.{u}) (T : ℕ → ℝ), G 0 = g ∧ G n = h ∧
      (∀ i ≤ n, T i ∈ Set.Icc τ1 τ2 ∧ dist (c (T i)) (ρ (G i) x0) < R) ∧
      (∀ i < n, h2_St N ((G i)⁻¹ * G (i + 1))) ∧ (n : ℝ) ≤ (τ2 - τ1) * L + 2 := by
  have hm0 : 0 ≤ (τ2 - τ1) * L := mul_nonneg (by linarith) hL
  set n := ⌈(τ2 - τ1) * L⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have hnn : n ≠ 0 := by omega
  have hnL : (τ2 - τ1) * L ≤ n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil ((τ2 - τ1) * L)]
  choose f hf using hcov
  set T : ℕ → ℝ := fun i => τ1 + (i / n) * (τ2 - τ1) with hT
  have hTm : ∀ i ≤ n, T i ∈ Set.Icc τ1 τ2 := by
    intro i hi
    have h3 : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hi
    have h4 : (0 : ℝ) ≤ i / n := by positivity
    constructor <;> simp only [hT] <;> nlinarith
  have hT0 : T 0 = τ1 := by simp [hT]
  have hTn : T n = τ2 := by simp only [hT]; rw [div_self hn0.ne']; ring
  set G : ℕ → BS.{u} := fun i => if i = 0 then g else if i = n then h else f (c (T i)) with hG
  have hGn : ∀ i ≤ n, dist (c (T i)) (ρ (G i) x0) < R := by
    intro i _
    by_cases h3 : i = 0
    · subst h3; rw [hT0]; simpa [hG] using hg
    · by_cases h4 : i = n
      · rw [h4, hTn]; simpa [hG, hnn] using hh
      · simpa [hG, h3, h4] using hf (c (T i))
  refine ⟨n, G, T, by simp [hG], by simp [hG, hnn], fun i hi => ⟨hTm i hi, hGn i hi⟩, ?_, ?_⟩
  · intro i hi
    apply hN
    rw [← h2_dist]
    have h3 := hGn i hi.le
    have h4 := hGn (i + 1) hi
    have h5 := hTm i hi.le
    have h6 := hTm (i + 1) hi
    have h7 : dist (c (T i)) (c (T (i + 1))) ≤ 1 := by
      rw [hc _ ⟨h1.trans h5.1, h5.2.trans h2⟩ _ ⟨h1.trans h6.1, h6.2.trans h2⟩]
      have h8 : T i - T (i + 1) = -((τ2 - τ1) / n) := by
        simp only [hT]; push_cast; field_simp; ring
      rw [h8, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hn0.le), div_mul_eq_mul_div,
        div_le_one hn0]
      exact hnL
    have h9 := dist_triangle4 (ρ (G i) x0) (c (T i)) (c (T (i + 1))) (ρ (G (i + 1)) x0)
    rw [dist_comm (ρ (G i) x0) (c (T i))] at h9
    linarith
  · rw [hn]; push_cast
    linarith [(Nat.ceil_lt_add_one hm0).le]

/-- 2(a) for group elements -/
lemma h2_k_le {R : ℝ} (hR : 1 ≤ R) {N : ℕ}
    (hN : ∀ φ : BS.{u}, dist x0 (ρ φ x0) ≤ 2 * R + 1 → h2_St N φ)
    (hcov : ∀ x, ∃ g : BS.{u}, dist x (ρ g x0) < R)
    (σ : X → X → ℝ → X) (h0 : ∀ x y, σ x y 0 = x) (h1 : ∀ x y, σ x y 1 = y)
    (hd : ∀ x y, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      dist (σ x y s) (σ x y t) = |s - t| * dist x y) (g h : BS.{u}) :
    |(g.k : ℝ) - h.k| ≤ N * (dist (ρ g x0) (ρ h x0) + 2) := by
  obtain ⟨n, G, T, hG0, hGn, -, hS, hn⟩ := h2_chain ρ x0 hN hcov
    (σ (ρ g x0) (ρ h x0)) _ dist_nonneg (hd _ _) le_rfl zero_le_one le_rfl (g := g) (h := h)
    (by rw [h0, dist_self]; linarith) (by rw [h1, dist_self]; linarith)
  have h2 := h2_seq_k hS n le_rfl
  rw [hG0, hGn] at h2
  have h3 : |(h.k : ℝ) - g.k| ≤ N * n := by exact_mod_cast h2
  rw [abs_sub_comm]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith

lemma h2_comm (g : BS.{u}) (hg : g.k = 0) : g * BS.a = BS.a * g := by
  apply BS.ext'
  · simp [hg]; ring
  · simp

theorem h2_core' (σ : X → X → ℝ → X)
    (hσc : ContinuousOn (fun p : X × X × ℝ => σ p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 1))
    (h0 : ∀ x y, σ x y 0 = x) (h1 : ∀ x y, σ x y 1 = y)
    (hd : ∀ x y, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      dist (σ x y s) (σ x y t) = |s - t| * dist x y)
    (heq : ∀ (φ : X ≃ᵢ X) x y, ∀ t ∈ Set.Icc (0:ℝ) 1, φ (σ x y t) = σ (φ x) (φ y) t)
    (hfin : ∀ C : ℝ, {g : BS.{u} | dist x0 (ρ g x0) ≤ C}.Finite)
    (R : ℝ) (hR : 1 ≤ R) (hcov : ∀ x, ∃ g : BS.{u}, dist x (ρ g x0) < R) : False := by
  obtain ⟨N, hN1, hN⟩ := h2_St_fin (hfin (2 * R + 1))
  have hN : ∀ φ : BS.{u}, dist x0 (ρ φ x0) ≤ 2 * R + 1 → h2_St N φ := hN
  have hka := h2_k_le ρ x0 hR hN hcov σ h0 h1 hd
  set T := dist x0 (ρ BS.t x0) with hT
  set A := dist x0 (ρ BS.a x0) with hA
  have hT0 : 0 ≤ T := dist_nonneg
  have hA0 : 0 ≤ A := dist_nonneg
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set Q : ℝ := 3 * A + R + 2 * T + 1 + N * T with hQ
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (N + N * (Q + 2 * R + 2) : ℝ)
  have hDN : N + 1 ≤ D := by
    have : (N : ℝ) < D := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hD
    exact_mod_cast this
  obtain ⟨g, hgk, hgl, hgm⟩ := h2_long ρ x0 (2 ^ D * N) (2 * A + 2) (by positivity) (by positivity)
  set ℓ := dist x0 (ρ g x0) with hℓ
  rw [← hT] at hgm
  -- the path of base points
  set P : ℝ → X := fun s => σ x0 (ρ BS.a x0) s with hP
  have hPA : ∀ s ∈ Set.Icc (0:ℝ) 1, dist x0 (P s) ≤ A := by
    intro s hs
    have := hd x0 (ρ BS.a x0) 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [h0] at this
    rw [hP]; simp only
    rw [this, zero_sub, abs_neg, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left hA0 hs.2
  have hLs : ∀ s ∈ Set.Icc (0:ℝ) 1, dist (P s) (ρ g (P s)) ≤ ℓ + 2 * A := by
    intro s hs
    have h2 := dist_triangle4 (P s) x0 (ρ g x0) (ρ g (P s))
    rw [(ρ g).dist_eq, dist_comm (P s) x0] at h2
    linarith [hPA s hs]
  set Γ : ℝ → ℝ → X := fun s τ => σ (P s) (ρ g (P s)) τ with hΓ
  -- VISIT
  have visit : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ τ ∈ Set.Icc (0:ℝ) 1, ∃ h : BS.{u},
      (D : ℤ) ≤ h.k ∧ dist (Γ s τ) (ρ h x0) < R := by
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨g0, hg0⟩ := hcov (P s)
    obtain ⟨n, G, S, hG0, hGn, hnear, hS, hn⟩ := h2_chain ρ x0 hN hcov
      (Γ s) _ dist_nonneg (hd _ _) le_rfl zero_le_one le_rfl (g := g0) (h := g * g0)
      (by simp only [hΓ]; rw [h0]; exact hg0)
      (by simp only [hΓ]; rw [h1, h2_act, (ρ g).dist_eq]; exact hg0)
    have h2 := h2_seq_b (D := D) hS (by
      intro i hi
      by_contra h3
      exact absurd (hnear i hi).2 (not_lt.2 (hcon _ (hnear i hi).1 _ (not_lt.1 h3)))) n le_rfl
    rw [hG0, hGn] at h2
    have h3 : (g * g0).b - g0.b = g.b := by simp [hgk]
    rw [h3] at h2
    have h4 : |(g.b : ℝ)| ≤ n * (2 ^ D * N) := by exact_mod_cast h2
    have h5 : (n : ℝ) * (2 ^ D * N) ≤ (ℓ + (2 * A + 2)) * (2 ^ D * N) :=
      mul_le_mul_of_nonneg_right (by linarith [hLs s hs]) (by positivity)
    linarith
  -- UNIQUE
  have unique1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ τ1 ∈ Set.Icc (0:ℝ) 1, ∀ τ2 ∈ Set.Icc (0:ℝ) 1, τ1 ≤ τ2 →
      ∀ g1 g2 : BS.{u}, (D : ℤ) ≤ g1.k → (D : ℤ) ≤ g2.k → dist (Γ s τ1) (ρ g1 x0) < R →
      dist (Γ s τ2) (ρ g2 x0) < R → h2_Ev (g2.b - g1.b) := by
    intro s hs τ1 hτ1 τ2 hτ2 h12 g1 g2 hk1 hk2 hn1 hn2
    by_contra hne
    obtain ⟨n, G, S, hG0, hGn, hnear, hS, -⟩ := h2_chain ρ x0 hN hcov
      (Γ s) _ dist_nonneg (hd _ _) hτ1.1 h12 hτ2.2 hn1 hn2
    obtain ⟨i, hi, hik0, hikN⟩ := h2_seq_ev hS (by rw [hG0]; omega) (by rw [hG0, hGn]; exact hne)
    obtain ⟨⟨hSi1, hSi2⟩, hy⟩ := hnear i hi
    set h := G i with hh
    set τ := S i with hτ
    have hτI : τ ∈ Set.Icc (0:ℝ) 1 := ⟨hτ1.1.trans hSi1, hSi2.trans hτ2.2⟩
    set y := Γ s τ with hyd
    set L := dist (P s) (ρ g (P s)) with hL
    have hL0 : 0 ≤ L := dist_nonneg
    have hLl : L ≤ ℓ + 2 * A := hLs s hs
    -- any near element of large level is far from h
    have far : ∀ g' : BS.{u}, (D : ℤ) ≤ g'.k → ∀ τ' ∈ Set.Icc (0:ℝ) 1,
        dist (Γ s τ') (ρ g' x0) < R → |τ - τ'| * L ≤ Q → False := by
      intro g' hk' τ' hτ' hn' hle
      have h2 := hka g' h
      have h3 := dist_triangle4 (ρ g' x0) (Γ s τ') y (ρ h x0)
      have h4 : dist (Γ s τ') y = |τ - τ'| * L := by
        rw [dist_comm]; exact hd _ _ _ hτI _ hτ'
      rw [dist_comm (ρ g' x0) (Γ s τ')] at h3
      have h5 : (D : ℝ) ≤ g'.k := by exact_mod_cast hk'
      have h6 : (h.k : ℝ) ≤ N := by exact_mod_cast hikN
      have h7 : (N : ℝ) * (dist (ρ g' x0) (ρ h x0) + 2) ≤ N * (Q + 2 * R + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h8 := (abs_le.1 h2).2
      linarith
    have hτ' : dist (P s) y = τ * L := by
      have := hd (P s) (ρ g (P s)) 0 ⟨le_rfl, zero_le_one⟩ τ hτI
      rw [h0, zero_sub, abs_neg, abs_of_nonneg hτI.1] at this
      exact this
    have hτ'' : dist y (ρ g (P s)) = (1 - τ) * L := by
      have := hd (P s) (ρ g (P s)) τ hτI 1 ⟨zero_le_one, le_rfl⟩
      rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [hτI.2])] at this
      exact this
    -- the translation by h.b
    obtain ⟨htk, htb⟩ := h2_tz.{u} (-h.k)
    set z : BS.{u} := BS.t ^ (-h.k) with hz
    have hzl : dist x0 (ρ z x0) ≤ N * T := by
      refine (h2_tzpow ρ x0 (-h.k)).trans (mul_le_mul_of_nonneg_right ?_ hT0)
      push_cast
      rw [abs_neg, abs_of_nonneg (by exact_mod_cast hik0)]
      exact_mod_cast hikN
    have hPs := hPA s hs
    rcases le_total (|(g.b : ℝ)| / 2) |(h.b : ℝ)| with hc | hc
    · have h2 := hgm (h * z) (by simp [htk]) (by simpa [htb] using hc)
      have h3 := h2_mul ρ x0 h z
      have h4 := dist_triangle4 x0 (P s) y (ρ h x0)
      refine far g2 hk2 τ2 hτ2 hn2 ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have h5 : (τ2 - τ) * L ≤ (1 - τ) * L :=
        mul_le_mul_of_nonneg_right (by linarith [hτ2.2]) hL0
      nlinarith
    · have h2 := hgm (g⁻¹ * (h * z)) (by simp [htk, hgk]) (by
        have h6 : (g⁻¹ * (h * z)).b = h.b - g.b := by simp [htb, hgk]; ring
        rw [h6]; push_cast
        have := abs_sub_abs_le_abs_sub (g.b : ℝ) h.b
        rw [abs_sub_comm] at this
        linarith)
      have h3 := h2_mul ρ x0 (g⁻¹ * h) z
      rw [mul_assoc, ← h2_dist ρ x0 g h] at h3
      have h4 := dist_triangle4 (ρ g x0) (ρ g (P s)) y (ρ h x0)
      rw [(ρ g).dist_eq, dist_comm (ρ g (P s)) y] at h4
      refine far g1 hk1 τ1 hτ1 hn1 ?_
      rw [abs_of_nonneg (by linarith)]
      have h5 : (τ - τ1) * L ≤ τ * L :=
        mul_le_mul_of_nonneg_right (by linarith [hτ1.1]) hL0
      nlinarith
  have unique : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ τ1 ∈ Set.Icc (0:ℝ) 1, ∀ τ2 ∈ Set.Icc (0:ℝ) 1,
      ∀ g1 g2 : BS.{u}, (D : ℤ) ≤ g1.k → (D : ℤ) ≤ g2.k → dist (Γ s τ1) (ρ g1 x0) < R →
      dist (Γ s τ2) (ρ g2 x0) < R → h2_Ev (g2.b - g1.b) := by
    intro s hs τ1 hτ1 τ2 hτ2 g1 g2 hk1 hk2 hn1 hn2
    rcases le_total τ1 τ2 with h12 | h12
    · exact unique1 s hs τ1 hτ1 τ2 hτ2 h12 g1 g2 hk1 hk2 hn1 hn2
    · have := h2_Ev_neg (unique1 s hs τ2 hτ2 τ1 hτ1 h12 g2 g1 hk2 hk1 hn2 hn1)
      rwa [neg_sub] at this
  -- continuity in s
  have hPc : Continuous (fun s : Set.Icc (0:ℝ) 1 => P s) :=
    hσc.comp_continuous (f := fun s : Set.Icc (0:ℝ) 1 => (x0, ρ BS.a x0, (s : ℝ)))
      (by fun_prop) (fun s => ⟨trivial, trivial, s.2⟩)
  have hΓc : ∀ τ ∈ Set.Icc (0:ℝ) 1, Continuous (fun s : Set.Icc (0:ℝ) 1 => Γ s τ) := by
    intro τ hτ
    exact hσc.comp_continuous (f := fun s : Set.Icc (0:ℝ) 1 => (P s, ρ g (P s), τ))
      (hPc.prodMk (((ρ g).continuous.comp hPc).prodMk continuous_const))
      (fun s => ⟨trivial, trivial, hτ⟩)
  have hopen : ∀ p : BS.{u} → Prop, IsOpen {s : Set.Icc (0:ℝ) 1 | ∃ τ ∈ Set.Icc (0:ℝ) 1,
      ∃ h : BS.{u}, p h ∧ (D : ℤ) ≤ h.k ∧ dist (Γ s τ) (ρ h x0) < R} := by
    intro p
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨τ, hτ, h, hp, hk, hn⟩
    have : ∀ᶠ s' : Set.Icc (0:ℝ) 1 in nhds s, dist (Γ s' τ) (ρ h x0) < R :=
      ((hΓc τ hτ).dist continuous_const).continuousAt.eventually_lt continuousAt_const hn
    filter_upwards [this] with s' hs'
    exact ⟨τ, hτ, h, hp, hk, hs'⟩
  obtain ⟨τ0, hτ0, g0, hk0, hn0⟩ := visit 0 ⟨le_rfl, zero_le_one⟩
  set U : Set (Set.Icc (0:ℝ) 1) := {s | ∃ τ ∈ Set.Icc (0:ℝ) 1,
      ∃ h : BS.{u}, h2_Ev (h.b - g0.b) ∧ (D : ℤ) ≤ h.k ∧ dist (Γ s τ) (ρ h x0) < R} with hU
  have hUc : Uᶜ = {s : Set.Icc (0:ℝ) 1 | ∃ τ ∈ Set.Icc (0:ℝ) 1,
      ∃ h : BS.{u}, ¬ h2_Ev (h.b - g0.b) ∧ (D : ℤ) ≤ h.k ∧ dist (Γ s τ) (ρ h x0) < R} := by
    ext s
    constructor
    · intro hs
      obtain ⟨τ, hτ, h, hk, hn⟩ := visit s s.2
      exact ⟨τ, hτ, h, fun hev => hs ⟨τ, hτ, h, hev, hk, hn⟩, hk, hn⟩
    · rintro ⟨τ, hτ, h, hev, hk, hn⟩ ⟨τ', hτ', h', hev', hk', hn'⟩
      apply hev
      have := h2_Ev_add (unique s s.2 τ' hτ' τ hτ h' h hk' hk hn' hn) hev'
      rwa [sub_add_sub_cancel] at this
  have hclopen : IsClopen U := ⟨⟨by rw [hUc]; exact hopen _⟩, hopen _⟩
  have h0U : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0:ℝ) 1) ∈ U :=
    ⟨τ0, hτ0, g0, ⟨0, by simp⟩, hk0, hn0⟩
  have h1U : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0:ℝ) 1) ∈ Uᶜ := by
    rw [hUc]
    refine ⟨τ0, hτ0, BS.a * g0, ?_, by simpa using hk0, ?_⟩
    · have : (BS.a * g0).b - g0.b = 1 := by simp
      rw [this]; exact h2_not_Ev_one
    · have hP0 : P 0 = x0 := h0 _ _
      have hP1 : P 1 = ρ BS.a x0 := h1 _ _
      have h2 : Γ 1 τ0 = ρ BS.a (Γ 0 τ0) := by
        simp only [hΓ]
        rw [heq _ _ _ _ hτ0, hP0, hP1, ← h2_act, ← h2_act, h2_comm g hgk]
      show dist (Γ 1 τ0) _ < R
      rw [h2, h2_act, (ρ BS.a).dist_eq]
      exact hn0
  rcases isClopen_iff.1 hclopen with h2 | h2
  · rw [h2] at h0U; exact h0U
  · rw [h2] at h1U; exact h1U trivial

end

theorem h2_core {X : Type u} [MetricSpace X] (ρ : BS.{u} →* (X ≃ᵢ X)) (x0 : X) (σ : X → X → ℝ → X)
  (hσc : ContinuousOn (fun p : X × X × ℝ => σ p.1 p.2.1 p.2.2) (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 1))
  (h0 : ∀ x y, σ x y 0 = x) (h1 : ∀ x y, σ x y 1 = y)
  (hd : ∀ x y, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (σ x y s) (σ x y t) = |s - t| * dist x y)
  (heq : ∀ (φ : X ≃ᵢ X) x y, ∀ t ∈ Set.Icc (0:ℝ) 1, φ (σ x y t) = σ (φ x) (φ y) t)
  (hfin : ∀ C : ℝ, {g : BS.{u} | dist x0 (ρ g x0) ≤ C}.Finite)
  (R : ℝ) (hR : 1 ≤ R) (hcov : ∀ x, ∃ g : BS.{u}, dist x (ρ g x0) < R) : False :=
  h2_core' ρ x0 σ hσc h0 h1 hd heq hfin R hR hcov




/-! ### helper 3: the CW structure -/

abbrev h3_B : Type u := Quotient (MulAction.orbitRel BS.{u} E.{u})

noncomputable def h3_p (e : E.{u}) : h3_B.{u} := Quotient.mk _ e

lemma h3_p_cont : Continuous h3_p.{u} := continuous_quotient_mk'

lemma h3_mk_eq {x r x' r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {q q' : ℚ} (hq : Dy q) (hq' : Dy q')
    (k : ℤ) (b : ℚ) (hb : Dy b) (hx : x' = 2 ^ k * x + b) (hrr : r' = 2 ^ (-k) * r)
    (hn : nm (2 ^ k * q + b - q') ≤ r') :
    h3_p.{u} (E.mk' x r hr q hq) = h3_p (E.mk' x' r' hr' q' hq') := by
  symm
  apply Quotient.sound
  refine ⟨(⟨b, k, hb⟩ : BS.{u}), ?_⟩
  change (⟨b, k, hb⟩ : BS.{u}) • E.mk' x r hr q hq = _
  rw [E.smul_mk']
  subst hx
  subst hrr
  apply E.ext'
  · rfl
  · rfl
  · intro s
    simp only [E.mk']
    set c : ℚ := 2 ^ k * q + b
    have h1 := nm_add (c - q') (q' - s)
    have h2 := nm_add (q' - c) (c - s)
    rw [nm_sub_comm q' c] at h2
    rw [sub_add_sub_cancel] at h1 h2
    apply le_antisymm
    · exact max_le (le_max_left _ _) (h1.trans (max_le (hn.trans (le_max_left _ _)) (le_max_right _ _)))
    · exact max_le (le_max_left _ _) (h2.trans (max_le (hn.trans (le_max_left _ _)) (le_max_right _ _)))

lemma h3_pos (r : ℝ) : 0 < max r (1 / 2) := lt_max_of_lt_right (by norm_num)

noncomputable def h3_P (z : ℝ × ℝ) : h3_B.{u} :=
  h3_p (E.mk' z.1 (max z.2 (1 / 2)) (h3_pos _) 0 Dy.zero)

lemma h3_P_cont : Continuous h3_P.{u} := by
  apply h3_p_cont.comp
  rw [E.continuous_iff]
  have h : Continuous (fun z : ℝ × ℝ => max z.2 (1 / 2)) := continuous_snd.max continuous_const
  exact ⟨continuous_fst, h, fun q => h.max continuous_const⟩

lemma h3_dy_int {b : ℚ} (hb : Dy b) (h : nm b ≤ 1) : ∃ m : ℤ, b = m := by
  obtain ⟨n, m, hm⟩ := hb
  have h1 : nm (m : ℚ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [← hm, nm_mul, ← zpow_natCast, nm_zpow]
    exact mul_le_of_le_one_left (by positivity) h
  have h2 : padicNorm 2 (m : ℚ) ≤ ((2 : ℕ) : ℚ) ^ (-(n : ℤ)) := by
    unfold nm at h1
    have : ((padicNorm 2 (m : ℚ) : ℚ) : ℝ) ≤ (((2 : ℕ) : ℚ) ^ (-(n : ℤ)) : ℚ) := by
      push_cast; exact h1
    exact_mod_cast this
  rw [← padicNorm.dvd_iff_norm_le] at h2
  obtain ⟨c, rfl⟩ := h2
  refine ⟨c, ?_⟩
  have h3 : (2 : ℚ) ^ n ≠ 0 := by positivity
  apply mul_right_cancel₀ h3
  rw [hm]; push_cast; ring

lemma h3_even {m : ℤ} (h : nm (m : ℚ) < 1) : ∃ c : ℤ, m = 2 * c := by
  have h1 : padicNorm 2 (m : ℚ) < 1 := by
    unfold nm at h; exact_mod_cast h
  obtain ⟨c, hc⟩ := (padicNorm.int_lt_one_iff m).1 h1
  exact ⟨c, by exact_mod_cast hc⟩

/-- the fundamental domain -/
def h3_D : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 < 2 ∧ 1 / 2 < z.2 ∧ z.2 ≤ 1 ∧ (z.2 = 1 → z.1 < 1)}

lemma h3_P_inj : Set.InjOn h3_P.{u} h3_D := by
  rintro ⟨x, r⟩ ⟨h1, h2, h3, h4, h5⟩ ⟨x', r'⟩ ⟨h1', h2', h3', h4', h5'⟩ h
  simp only at h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • E.mk'.{u} x' (max r' (1 / 2)) _ 0 Dy.zero = E.mk' x (max r (1 / 2)) _ 0 Dy.zero at hg
  have e1 := congrArg E.x hg
  have e2 := congrArg E.r hg
  have e3 := congrFun (congrArg E.f hg) 0
  simp only [E.smul_x, E.smul_r, E.smul_f] at e1 e2 e3
  simp only [E.mk', max_eq_left h3.le, max_eq_left h3'.le] at e1 e2 e3
  have hk : g.k = 0 := by
    have k1 : (2 : ℝ) ^ (-g.k) < 2 ^ (1 : ℤ) := by
      rw [zpow_one]; nlinarith
    have k2 : (2 : ℝ) ^ (-1 : ℤ) < 2 ^ (-g.k) := by
      have : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [this]
      have : (0 : ℝ) < 2 ^ (-g.k) := by positivity
      nlinarith
    have k3 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k1
    have k4 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k2
    omega
  rw [hk] at e1 e2 e3
  simp only [neg_zero, zpow_zero, one_mul, zero_sub, sub_neg_eq_add, zero_add, sub_zero, nm_zero] at e1 e2 e3
  subst e2
  have hb : nm g.b ≤ r' := by
    have := le_max_right r' (nm g.b)
    rw [e3] at this
    exact this.trans (max_le le_rfl (by linarith))
  obtain ⟨m, hm⟩ := h3_dy_int g.dy (hb.trans h4)
  rw [hm] at e1 hb
  push_cast at e1
  have hm0 : m = 0 := by
    rcases h4.eq_or_lt with h6 | h6
    · have a1 := h5 h6
      have a2 := h5' h6
      have a3 : (m : ℝ) < 1 := by linarith
      have a4 : (-1 : ℝ) < m := by linarith
      have a3 : m < 1 := by exact_mod_cast a3
      have a4 : -1 < m := by exact_mod_cast a4
      omega
    · obtain ⟨c, rfl⟩ := h3_even (hb.trans_lt h6)
      push_cast at e1
      have a3 : (c : ℝ) < 1 := by linarith
      have a4 : (-1 : ℝ) < c := by linarith
      have a3 : c < 1 := by exact_mod_cast a3
      have a4 : -1 < c := by exact_mod_cast a4
      omega
  rw [hm0] at e1
  simp only [Int.cast_zero, add_zero] at e1
  rw [e1]

lemma h3_P_one (x : ℝ) : h3_P.{u} (x + 1, 1) = h3_P (x, 1) := by
  symm
  apply h3_mk_eq _ _ _ _ 0 1 (by simpa using Dy.int 1)
  · simp
  · simp
  · have := nm_int_le 1
    simp at this ⊢
    exact Or.inl this

lemma h3_P_two (x r : ℝ) : h3_P.{u} (x + 2, r) = h3_P (x, r) := by
  symm
  apply h3_mk_eq _ _ _ _ 0 2 (by simpa using Dy.int 2)
  · simp
  · simp
  · have := nm_zpow 1
    simp at this ⊢
    rw [this]; exact Or.inr (by norm_num)

lemma h3_P_half (x : ℝ) : h3_P.{u} (x, 1 / 2) = h3_P (x / 2, 1) := by
  apply h3_mk_eq _ _ _ _ (-1) 0 Dy.zero
  · simp; ring
  · norm_num
  · simp

lemma h3_cover (b : h3_B.{u}) : ∃ x r : ℝ, 0 ≤ x ∧ x ≤ 2 ∧ 1 / 2 ≤ r ∧ r ≤ 1 ∧ h3_P (x, r) = b := by
  induction b using Quotient.inductionOn with
  | h e =>
  obtain ⟨x, r, f, hr, q, hq, hf⟩ := e
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hr (by norm_num : (1 : ℝ) < 2)
  have he : (⟨x, r, f, hr, q, hq, hf⟩ : E.{u}) = E.mk' x r hr q hq := E.ext' rfl rfl hf
  have h2 : (2 : ℝ) ^ (-(n + 1)) * 2 ^ (n + 1) = 1 := by
    rw [← zpow_add₀ (by norm_num)]; simp
  have h3 : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := zpow_add_one₀ (by norm_num) n
  have hp : (0 : ℝ) < 2 ^ (-(n + 1)) := by positivity
  have r1 : 1 / 2 ≤ (2 : ℝ) ^ (-(n + 1)) * r := by
    have := mul_lt_mul_of_pos_left hn1 hp
    rw [h3] at h2
    linarith
  have r2 : (2 : ℝ) ^ (-(n + 1)) * r ≤ 1 := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left hn2 hp.le
  set y : ℝ := 2 ^ (n + 1) * x - 2 ^ (n + 1) * q with hy
  set m : ℤ := ⌊y / 2⌋ with hm
  have m1 : (m : ℝ) ≤ y / 2 := Int.floor_le _
  have m2 : y / 2 < m + 1 := Int.lt_floor_add_one _
  refine ⟨y - 2 * m, (2 : ℝ) ^ (-(n + 1)) * r, by linarith, by linarith, r1, r2, ?_⟩
  change _ = h3_p _
  rw [he]
  symm
  apply h3_mk_eq _ _ _ _ (n + 1) (-(2 ^ (n + 1) * q) + ((-(2 * m) : ℤ) : ℚ))
    ((hq.zpow_mul _).neg.add (Dy.int _))
  · push_cast; rw [hy]; ring
  · exact max_eq_left r1
  · refine le_trans ?_ (le_max_right _ _)
    have e : (2 : ℚ) ^ (n + 1) * q + (-(2 ^ (n + 1) * q) + ((-(2 * m) : ℤ) : ℚ)) - 0
        = 2 ^ (1 : ℤ) * ((-m : ℤ) : ℚ) := by push_cast; ring
    rw [e, nm_mul, nm_zpow]
    have := nm_int_le (-m)
    have h4 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h4]; linarith

/-- inverse of a characteristic map is continuous -/
lemma h3_symm {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] (F : (Fin n → ℝ) → Y)
    (hF : ContinuousOn F (Metric.closedBall 0 1)) (hi : Set.InjOn F (Metric.ball 0 1))
    (hd : ∀ v ∈ Metric.ball (0 : Fin n → ℝ) 1, ∀ w ∈ Metric.sphere (0 : Fin n → ℝ) 1, F v ≠ F w) :
    ContinuousOn (hi.toPartialEquiv F _).symm (hi.toPartialEquiv F _).target := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨F '' (C ∩ Metric.closedBall 0 1), ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).inter_left hC).image_of_continuousOn
      (hF.mono Set.inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, ⟨h1, Metric.ball_subset_closedBall ((hi.toPartialEquiv F _).map_target h2)⟩, ?_⟩, h2⟩
      exact (hi.toPartialEquiv F _).right_inv h2
    · rintro ⟨⟨v, ⟨h1, h2⟩, rfl⟩, h3⟩
      refine ⟨?_, h3⟩
      have h4 : v ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
        obtain ⟨w, hw, hwv⟩ := h3
        rcases (Metric.mem_closedBall.1 h2).lt_or_eq with h5 | h5
        · exact h5
        · exact absurd hwv (hd w hw v h5)
      change (hi.toPartialEquiv F _).symm (hi.toPartialEquiv F _ v) ∈ C
      rw [(hi.toPartialEquiv F _).left_inv h4]
      exact h1

def h3_cell : ℕ → Type u
  | 0 => PUnit
  | 1 => ULift Bool
  | 2 => PUnit
  | _ + 3 => PEmpty

/-- parameters of the characteristic maps -/
noncomputable def h3_XR : (n : ℕ) → h3_cell.{u} n → (Fin n → ℝ) → ℝ × ℝ
  | 0, _, _ => (0, 1)
  | 1, i, w => if ULift.down (show ULift.{u} Bool from i) then (0, (3 + w 0) / 4) else ((1 + w 0) / 2, 1)
  | 2, _, w => (1 + w 0, (3 + w 1) / 4)
  | _ + 3, i, _ => PEmpty.elim i

lemma h3_XR_cont (n : ℕ) (i : h3_cell.{u} n) : Continuous (h3_XR n i) := by
  match n, i with
  | 0, _ => exact continuous_const
  | 1, ⟨true⟩ =>
    change Continuous (fun w : Fin 1 → ℝ => ((0 : ℝ), (3 + w 0) / 4)); fun_prop
  | 1, ⟨false⟩ =>
    change Continuous (fun w : Fin 1 → ℝ => ((1 + w 0) / 2, (1 : ℝ))); fun_prop
  | 2, _ =>
    change Continuous (fun w : Fin 2 → ℝ => (1 + w 0, (3 + w 1) / 4)); fun_prop
  | _ + 3, i => exact PEmpty.elim i

lemma h3_ball {n : ℕ} {w : Fin n → ℝ} (h : w ∈ Metric.ball (0 : Fin n → ℝ) 1) (i : Fin n) :
    -1 < w i ∧ w i < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at h
  exact abs_lt.1 (h i)

lemma h3_cball {n : ℕ} {w : Fin n → ℝ} (h : w ∈ Metric.sphere (0 : Fin n → ℝ) 1) (i : Fin n) :
    -1 ≤ w i ∧ w i ≤ 1 := by
  have h : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 h).le
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at h
  exact abs_le.1 (h i)

lemma h3_XR_D (n : ℕ) (i : h3_cell.{u} n) (w : Fin n → ℝ) (hw : w ∈ Metric.ball 0 1) :
    h3_XR n i w ∈ h3_D := by
  match n, i with
  | 0, _ => simp only [h3_XR, h3_D, Set.mem_ofPred_eq]; norm_num
  | 1, ⟨true⟩ =>
    have := h3_ball hw 0
    simp only [h3_XR, h3_D, Set.mem_ofPred_eq, if_true]
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩ <;> linarith
  | 1, ⟨false⟩ =>
    have := h3_ball hw 0
    simp only [h3_XR, h3_D, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩ <;> simp <;> linarith
  | 2, _ =>
    have := h3_ball hw 0
    have := h3_ball hw 1
    simp only [h3_XR, h3_D, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩ <;> linarith
  | _ + 3, i => exact PEmpty.elim i

lemma h3_XR_inj (n : ℕ) (i : h3_cell.{u} n) : Function.Injective (h3_XR n i) := by
  match n, i with
  | 0, _ => exact Function.injective_of_subsingleton _
  | 1, ⟨true⟩ =>
    intro v w h
    simp only [h3_XR, if_true, Prod.mk.injEq] at h
    ext j; fin_cases j; simp; linarith [h.2]
  | 1, ⟨false⟩ =>
    intro v w h
    simp [h3_XR] at h
    ext j; fin_cases j; simp; linarith
  | 2, _ =>
    intro v w h
    simp only [h3_XR, Prod.mk.injEq] at h
    ext j; fin_cases j <;> simp <;> linarith [h.1, h.2]
  | _ + 3, i => exact PEmpty.elim i

lemma h3_XR_cells (n m : ℕ) (i : h3_cell.{u} n) (j : h3_cell.{u} m) (v : Fin n → ℝ)
    (w : Fin m → ℝ) (hv : v ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1)
    (h : h3_XR n i v = h3_XR m j w) :
    (⟨n, i⟩ : Σ n, h3_cell.{u} n) = ⟨m, j⟩ := by
  have a := h3_ball hv
  have b := h3_ball hw
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  clear h hv hw
  match n, i, v, a, m, j, w, b, h1, h2 with
  | _ + 3, i, _, _, _, _, _, _, _, _ => exact PEmpty.elim i
  | _, _, _, _, _ + 3, j, _, _, _, _ => exact PEmpty.elim j
  | 0, _, _, _, 0, _, _, _, _, _ => rfl
  | 1, ⟨true⟩, _, _, 1, ⟨true⟩, _, _, _, _ => rfl
  | 1, ⟨false⟩, _, _, 1, ⟨false⟩, _, _, _, _ => rfl
  | 2, _, _, _, 2, _, _, _, _, _ => rfl
  | 0, _, v, a, 1, ⟨true⟩, w, b, h1, h2 =>
    have h2 : (1 : ℝ) = (3 + w 0) / 4 := h2
    linarith [b 0]
  | 0, _, v, a, 1, ⟨false⟩, w, b, h1, h2 =>
    have h1 : (0 : ℝ) = (1 + w 0) / 2 := h1
    linarith [b 0]
  | 0, _, v, a, 2, _, w, b, h1, h2 =>
    have h1 : (0 : ℝ) = 1 + w 0 := h1
    linarith [b 0]
  | 1, ⟨true⟩, v, a, 0, _, w, b, h1, h2 =>
    have h2 : (3 + v 0) / 4 = (1 : ℝ) := h2
    linarith [a 0]
  | 1, ⟨false⟩, v, a, 0, _, w, b, h1, h2 =>
    have h1 : (1 + v 0) / 2 = (0 : ℝ) := h1
    linarith [a 0]
  | 2, _, v, a, 0, _, w, b, h1, h2 =>
    have h1 : 1 + v 0 = (0 : ℝ) := h1
    linarith [a 0]
  | 1, ⟨true⟩, v, a, 1, ⟨false⟩, w, b, h1, h2 =>
    have h1 : (0 : ℝ) = (1 + w 0) / 2 := h1
    linarith [b 0]
  | 1, ⟨false⟩, v, a, 1, ⟨true⟩, w, b, h1, h2 =>
    have h1 : (1 + v 0) / 2 = (0 : ℝ) := h1
    linarith [a 0]
  | 1, ⟨true⟩, v, a, 2, _, w, b, h1, h2 =>
    have h1 : (0 : ℝ) = 1 + w 0 := h1
    linarith [b 0]
  | 1, ⟨false⟩, v, a, 2, _, w, b, h1, h2 =>
    have h2 : (1 : ℝ) = (3 + w 1) / 4 := h2
    linarith [b 1]
  | 2, _, v, a, 1, ⟨true⟩, w, b, h1, h2 =>
    have h1 : 1 + v 0 = (0 : ℝ) := h1
    linarith [a 0]
  | 2, _, v, a, 1, ⟨false⟩, w, b, h1, h2 =>
    have h2 : (3 + v 1) / 4 = (1 : ℝ) := h2
    linarith [a 1]

/-- characteristic maps -/
noncomputable def h3_F (n : ℕ) (i : h3_cell.{u} n) (w : Fin n → ℝ) : h3_B.{u} :=
  h3_P (h3_XR n i w)

lemma h3_F_cont (n : ℕ) (i : h3_cell.{u} n) : Continuous (h3_F n i) :=
  h3_P_cont.comp (h3_XR_cont n i)

lemma h3_F_inj (n : ℕ) (i : h3_cell.{u} n) : Set.InjOn (h3_F n i) (Metric.ball 0 1) :=
  fun v hv w hw h => h3_XR_inj n i (h3_P_inj (h3_XR_D n i v hv) (h3_XR_D n i w hw) h)

lemma h3_F_cells (n m : ℕ) (i : h3_cell.{u} n) (j : h3_cell.{u} m) (v : Fin n → ℝ)
    (w : Fin m → ℝ) (hv : v ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1)
    (h : h3_F n i v = h3_F m j w) :
    (⟨n, i⟩ : Σ n, h3_cell.{u} n) = ⟨m, j⟩ :=
  h3_XR_cells n m i j v w hv hw (h3_P_inj (h3_XR_D n i v hv) (h3_XR_D m j w hw) h)

lemma h3_sph {n : ℕ} {w : Fin n → ℝ} (h : w ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    ∃ i, w i = 1 ∨ w i = -1 := by
  by_contra! hc
  have h1 : ‖w‖ < 1 := by
    rw [pi_norm_lt_iff one_pos]
    intro i
    obtain ⟨a, b⟩ := h3_cball h i
    exact abs_lt.2 ⟨lt_of_le_of_ne a (hc i).2.symm, lt_of_le_of_ne b (hc i).1⟩
  exact h1.ne (mem_sphere_zero_iff_norm.1 h)

lemma h3_mem_ball_one {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    (fun _ => t : Fin 1 → ℝ) ∈ Metric.ball 0 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  exact fun _ => abs_lt.2 ⟨h1, h2⟩

lemma h3_vertex : ∃ m, m < 1 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
    h3_F m j w = h3_P (0, 1) :=
  ⟨0, one_pos, PUnit.unit, 0, Metric.mem_ball_self one_pos, rfl⟩

lemma h3_loopA {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) :
    ∃ m, m < 2 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P (x, 1) := by
  obtain ⟨m, hm, H⟩ := h3_vertex.{u}
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨m, by omega, H⟩
  rcases h2.eq_or_lt with rfl | h2
  · have := h3_P_one.{u} 0
    rw [zero_add] at this
    rw [this]
    exact ⟨m, by omega, H⟩
  refine ⟨1, by norm_num, ULift.up false, fun _ => 2 * x - 1,
    h3_mem_ball_one (by linarith) (by linarith), ?_⟩
  change h3_P ((1 + (2 * x - 1)) / 2, 1) = _
  congr 2; ring

lemma h3_loopS {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 1) :
    ∃ m, m < 2 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P (0, r) := by
  obtain ⟨m, hm, H⟩ := h3_vertex.{u}
  rcases h1.eq_or_lt with rfl | h1
  · rw [h3_P_half, zero_div]
    exact ⟨m, by omega, H⟩
  rcases h2.eq_or_lt with rfl | h2
  · exact ⟨m, by omega, H⟩
  refine ⟨1, by norm_num, ULift.up true, fun _ => 4 * r - 3,
    h3_mem_ball_one (by linarith) (by linarith), ?_⟩
  change h3_P (0, (3 + (4 * r - 3)) / 4) = _
  congr 2; ring

lemma h3_F_bd (n : ℕ) (i : h3_cell.{u} n) (v : Fin n → ℝ) (hv : v ∈ Metric.sphere 0 1) :
    ∃ m, m < n ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_F n i v := by
  have a := h3_cball hv
  obtain ⟨k, hk⟩ := h3_sph hv
  match n, i, v, a, k, hk with
  | 0, _, _, _, k, _ => exact k.elim0
  | 1, ⟨true⟩, v, a, 0, hk =>
    change ∃ m, m < 1 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P (0, (3 + v 0) / 4)
    rcases hk with hk | hk
    · rw [hk, show ((3 + 1) / 4 : ℝ) = 1 by norm_num]
      exact h3_vertex
    · rw [hk, show ((3 + -1) / 4 : ℝ) = 1 / 2 by norm_num, h3_P_half, zero_div]
      exact h3_vertex
  | 1, ⟨false⟩, v, a, 0, hk =>
    change ∃ m, m < 1 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P ((1 + v 0) / 2, 1)
    rcases hk with hk | hk
    · rw [hk, show ((1 + 1) / 2 : ℝ) = 0 + 1 by norm_num, h3_P_one]
      exact h3_vertex
    · rw [hk, show ((1 + -1) / 2 : ℝ) = 0 by norm_num]
      exact h3_vertex
  | 2, _, v, a, 0, hk =>
    change ∃ m, m < 2 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P (1 + v 0, (3 + v 1) / 4)
    have a1 := a 1
    rcases hk with hk | hk
    · rw [hk, show (1 + 1 : ℝ) = 0 + 2 by norm_num, h3_P_two]
      exact h3_loopS (by linarith) (by linarith)
    · rw [hk, show (1 + -1 : ℝ) = 0 by norm_num]
      exact h3_loopS (by linarith) (by linarith)
  | 2, _, v, a, 1, hk =>
    change ∃ m, m < 2 ∧ ∃ (j : h3_cell.{u} m) (w : Fin m → ℝ), w ∈ Metric.ball 0 1 ∧
      h3_F m j w = h3_P (1 + v 0, (3 + v 1) / 4)
    have a0 := a 0
    rcases hk with hk | hk
    · rw [hk, show ((3 + 1) / 4 : ℝ) = 1 by norm_num]
      rcases le_total (v 0) 0 with h | h
      · exact h3_loopA (by linarith) (by linarith)
      · rw [add_comm, h3_P_one]
        exact h3_loopA h a0.2
    · rw [hk, show ((3 + -1) / 4 : ℝ) = 1 / 2 by norm_num, h3_P_half]
      exact h3_loopA (by linarith) (by linarith)
  | _ + 3, i, _, _, _, _ => exact PEmpty.elim i

lemma h3_F_cover (b : h3_B.{u}) : ∃ w ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1,
    h3_F 2 PUnit.unit w = b := by
  obtain ⟨x, r, h1, h2, h3, h4, h⟩ := h3_cover b
  refine ⟨![x - 1, 4 * r - 3], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    fin_cases j <;> simp <;> constructor <;> linarith
  · rw [← h]
    simp only [h3_F, h3_XR]
    congr 1
    ext <;> simp

theorem h3_cw [T2Space h3_B.{u}] : ∃ _ : Topology.CWComplex (Set.univ : Set h3_B.{u}),
    Topology.CWComplex.Finite (Set.univ : Set h3_B.{u}) := by
  refine ⟨Topology.CWComplex.mkFinite Set.univ h3_cell.{u}
    (fun n i => (h3_F_inj n i).toPartialEquiv _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    Topology.CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [Filter.eventually_atTop]
    refine ⟨3, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty PEmpty)
  · intro n
    match n with
    | 0 => exact inferInstanceAs (Finite PUnit)
    | 1 => exact inferInstanceAs (Finite (ULift Bool))
    | 2 => exact inferInstanceAs (Finite PUnit)
    | _ + 3 => exact inferInstanceAs (Finite PEmpty)
  · intro n i; rfl
  · intro n i; exact (h3_F_cont n i).continuousOn
  · intro n i
    apply h3_symm _ (h3_F_cont n i).continuousOn
    intro v hv w hw h
    obtain ⟨m, hm, j, w', hw', h'⟩ := h3_F_bd n i w hw
    have := congrArg Sigma.fst (h3_F_cells n m i j v w' hv hw' (h.trans h'.symm))
    exact hm.ne' this
  · rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    exact hne (h3_F_cells n m i j v w hv hw h.symm)
  · intro n i v hv
    obtain ⟨m, hm, j, w, hw, h⟩ := h3_F_bd n i v hv
    simp only [Set.mem_iUnion]
    exact ⟨m, hm, j, w, Metric.ball_subset_closedBall hw, h⟩
  · rw [Set.eq_univ_iff_forall]
    intro b
    obtain ⟨w, hw, h⟩ := h3_F_cover b
    simp only [Set.mem_iUnion]
    exact ⟨2, PUnit.unit, w, hw, h⟩


/-- BS(1,2) has a finite classifying space: the quotient of E, one vertex, two edges, one square. -/
theorem bs_type_F : HasFiniteClassifyingSpace BS.{u} := by
  obtain ⟨hT2, hcov⟩ := h1_quot.{u}
  haveI := hT2
  haveI := h1_pathConnected.{u}
  haveI := h1_contractible.{u}
  obtain ⟨cw, hfin⟩ := h3_cw.{u}
  obtain ⟨b, hb⟩ := h1_pi1.{u}
  exact ⟨Quotient (MulAction.orbitRel BS.{u} E.{u}), inferInstance, hT2, inferInstance, cw, hfin, b,
    E.{u}, inferInstance, inferInstance, Quotient.mk (MulAction.orbitRel BS.{u} E.{u}),
    hcov.isCoveringMap, hb⟩

/-- BS(1,2) acts properly and cocompactly on no uniquely geodesic space. -/
theorem bs_no_model (X : Type u) [MetricSpace X] (ρ : BS.{u} →* (X ≃ᵢ X)) (hne : Nonempty X)
    (hU : UniquelyGeodesic X) (hP : ProperCocompact ρ) : False := by
  obtain ⟨x0⟩ := hne
  haveI := h1_proper ρ hU hP
  obtain ⟨σ, hσc, h0, h1, hd, heq⟩ := h1_sigma hU
  obtain ⟨R, hR, hcov⟩ := h1_cov ρ hP x0
  exact h2_core ρ x0 σ hσc h0 h1 hd heq (h1_fin ρ hP x0) R hR hcov

end OMA.BSProof

open OMA.S_mo_140143 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140143.main) := by
  intro h
  obtain ⟨X, hX, ρ, hne, hU, hP⟩ := h OMA.BSProof.BS OMA.BSProof.bs_type_F
  exact OMA.BSProof.bs_no_model X ρ hne hU hP
