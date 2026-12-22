import OMAStatements.S_mo_410843
import Mathlib

namespace OMA.Aux410843

open Filter Topology

noncomputable section

/-- path sum of squared differences along an index list -/
def P (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (x a - x b) ^ 2 + P x (b :: t)

/-- half the cyclic sum -/
def V (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: t => P x (a :: (t ++ [a])) / 2

lemma P_nil (x : ℕ → ℝ) : P x [] = 0 := rfl
lemma P_single (x : ℕ → ℝ) (a : ℕ) : P x [a] = 0 := rfl
lemma P_cc (x : ℕ → ℝ) (a b : ℕ) (t : List ℕ) :
    P x (a :: b :: t) = (x a - x b) ^ 2 + P x (b :: t) := rfl
lemma V_nil (x : ℕ → ℝ) : V x [] = 0 := rfl
lemma V_cons (x : ℕ → ℝ) (a : ℕ) (t : List ℕ) : V x (a :: t) = P x (a :: (t ++ [a])) / 2 := rfl

lemma P_nonneg (x : ℕ → ℝ) : ∀ l : List ℕ, 0 ≤ P x l
  | [] => le_refl _
  | [_] => le_refl _
  | a :: b :: t => by rw [P_cc]; have := P_nonneg x (b :: t); positivity

lemma V_nonneg (x : ℕ → ℝ) (l : List ℕ) : 0 ≤ V x l := by
  cases l with
  | nil => exact le_refl _
  | cons a t => rw [V_cons]; have := P_nonneg x (a :: (t ++ [a])); positivity

lemma P_split (x : ℕ → ℝ) (c : ℕ) (l2 : List ℕ) : ∀ l1 : List ℕ,
    P x (l1 ++ c :: l2) = P x (l1 ++ [c]) + P x (c :: l2)
  | [] => by simp [P_single]
  | [a] => by simp [P_cc, P_single]
  | a :: b :: t => by
    have ih := P_split x c l2 (b :: t)
    simp only [List.cons_append] at ih ⊢
    rw [P_cc, P_cc, ih]; ring

lemma V_rot (x : ℕ → ℝ) (l1 l2 : List ℕ) : V x (l1 ++ l2) = V x (l2 ++ l1) := by
  cases l1 with
  | nil => simp
  | cons a t =>
    cases l2 with
    | nil => simp
    | cons b u =>
      have e1 : V x ((a :: t) ++ (b :: u)) = P x ((a :: t) ++ b :: (u ++ [a])) / 2 := by
        simp [V_cons]
      have e2 : V x ((b :: u) ++ (a :: t)) = P x ((b :: u) ++ a :: (t ++ [b])) / 2 := by
        simp [V_cons]
      rw [e1, e2, P_split x b (u ++ [a]) (a :: t), P_split x a (t ++ [b]) (b :: u)]
      simp only [List.cons_append]
      ring

lemma P_congr (x y : ℕ → ℝ) : ∀ l : List ℕ, (∀ i ∈ l, x i = y i) → P x l = P y l
  | [] => fun _ => rfl
  | [_] => fun _ => rfl
  | a :: b :: t => fun h => by
    rw [P_cc, P_cc, P_congr x y (b :: t) (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      h a (by simp), h b (by simp)]

lemma V_congr (x y : ℕ → ℝ) (l : List ℕ) (h : ∀ i ∈ l, x i = y i) : V x l = V y l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [V_cons, V_cons, P_congr x y]
    intro i hi
    apply h
    simp only [List.mem_cons, List.mem_append] at hi ⊢
    aesop

lemma P_map (x : ℕ → ℝ) (f : ℕ → ℕ) : ∀ l : List ℕ, P (fun i => x (f i)) l = P x (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    rw [P_cc, P_map x f (b :: t)]; simp [P_cc]

lemma V_map (x : ℕ → ℝ) (f : ℕ → ℕ) (l : List ℕ) : V (fun i => x (f i)) l = V x (l.map f) := by
  cases l with
  | nil => rfl
  | cons a t => simp [V_cons, P_map]

lemma P_trans (x : ℕ → ℝ) (c : ℝ) : ∀ l : List ℕ, P (fun i => x i + c) l = P x l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by rw [P_cc, P_cc, P_trans x c (b :: t)]; ring

lemma V_trans (x : ℕ → ℝ) (c : ℝ) (l : List ℕ) : V (fun i => x i + c) l = V x l := by
  cases l with
  | nil => rfl
  | cons a t => simp [V_cons, P_trans]

lemma P_smul (x : ℕ → ℝ) (c : ℝ) : ∀ l : List ℕ, P (fun i => c * x i) l = c ^ 2 * P x l
  | [] => by simp [P_nil]
  | [_] => by simp [P_single]
  | a :: b :: t => by rw [P_cc, P_cc, P_smul x c (b :: t)]; ring

lemma V_smul (x : ℕ → ℝ) (c : ℝ) (l : List ℕ) : V (fun i => c * x i) l = c ^ 2 * V x l := by
  cases l with
  | nil => simp [V_nil]
  | cons a t => simp only [V_cons, P_smul]; ring

/-- the polarization -/
def Pb (x y : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (x a - x b) * (y a - y b) + Pb x y (b :: t)

lemma P_add_smul (x y : ℕ → ℝ) (r : ℝ) : ∀ l : List ℕ,
    P (fun i => x i + r * y i) l = P x l + 2 * r * Pb x y l + r ^ 2 * P y l
  | [] => by simp [P_nil, Pb]
  | [_] => by simp [P_single, Pb]
  | a :: b :: t => by
    rw [P_cc, P_cc, P_cc, P_add_smul x y r (b :: t)]; simp only [Pb]; ring

lemma Pb_sq_le (x y : ℕ → ℝ) (l : List ℕ) : (Pb x y l) ^ 2 ≤ P x l * P y l := by
  have h : ∀ r : ℝ, 0 ≤ P y l * (r * r) + 2 * Pb x y l * r + P x l := by
    intro r
    have := P_nonneg (fun i => x i + r * y i) l
    rw [P_add_smul] at this; nlinarith
  have := discrim_le_zero h
  unfold discrim at this; nlinarith

lemma P_add_le (x y : ℕ → ℝ) (l : List ℕ) :
    P (fun i => x i + y i) l ≤ (Real.sqrt (P x l) + Real.sqrt (P y l)) ^ 2 := by
  have h1 := P_add_smul x y 1 l
  simp only [one_mul, one_pow] at h1
  rw [h1]
  have hx := P_nonneg x l
  have hy := P_nonneg y l
  have hb : Pb x y l ≤ Real.sqrt (P x l) * Real.sqrt (P y l) := by
    rw [← Real.sqrt_mul hx]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (Pb_sq_le x y l))
  have e1 := Real.sq_sqrt hx
  have e2 := Real.sq_sqrt hy
  nlinarith

lemma V_add_le (x y : ℕ → ℝ) (l : List ℕ) :
    V (fun i => x i + y i) l ≤ (Real.sqrt (V x l) + Real.sqrt (V y l)) ^ 2 := by
  cases l with
  | nil => simp [V_nil]
  | cons a t =>
    simp only [V_cons]
    have h := P_add_le x y (a :: (t ++ [a]))
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
    rw [← add_div, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)

lemma V_pair (x : ℕ → ℝ) (i j : ℕ) : V x [i, j] = (x i - x j) ^ 2 := by
  simp [V_cons, P_cc, P_single]; ring

/-- constant merge: if x is constant c on b :: B then the run collapses -/
lemma P_const_run (x : ℕ → ℝ) (b : ℕ) (l : List ℕ) : ∀ B : List ℕ,
    (∀ i ∈ B, x i = x b) → P x (b :: (B ++ l)) = P x (b :: l)
  | [] => fun _ => rfl
  | c :: B => fun h => by
    simp only [List.cons_append]
    rw [P_cc, h c (by simp), sub_self, P_const_run x c l B ?_]
    · cases l with
      | nil => simp [P_single]
      | cons d l => rw [P_cc, P_cc, h c (by simp)]; ring
    · intro i hi; rw [h i (by simp [hi]), h c (by simp)]


lemma P_zero : ∀ l : List ℕ, P (fun _ => (0:ℝ)) l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by rw [P_cc, P_zero (b :: t)]; ring

lemma V_zero (l : List ℕ) : V (fun _ => (0:ℝ)) l = 0 := by
  cases l with
  | nil => rfl
  | cons a t => simp [V_cons, P_zero]

/-- strictly increasing index lists -/
def SL : Type := {s : List ℕ // s.Pairwise (· < ·)}

instance : Nonempty SL := ⟨⟨[], List.Pairwise.nil⟩⟩

/-- squared James norm -/
def N2 (x : ℕ → ℝ) : ℝ := ⨆ s : SL, V x s.1

/-- bounded cyclic variation -/
def BV (x : ℕ → ℝ) : Prop := BddAbove (Set.range fun s : SL => V x s.1)

lemma bv_of_le {x : ℕ → ℝ} (c : ℝ) (h : ∀ s : List ℕ, s.Pairwise (· < ·) → V x s ≤ c) : BV x :=
  ⟨c, by rintro _ ⟨s, rfl⟩; exact h s.1 s.2⟩

lemma le_N2 {x : ℕ → ℝ} (hx : BV x) (s : List ℕ) (hs : s.Pairwise (· < ·)) : V x s ≤ N2 x :=
  le_ciSup hx (⟨s, hs⟩ : SL)

lemma N2_le {x : ℕ → ℝ} {c : ℝ} (h : ∀ s : List ℕ, s.Pairwise (· < ·) → V x s ≤ c) : N2 x ≤ c :=
  ciSup_le fun s => h s.1 s.2

lemma N2_nonneg (x : ℕ → ℝ) : 0 ≤ N2 x := Real.iSup_nonneg fun s => V_nonneg x s.1

lemma bv_add {x y : ℕ → ℝ} (hx : BV x) (hy : BV y) : BV (x + y) := by
  refine bv_of_le ((Real.sqrt (N2 x) + Real.sqrt (N2 y)) ^ 2) fun s hs => ?_
  refine le_trans (V_add_le x y s) ?_
  have h1 := Real.sqrt_le_sqrt (le_N2 hx s hs)
  have h2 := Real.sqrt_le_sqrt (le_N2 hy s hs)
  have := Real.sqrt_nonneg (V x s)
  have := Real.sqrt_nonneg (V y s)
  gcongr

lemma N2_add_le {x y : ℕ → ℝ} (hx : BV x) (hy : BV y) :
    N2 (x + y) ≤ (Real.sqrt (N2 x) + Real.sqrt (N2 y)) ^ 2 := by
  refine N2_le fun s hs => ?_
  refine le_trans (V_add_le x y s) ?_
  have h1 := Real.sqrt_le_sqrt (le_N2 hx s hs)
  have h2 := Real.sqrt_le_sqrt (le_N2 hy s hs)
  have := Real.sqrt_nonneg (V x s)
  have := Real.sqrt_nonneg (V y s)
  gcongr

lemma N2_smul (c : ℝ) (x : ℕ → ℝ) : N2 (c • x) = c ^ 2 * N2 x := by
  unfold N2
  rw [Real.mul_iSup_of_nonneg (sq_nonneg c)]
  congr 1; ext s; exact V_smul x c s.1

lemma bv_smul (c : ℝ) {x : ℕ → ℝ} (hx : BV x) : BV (c • x) :=
  bv_of_le (c ^ 2 * N2 x) fun s hs => by
    rw [show V (c • x) s = c ^ 2 * V x s from V_smul x c s]
    exact mul_le_mul_of_nonneg_left (le_N2 hx s hs) (sq_nonneg c)

lemma N2_zero : N2 (fun _ => (0:ℝ)) = 0 := by
  unfold N2; simp only [V_zero]; exact ciSup_const

/-- James space as a submodule -/
def Jset : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | Tendsto x atTop (𝓝 0) ∧ BV x}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by have := h1.add h3; rw [add_zero] at this; exact this, bv_add h2 h4⟩
  zero_mem' := ⟨tendsto_const_nhds, bv_of_le 0 fun s _ => le_of_eq (V_zero s)⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by have := h1.const_smul c; rw [smul_zero] at this; exact this, bv_smul c h2⟩

lemma sq_le_N2 {x : ℕ → ℝ} (hx : x ∈ Jset) (i : ℕ) : (x i) ^ 2 ≤ N2 x := by
  have ht : Tendsto (fun j => (x i - x j) ^ 2) atTop (𝓝 ((x i - 0) ^ 2)) :=
    (tendsto_const_nhds.sub hx.1).pow 2
  rw [sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop i] with j hj
  rw [← V_pair]
  exact le_N2 hx.2 [i, j] (by simp [hj])

/-- the James space as a type -/
def JT : Type := ↥Jset

instance : AddCommGroup JT := inferInstanceAs (AddCommGroup ↥Jset)
instance : Module ℝ JT := inferInstanceAs (Module ℝ ↥Jset)

def toF (x : JT) : ℕ → ℝ := (x : ↥Jset).1

def mkJ (x : ℕ → ℝ) (h : x ∈ Jset) : JT := (⟨x, h⟩ : ↥Jset)

lemma toF_mem (x : JT) : toF x ∈ Jset := (x : ↥Jset).2
@[simp] lemma toF_mkJ (x : ℕ → ℝ) (h : x ∈ Jset) : toF (mkJ x h) = x := rfl
@[simp] lemma toF_add (x y : JT) : toF (x + y) = toF x + toF y := rfl
@[simp] lemma toF_smul (c : ℝ) (x : JT) : toF (c • x) = c • toF x := rfl
@[simp] lemma toF_zero : toF (0 : JT) = 0 := rfl
@[simp] lemma toF_neg (x : JT) : toF (-x) = -toF x := rfl
@[simp] lemma toF_sub (x y : JT) : toF (x - y) = toF x - toF y := rfl
lemma JT_ext {x y : JT} (h : toF x = toF y) : x = y := Subtype.ext h

instance : Norm JT := ⟨fun x => Real.sqrt (N2 (toF x))⟩

lemma norm_def (x : JT) : ‖x‖ = Real.sqrt (N2 (toF x)) := rfl

lemma coord_le (x : JT) (i : ℕ) : |toF x i| ≤ ‖x‖ :=
  Real.abs_le_sqrt (sq_le_N2 (toF_mem x) i)

lemma V_le_norm (x : JT) (s : List ℕ) (hs : s.Pairwise (· < ·)) : V (toF x) s ≤ ‖x‖ ^ 2 := by
  rw [norm_def, Real.sq_sqrt (N2_nonneg _)]; exact le_N2 (toF_mem x).2 s hs

lemma norm_le_of {x : JT} {c : ℝ} (hc : 0 ≤ c) (h : ∀ s : List ℕ, s.Pairwise (· < ·) → V (toF x) s ≤ c ^ 2) :
    ‖x‖ ≤ c := by
  rw [norm_def]; exact Real.sqrt_le_iff.2 ⟨hc, N2_le h⟩

lemma coreJ : NormedSpace.Core ℝ JT where
  norm_nonneg x := Real.sqrt_nonneg _
  norm_smul c x := by
    rw [norm_def, norm_def, toF_smul, N2_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs]
  norm_triangle x y := by
    rw [norm_def, norm_def, norm_def, toF_add]
    have := N2_add_le (toF_mem x).2 (toF_mem y).2
    calc Real.sqrt (N2 (toF x + toF y))
        ≤ Real.sqrt ((Real.sqrt (N2 (toF x)) + Real.sqrt (N2 (toF y))) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (by positivity)
  norm_eq_zero_iff x := by
    constructor
    · intro h
      apply JT_ext
      funext i
      have := coord_le x i
      rw [h] at this
      simpa using abs_nonpos_iff.1 this
    · rintro rfl
      rw [norm_def, toF_zero]
      exact Real.sqrt_eq_zero'.2 (le_of_eq N2_zero)

instance : NormedAddCommGroup JT := NormedAddCommGroup.ofCore coreJ
instance : NormedSpace ℝ JT := NormedSpace.ofCore coreJ


lemma P_tend {ι : Type*} {F : Filter ι} (g : ι → ℕ → ℝ) (y : ℕ → ℝ) : ∀ l : List ℕ,
    (∀ i ∈ l, Tendsto (fun j => g j i) F (𝓝 (y i))) → Tendsto (fun j => P (g j) l) F (𝓝 (P y l))
  | [] => fun _ => tendsto_const_nhds
  | [_] => fun _ => tendsto_const_nhds
  | a :: b :: t => fun h => by
    simp only [P_cc]
    exact (((h a (by simp)).sub (h b (by simp))).pow 2).add
      (P_tend g y (b :: t) fun i hi => h i (List.mem_cons_of_mem _ hi))

lemma V_tend {ι : Type*} {F : Filter ι} (g : ι → ℕ → ℝ) (y : ℕ → ℝ) (l : List ℕ)
    (h : ∀ i ∈ l, Tendsto (fun j => g j i) F (𝓝 (y i))) :
    Tendsto (fun j => V (g j) l) F (𝓝 (V y l)) := by
  cases l with
  | nil => exact tendsto_const_nhds
  | cons a t =>
    simp only [V_cons]
    refine (P_tend g y _ fun i hi => h i ?_).div_const 2
    simp only [List.mem_cons, List.mem_append] at hi ⊢; aesop

instance : CompleteSpace JT := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hc : ∀ i, CauchySeq fun n => toF (u n) i := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := coord_le (u m - u n) i
    rw [toF_sub, Pi.sub_apply, ← dist_eq_norm] at this
    rw [Real.dist_eq]; exact lt_of_le_of_lt this (hN m hm n hn)
  choose x hx using fun i => cauchySeq_tendsto_of_complete (hc i)
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, (∀ s : List ℕ, s.Pairwise (· < ·) →
      V (toF (u n) - x) s ≤ ε ^ 2) ∧ ∀ i, |toF (u n) i - x i| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ⟨fun s hs => ?_, fun i => ?_⟩⟩
    · have ht : Tendsto (fun m => V (toF (u n) - toF (u m)) s) atTop (𝓝 (V (toF (u n) - x) s)) :=
        V_tend (fun m => toF (u n) - toF (u m)) _ s fun i _ => tendsto_const_nhds.sub (hx i)
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have := V_le_norm (u n - u m) s hs
      rw [toF_sub] at this
      refine this.trans ?_
      have h2 := hN n hn m hm
      rw [dist_eq_norm] at h2
      exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    · have ht : Tendsto (fun m => |toF (u n) i - toF (u m) i|) atTop (𝓝 (|toF (u n) i - x i|)) :=
        (tendsto_const_nhds.sub (hx i)).abs
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have := coord_le (u n - u m) i
      rw [toF_sub, Pi.sub_apply] at this
      have h2 := hN n hn m hm
      rw [dist_eq_norm] at h2
      exact this.trans h2.le
  have hmem : x ∈ Jset := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N', hN'⟩ := key (ε / 2) (by positivity)
      have h0 := (toF_mem (u N')).1
      rw [Metric.tendsto_atTop] at h0
      obtain ⟨M, hM⟩ := h0 (ε / 2) (by positivity)
      refine ⟨M, fun i hi => ?_⟩
      have h1 := (hN' N' le_rfl).2 i
      have h2 := hM i hi
      rw [Real.dist_eq, sub_zero] at h2 ⊢
      have h3 := abs_sub (toF (u N') i) (toF (u N') i - x i)
      rw [sub_sub_cancel] at h3
      linarith
    · have hd : BV (toF (u N) - x) := bv_of_le (1 ^ 2) (hN N le_rfl).1
      have := bv_add (toF_mem (u N)).2 (bv_smul (-1) hd)
      convert this using 1
      funext i; simp
  refine ⟨mkJ x hmem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have : ‖u n - mkJ x hmem‖ ≤ ε / 2 :=
    norm_le_of (by positivity) fun s hs => by rw [toF_sub, toF_mkJ]; exact (hN n hn).1 s hs
  linarith


lemma mem_le_sum : ∀ (s : List ℕ) (a : ℕ), a ∈ s → a ≤ s.sum
  | [], _, h => absurd h (by simp)
  | b :: t, a, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := mem_le_sum t a h; omega

lemma sorted_snoc {s : List ℕ} (hs : s.Pairwise (· < ·)) {j : ℕ} (hj : s.sum < j) :
    (s ++ [j]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hs, by simp, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb; subst hb
  exact lt_of_le_of_lt (mem_le_sum s a ha) hj

lemma Wle {z : ℕ → ℝ} (hz : z ∈ Jset) (y : ℕ → ℝ) (s : List ℕ) (k : ℕ)
    (hs : s.Pairwise (· < ·)) (hk : k ∉ s) (hy : ∀ i ∈ s, y i = z i) (hyk : y k = 0) :
    V y (s ++ [k]) ≤ N2 z := by
  let g : ℕ → ℕ → ℝ := fun j i => if i = k then z j else z i
  have ht : Tendsto (fun j => V (g j) (s ++ [k])) atTop (𝓝 (V y (s ++ [k]))) := by
    refine V_tend g y _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp only [g, if_true, hyk]; exact hz.1
    · have : i ∈ s := by simp at hi; tauto
      simp only [g, hik, if_false, hy i this]; exact tendsto_const_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop s.sum] with j hj
  have e : V (g j) (s ++ [k]) = V z (s ++ [j]) := by
    have h1 := V_map z (fun i => if i = k then j else i) (s ++ [k])
    have e2 : (s ++ [k]).map (fun i => if i = k then j else i) = s ++ [j] := by
      simp only [List.map_append, List.map_cons, List.map_nil, if_true]
      congr 1
      conv_rhs => rw [← List.map_id s]
      apply List.map_congr_left
      intro i hi
      have : i ≠ k := fun h => hk (h ▸ hi)
      simp [this]
    rw [e2] at h1
    rw [← h1]
    apply V_congr; intro i _; by_cases h : i = k <;> simp [g, h]
  rw [e]; exact le_N2 hz.2 _ (sorted_snoc hs hj)

lemma split_at (m : ℕ) : ∀ s : List ℕ, s.Pairwise (· < ·) →
    ∃ A B, s = A ++ B ∧ (∀ a ∈ A, a < m) ∧ (∀ b ∈ B, m ≤ b)
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | c :: t, h => by
    rw [List.pairwise_cons] at h
    by_cases hc : c < m
    · obtain ⟨A, B, rfl, hA, hB⟩ := split_at m t h.2
      refine ⟨c :: A, B, rfl, ?_, hB⟩
      intro a ha; simp only [List.mem_cons] at ha; rcases ha with rfl | ha
      · exact hc
      · exact hA a ha
    · refine ⟨[], c :: t, rfl, by simp, ?_⟩
      intro b hb; simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · have := h.1 b hb; omega

lemma V_drop_tail (y : ℕ → ℝ) (A : List ℕ) (b : ℕ) (B : List ℕ) (h : ∀ i ∈ B, y i = y b) :
    V y (A ++ b :: B) = V y (A ++ [b]) := by
  rw [V_rot, V_rot y A [b]]
  simp only [List.cons_append, List.nil_append, V_cons]
  rw [List.append_assoc, P_const_run y b _ B h]

lemma V_drop_head (y : ℕ → ℝ) (a : ℕ) (A B : List ℕ) (h : ∀ i ∈ A, y i = y a) :
    V y (a :: (A ++ B)) = V y (a :: B) := by
  simp only [V_cons, List.append_assoc]
  rw [P_const_run y a _ A h]

/-- truncation -/
def trunc (m : ℕ) (z : ℕ → ℝ) : ℕ → ℝ := fun i => if i < m then z i else 0
/-- tail -/
def tail (m : ℕ) (z : ℕ → ℝ) : ℕ → ℝ := fun i => if i < m then 0 else z i

lemma V_trunc_le {z : ℕ → ℝ} (hz : z ∈ Jset) (m : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·)) :
    V (trunc m z) s ≤ N2 z := by
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at m s hs
  have hs' := List.pairwise_append.1 hs
  cases B with
  | nil =>
    rw [List.append_nil, V_congr _ z A (fun i hi => by simp [trunc, hA i hi])]
    exact le_N2 hz.2 A hs'.1
  | cons b B' =>
    have hb := hB b (by simp)
    rw [V_drop_tail _ A b B' (fun i hi => by
      simp [trunc, not_lt.2 (hB i (by simp [hi])), not_lt.2 hb])]
    exact Wle hz _ A b hs'.1 (fun h => absurd (hA b h) (not_lt.2 hb))
      (fun i hi => by simp [trunc, hA i hi]) (by simp [trunc, not_lt.2 hb])

lemma V_tail_le {z : ℕ → ℝ} (hz : z ∈ Jset) (m : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·)) :
    V (tail m z) s ≤ N2 z := by
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at m s hs
  have hs' := List.pairwise_append.1 hs
  cases A with
  | nil =>
    rw [List.nil_append, V_congr _ z B (fun i hi => by simp [tail, not_lt.2 (hB i hi)])]
    exact le_N2 hz.2 B hs'.2.1
  | cons a A' =>
    have ha := hA a (by simp)
    rw [List.cons_append, V_drop_head _ a A' B (fun i hi => by
      simp [tail, hA i (by simp [hi]), ha])]
    rw [show a :: B = [a] ++ B from rfl, V_rot]
    exact Wle hz _ B a hs'.2.1 (fun h => absurd (hB a h) (not_le.2 ha))
      (fun i hi => by simp [tail, not_lt.2 (hB i hi)]) (by simp [tail, ha])

lemma V_shift_le {z : ℕ → ℝ} (hz : z ∈ Jset) (s : List ℕ) (hs : s.Pairwise (· < ·)) :
    V (fun i => z (i + 1)) s ≤ N2 z := by
  rw [V_map z (fun i => i + 1)]
  exact le_N2 hz.2 _ (hs.map _ fun a b h => by omega)

lemma trunc_mem {z : ℕ → ℝ} (hz : z ∈ Jset) (m : ℕ) : trunc m z ∈ Jset := by
  refine ⟨tendsto_const_nhds.congr' ?_, bv_of_le _ (V_trunc_le hz m)⟩
  filter_upwards [eventually_ge_atTop m] with i hi
  simp [trunc, not_lt.2 hi]

lemma tail_mem {z : ℕ → ℝ} (hz : z ∈ Jset) (m : ℕ) : tail m z ∈ Jset := by
  refine ⟨hz.1.congr' ?_, bv_of_le _ (V_tail_le hz m)⟩
  filter_upwards [eventually_ge_atTop m] with i hi
  simp [tail, not_lt.2 hi]

lemma shift_mem {z : ℕ → ℝ} (hz : z ∈ Jset) : (fun i => z (i + 1)) ∈ Jset :=
  ⟨hz.1.comp (tendsto_add_atTop_nat 1), bv_of_le _ (V_shift_le hz)⟩

/-- an operator from a linear map preserving the space and not increasing N2 -/
def mkOp (f : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hmem : ∀ z ∈ Jset, f z ∈ Jset)
    (hb : ∀ z ∈ Jset, ∀ s : List ℕ, s.Pairwise (· < ·) → V (f z) s ≤ N2 z) : JT →L[ℝ] JT :=
  LinearMap.mkContinuous
    { toFun := fun x => mkJ (f (toF x)) (hmem _ (toF_mem x))
      map_add' := fun x y => JT_ext (by simp)
      map_smul' := fun c x => JT_ext (by simp) } 1
    (fun x => by
      rw [one_mul]
      refine norm_le_of (norm_nonneg x) fun s hs => (hb _ (toF_mem x) s hs).trans ?_
      rw [norm_def, Real.sq_sqrt (N2_nonneg _)])

lemma toF_mkOp (f : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hmem) (hb) (x : JT) :
    toF (mkOp f hmem hb x) = f (toF x) := rfl

lemma norm_mkOp_le (f : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (hmem) (hb) (x : JT) :
    ‖mkOp f hmem hb x‖ ≤ ‖x‖ :=
  norm_le_of (norm_nonneg x) fun s hs => (hb _ (toF_mem x) s hs).trans
    (by rw [norm_def, Real.sq_sqrt (N2_nonneg _)])

def truncL (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := trunc m
  map_add' x y := by funext i; simp only [trunc, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext i; simp only [trunc, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def tailL (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := tail m
  map_add' x y := by funext i; simp only [tail, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext i; simp only [tail, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def shiftL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun z := fun i => z (i + 1)
  map_add' x y := rfl
  map_smul' c x := rfl

def Pop (m : ℕ) : JT →L[ℝ] JT := mkOp (truncL m) (fun z hz => trunc_mem hz m) (fun z hz => V_trunc_le hz m)
def Qop (m : ℕ) : JT →L[ℝ] JT := mkOp (tailL m) (fun z hz => tail_mem hz m) (fun z hz => V_tail_le hz m)
def Sop : JT →L[ℝ] JT := mkOp shiftL (fun z hz => shift_mem hz) (fun z hz => V_shift_le hz)

lemma toF_Pop (m : ℕ) (x : JT) : toF (Pop m x) = trunc m (toF x) := rfl
lemma toF_Qop (m : ℕ) (x : JT) : toF (Qop m x) = tail m (toF x) := rfl
lemma toF_Sop (x : JT) : toF (Sop x) = fun i => toF x (i + 1) := rfl
lemma norm_Pop (m : ℕ) (x : JT) : ‖Pop m x‖ ≤ ‖x‖ := norm_mkOp_le _ _ _ x
lemma norm_Qop (m : ℕ) (x : JT) : ‖Qop m x‖ ≤ ‖x‖ := norm_mkOp_le _ _ _ x
lemma norm_Sop (x : JT) : ‖Sop x‖ ≤ ‖x‖ := norm_mkOp_le _ _ _ x

lemma P_add_Q (m : ℕ) (x : JT) : Pop m x + Qop m x = x := by
  apply JT_ext; funext i
  simp only [toF_add, toF_Pop, toF_Qop, Pi.add_apply, trunc, tail]
  split_ifs <;> simp

/-- coordinate functional -/
def coordL (i : ℕ) : StrongDual ℝ JT :=
  LinearMap.mkContinuous
    { toFun := fun x => toF x i
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp } 1
    (fun x => by rw [one_mul, Real.norm_eq_abs]; exact coord_le x i)

lemma coordL_apply (i : ℕ) (x : JT) : coordL i x = toF x i := rfl


lemma norm_sq_le_of {x : JT} {c : ℝ} (h : ∀ s : List ℕ, s.Pairwise (· < ·) → V (toF x) s ≤ c) :
    ‖x‖ ^ 2 ≤ c := by
  rw [norm_def, Real.sq_sqrt (N2_nonneg _)]; exact N2_le h

lemma P_const (c : ℝ) : ∀ l : List ℕ, P (fun _ => c) l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by rw [P_cc, P_const c (b :: t)]; ring

/-- indicator of [0, m) -/
def ind (m : ℕ) : ℕ → ℝ := fun i => if i < m then 1 else 0

lemma V_ind_le (m : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·)) : V (ind m) s ≤ 1 := by
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at m s hs
  cases B with
  | nil =>
    rw [List.append_nil, V_congr _ (fun _ => 1) A (fun i hi => by simp [ind, hA i hi])]
    cases A with
    | nil => simp [V_nil]
    | cons a t => simp [V_cons, P_const]
  | cons b B' =>
    have hb := hB b (by simp)
    rw [V_drop_tail _ A b B' (fun i hi => by
      simp [ind, not_lt.2 (hB i (by simp [hi])), not_lt.2 hb])]
    cases A with
    | nil => simp [V_cons, P_cc, P_single]
    | cons a A' =>
      have ha := hA a (by simp)
      rw [List.cons_append, V_drop_head _ a A' [b] (fun i hi => by
        simp [ind, hA i (by simp [hi]), ha]), V_pair]
      simp [ind, ha, not_lt.2 hb]

lemma ind_mem (m : ℕ) : ind m ∈ Jset := by
  refine ⟨tendsto_const_nhds.congr' ?_, bv_of_le 1 (V_ind_le m)⟩
  filter_upwards [eventually_ge_atTop m] with i hi
  simp [ind, not_lt.2 hi]

def indJ (m : ℕ) : JT := mkJ (ind m) (ind_mem m)

lemma norm_indJ (m : ℕ) : ‖indJ m‖ ≤ 1 :=
  norm_le_of zero_le_one fun s hs => by rw [one_pow]; exact V_ind_le m s hs

/-- unit vectors -/
def eJ (i : ℕ) : JT := indJ (i + 1) - indJ i

lemma toF_eJ (i j : ℕ) : toF (eJ i) j = if j = i then 1 else 0 := by
  simp only [eJ, indJ, toF_sub, toF_mkJ, Pi.sub_apply, ind]
  split_ifs <;> (try norm_num) <;> omega

lemma P_snoc_le (y : ℕ → ℝ) (k : ℕ) (M : ℝ) (hM : 0 ≤ M) : ∀ l : List ℕ,
    (∀ i ∈ l, y i ^ 2 ≤ M) → P y (l ++ [k]) ≤ P y l + 2 * y k ^ 2 + 2 * M
  | [] => fun _ => by simp only [List.nil_append, P_single, P_nil]; nlinarith [sq_nonneg (y k)]
  | [a] => fun h => by
    simp only [List.cons_append, List.nil_append, P_cc, P_single]
    have := h a (by simp); nlinarith [sq_nonneg (y a + y k)]
  | a :: b :: t => fun h => by
    have := P_snoc_le y k M hM (b :: t) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.cons_append] at this ⊢
    rw [P_cc, P_cc]
    linarith

lemma V_le_P (y : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (l : List ℕ) (h : ∀ i ∈ l, y i ^ 2 ≤ M) :
    V y l ≤ (P y l + 4 * M) / 2 := by
  cases l with
  | nil => simp [V_nil, P_nil]; linarith
  | cons a t =>
    rw [V_cons]
    have h1 := P_snoc_le y a M hM (a :: t) h
    simp only [List.cons_append] at h1
    have h2 := h a (by simp)
    linarith

lemma V_cons0_le (y : ℕ → ℝ) (k : ℕ) (hk : y k = 0) (M : ℝ) (hM : 0 ≤ M) (l : List ℕ)
    (h : ∀ i ∈ l, y i ^ 2 ≤ M) : V y (k :: l) ≤ (P y l + 3 * M) / 2 := by
  cases l with
  | nil => simp [V_cons, P_cc, P_single, hk, P_nil]; linarith
  | cons a t =>
    rw [V_cons]
    simp only [List.cons_append]
    rw [P_cc]
    have h1 := P_snoc_le y k M hM (a :: t) h
    simp only [List.cons_append] at h1
    have h2 := h a (by simp)
    rw [hk] at h1 ⊢
    nlinarith

lemma P_snoc_ge (y : ℕ → ℝ) (c : ℕ) : ∀ l : List ℕ, P y l ≤ P y (l ++ [c])
  | [] => le_refl _
  | [a] => by simp [P_cc, P_single]; positivity
  | a :: b :: t => by
    have := P_snoc_ge y c (b :: t)
    simp only [List.cons_append] at this ⊢
    rw [P_cc, P_cc]; linarith

lemma P_append_ge (y : ℕ → ℝ) (l1 l2 : List ℕ) : P y l1 + P y l2 ≤ P y (l1 ++ l2) := by
  cases l2 with
  | nil => simp [P_nil]
  | cons c l2 => rw [P_split]; have := P_snoc_ge y c l1; linarith

lemma P_le_2V (y : ℕ → ℝ) (l : List ℕ) : P y l ≤ 2 * V y l := by
  cases l with
  | nil => simp [P_nil, V_nil]
  | cons a t =>
    rw [V_cons]; have := P_snoc_ge y a (a :: t); simp only [List.cons_append] at this; linarith

lemma tailvar {y : ℕ → ℝ} (C : ℝ) (hC : ∀ s : List ℕ, s.Pairwise (· < ·) → P y s ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ s : List ℕ, s.Pairwise (· < ·) → (∀ b ∈ s, m ≤ b) → P y s ≤ ε := by
  have hbdd : BddAbove (Set.range fun s : SL => P y s.1) :=
    ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s.1 s.2⟩
  obtain ⟨s0, hs0⟩ := exists_lt_of_lt_ciSup
    (show (⨆ s : SL, P y s.1) - ε < ⨆ s : SL, P y s.1 by linarith)
  refine ⟨s0.1.sum + 1, fun s hs hm => ?_⟩
  have hsort : (s0.1 ++ s).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨s0.2, hs, fun a ha b hb => ?_⟩
    have := mem_le_sum _ a ha; have := hm b hb; omega
  have h1 := P_append_ge y s0.1 s
  have h2 : P y (s0.1 ++ s) ≤ ⨆ s : SL, P y s.1 := le_ciSup hbdd (⟨_, hsort⟩ : SL)
  linarith

lemma basis_tail (x : JT) {ε : ℝ} (hε : 0 < ε) : ∃ M, ∀ m ≥ M, ‖Qop m x‖ ≤ ε := by
  have hz := toF_mem x
  set z := toF x
  set δ := ε ^ 2 / 3 with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨m1, hm1⟩ := tailvar (2 * N2 z)
    (fun s hs => (P_le_2V z s).trans (by linarith [le_N2 hz.2 s hs])) hδp
  have hz2 : Tendsto (fun i => z i ^ 2) atTop (𝓝 0) := by simpa using hz.1.pow 2
  obtain ⟨m2, hm2⟩ := eventually_atTop.1 ((tendsto_order.1 hz2).2 δ hδp)
  refine ⟨max m1 m2, fun m hm => ?_⟩
  refine norm_le_of hε.le fun s hs => ?_
  rw [toF_Qop]
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at m s hs
  have hs' := List.pairwise_append.1 hs
  have hBm1 : ∀ b ∈ B, m1 ≤ b := fun b hb => le_trans (le_of_max_le_left hm) (hB b hb)
  have hBm2 : ∀ b ∈ B, z b ^ 2 ≤ δ := fun b hb =>
    (hm2 b (le_trans (le_of_max_le_right hm) (hB b hb))).le
  have hPB : P (tail m z) B = P z B :=
    P_congr _ _ B fun i hi => by simp [tail, not_lt.2 (hB i hi)]
  have hPB' : P z B ≤ δ := hm1 B hs'.2.1 hBm1
  have hyB : ∀ i ∈ B, (tail m z) i ^ 2 ≤ δ := fun i hi => by
    simp only [tail, not_lt.2 (hB i hi), if_false]; exact hBm2 i hi
  have hsq := sq_nonneg ε
  cases A with
  | nil =>
    rw [List.nil_append]
    have := V_le_P (tail m z) δ hδp.le B hyB
    linarith
  | cons a A' =>
    have ha := hA a (by simp)
    rw [List.cons_append, V_drop_head _ a A' B (fun i hi => by
      simp [tail, hA i (by simp [hi]), ha])]
    have := V_cons0_le (tail m z) a (by simp [tail, ha]) δ hδp.le B hyB
    linarith


lemma P_snoc_eq (f : ℕ → ℝ) (L : List ℕ) (c k : ℕ) :
    P f (L ++ [c] ++ [k]) = P f (L ++ [c]) + (f c - f k) ^ 2 := by
  rw [List.append_assoc, show [c] ++ [k] = c :: [k] from rfl, P_split]
  simp [P_cc, P_single]

lemma V_two (f : ℕ → ℝ) (a c b d : ℕ) (A' A0 B' B0 : List ℕ) (hA : a :: A' = A0 ++ [c])
    (hB : b :: B' = B0 ++ [d]) :
    2 * V f ((a :: A') ++ (b :: B')) =
      P f (a :: A') + (f c - f b) ^ 2 + P f (b :: B') + (f d - f a) ^ 2 := by
  have e0 : V f ((a :: A') ++ (b :: B')) = P f ((a :: A') ++ b :: (B' ++ [a])) / 2 := by
    simp [V_cons]
  have e1 := P_split f b (B' ++ [a]) (a :: A')
  have e2 : P f ((a :: A') ++ [b]) = P f (a :: A') + (f c - f b) ^ 2 := by
    rw [hA]; exact P_snoc_eq f A0 c b
  have e3 : P f (b :: (B' ++ [a])) = P f (b :: B') + (f d - f a) ^ 2 := by
    rw [← List.cons_append, hB]; exact P_snoc_eq f B0 d a
  rw [e0, e1, e2, e3]; ring

lemma neg_mul_le' (p q Mp Mq : ℝ) (hp : |p| ≤ Mp) (hq : |q| ≤ Mq) : -(p * q) ≤ Mp * Mq :=
  calc -(p * q) ≤ |p * q| := neg_le_abs _
    _ = |p| * |q| := abs_mul _ _
    _ ≤ Mp * Mq := mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

lemma block (x y : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hx : ∀ i, n ≤ i → x i = 0)
    (hy : ∀ i, i < n → y i = 0) (Mx My : ℝ) (hMx : ∀ i, |x i| ≤ Mx) (hMy : ∀ i, |y i| ≤ My)
    (cx cy : ℝ) (hcx : ∀ s : List ℕ, s.Pairwise (· < ·) → V x s ≤ cx)
    (hcy : ∀ s : List ℕ, s.Pairwise (· < ·) → V y s ≤ cy) :
    ∀ s : List ℕ, s.Pairwise (· < ·) → V (x + y) s ≤ cx + cy + 2 * Mx * My := by
  intro s hs
  have cx0 : 0 ≤ cx := (V_nonneg x []).trans (hcx [] List.Pairwise.nil)
  have cy0 : 0 ≤ cy := (V_nonneg y []).trans (hcy [] List.Pairwise.nil)
  have Mx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0)
  have My0 : 0 ≤ My := (abs_nonneg _).trans (hMy 0)
  have hMM : 0 ≤ 2 * Mx * My := by positivity
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at n s hs
  have hs' := List.pairwise_append.1 hs
  have hxyA : ∀ i ∈ A, (x + y) i = x i := fun i hi => by simp [hy i (hA i hi)]
  have hxyB : ∀ i ∈ B, (x + y) i = y i := fun i hi => by simp [hx i (hB i hi)]
  cases B with
  | nil =>
    rw [List.append_nil, V_congr _ _ A hxyA]
    have := hcx A hs'.1; linarith
  | cons b B' =>
    cases A with
    | nil =>
      rw [List.nil_append, V_congr _ _ _ hxyB]
      have := hcy _ hs'.2.1; linarith
    | cons a A' =>
      obtain ⟨A0, c, hAc⟩ : ∃ A0 c, a :: A' = A0 ++ [c] :=
        (List.eq_nil_or_concat' (a :: A')).resolve_left (by simp)
      obtain ⟨B0, d, hBd⟩ : ∃ B0 d, b :: B' = B0 ++ [d] :=
        (List.eq_nil_or_concat' (b :: B')).resolve_left (by simp)
      have hcA : c ∈ a :: A' := by rw [hAc]; simp
      have hdB : d ∈ b :: B' := by rw [hBd]; simp
      have h1 := V_two (x + y) a c b d A' A0 B' B0 hAc hBd
      have h2 := V_two x a c n n A' A0 [] [] hAc rfl
      have h3 := V_two y 0 0 b d [] [] B' B0 rfl hBd
      have hsx : ((a :: A') ++ [n]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hs'.1, by simp, fun i hi j hj => ?_⟩
        simp only [List.mem_singleton] at hj; subst hj; exact hA i hi
      have hsy : ([0] ++ (b :: B')).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨by simp, hs'.2.1, fun i hi j hj => ?_⟩
        simp only [List.mem_singleton] at hi; subst hi; have := hB j hj; omega
      have h4 := hcx _ hsx
      have h5 := hcy _ hsy
      rw [P_congr _ _ _ hxyA, P_congr _ _ _ hxyB, hxyA a (by simp), hxyA c hcA,
        hxyB b (by simp), hxyB d hdB] at h1
      rw [hx n le_rfl] at h2
      rw [hy 0 hn] at h3
      simp only [P_single] at h2 h3
      have k1 := neg_mul_le' (x c) (y b) Mx My (hMx c) (hMy b)
      have k2 := neg_mul_le' (y d) (x a) My Mx (hMy d) (hMx a)
      nlinarith


lemma step (f : StrongDual ℝ JT) {ε : ℝ} (hε : 0 < ε) (m : ℕ) (z : JT)
    (hz : ε * ‖z‖ < |f (Qop m z)|) :
    ∃ k, m < k ∧ ∃ u : JT, ‖u‖ ≤ 1 ∧ ε < f u ∧ (∀ i, i < m → toF u i = 0) ∧
      (∀ i, k ≤ i → toF u i = 0) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set q := f (Qop m z) with hqdef
  have hq : 0 < |q| := lt_of_le_of_lt (by positivity) hz
  set z' := (q / (|q| * ‖z‖)) • z with hz'
  have hz'n : ‖z'‖ = 1 := by
    rw [hz', norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_of_pos hn]
    field_simp
  have hfz' : f (Qop m z') = |q| / ‖z‖ := by
    rw [hz', map_smul, map_smul, smul_eq_mul, ← hqdef]
    field_simp
    rw [sq_abs]
  have hgt : ε < f (Qop m z') := by rw [hfz', lt_div_iff₀ hn]; linarith
  set w := Qop m z' with hw
  have hδ : 0 < f w - ε := by linarith
  have hfn := norm_nonneg f
  obtain ⟨K, hK⟩ := basis_tail w (ε := (f w - ε) / (‖f‖ + 1)) (by positivity)
  refine ⟨max K (m + 1), by omega, Pop (max K (m + 1)) w,
    (norm_Pop _ w).trans ((norm_Qop m z').trans hz'n.le), ?_, ?_, ?_⟩
  · have hsplit := P_add_Q (max K (m + 1)) w
    have hQ := hK (max K (m + 1)) (le_max_left _ _)
    have hfQ : |f (Qop (max K (m + 1)) w)| ≤ ‖f‖ * ‖Qop (max K (m + 1)) w‖ := f.le_opNorm _
    have e : f (Pop (max K (m + 1)) w) = f w - f (Qop (max K (m + 1)) w) := by
      have := congrArg f hsplit; rw [map_add] at this; linarith
    rw [e]
    have h1 : ‖f‖ * ‖Qop (max K (m + 1)) w‖ ≤ ‖f‖ * ((f w - ε) / (‖f‖ + 1)) :=
      mul_le_mul_of_nonneg_left hQ hfn
    have h2 : ‖f‖ * ((f w - ε) / (‖f‖ + 1)) < f w - ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    have := le_abs_self (f (Qop (max K (m + 1)) w))
    linarith
  · intro i hi
    simp [hw, toF_Pop, toF_Qop, trunc, tail, hi]
  · intro i hi
    have : ¬ i < max K (m + 1) := not_lt.2 hi
    simp [toF_Pop, trunc, this]

theorem shrink (f : StrongDual ℝ JT) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ z : JT, |f (Qop m z)| ≤ ε * ‖z‖ := by
  by_contra hcon
  push_neg at hcon
  have st : ∀ m, ∃ k, m < k ∧ ∃ u : JT, ‖u‖ ≤ 1 ∧ ε < f u ∧ (∀ i, i < m → toF u i = 0) ∧
      (∀ i, k ≤ i → toF u i = 0) := fun m => by
    obtain ⟨z, hz⟩ := hcon m; exact step f hε m z hz
  choose K hK U hU1 hU2 hU3 hU4 using st
  let ms : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 1 (fun _ p => K p) j
  have ms_succ : ∀ j, ms (j + 1) = K (ms j) := fun j => rfl
  have ms_pos : ∀ j, 0 < ms j := by
    intro j
    induction j with
    | zero => exact one_pos
    | succ j ih => rw [ms_succ]; exact lt_trans ih (hK _)
  let T : ℕ → JT := fun N => ∑ j ∈ Finset.range N, U (ms j)
  have key : ∀ N : ℕ, (∀ i, ms N ≤ i → toF (T N) i = 0) ∧ (∀ i, |toF (T N) i| ≤ 1) ∧
      ‖T N‖ ^ 2 ≤ 3 * N ∧ N * ε ≤ f (T N) := by
    intro N
    induction N with
    | zero => simp [T]
    | succ N ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hT : T (N + 1) = T N + U (ms N) := Finset.sum_range_succ _ _
      have hu1 := hU1 (ms N)
      have hu3 := hU3 (ms N)
      have hu4 := hU4 (ms N)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [ms_succ] at hi
        rw [hT, toF_add, Pi.add_apply, h1 i (le_trans (le_of_lt (hK _)) hi), hu4 i hi, add_zero]
      · intro i
        rw [hT, toF_add, Pi.add_apply]
        by_cases hi : i < ms N
        · rw [hu3 i hi, add_zero]; exact h2 i
        · rw [h1 i (not_lt.1 hi), zero_add]; exact (coord_le _ i).trans hu1
      · have hb := block (toF (T N)) (toF (U (ms N))) (ms N) (ms_pos N) h1 hu3 1 1 h2
          (fun i => (coord_le _ i).trans hu1) (‖T N‖ ^ 2) 1 (V_le_norm _)
          (fun s hs => (V_le_norm _ s hs).trans (by nlinarith [norm_nonneg (U (ms N))]))
        rw [hT]
        refine (norm_sq_le_of (fun s hs => by rw [toF_add]; exact hb s hs)).trans ?_
        push_cast; linarith
      · rw [hT, map_add]; push_cast; linarith [hU2 (ms N)]
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * ‖f‖ ^ 2 / ε ^ 2)
  obtain ⟨_, _, h3, h4⟩ := key N
  have h5 : f (T N) ≤ ‖f‖ * ‖T N‖ := (le_abs_self _).trans (f.le_opNorm _)
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have h6 : ((N:ℝ) * ε) ^ 2 ≤ ‖f‖ ^ 2 * (3 * N) := by
    have : 0 ≤ (N:ℝ) * ε := by positivity
    calc ((N:ℝ) * ε) ^ 2 ≤ (‖f‖ * ‖T N‖) ^ 2 := pow_le_pow_left₀ this (h4.trans h5) 2
      _ = ‖f‖ ^ 2 * ‖T N‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith [mul_lt_mul_of_pos_left hN hNpos]


lemma indJ_trunc (k m : ℕ) (h : k ≤ m) : Pop k (indJ m) = indJ k := by
  apply JT_ext; funext i
  simp only [toF_Pop, indJ, toF_mkJ, trunc, ind]
  split_ifs <;> first | rfl | omega

lemma ind_cauchy (f : StrongDual ℝ JT) : CauchySeq fun m => f (indJ m) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := shrink f (ε := ε / 2) (by positivity)
  refine ⟨k, fun m hm => ?_⟩
  have h1 := congrArg f (P_add_Q k (indJ m))
  rw [map_add, indJ_trunc k m hm] at h1
  have h2 := hk (indJ m)
  have h3 := norm_indJ m
  rw [Real.dist_eq]
  have : f (indJ m) - f (indJ k) = f (Qop k (indJ m)) := by linarith
  rw [this]
  calc _ ≤ ε / 2 * ‖indJ m‖ := h2
    _ ≤ ε / 2 * 1 := by gcongr
    _ < ε := by linarith

def psiF (f : StrongDual ℝ JT) : ℝ := limUnder atTop fun m => f (indJ m)

lemma psiF_tendsto (f : StrongDual ℝ JT) : Tendsto (fun m => f (indJ m)) atTop (𝓝 (psiF f)) :=
  (ind_cauchy f).tendsto_limUnder

def psi : StrongDual ℝ (StrongDual ℝ JT) :=
  LinearMap.mkContinuous
    { toFun := psiF
      map_add' := fun f g =>
        tendsto_nhds_unique (psiF_tendsto (f + g)) ((psiF_tendsto f).add (psiF_tendsto g))
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (psiF_tendsto (c • f)) ((psiF_tendsto f).const_mul c) } 1
    (fun f => by
      rw [one_mul, Real.norm_eq_abs]
      refine le_of_tendsto (psiF_tendsto f).abs (Eventually.of_forall fun m => ?_)
      calc |f (indJ m)| ≤ ‖f‖ * ‖indJ m‖ := f.le_opNorm _
        _ ≤ ‖f‖ * 1 := by gcongr; exact norm_indJ m
        _ = ‖f‖ := mul_one _)

lemma psi_apply (f : StrongDual ℝ JT) : psi f = psiF f := rfl

lemma psi_coord (i : ℕ) : psi (coordL i) = 1 := by
  refine tendsto_nhds_unique (psiF_tendsto (coordL i)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop i] with m hm
  simp [coordL_apply, indJ, ind, hm]

def Phi : JT →L[ℝ] StrongDual ℝ (StrongDual ℝ JT) :=
  (NormedSpace.inclusionInDoubleDual ℝ JT).comp Sop - (coordL 0).smulRight psi

lemma Phi_apply (x : JT) (f : StrongDual ℝ JT) : Phi x f = f (Sop x) - toF x 0 * psi f := rfl

def gk (k : ℕ) (i : ℕ) : ℕ := if i < k then i + 1 else 0

def wk (k : ℕ) (x : JT) : JT := Pop k (Sop x) - toF x 0 • indJ k

lemma toF_wk (k : ℕ) (x : JT) : toF (wk k x) = fun i => toF x (gk k i) + (-toF x 0) := by
  funext i
  simp only [wk, toF_sub, toF_smul, toF_Pop, toF_Sop, indJ, toF_mkJ, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, trunc, ind, gk]
  split_ifs <;> ring

lemma V_wk (k : ℕ) (x : JT) (s : List ℕ) : V (toF (wk k x)) s = V (toF x) (s.map (gk k)) := by
  rw [toF_wk, V_trans (fun i => toF x (gk k i)), V_map]

lemma norm_wk (k : ℕ) (x : JT) : ‖wk k x‖ ≤ ‖x‖ := by
  refine norm_le_of (norm_nonneg x) fun s hs => ?_
  rw [norm_def, Real.sq_sqrt (N2_nonneg _)]
  have hx := toF_mem x
  obtain ⟨A, B, rfl, hA, hB⟩ := split_at k s hs
  have hs' := List.pairwise_append.1 hs
  have hmapA : A.map (gk k) = A.map (· + 1) :=
    List.map_congr_left fun i hi => by simp [gk, hA i hi]
  have hsA : (A.map (· + 1)).Pairwise (· < ·) := hs'.1.map _ fun a b h => by omega
  cases B with
  | nil =>
    rw [List.append_nil, V_wk, hmapA]; exact le_N2 hx.2 _ hsA
  | cons b B' =>
    have hb := hB b (by simp)
    rw [V_drop_tail _ A b B' (fun i hi => by
      rw [toF_wk]; simp [gk, not_lt.2 (hB i (by simp [hi])), not_lt.2 hb])]
    rw [V_wk, List.map_append, hmapA, List.map_singleton,
      show gk k b = 0 by simp [gk, not_lt.2 hb], V_rot]
    refine le_N2 hx.2 _ ?_
    rw [List.pairwise_append]
    refine ⟨by simp, hsA, fun i hi j hj => ?_⟩
    simp only [List.mem_singleton] at hi; subst hi
    simp only [List.mem_map] at hj; obtain ⟨a, _, rfl⟩ := hj; omega

lemma Pop_tendsto (y : JT) : Tendsto (fun k => Pop k y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := basis_tail y (ε := ε / 2) (by positivity)
  refine ⟨M, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have : Pop k y - y = -Qop k y := by
    calc Pop k y - y = Pop k y - (Pop k y + Qop k y) := by rw [P_add_Q]
      _ = -Qop k y := by abel
  rw [this, norm_neg]; linarith [hM k hk]

lemma Phi_lim (x : JT) (f : StrongDual ℝ JT) :
    Tendsto (fun k => f (wk k x)) atTop (𝓝 (Phi x f)) := by
  rw [Phi_apply, psi_apply]
  have h1 := (f.continuous.tendsto _).comp (Pop_tendsto (Sop x))
  have h2 := (psiF_tendsto f).const_mul (toF x 0)
  refine (h1.sub h2).congr fun k => ?_
  simp [wk, map_sub, map_smul]

lemma Phi_le (x : JT) : ‖Phi x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun f => ?_
  rw [Real.norm_eq_abs]
  refine le_of_tendsto (Phi_lim x f).abs (Eventually.of_forall fun k => ?_)
  calc |f (wk k x)| ≤ ‖f‖ * ‖wk k x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * ‖x‖ := by gcongr; exact norm_wk k x
    _ = ‖x‖ * ‖f‖ := mul_comm _ _

lemma Pop_opNorm (m : ℕ) : ‖Pop m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact norm_Pop m x

lemma Pop_wk (m k : ℕ) (x : JT) (h : m ≤ k) : Pop m (wk k x) = wk m x := by
  apply JT_ext; funext i
  rw [toF_Pop, toF_wk, toF_wk]
  simp only [trunc, gk]
  split_ifs <;> first | (exfalso; omega) | ring

lemma wk_le_Phi (m : ℕ) (x : JT) : ‖wk m x‖ ≤ ‖Phi x‖ := by
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ (wk m x)
  have hf : ‖g.comp (Pop m)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [Pop_opNorm m, norm_nonneg g, norm_nonneg (Pop m)])
  have hlim : Phi x (g.comp (Pop m)) = g (wk m x) := by
    refine tendsto_nhds_unique (Phi_lim x _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with k hk
    simp [Pop_wk m k x hk]
  have h1 := (Phi x).le_opNorm (g.comp (Pop m))
  rw [hlim, hg2] at h1
  have h2 : ‖Phi x‖ * ‖g.comp (Pop m)‖ ≤ ‖Phi x‖ := by
    nlinarith [norm_nonneg (Phi x), norm_nonneg (g.comp (Pop m))]
  simpa using h1.trans h2

lemma reindex (y z : ℕ → ℝ) (k : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·)) (hk : s.sum < k)
    (h0 : y 0 = z k) (hpos : ∀ j, 1 ≤ j → j ≤ k → y j = z (j - 1)) :
    ∃ s' : List ℕ, s'.Pairwise (· < ·) ∧ V y s = V z s' := by
  let h : ℕ → ℕ := fun j => if j = 0 then k else j - 1
  have hyz : ∀ j, j ≤ k → y j = z (h j) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [h, h0]
    · simp only [h, hj0, if_false]; exact hpos j (by omega) hj
  have hle : ∀ j ∈ s, j < k := fun j hj => lt_of_le_of_lt (mem_le_sum s j hj) hk
  cases s with
  | nil => exact ⟨[], List.Pairwise.nil, rfl⟩
  | cons a t =>
    have ht := List.pairwise_cons.1 hs
    by_cases ha : a = 0
    · subst ha
      refine ⟨t.map h ++ [k], ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨?_, by simp, ?_⟩
        · rw [List.pairwise_map]
          refine ht.2.imp_of_mem fun {i j} hi hj hij => ?_
          have := ht.1 i hi; have := ht.1 j hj; simp only [h]; split_ifs <;> omega
        · intro i hi j hj
          simp only [List.mem_singleton] at hj; subst hj
          simp only [List.mem_map] at hi; obtain ⟨b, hb, rfl⟩ := hi
          have := ht.1 b hb; have := hle b (by simp [hb]); simp only [h]; split_ifs <;> omega
      · rw [show (0 :: t) = [0] ++ t from rfl, V_rot, V_congr y (fun i => z (h i)) _ ?_, V_map]
        · simp [h]
        · intro j hj
          refine hyz j (le_of_lt (hle j ?_))
          simp only [List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | hj
          · exact List.mem_cons_of_mem _ hj
          · subst hj; simp
    · refine ⟨(a :: t).map h, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine hs.imp_of_mem fun {i j} hi hj hij => ?_
        have hi1 : i ≠ 0 := by
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hi
          · exact ha
          · have := ht.1 i hi; omega
        have hj1 : j ≠ 0 := by omega
        simp only [h, hi1, hj1, if_false]; omega
      · rw [V_congr y (fun i => z (h i)) _ (fun j hj => hyz j (le_of_lt (hle j hj))), V_map]

lemma Phi_ge (x : JT) : ‖x‖ ≤ ‖Phi x‖ := by
  refine norm_le_of (norm_nonneg (Phi x)) fun s hs => ?_
  obtain ⟨s', hs', he⟩ := reindex (fun i => toF x i + (-toF x 0)) (toF (wk (s.sum + 1) x))
    (s.sum + 1) s hs (by omega) (by rw [toF_wk]; simp [gk])
    (fun j hj1 hj2 => by
      rw [toF_wk]
      have : j - 1 < s.sum + 1 := by omega
      simp only [gk, this, if_true]
      congr 2; omega)
  rw [← V_trans (toF x) (-toF x 0) s, he]
  exact (V_le_norm _ s' hs').trans (pow_le_pow_left₀ (norm_nonneg _) (wk_le_Phi _ x) 2)

lemma Phi_norm (x : JT) : ‖Phi x‖ = ‖x‖ := le_antisymm (Phi_le x) (Phi_ge x)


lemma toF_sum (n : ℕ) (g : ℕ → JT) :
    toF (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, toF (g i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, toF_add, ih]

lemma toF_sum_e (m : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    toF (∑ i ∈ Finset.range m, c i • eJ i) j = if j < m then c j else 0 := by
  rw [toF_sum, Finset.sum_apply]
  simp only [toF_smul, Pi.smul_apply, toF_eJ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma Pop_eq_sum (m : ℕ) (y : JT) : Pop m y = ∑ i ∈ Finset.range m, toF y i • eJ i := by
  apply JT_ext; funext j
  rw [toF_Pop, toF_sum_e]; rfl

lemma comp_Pop (f : StrongDual ℝ JT) (m : ℕ) :
    f.comp (Pop m) = ∑ i ∈ Finset.range m, f (eJ i) • coordL i := by
  ext y
  rw [ContinuousLinearMap.comp_apply, Pop_eq_sum, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ContinuousLinearMap.smul_apply, coordL_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- the finite sections of an element of the bidual -/
def uF (F : StrongDual ℝ (StrongDual ℝ JT)) (m : ℕ) : JT :=
  ∑ i ∈ Finset.range m, F (coordL i) • eJ i

lemma F_comp_Pop (F : StrongDual ℝ (StrongDual ℝ JT)) (f : StrongDual ℝ JT) (m : ℕ) :
    F (f.comp (Pop m)) = f (uF F m) := by
  rw [comp_Pop, map_sum, uF, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

lemma norm_uF (F : StrongDual ℝ (StrongDual ℝ JT)) (m : ℕ) : ‖uF F m‖ ≤ ‖F‖ := by
  refine NormedSpace.norm_le_dual_bound ℝ (uF F m) (norm_nonneg F) fun f => ?_
  rw [← F_comp_Pop]
  calc ‖F (f.comp (Pop m))‖ ≤ ‖F‖ * ‖f.comp (Pop m)‖ := F.le_opNorm _
    _ ≤ ‖F‖ * ‖f‖ := by
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [Pop_opNorm m, norm_nonneg f, norm_nonneg (Pop m)])

/-- the sequence (0, F e_0*, F e_1*, ...) -/
def a0 (F : StrongDual ℝ (StrongDual ℝ JT)) : ℕ → ℝ := fun i => if i = 0 then 0 else F (coordL (i - 1))

lemma a0_V (F : StrongDual ℝ (StrongDual ℝ JT)) (s : List ℕ) (hs : s.Pairwise (· < ·)) :
    V (a0 F) s ≤ ‖F‖ ^ 2 := by
  obtain ⟨s', hs', he⟩ := reindex (a0 F) (toF (uF F (s.sum + 1))) (s.sum + 1) s hs (by omega)
    (by rw [uF, toF_sum_e]; simp [a0])
    (fun j hj1 hj2 => by
      rw [uF, toF_sum_e]
      have h1 : j ≠ 0 := by omega
      have h2 : j - 1 < s.sum + 1 := by omega
      simp [a0, h1, h2])
  rw [he]
  exact (V_le_norm _ s' hs').trans (pow_le_pow_left₀ (norm_nonneg _) (norm_uF F _) 2)

lemma a0_cauchy (F : StrongDual ℝ (StrongDual ℝ JT)) : CauchySeq (a0 F) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := tailvar (2 * ‖F‖ ^ 2)
    (fun s hs => (P_le_2V _ s).trans (by linarith [a0_V F s hs])) (ε := (ε / 2) ^ 2)
    (by positivity)
  have key : ∀ i j, m ≤ i → i < j → |a0 F i - a0 F j| < ε := by
    intro i j hi hij
    have h := hm [i, j] (by simp [hij]) (by intro b hb; simp at hb; omega)
    simp only [P_cc, P_single, add_zero] at h
    nlinarith [sq_abs (a0 F i - a0 F j), abs_nonneg (a0 F i - a0 F j)]
  refine ⟨m, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy i j with h | rfl | h
  · exact key i j hi h
  · simp; exact hε
  · rw [abs_sub_comm]; exact key j i hj h

def LF (F : StrongDual ℝ (StrongDual ℝ JT)) : ℝ := limUnder atTop (a0 F)

lemma XF_mem (F : StrongDual ℝ (StrongDual ℝ JT)) : (fun i => a0 F i + -LF F) ∈ Jset := by
  constructor
  · have := ((a0_cauchy F).tendsto_limUnder).add_const (-LF F)
    rw [show limUnder atTop (a0 F) + -LF F = 0 by simp [LF]] at this
    exact this
  · exact bv_of_le (‖F‖ ^ 2) fun s hs => by rw [V_trans]; exact a0_V F s hs

def XF (F : StrongDual ℝ (StrongDual ℝ JT)) : JT := mkJ _ (XF_mem F)

lemma Phi_XF_coord (F : StrongDual ℝ (StrongDual ℝ JT)) (i : ℕ) :
    Phi (XF F) (coordL i) = F (coordL i) := by
  rw [Phi_apply, psi_coord, coordL_apply, toF_Sop]
  simp [XF, a0]

lemma Phi_XF (F : StrongDual ℝ (StrongDual ℝ JT)) : Phi (XF F) = F := by
  set G := F - Phi (XF F) with hG
  have hGc : ∀ i, G (coordL i) = 0 := fun i => by
    rw [hG, ContinuousLinearMap.sub_apply, Phi_XF_coord, sub_self]
  have hGP : ∀ (f : StrongDual ℝ JT) m, G (f.comp (Pop m)) = 0 := by
    intro f m
    rw [comp_Pop, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hGc, smul_zero]
  have hGf : ∀ f : StrongDual ℝ JT, G f = 0 := by
    intro f
    have hb : ∀ ε > 0, |G f| ≤ ‖G‖ * ε := by
      intro ε hε
      obtain ⟨m, hm⟩ := shrink f hε
      have hsplit : f = f.comp (Pop m) + f.comp (Qop m) := by
        ext z
        rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← map_add, P_add_Q]
      have hQ : ‖f.comp (Qop m)‖ ≤ ε :=
        ContinuousLinearMap.opNorm_le_bound _ hε.le fun z => by
          rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]; exact hm z
      have : G f = G (f.comp (Qop m)) := by
        conv_lhs => rw [hsplit]
        rw [map_add, hGP, zero_add]
      rw [this]
      calc |G (f.comp (Qop m))| ≤ ‖G‖ * ‖f.comp (Qop m)‖ := G.le_opNorm _
        _ ≤ ‖G‖ * ε := by gcongr
    by_contra hne
    have hpos : 0 < |G f| := abs_pos.2 hne
    have hGn := norm_nonneg G
    have := hb (|G f| / (2 * (‖G‖ + 1))) (by positivity)
    have h2 : ‖G‖ * (|G f| / (2 * (‖G‖ + 1))) < |G f| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ContinuousLinearMap.ext fun f => ?_
  have h := hGf f
  rw [hG] at h
  exact (sub_eq_zero.1 (show F f - Phi (XF F) f = 0 from h)).symm

def PhiLI : JT →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ JT) :=
  { toLinearMap := Phi.toLinearMap
    norm_map' := Phi_norm }

/-- James' space is isometric to its bidual -/
def JJ : JT ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ JT) :=
  LinearIsometryEquiv.ofSurjective PhiLI fun F => ⟨XF F, Phi_XF F⟩

lemma not_refl_JT (z : JT) (hz : NormedSpace.inclusionInDoubleDual ℝ JT z = psi) : False := by
  have h1 : ∀ i, toF z i = 1 := fun i => by
    have := congrArg (fun F => F (coordL i)) hz
    simp only [NormedSpace.dual_def, coordL_apply, psi_coord] at this
    exact this
  have h2 := (toF_mem z).1
  have h3 : Tendsto (toF z) atTop (𝓝 1) := by
    rw [show toF z = fun _ => (1:ℝ) from funext h1]; exact tendsto_const_nhds
  have := tendsto_nhds_unique h2 h3
  norm_num at this


end

end OMA.Aux410843
namespace OMA.Aux410843

noncomputable section

open OMA.S_mo_410843

universe u

def dualIso {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F where
  toFun f := f.comp (e.symm : F →L[ℝ] E)
  invFun g := g.comp (e : E →L[ℝ] F)
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  norm_map' f := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f e.symm

def JB : BanachSpace.{u} ℝ := ⟨ULift.{u} JT, inferInstance, inferInstance, inferInstance⟩

def dualIsoB {A B : BanachSpace.{u} ℝ} (e : A.carrier ≃ₗᵢ[ℝ] B.carrier) :
    (BanachSpace.dual A).carrier ≃ₗᵢ[ℝ] (BanachSpace.dual B).carrier := dualIso e

def Wbi : StrongDual ℝ (StrongDual ℝ (ULift.{u} JT)) ≃ₗᵢ[ℝ] ULift.{u} JT :=
  (dualIso (dualIso (LinearIsometryEquiv.ulift ℝ JT))).trans
    (JJ.symm.trans (LinearIsometryEquiv.ulift ℝ JT).symm)

lemma even_iso (k : ℕ) :
    Nonempty ((BanachSpace.dual^[2 * k] JB.{u}).carrier ≃ₗᵢ[ℝ] ULift.{u} JT) := by
  induction k with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ _⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    rw [show 2 * (k + 1) = (2 * k).succ.succ by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    have e1 := dualIsoB (B := BanachSpace.dual JB.{u}) (dualIsoB (B := JB.{u}) e)
    have W : (BanachSpace.dual (BanachSpace.dual JB.{u})).carrier ≃ₗᵢ[ℝ] ULift.{u} JT := Wbi
    exact ⟨e1.trans W⟩

lemma preduals (n : ℕ) : HasPredualOfOrder ℝ n (ULift.{u} JT) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨JB, even_iso k⟩
  · refine ⟨BanachSpace.dual JB, ?_⟩
    have e : BanachSpace.nthDual (2 * k + 1) (BanachSpace.dual JB.{u}) =
        BanachSpace.dual^[2 * (k + 1)] JB.{u} := by
      unfold BanachSpace.nthDual
      rw [← Function.iterate_succ_apply, show 2 * (k + 1) = (2 * k + 1).succ by omega]
    rw [e]; exact even_iso (k + 1)

lemma not_refl_U : ¬ IsReflexive ℝ (ULift.{u} JT) := by
  intro h
  let U : ULift.{u} JT →L[ℝ] JT := (LinearIsometryEquiv.ulift ℝ JT : ULift.{u} JT →L[ℝ] JT)
  let psiU : StrongDual ℝ (StrongDual ℝ (ULift.{u} JT)) :=
    psi.comp ((dualIso (LinearIsometryEquiv.ulift ℝ JT) :
      StrongDual ℝ (ULift.{u} JT) →L[ℝ] StrongDual ℝ JT))
  obtain ⟨z, hz⟩ := h psiU
  refine not_refl_JT z.down (ContinuousLinearMap.ext fun f => ?_)
  have h1 := congrArg (fun F => F (f.comp U)) hz
  have h2 : psiU (f.comp U) = psi f := by
    show psi ((f.comp U).comp _) = psi f
    congr 1
  exact h1.trans h2

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_410843.main.{u}) := by
  intro h
  exact not_refl_U.{u} (h ℝ (ULift.{u} JT) fun n _ => preduals n)

end

end OMA.Aux410843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410843.main) :=
  OMA.Aux410843.disproof_aux
