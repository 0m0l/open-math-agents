import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3
import Mathlib

/-!
Random rounding for the Erdős 138 upper-bound route (step R1.H2.R2.H3.R3.H2).

Outside `[1, N]` we put each `x < P` into `B` with an independent coin of bias
`δ = |A|/N`. Hoeffding's lemma (Mathlib's `mgf_le_of_mem_Icc_of_integral_eq_zero`),
a Chernoff bound and a union bound over all arithmetic-progression cells give the
discrepancy estimate. Independence gives `E[∏ (f + ε)] = ∏ f` on non-degenerate cubes;
degenerate cubes are a `4^s/P` fraction, and the global mean shift costs
`2^s 3^(2^s) √(3 log P / P)`. All error terms are below the cube density because `P`
is a tower in `k`. A good coin vector exists by averaging.
All probability is written as finite sums over `ZMod P → Bool`.
-/

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

/-- Weight of one coin. -/
noncomputable def pw (δ : ℝ) (b : Bool) : ℝ := if b then δ else 1 - δ

lemma pw_sum (δ : ℝ) : ∑ b : Bool, pw δ b = 1 := by
  simp [pw]

lemma pw_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : Bool) : 0 ≤ pw δ b := by
  cases b <;> simp [pw] <;> linarith

/-- Hoeffding's lemma for one centred coin, from Mathlib's version. -/
lemma coin_mgf {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∑ b : Bool, pw δ b * exp (t * ((if b then 1 else 0) - δ)) ≤ exp (t ^ 2 / 8) := by
  let p : unitInterval := ⟨δ, h0, h1⟩
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (μ := ProbabilityTheory.bernoulliMeasure true false p)
    (X := fun b : Bool => (if b then (1:ℝ) else 0) - δ) (a := -δ) (b := 1 - δ)
    (measurable_of_finite _).aemeasurable
    (Filter.Eventually.of_forall (fun b => by
      cases b <;> simp))
    (by rw [ProbabilityTheory.integral_bernoulliMeasure]; simp [p]; ring) ht
  have hnorm : (‖(1 - δ) - -δ‖₊ : ℝ) = 1 := by
    rw [show (1 - δ) - -δ = (1:ℝ) by ring]; simp
  rw [hnorm] at key
  have hm : ProbabilityTheory.mgf (fun b : Bool => (if b then (1:ℝ) else 0) - δ)
      (ProbabilityTheory.bernoulliMeasure true false p) t =
      ∑ b : Bool, pw δ b * exp (t * ((if b then 1 else 0) - δ)) := by
    rw [ProbabilityTheory.mgf, ProbabilityTheory.integral_bernoulliMeasure]
    simp [pw, p]
  rw [← hm]
  calc _ ≤ _ := key
    _ = exp (t ^ 2 / 8) := by congr 1; ring

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Product weight of a coin vector. -/
noncomputable def wt (δ : ℝ) (ω : G → Bool) : ℝ := ∏ y, pw δ (ω y)

lemma sum_prod_coord (F : G → Bool → ℝ) :
    ∑ ω : G → Bool, ∏ y, F y (ω y) = ∏ y, ∑ b, F y b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Independence in finite form: the expectation of a product over distinct
coordinates is the product of the one-coin expectations. -/
lemma expect_prod (δ : ℝ) (S : Finset G) (K : G → Bool → ℝ) :
    ∑ ω : G → Bool, wt δ ω * ∏ y ∈ S, K y (ω y) =
      ∏ y ∈ S, ∑ b, pw δ b * K y b := by
  have h1 : ∀ ω : G → Bool, wt δ ω * ∏ y ∈ S, K y (ω y) =
      ∏ y, (pw δ (ω y) * if y ∈ S then K y (ω y) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, wt, Finset.prod_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_prod_coord (fun y b => pw δ b * if y ∈ S then K y b else 1)]
  calc _ = ∏ y, (if y ∈ S then ∑ b, pw δ b * K y b else 1) := by
        apply Finset.prod_congr rfl
        intro y _
        split_ifs
        · rfl
        · simp [pw]
    _ = _ := by rw [Finset.prod_ite_mem, univ_inter]

omit [DecidableEq G] in
lemma wt_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ω : G → Bool) : 0 ≤ wt δ ω :=
  Finset.prod_nonneg (fun _ _ => pw_nonneg h0 h1 _)

lemma wt_sum (δ : ℝ) : ∑ ω : G → Bool, wt δ ω = 1 := by
  have := expect_prod (G := G) δ ∅ (fun _ _ => 1)
  simpa using this

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

lemma coin_pos {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {l : ℝ} (hl : 0 < l) :
    ∑ b : Bool, pw δ b * exp (l * ((if b then 1 else 0) - δ)) ≤ exp (l ^ 2 / 8) :=
  coin_mgf h0 h1 hl

lemma coin_neg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {l : ℝ} (hl : 0 < l) :
    ∑ b : Bool, pw δ b * exp (l * -((if b then 1 else 0) - δ)) ≤ exp (l ^ 2 / 8) := by
  have h := coin_mgf (δ := 1 - δ) (by linarith) (by linarith) hl
  rw [Fintype.sum_bool] at h ⊢
  simp only [pw, if_true, Bool.false_eq_true, if_false] at h ⊢
  have e1 : l * -((1:ℝ) - δ) = l * (0 - (1 - δ)) := by ring
  have e2 : l * -((0:ℝ) - δ) = l * (1 - (1 - δ)) := by ring
  rw [e1, e2]
  have e3 : (1:ℝ) - (1 - δ) = δ := by ring
  rw [e3] at h ⊢
  linarith

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Chernoff bound in finite form. -/
lemma tail_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (X : Bool → ℝ)
    (hX : ∀ l : ℝ, 0 < l → ∑ b : Bool, pw δ b * exp (l * X b) ≤ exp (l ^ 2 / 8))
    (S : Finset G) (hS : S.Nonempty) {t : ℝ} (ht : 0 < t) :
    ∑ ω : G → Bool, (if t ≤ ∑ y ∈ S, X (ω y) then wt δ ω else 0) ≤
      exp (-2 * t ^ 2 / S.card) := by
  set n : ℝ := (S.card : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hS.card_pos
  set l : ℝ := 4 * t / n with hl_def
  have hl : 0 < l := by positivity
  have hpt : ∀ ω : G → Bool, (if t ≤ ∑ y ∈ S, X (ω y) then wt δ ω else 0) ≤
      exp (-(l * t)) * (wt δ ω * ∏ y ∈ S, exp (l * X (ω y))) := by
    intro ω
    have hw := wt_nonneg h0 h1 ω
    have hprod : exp (-(l * t)) * ∏ y ∈ S, exp (l * X (ω y)) =
        exp (l * (∑ y ∈ S, X (ω y) - t)) := by
      rw [← Real.exp_sum, ← Real.exp_add]; congr 1; rw [mul_sub, Finset.mul_sum]; ring
    have : exp (-(l * t)) * (wt δ ω * ∏ y ∈ S, exp (l * X (ω y))) =
        wt δ ω * exp (l * (∑ y ∈ S, X (ω y) - t)) := by rw [← hprod]; ring
    rw [this]
    split_ifs with hc
    · have : 1 ≤ exp (l * (∑ y ∈ S, X (ω y) - t)) :=
        Real.one_le_exp (mul_nonneg hl.le (by linarith))
      nlinarith
    · positivity
  calc _ ≤ ∑ ω : G → Bool, exp (-(l * t)) * (wt δ ω * ∏ y ∈ S, exp (l * X (ω y))) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ = exp (-(l * t)) * ∏ y ∈ S, ∑ b, pw δ b * exp (l * X b) := by
        rw [← Finset.mul_sum, expect_prod δ S (fun _ b => exp (l * X b))]
    _ ≤ exp (-(l * t)) * ∏ _y ∈ S, exp (l ^ 2 / 8) := by
        gcongr with y _
        · intro y _
          exact Finset.sum_nonneg (fun b _ => mul_nonneg (pw_nonneg h0 h1 b) (exp_pos _).le)
        · exact hX l hl
    _ = exp (-2 * t ^ 2 / n) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add, ← hn_def]
        congr 1
        rw [hl_def]
        field_simp
        ring

lemma tail_abs {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (S : Finset G) (hS : S.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    ∑ ω : G → Bool,
      (if t ≤ |∑ y ∈ S, ((if ω y then 1 else 0) - δ)| then wt δ ω else 0) ≤
      2 * exp (-2 * t ^ 2 / S.card) := by
  have hA := tail_one h0 h1 (fun b => (if b then (1:ℝ) else 0) - δ)
    (fun l hl => coin_pos h0 h1 hl) S hS ht
  have hB := tail_one h0 h1 (fun b => -((if b then (1:ℝ) else 0) - δ))
    (fun l hl => coin_neg h0 h1 hl) S hS ht
  have hpt : ∀ ω : G → Bool,
      (if t ≤ |∑ y ∈ S, ((if ω y then 1 else 0) - δ)| then wt δ ω else 0) ≤
      (if t ≤ ∑ y ∈ S, ((if ω y then (1:ℝ) else 0) - δ) then wt δ ω else 0) +
      (if t ≤ ∑ y ∈ S, -((if ω y then (1:ℝ) else 0) - δ) then wt δ ω else 0) := by
    intro ω
    have hw := wt_nonneg h0 h1 ω
    rw [Finset.sum_neg_distrib]
    split_ifs with c1 c2 c3 c2 c3 <;> first | linarith | (exfalso; rcases le_abs'.mp c1 with h | h <;> linarith)
  calc _ ≤ ∑ ω : G → Bool,
      ((if t ≤ ∑ y ∈ S, ((if ω y then (1:ℝ) else 0) - δ) then wt δ ω else 0) +
      (if t ≤ ∑ y ∈ S, -((if ω y then (1:ℝ) else 0) - δ) then wt δ ω else 0)) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

lemma abs_prod_le {ι : Type*} (W : Finset ι) (a : ι → ℝ) {c : ℝ}
    (h : ∀ i ∈ W, |a i| ≤ c) : |∏ i ∈ W, a i| ≤ c ^ W.card := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ W, |a i| ≤ ∏ _i ∈ W, c :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) h
    _ = c ^ W.card := Finset.prod_const _

lemma prod_perturb {ι : Type*} [DecidableEq ι] (W : Finset ι) (a b : ι → ℝ) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : ∀ i ∈ W, |a i| ≤ 2) (hb : ∀ i ∈ W, |b i - a i| ≤ μ) :
    |∏ i ∈ W, b i - ∏ i ∈ W, a i| ≤ W.card * 3 ^ W.card * μ := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have ha' : ∀ j ∈ s, |a j| ≤ 2 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, |b j - a j| ≤ μ := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have ih' := ih ha' hb'
    have hai := ha i (Finset.mem_insert_self _ _)
    have hbi := hb i (Finset.mem_insert_self _ _)
    have hbi3 : |b i| ≤ 3 := by
      calc |b i| = |(b i - a i) + a i| := by ring_nf
        _ ≤ |b i - a i| + |a i| := abs_add_le _ _
        _ ≤ 3 := by linarith
    have hpa : |∏ j ∈ s, a j| ≤ 2 ^ s.card := abs_prod_le s a ha'
    have h23 : (2:ℝ) ^ s.card ≤ 3 ^ s.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have e : b i * ∏ j ∈ s, b j - a i * ∏ j ∈ s, a j =
        b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j := by ring
    rw [e]
    have hc : (0:ℝ) ≤ s.card := by positivity
    have h3 : (0:ℝ) ≤ 3 ^ s.card := by positivity
    calc |b i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) + (b i - a i) * ∏ j ∈ s, a j|
        ≤ |b i| * |∏ j ∈ s, b j - ∏ j ∈ s, a j| + |b i - a i| * |∏ j ∈ s, a j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 3 * (s.card * 3 ^ s.card * μ) + μ * 3 ^ s.card := by
          gcongr
          · exact le_trans hpa h23
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * 3 ^ (s.card + 1) * μ := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hc h3) hμ0, mul_nonneg h3 hμ0]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The `w`-sum of a cube direction vector. -/
def csum {s : ℕ} (w : Fin s → Bool) (h : Fin s → G) : G := ∑ j, if w j then h j else 0

/-- Unnormalized cube sum. -/
noncomputable def cubeT (s : ℕ) (F : G → ℝ) : ℝ :=
  ∑ x : G, ∑ h : Fin s → G, ∏ w : Fin s → Bool, F (x + csum w h)

omit [Fintype G] [DecidableEq G] in
lemma csum_update {s : ℕ} (w : Fin s → Bool) (h : Fin s → G) (j0 : Fin s) (u : G) :
    csum w (Function.update h j0 u) = csum w h + (if w j0 then u - h j0 else 0) := by
  unfold csum
  have : ∀ j, (if w j then Function.update h j0 u j else 0) =
      (if w j then h j else 0) + (if j = j0 then (if w j0 then u - h j0 else 0) else 0) := by
    intro j
    by_cases hj : j = j0
    · subst hj; simp only [Function.update_self, if_true]; split_ifs <;> abel
    · simp [hj]
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- At most a `1/|G|` fraction of direction vectors give equal vertices for two
distinct corners. -/
lemma card_coincide {s : ℕ} {w w' : Fin s → Bool} (hne : w ≠ w') :
    (univ.filter (fun h : Fin s → G => csum w h = csum w' h)).card * Fintype.card G ≤
      Fintype.card G ^ s := by
  obtain ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ w' j0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  set T := univ.filter (fun h : Fin s → G => csum w h = csum w' h)
  have hcard : (T ×ˢ (univ : Finset G)).card ≤ (univ : Finset (Fin s → G)).card := by
    apply Finset.card_le_card_of_injOn (fun p => Function.update p.1 j0 (p.1 j0 + p.2))
    · intro p _; simp
    · intro p hp q hq hpq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, T] at hp hq
      have hp1 := hp.1
      have hq1 := hq.1
      have hpq' : Function.update p.1 j0 (p.1 j0 + p.2) =
          Function.update q.1 j0 (q.1 j0 + q.2) := hpq
      have k1 := congrArg (fun h => csum w h - csum w' h) hpq'
      simp only [csum_update, add_sub_cancel_left] at k1
      have ht : p.2 = q.2 := by
        rcases Bool.eq_false_or_eq_true (w j0) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (w' j0) with h2 | h2 <;>
        simp_all
      have hfun : ∀ j, p.1 j = q.1 j := by
        intro j
        by_cases hj : j = j0
        · subst hj
          have := congrFun hpq' j
          simp only [Function.update_self] at this
          rw [ht] at this
          exact add_right_cancel this
        · have := congrFun hpq' j
          simpa [Function.update_of_ne hj] using this
      exact Prod.ext (funext hfun) ht
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at hcard
  simpa [T] using hcard

/-- Count of direction vectors whose cube is degenerate. -/
lemma card_degenerate (s : ℕ) :
    (univ.filter (fun h : Fin s → G => ¬ Function.Injective (fun w => csum w h))).card *
      Fintype.card G ≤ 4 ^ s * Fintype.card G ^ s := by
  set Pr := (univ : Finset ((Fin s → Bool) × (Fin s → Bool))).filter (fun q => q.1 ≠ q.2)
  have hsub : univ.filter (fun h : Fin s → G => ¬ Function.Injective (fun w => csum w h)) ⊆
      Pr.biUnion (fun q => univ.filter (fun h : Fin s → G => csum q.1 h = csum q.2 h)) := by
    intro h hh0
    have hh : ¬ Function.Injective (fun w => csum w h) := (Finset.mem_filter.mp hh0).2
    unfold Function.Injective at hh
    push Not at hh
    obtain ⟨a, b, hab, hne⟩ := hh
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Pr]
    exact ⟨(a, b), hne, hab⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Pr)
    (t := fun q => univ.filter (fun h : Fin s → G => csum q.1 h = csum q.2 h))
  have hPr : Pr.card ≤ 4 ^ s := by
    calc Pr.card ≤ (univ : Finset ((Fin s → Bool) × (Fin s → Bool))).card :=
          Finset.card_filter_le _ _
      _ = 4 ^ s := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, ← mul_pow]
          norm_num
  calc _ ≤ (∑ q ∈ Pr, (univ.filter
        (fun h : Fin s → G => csum q.1 h = csum q.2 h)).card) * Fintype.card G :=
        Nat.mul_le_mul_right _ (h1.trans h2)
    _ = ∑ q ∈ Pr, (univ.filter
        (fun h : Fin s → G => csum q.1 h = csum q.2 h)).card * Fintype.card G := by
        rw [Finset.sum_mul]
    _ ≤ ∑ _q ∈ Pr, Fintype.card G ^ s := by
        apply Finset.sum_le_sum
        intro q hq
        simp only [Finset.mem_filter, Pr] at hq
        exact card_coincide hq.2
    _ = Pr.card * Fintype.card G ^ s := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 ^ s * Fintype.card G ^ s := Nat.mul_le_mul_right _ hPr

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma cube_expect_inj (δ : ℝ) (K : G → Bool → ℝ) {s : ℕ} (x : G) (h : Fin s → G)
    (hinj : Function.Injective (fun w => csum w h)) :
    ∑ ω : G → Bool, wt δ ω * ∏ w : Fin s → Bool, K (x + csum w h) (ω (x + csum w h)) =
      ∏ w : Fin s → Bool, ∑ b, pw δ b * K (x + csum w h) b := by
  have hv : ∀ a ∈ (univ : Finset (Fin s → Bool)), ∀ b ∈ (univ : Finset (Fin s → Bool)),
      x + csum a h = x + csum b h → a = b := by
    intro a _ b _ hab
    exact hinj (add_left_cancel hab)
  have e1 : ∀ ω : G → Bool, ∏ w : Fin s → Bool, K (x + csum w h) (ω (x + csum w h)) =
      ∏ y ∈ univ.image (fun w : Fin s → Bool => x + csum w h), K y (ω y) := by
    intro ω; rw [Finset.prod_image hv]
  simp_rw [e1]
  rw [expect_prod, Finset.prod_image hv]

lemma cube_expect {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (s : ℕ) (F0 : G → ℝ) (E : G → Bool → ℝ)
    (hE : ∀ y, ∑ b, pw δ b * E y b = 0) (hF : ∀ y, |F0 y| ≤ 1)
    (hFE : ∀ y b, |F0 y + E y b| ≤ 2) :
    cubeT s F0 - (2 ^ (2 ^ s) + 1) *
        ((univ.filter (fun h : Fin s → G => ¬ Function.Injective (fun w => csum w h))).card *
          Fintype.card G : ℕ) ≤
      ∑ ω : G → Bool, wt δ ω * cubeT s (fun y => F0 y + E y (ω y)) := by
  set c : ℝ := 2 ^ (2 ^ s) + 1
  have hcount : ∑ _x : G, ∑ h : Fin s → G,
      (if ¬ Function.Injective (fun w => csum w h) then (1:ℝ) else 0) =
      ((univ.filter (fun h : Fin s → G => ¬ Function.Injective (fun w => csum w h))).card *
          Fintype.card G : ℕ) := by
    rw [Finset.sum_const, Finset.sum_boole, Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  have hL : cubeT s F0 - c *
      ((univ.filter (fun h : Fin s → G => ¬ Function.Injective (fun w => csum w h))).card *
          Fintype.card G : ℕ) =
      ∑ x : G, ∑ h : Fin s → G, (∏ w : Fin s → Bool, F0 (x + csum w h) -
        c * (if ¬ Function.Injective (fun w => csum w h) then (1:ℝ) else 0)) := by
    rw [← hcount, Finset.mul_sum, cubeT, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hR : ∑ ω : G → Bool, wt δ ω * cubeT s (fun y => F0 y + E y (ω y)) =
      ∑ x : G, ∑ h : Fin s → G, ∑ ω : G → Bool,
        wt δ ω * ∏ w : Fin s → Bool, (F0 (x + csum w h) + E (x + csum w h) (ω (x + csum w h))) := by
    unfold cubeT
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
  rw [hL, hR]
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro h _
  by_cases hinj : Function.Injective (fun w => csum w h)
  · rw [if_neg (not_not.mpr hinj), mul_zero, sub_zero]
    rw [cube_expect_inj δ (fun y b => F0 y + E y b) x h hinj]
    apply le_of_eq
    apply Finset.prod_congr rfl; intro w _
    have := hE (x + csum w h)
    simp only [mul_add, Finset.sum_add_distrib, this, add_zero]
    rw [← Finset.sum_mul, pw_sum, one_mul]
  · rw [if_pos hinj, mul_one]
    have hP : ∏ w : Fin s → Bool, F0 (x + csum w h) ≤ 1 := by
      have := abs_prod_le (univ : Finset (Fin s → Bool)) (fun w => F0 (x + csum w h))
        (c := 1) (fun w _ => hF _)
      rw [one_pow] at this
      exact le_trans (le_abs_self _) this
    have hQ : ∀ ω : G → Bool, -(2 : ℝ) ^ (2 ^ s) * wt δ ω ≤
        wt δ ω * ∏ w : Fin s → Bool, (F0 (x + csum w h) + E (x + csum w h) (ω (x + csum w h))) := by
      intro ω
      have hw := wt_nonneg h0 h1 ω
      have := abs_prod_le (univ : Finset (Fin s → Bool))
        (fun w => F0 (x + csum w h) + E (x + csum w h) (ω (x + csum w h)))
        (c := 2) (fun w _ => hFE _ _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
      have h2 := neg_abs_le (∏ w : Fin s → Bool,
        (F0 (x + csum w h) + E (x + csum w h) (ω (x + csum w h))))
      nlinarith
    have hS := Finset.sum_le_sum (fun ω (_ : ω ∈ (univ : Finset (G → Bool))) => hQ ω)
    rw [← Finset.mul_sum, wt_sum, mul_one] at hS
    linarith

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

lemma tail_bound {G : Type*} [Fintype G] [DecidableEq G] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (S : Finset G) (n : ℕ) (hn : S.card ≤ n) {L : ℝ} (hL : 0 < L) :
    ∑ ω : G → Bool,
      (if √(3 * n * L) < |∑ y ∈ S, ((if ω y then 1 else 0) - δ)| then wt δ ω else 0) ≤
      2 * exp (-6 * L) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have : ∀ ω : G → Bool, (if √(3 * n * L) < |∑ y ∈ (∅ : Finset G),
        ((if ω y then (1:ℝ) else 0) - δ)| then wt δ ω else 0) = 0 := by
      intro ω; rw [if_neg]; simp; positivity
    simp_rw [this]; simp; positivity
  · have hcS : 0 < S.card := hS.card_pos
    have hnpos : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hcS hn
    set t := √(3 * n * L) with ht_def
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hpt : ∀ ω : G → Bool,
        (if t < |∑ y ∈ S, ((if ω y then (1:ℝ) else 0) - δ)| then wt δ ω else 0) ≤
        (if t ≤ |∑ y ∈ S, ((if ω y then (1:ℝ) else 0) - δ)| then wt δ ω else 0) := by
      intro ω
      split_ifs with c1 c2
      · exact le_rfl
      · exact absurd c1.le c2
      · exact wt_nonneg h0 h1 ω
      · exact le_rfl
    calc _ ≤ _ := Finset.sum_le_sum (fun ω _ => hpt ω)
      _ ≤ 2 * exp (-2 * t ^ 2 / S.card) := tail_abs h0 h1 S hS ht
      _ ≤ 2 * exp (-6 * L) := by
          gcongr
          rw [ht_def, Real.sq_sqrt (by positivity)]
          have hc : (0:ℝ) < S.card := by exact_mod_cast hcS
          have hle : (S.card : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_iff₀ hc]
          nlinarith

variable {P : ℕ} [NeZero P]

/-- The rounded set: `A` inside `[1, N]`, independent coins outside. -/
def Bset (P N : ℕ) (A : Finset ℕ) (ω : ZMod P → Bool) : Finset ℕ :=
  A ∪ (range P).filter (fun x => x ∉ Icc 1 N ∧ ω (x : ZMod P) = true)

/-- The centred coin at `x`, zero inside `[1, N]`. -/
noncomputable def eps (P N : ℕ) (δ : ℝ) (ω : ZMod P → Bool) (x : ℕ) : ℝ :=
  if x ∈ Icc 1 N then 0 else (if ω (x : ZMod P) then 1 else 0) - δ

noncomputable def gB (P : ℕ) (B : Finset ℕ) (x : ℕ) : ℝ :=
  (if x ∈ B then 1 else 0) - (B.card : ℝ) / P

noncomputable def iB (N : ℕ) (A : Finset ℕ) (x : ℕ) : ℝ :=
  (if x ∈ A then 1 else 0) - (A.card : ℝ) / N * (if x ∈ Icc 1 N then 1 else 0)

omit [NeZero P] in
lemma gB_eq {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (ω : ZMod P → Bool) {x : ℕ}
    (hx : x < P) :
    gB P (Bset P N A ω) x = iB N A x + eps P N ((A.card : ℝ) / N) ω x -
      (((Bset P N A ω).card : ℝ) / P - (A.card : ℝ) / N) := by
  by_cases hI : x ∈ Icc 1 N
  · have hmem : x ∈ Bset P N A ω ↔ x ∈ A := by
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact h
        · exact absurd hI (Finset.mem_filter.mp h).2.1
      · intro h; exact Finset.mem_union_left _ h
    unfold gB iB eps
    rw [if_pos hI, if_pos hI]
    by_cases hxA : x ∈ A
    · rw [if_pos (hmem.mpr hxA), if_pos hxA]; ring
    · rw [if_neg (fun h => hxA (hmem.mp h)), if_neg hxA]; ring
  · have hxA : x ∉ A := fun h => hI (hA h)
    have hmem : x ∈ Bset P N A ω ↔ ω (x : ZMod P) = true := by
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact absurd h hxA
        · exact (Finset.mem_filter.mp h).2.2
      · intro h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hI, h⟩)
    unfold gB iB eps
    rw [if_neg hI, if_neg hI, if_neg hxA]
    by_cases hw : ω (x : ZMod P) = true
    · rw [if_pos (hmem.mpr hw), if_pos hw]; ring
    · rw [if_neg (fun h => hw (hmem.mp h)), if_neg hw]; ring

omit [NeZero P] in
lemma card_Bset {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (ω : ZMod P → Bool) :
    (Bset P N A ω).card =
      A.card + ((range P).filter (fun x => x ∉ Icc 1 N ∧ ω (x : ZMod P) = true)).card := by
  unfold Bset
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro x hxA hx
  simp only [Finset.mem_filter] at hx
  exact hx.2.1 (hA hxA)

omit [NeZero P] in
lemma sum_eps {N : ℕ} (hNP : N < P) (δ : ℝ) (ω : ZMod P → Bool) :
    ∑ x ∈ range P, eps P N δ ω x =
      (((range P).filter (fun x => x ∉ Icc 1 N ∧ ω (x : ZMod P) = true)).card : ℝ) -
        δ * ((P : ℝ) - N) := by
  have h1 : ∑ x ∈ range P, eps P N δ ω x =
      ∑ x ∈ (range P).filter (fun x => x ∉ Icc 1 N),
        ((if ω (x : ZMod P) then (1:ℝ) else 0) - δ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    unfold eps; split_ifs <;> simp_all
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc := Finset.card_filter_add_card_filter_not (s := range P) (fun x => x ∈ Icc 1 N)
  have hIcc : (range P).filter (fun x => x ∈ Icc 1 N) = Icc 1 N := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hIcc, Nat.card_Icc, Finset.card_range] at hc
  have : (((range P).filter (fun x => x ∉ Icc 1 N)).card : ℝ) = (P : ℝ) - N := by
    have : ((range P).filter (fun x => x ∉ Icc 1 N)).card = P - N := by omega
    rw [this, Nat.cast_sub hNP.le]
  rw [this]; ring

omit [NeZero P] in
lemma sum_eps_cast {N : ℕ} (δ : ℝ) (ω : ZMod P → Bool) {Q : Finset ℕ} (hQ : Q ⊆ range P) :
    ∑ x ∈ Q, eps P N δ ω x =
      ∑ y ∈ (Q.filter (fun x => x ∉ Icc 1 N)).image (fun x : ℕ => (x : ZMod P)),
        ((if ω y then 1 else 0) - δ) := by
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    unfold eps; split_ifs <;> simp_all
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    have hx' := Finset.mem_range.mp (hQ hx.1)
    have hy' := Finset.mem_range.mp (hQ hy.1)
    have := congrArg ZMod.val hxy
    simp only at this
    rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this

omit [NeZero P] in
lemma card_image_le_Q {N : ℕ} (Q : Finset ℕ) :
    ((Q.filter (fun x => x ∉ Icc 1 N)).image (fun x : ℕ => (x : ZMod P))).card ≤ Q.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- The coins enter `gB` through `eps` evaluated at representatives. -/
lemma eps_val {N : ℕ} (δ : ℝ) (ω : ZMod P → Bool) (y : ZMod P) :
    eps P N δ ω y.val =
      (if y.val ∈ Icc 1 N then 0 else (if ω y then 1 else 0) - δ) := by
  unfold eps; rw [ZMod.natCast_zmod_val]

/-- Normalization of the cube average. -/
lemma cm_eq (s : ℕ) (F : ZMod P → ℝ) :
    (𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
      ∏ w : Fin s → Bool, F (x + ∑ j, if w j then h j else 0)) =
      cubeT s F / ((P : ℝ) ^ (s + 1)) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_div, cubeT, div_div]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; ring

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num
    · rw [pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega

lemma nat_A (k : ℕ) : 256 * k ^ 2 * 2 ^ k ≤ 2 ^ (3 * k + 8) := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk.le 2
  have e : 2 ^ (3 * k + 8) = 256 * (2 ^ k) ^ 2 * 2 ^ k := by
    rw [← pow_mul, show 3 * k + 8 = 8 + (k * 2 + k) by ring, pow_add, pow_add]; ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)

/-- The working exponent. -/
def X0 (k : ℕ) : ℕ := 3 * (3 * k + 8) * 2 ^ (k - 1) + 3

def Zexp (k : ℕ) : ℕ := 16 + 12 * 2 ^ (k - 1) + 4 * X0 k

lemma nat_B {k : ℕ} (hk : 4 ≤ k) : Zexp k ≤ 2 ^ (2 * k + 8) := by
  have hK : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hkK : k < 2 ^ k := Nat.lt_two_pow_self
  have e : 2 ^ (2 * k + 8) = 256 * 2 ^ k * 2 ^ k := by
    rw [show 2 * k + 8 = 8 + (k + k) by ring, pow_add, pow_add]; norm_num; ring
  rw [e, Zexp, X0]
  set n := 2 ^ (k - 1)
  have hn : 1 ≤ n := Nat.one_le_two_pow
  rw [hK] at hkK ⊢
  nlinarith

lemma nat_C {k : ℕ} : 2 * k + 8 ≤ 2 ^ (k + 7) := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  rw [pow_add]; norm_num; omega

lemma nat_D {k : ℕ} : 2 * k + 8 ≤ 2 ^ (2 ^ (k + 8)) := by
  have h1 : 2 * k + 8 ≤ 2 ^ (k + 7) := nat_C
  have h2 : 2 ^ (k + 7) ≤ 2 ^ (k + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (k + 8) < 2 ^ (2 ^ (k + 8)) := Nat.lt_two_pow_self
  omega

/-- `P` is far above every error scale. -/
lemma P_large {k N P : ℕ} (hk : 4 ≤ k) (hN : 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) ≤ N) (hNP : N < P) :
    2 ^ Zexp k ≤ P := by
  have h1 : Zexp k ≤ 2 ^ (2 * k + 8) := nat_B hk
  have h2 : 2 ^ (2 * k + 8) ≤ 2 ^ (2 ^ (2 ^ (k + 8))) :=
    Nat.pow_le_pow_right (by norm_num) nat_D
  have h3 : 2 ^ Zexp k ≤ 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) :=
    Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
  omega

/-- Lower bound for the density parameter. -/
lemma c0_lower {k : ℕ} (hk : 4 ≤ k) :
    ((2:ℝ) ^ X0 k)⁻¹ ≤ ((1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ (2 ^ (k - 1)) / 2) ^ 3 ∧
    ((1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ (2 ^ (k - 1)) / 2) ^ 3 ≤ 1 / 8 := by
  set b : ℝ := 1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hden : (0:ℝ) < 256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k := by positivity
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [div_le_one hden]
    have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hbl : ((2:ℝ) ^ (3 * k + 8))⁻¹ ≤ b := by
    rw [← one_div]
    apply one_div_le_one_div_of_le hden
    exact_mod_cast nat_A k
  set n := 2 ^ (k - 1)
  have hτl : ((2:ℝ) ^ ((3 * k + 8) * n))⁻¹ ≤ b ^ n := by
    rw [pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hbl n
  have hτ1 : b ^ n ≤ 1 := pow_le_one₀ hb0.le hb1
  constructor
  · have hX : X0 k = ((3 * k + 8) * n + 1) * 3 := by simp only [X0, n]; ring
    have : ((2:ℝ) ^ X0 k)⁻¹ = (((2:ℝ) ^ ((3 * k + 8) * n))⁻¹ / 2) ^ 3 := by
      rw [hX, div_eq_mul_inv, ← mul_inv, inv_pow]; congr 1; ring
    rw [this]
    gcongr
  · have : (b ^ n / 2) ^ 3 ≤ (1 / 2) ^ 3 := by
      gcongr
    calc _ ≤ _ := this
      _ = 1 / 8 := by norm_num

lemma beta_upper {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1 / 2) (s : ℕ) :
    α ^ (2 ^ (2 ^ (s + 9)) : ℕ) ≤ (2 : ℝ) ^ (-20 : ℤ) := by
  have hE : 20 ≤ 2 ^ (2 ^ (s + 9)) := by
    have : 2 ^ 9 ≤ 2 ^ (s + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 9 < 2 ^ (2 ^ 9) := Nat.lt_two_pow_self
    have h3 : 2 ^ (2 ^ 9) ≤ 2 ^ (2 ^ (s + 9)) := Nat.pow_le_pow_right (by norm_num) this
    norm_num at h2 h3 ⊢; omega
  calc α ^ (2 ^ (2 ^ (s + 9)) : ℕ) ≤ α ^ 20 :=
        pow_le_pow_of_le_one h0.le (by linarith) hE
    _ ≤ (1 / 2) ^ 20 := pow_le_pow_left₀ h0.le h1 20
    _ = (2 : ℝ) ^ (-20 : ℤ) := by norm_num

lemma beta_lower {k : ℕ} (hk : 4 ≤ k) {α : ℝ} (hα : ((2:ℝ) ^ (X0 k + 2))⁻¹ ≤ α) :
    √(((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹) ≤ α ^ (2 ^ (2 ^ (k - 1 + 9)) : ℕ) := by
  have hs : k - 1 + 9 = k + 8 := by omega
  rw [hs]
  set E : ℕ := 2 ^ (2 ^ (k + 8))
  set M : ℕ := (X0 k + 2) * E
  have hlow : ((2:ℝ) ^ M)⁻¹ ≤ α ^ E := by
    rw [pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hα E
  have hnat : 2 * M ≤ 2 ^ (3 * 2 ^ (k + 7)) := by
    have h1 : 2 * (X0 k + 2) ≤ Zexp k := by unfold Zexp; omega
    have h2 : Zexp k ≤ 2 ^ (2 ^ (k + 7)) :=
      (nat_B hk).trans (Nat.pow_le_pow_right (by norm_num) nat_C)
    have e : 2 ^ (3 * 2 ^ (k + 7)) = 2 ^ (2 ^ (k + 7)) * E := by
      rw [← pow_add]; congr 1; rw [pow_succ]; ring
    rw [e]
    calc 2 * M = (2 * (X0 k + 2)) * E := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (h1.trans h2)
  have hη : ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹ ≤ (((2:ℝ) ^ M)⁻¹) ^ 2 := by
    have e2 : (((2:ℝ) ^ M)⁻¹) ^ 2 = ((2:ℝ) ^ (2 * M))⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm]
    rw [e2]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hnat
  calc √(((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹) ≤ √((((2:ℝ) ^ M)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt hη
    _ = ((2:ℝ) ^ M)⁻¹ := Real.sqrt_sq (by positivity)
    _ ≤ α ^ E := hlow

/-- All error terms of the rounding argument are below `3/4` of the cube density. -/
lemma errors {P s X : ℕ} {c0 : ℝ} (hc0 : ((2:ℝ) ^ X)⁻¹ ≤ c0) (hs : 2 * s ≤ 2 ^ s)
    (hP : 2 ^ (16 + 12 * 2 ^ s + 4 * X) ≤ P) :
    √(3 * (P : ℝ) * log P) / P ≤ 1 ∧
    ((2:ℝ) ^ (2 ^ s) + 1) * 4 ^ s / P + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * (√(3 * (P : ℝ) * log P) / P)
      + (2:ℝ) ^ (2 ^ s) * (10 / (P : ℝ) ^ 3) < 3 / 4 * c0 := by
  set u : ℝ := (2:ℝ) ^ X
  set v : ℝ := (2:ℝ) ^ (2 ^ s)
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hPr : (2:ℝ) ^ 16 * v ^ 12 * u ^ 4 ≤ P := by
    have e : (2:ℝ) ^ 16 * v ^ 12 * u ^ 4 = ((2 ^ (16 + 12 * 2 ^ s + 4 * X) : ℕ) : ℝ) := by
      simp only [u, v]; push_cast; rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring
    rw [e]; exact_mod_cast hP
  have hPpos : (0:ℝ) < P := lt_of_lt_of_le (by positivity) hPr
  have hP1 : (1:ℝ) ≤ P := by
    have : 1 ≤ P := le_trans Nat.one_le_two_pow hP
    exact_mod_cast this
  have hsq : (2:ℝ) ^ 8 * v ^ 6 * u ^ 2 ≤ √(P : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    calc ((2:ℝ) ^ 8 * v ^ 6 * u ^ 2) ^ 2 = (2:ℝ) ^ 16 * v ^ 12 * u ^ 4 := by ring
      _ ≤ (P : ℝ) := hPr
  have hsqpos : 0 < √(P : ℝ) := Real.sqrt_pos.mpr hPpos
  have hlog : log P ≤ 2 * √(P : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqpos
    rw [Real.log_sqrt hPpos.le] at h1
    linarith
  have hlog0 : 0 ≤ log (P : ℝ) := Real.log_nonneg hP1
  set μ := √(3 * (P : ℝ) * log P) / P
  have hμ0 : 0 ≤ μ := by positivity
  have hμsq : μ ^ 2 ≤ 6 / √(P : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hsqpos]
    calc 3 * (P : ℝ) * log P * √(P : ℝ) ≤ 3 * P * (2 * √(P : ℝ)) * √(P : ℝ) := by gcongr
      _ = 6 * P * (√(P : ℝ)) ^ 2 := by ring
      _ = 6 * (P : ℝ) ^ 2 := by rw [Real.sq_sqrt hPpos.le]; ring
  have hμsq2 : μ ^ 2 ≤ 6 / ((2:ℝ) ^ 8 * v ^ 6 * u ^ 2) :=
    hμsq.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
  have hv6 : 0 < v ^ 6 := by positivity
  have hu2 : 0 < u ^ 2 := by positivity
  have hμ1 : μ ≤ 1 := by
    have : μ ^ 2 ≤ 1 := by
      refine hμsq2.trans ?_
      rw [div_le_one (by positivity)]
      have a1 : (1:ℝ) ≤ v ^ 6 := one_le_pow₀ hv
      have a2 : (1:ℝ) ≤ u ^ 2 := one_le_pow₀ hu
      nlinarith
    nlinarith
  refine ⟨hμ1, ?_⟩
  have hn : ((2 ^ s : ℕ) : ℝ) ≤ v := by
    have : 2 ^ s < 2 ^ (2 ^ s) := Nat.lt_two_pow_self
    show ((2 ^ s : ℕ) : ℝ) ≤ (2:ℝ) ^ (2 ^ s)
    exact_mod_cast this.le
  have h3 : (3:ℝ) ^ (2 ^ s) ≤ v ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : (4:ℝ) ^ s ≤ v := by
    have : (4:ℝ) ^ s = 2 ^ (2 * s) := by rw [pow_mul]; norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) hs
  have hcu : 1 / u ≤ c0 := by rw [one_div]; exact hc0
  -- term 1
  have e1 : (v + 1) * 4 ^ s / P ≤ 1 / (5 * u) := by
    rw [div_le_div_iff₀ hPpos (by positivity)]
    have : (v + 1) * 4 ^ s ≤ 2 * v ^ 2 := by nlinarith
    calc (v + 1) * 4 ^ s * (5 * u) ≤ 2 * v ^ 2 * (5 * u) := by gcongr
      _ ≤ (2:ℝ) ^ 16 * v ^ 12 * u ^ 4 := by
          have a1 : v ^ 2 ≤ v ^ 12 := pow_le_pow_right₀ hv (by norm_num)
          have a2 : u ≤ u ^ 4 := by
            calc u = u ^ 1 := (pow_one u).symm
              _ ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
          have : (0:ℝ) ≤ v ^ 2 := by positivity
          nlinarith [mul_le_mul a1 a2 (by positivity) (by positivity)]
      _ ≤ 1 * P := by linarith
  -- term 3
  have e3 : v * (10 / (P : ℝ) ^ 3) ≤ 1 / (5 * u) := by
    have hP3 : (P : ℝ) ≤ (P : ℝ) ^ 3 := le_self_pow₀ hP1 (by norm_num)
    have : v * (10 / (P : ℝ) ^ 3) ≤ v * (10 / P) := by
      gcongr
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hPpos (by positivity)]
    have a1 : v ≤ v ^ 12 := by
      calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 12 := pow_le_pow_right₀ hv (by norm_num)
    have a2 : u ≤ u ^ 4 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
    nlinarith [mul_le_mul a1 a2 (by positivity) (by positivity)]
  -- term 2
  have e2 : ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ < 1 / (5 * u) := by
    have hle : ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ ≤ v ^ 3 * μ := by
      have : ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) ≤ v * v ^ 2 :=
        mul_le_mul hn h3 (by positivity) (by positivity)
      calc _ ≤ v * v ^ 2 * μ := by gcongr
        _ = v ^ 3 * μ := by ring
    refine lt_of_le_of_lt hle ?_
    have hsq2 : (v ^ 3 * μ) ^ 2 < (1 / (5 * u)) ^ 2 := by
      calc (v ^ 3 * μ) ^ 2 = v ^ 6 * μ ^ 2 := by ring
        _ ≤ v ^ 6 * (6 / ((2:ℝ) ^ 8 * v ^ 6 * u ^ 2)) := by gcongr
        _ = 6 / (256 * u ^ 2) := by field_simp; norm_num
        _ < (1 / (5 * u)) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2
  have hc0pos : 0 < c0 := lt_of_lt_of_le (by positivity) hc0
  have h5u : 1 / (5 * u) = (1 / u) / 5 := by field_simp
  linarith
end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators

lemma cubeT_perturb {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (s : ℕ)
    (a b : G → ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : ∀ y, |a y| ≤ 2) (hb : ∀ y, |b y - a y| ≤ μ) :
    |cubeT s b - cubeT s a| ≤
      ((Fintype.card G * Fintype.card G ^ s : ℕ) : ℝ) * (((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ) := by
  unfold cubeT
  rw [← Finset.sum_sub_distrib]
  have hcard : (univ : Finset (Fin s → Bool)).card = 2 ^ s := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hone : ∀ x : G, ∀ h : Fin s → G,
      |∏ w : Fin s → Bool, b (x + csum w h) - ∏ w : Fin s → Bool, a (x + csum w h)| ≤
        ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ := by
    intro x h
    have := prod_perturb (univ : Finset (Fin s → Bool)) (fun w => a (x + csum w h))
      (fun w => b (x + csum w h)) hμ0 hμ1 (fun w _ => ha _) (fun w _ => hb _)
    rwa [hcard] at this
  calc |∑ x : G, (∑ h : Fin s → G, ∏ w : Fin s → Bool, b (x + csum w h) -
          ∑ h : Fin s → G, ∏ w : Fin s → Bool, a (x + csum w h))|
      ≤ ∑ x : G, |∑ h : Fin s → G, ∏ w : Fin s → Bool, b (x + csum w h) -
          ∑ h : Fin s → G, ∏ w : Fin s → Bool, a (x + csum w h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : G, ∑ _h : Fin s → G, ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ := by
        apply Finset.sum_le_sum; intro x _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum (fun h _ => hone x h)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

lemma cubeT_upper {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (s : ℕ)
    (a : G → ℝ) (ha : ∀ y, |a y| ≤ 2) :
    cubeT s a ≤ ((Fintype.card G * Fintype.card G ^ s : ℕ) : ℝ) * (2:ℝ) ^ (2 ^ s) := by
  unfold cubeT
  have hone : ∀ x : G, ∀ h : Fin s → G,
      ∏ w : Fin s → Bool, a (x + csum w h) ≤ (2:ℝ) ^ (2 ^ s) := by
    intro x h
    have := abs_prod_le (univ : Finset (Fin s → Bool)) (fun w => a (x + csum w h))
      (c := 2) (fun w _ => ha _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact (le_abs_self _).trans this
  calc _ ≤ ∑ _x : G, ∑ _h : Fin s → G, (2:ℝ) ^ (2 ^ s) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun h _ => hone x h))
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

/-- Public copies of the reduction's private definitions. -/
noncomputable def cubeMeanQ {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
    ∏ w : Fin s → Bool, f (x + ∑ j, if w j then h j else 0)

def cellQ (a d L : ℕ) : Finset ℕ := (range L).image (fun i => a + i * d)

noncomputable def betaQ (s : ℕ) (α : ℝ) : ℝ := α ^ (2 ^ (2 ^ (s + 9)) : ℕ)

lemma cell_normal {P a d L : ℕ} (hP : 0 < P) (hd : 0 < d) (hQ : cellQ a d L ⊆ range P) :
    ∃ i ∈ range P ×ˢ (range (P + 1) ×ˢ range (P + 1)),
      cellQ i.1 i.2.1 i.2.2 = cellQ a d L := by
  have hmem : ∀ i < L, a + i * d < P := by
    intro i hi
    have : a + i * d ∈ cellQ a d L :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    exact Finset.mem_range.mp (hQ this)
  rcases L with _ | _ | L
  · refine ⟨(0, 1, 0), ?_, ?_⟩
    · simp [hP]
    · simp [cellQ]
  · have ha : a < P := by simpa using hmem 0 (by norm_num)
    refine ⟨(a, 1, 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · simp [cellQ]
  · have ha : a < P := by simpa using hmem 0 (by omega)
    have had : a + d < P := by simpa using hmem 1 (by omega)
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      simp only at hij
      exact Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hcard : (cellQ a d (L + 2)).card = L + 2 := by
      rw [cellQ, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hle := Finset.card_le_card hQ
    rw [hcard, Finset.card_range] at hle
    refine ⟨(a, d, L + 2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]; omega

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators Classical

lemma ite_mono {p q : Prop} [Decidable p] [Decidable q] {w : ℝ} (hw : 0 ≤ w) (h : p → q) :
    (if p then w else 0) ≤ (if q then w else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> linarith

variable {P : ℕ} [NeZero P]

def goodCell (P N : ℕ) (δ : ℝ) (ω : ZMod P → Bool) (Q : Finset ℕ) : Prop :=
  |∑ x ∈ Q, eps P N δ ω x| ≤ √(3 * (Q.card : ℝ) * log P)

def good (P N : ℕ) (δ : ℝ) (ω : ZMod P → Bool) : Prop :=
  (∀ i ∈ range P ×ˢ (range (P + 1) ×ˢ range (P + 1)), cellQ i.1 i.2.1 i.2.2 ⊆ range P →
    goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2)) ∧ goodCell P N δ ω (range P)

lemma event_bound {N : ℕ} (hP : 2 ≤ P) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (Q : Finset ℕ) (hQ : Q ⊆ range P) :
    ∑ ω : ZMod P → Bool, (if ¬ goodCell P N δ ω Q then wt δ ω else 0) ≤ 2 * ((P : ℝ) ^ 6)⁻¹ := by
  have hPr1 : (1:ℝ) < P := by exact_mod_cast (by omega : 1 < P)
  have hPr : (0:ℝ) < P := by linarith
  have hlogP : 0 < log (P:ℝ) := Real.log_pos hPr1
  have hexp : exp (-6 * log (P:ℝ)) = ((P:ℝ) ^ 6)⁻¹ := by
    rw [show -6 * log (P:ℝ) = -(log ((P:ℝ) ^ 6)) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
  rw [← hexp]
  have ht := tail_bound h0 h1
    ((Q.filter (fun x => x ∉ Icc 1 N)).image (fun x : ℕ => (x : ZMod P))) Q.card
    (card_image_le_Q Q) hlogP
  refine le_trans ?_ ht
  apply Finset.sum_le_sum; intro ω _
  apply ite_mono (wt_nonneg h0 h1 ω)
  intro hb
  unfold goodCell at hb
  rw [not_le, sum_eps_cast δ ω hQ] at hb
  exact hb

lemma bad_prob {N : ℕ} (hP : 2 ≤ P) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∑ ω : ZMod P → Bool, (if ¬ good P N δ ω then wt δ ω else 0) ≤ 10 / (P : ℝ) ^ 3 := by
  set I := range P ×ˢ (range (P + 1) ×ˢ range (P + 1)) with hI
  have hPr1 : (1:ℝ) < P := by exact_mod_cast (by omega : 1 < P)
  have hPr : (0:ℝ) < P := by linarith
  have hpt : ∀ ω : ZMod P → Bool, (if ¬ good P N δ ω then wt δ ω else 0) ≤
      ∑ i ∈ I, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) +
        (if ¬ goodCell P N δ ω (range P) then wt δ ω else 0) := by
    intro ω
    have hw := wt_nonneg h0 h1 ω
    have hnn : 0 ≤ ∑ i ∈ I, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith)
    have hlast : 0 ≤ (if ¬ goodCell P N δ ω (range P) then wt δ ω else 0) := by
      split_ifs <;> linarith
    by_cases hg : good P N δ ω
    · rw [if_neg (not_not.mpr hg)]; linarith
    · rw [if_pos hg]
      unfold good at hg
      rw [not_and_or] at hg
      rcases hg with hg | hg
      · push Not at hg
        obtain ⟨i, hi, hsub, hbad⟩ := hg
        have := Finset.single_le_sum (s := I)
          (f := fun i => if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
            ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0)
          (fun j _ => by split_ifs <;> linarith) hi
        simp only [if_pos (And.intro hsub hbad)] at this
        linarith
      · rw [if_pos hg]; linarith
  have hcell : ∀ i ∈ I, ∑ ω : ZMod P → Bool, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) ≤
        2 * ((P : ℝ) ^ 6)⁻¹ := by
    intro i _
    by_cases hsub : cellQ i.1 i.2.1 i.2.2 ⊆ range P
    · refine le_trans ?_ (event_bound (N := N) hP h0 h1 _ hsub)
      apply Finset.sum_le_sum; intro ω _
      exact ite_mono (wt_nonneg h0 h1 ω) (fun h => h.2)
    · have : ∀ ω : ZMod P → Bool, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) = 0 :=
        fun ω => if_neg (fun h => hsub h.1)
      simp only [this, Finset.sum_const_zero]; positivity
  have hglob := event_bound (N := N) hP h0 h1 (range P) (subset_refl _)
  have hcardI : (I.card : ℝ) = P * ((P + 1) * (P + 1)) := by
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
    push_cast; ring
  calc _ ≤ ∑ ω : ZMod P → Bool, (∑ i ∈ I, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) +
        (if ¬ goodCell P N δ ω (range P) then wt δ ω else 0)) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ = ∑ i ∈ I, ∑ ω : ZMod P → Bool, (if cellQ i.1 i.2.1 i.2.2 ⊆ range P ∧
          ¬ goodCell P N δ ω (cellQ i.1 i.2.1 i.2.2) then wt δ ω else 0) +
        ∑ ω : ZMod P → Bool, (if ¬ goodCell P N δ ω (range P) then wt δ ω else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ ∑ _i ∈ I, 2 * ((P : ℝ) ^ 6)⁻¹ + 2 * ((P : ℝ) ^ 6)⁻¹ :=
        add_le_add (Finset.sum_le_sum hcell) hglob
    _ = ((P : ℝ) * ((P + 1) * (P + 1)) + 1) * (2 * ((P : ℝ) ^ 6)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardI]; ring
    _ ≤ 10 / (P : ℝ) ^ 3 := by
        rw [← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (0:ℝ) < (P:ℝ) ^ 3 := by positivity
        have hP1 : (1:ℝ) ≤ P := hPr1.le
        have : ((P : ℝ) * ((P + 1) * (P + 1)) + 1) * 2 ≤ 10 * (P:ℝ) ^ 3 := by nlinarith
        calc ((P : ℝ) * ((P + 1) * (P + 1)) + 1) * 2 * (P:ℝ) ^ 3
            ≤ 10 * (P:ℝ) ^ 3 * (P:ℝ) ^ 3 := by gcongr
          _ = 10 * (P:ℝ) ^ 6 := by ring

end OMA.E138Round

namespace OMA.E138Round

open Finset Real
open scoped BigOperators Classical

theorem round_main :
    ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
      P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
      let s := k - 1
      let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ s)
      let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
      2 < (N : ℝ)^η →
      (τ / 2)^3 ≤ cubeMeanQ (P := P) s (fun x => iB N A x.val) →
      ∃ (B : Finset ℕ) (α : ℝ), B ⊆ range P ∧ 0 < α ∧ α ≤ 1/2 ∧
        α < cubeMeanQ (P := P) s (fun x => gB P B x.val) ∧
        √η ≤ betaQ s α ∧ betaQ s α ≤ (2 : ℝ) ^ (-20 : ℤ) ∧
        ∀ (a d L : ℕ), 0 < d → cellQ a d L ⊆ range P →
          let Q := cellQ a d L
          |(∑ x ∈ Q, gB P B x) - (∑ x ∈ Q, iB N A x)| ≤
            √(3 * (Q.card : ℝ) * log P) +
              (Q.card : ℝ) / (P : ℝ) * √(3 * (P : ℝ) * log P) := by
  intro k N P _ hk hN hp hPN _hP4 A hA _hAd s τ η _hpow hcube
  -- basic facts
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hN
  have hNP : N < P := by omega
  have hP0 : 0 < P := by omega
  have hP2 : 2 ≤ P := hp.two_le
  have hPr : (0:ℝ) < P := by exact_mod_cast hP0
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (A.card : ℝ) / N := ⟨_, rfl⟩
  have hAcard : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hNr]; exact_mod_cast hAcard
  have hδN : δ * N = A.card := by rw [hδ]; field_simp
  -- the coin model
  let F0 : ZMod P → ℝ := fun y => iB N A y.val
  let E : ZMod P → Bool → ℝ := fun y b =>
    if y.val ∈ Icc 1 N then 0 else (if b then 1 else 0) - δ
  have hE : ∀ y, ∑ b, pw δ b * E y b = 0 := by
    intro y
    simp only [E, Fintype.sum_bool, pw, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  have hF : ∀ y, |F0 y| ≤ 1 := by
    intro y
    simp only [F0, iB]
    rw [← hδ]
    by_cases h1 : y.val ∈ A
    · have h2 : y.val ∈ Icc 1 N := hA h1
      rw [if_pos h1, if_pos h2, mul_one, abs_le]; constructor <;> linarith
    · rw [if_neg h1]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hEb : ∀ y b, |E y b| ≤ 1 := by
    intro y b
    simp only [E]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hFE : ∀ y b, |F0 y + E y b| ≤ 2 := fun y b =>
    (abs_add_le _ _).trans (by linarith [hF y, hEb y b])
  let m : (ZMod P → Bool) → ℝ := fun ω => ((Bset P N A ω).card : ℝ) / P - δ
  have hkey : ∀ ω (y : ZMod P), gB P (Bset P N A ω) y.val = F0 y + E y (ω y) - m ω := by
    intro ω y
    have := gB_eq hA ω (ZMod.val_lt y)
    rw [← hδ, eps_val] at this
    rw [this]
  have hmsum : ∀ ω, m ω * P = ∑ x ∈ range P, eps P N δ ω x := by
    intro ω
    rw [sum_eps hNP]
    simp only [m]
    rw [card_Bset hA ω]
    push_cast
    rw [sub_mul, div_mul_cancel₀ _ hPr.ne']
    linear_combination (-1:ℝ) * hδN
  -- parameters
  set μ0 : ℝ := √(3 * (P:ℝ) * log P) / P with hμ0_def
  have hμ00 : 0 ≤ μ0 := by positivity
  obtain ⟨hc0l, hc0u⟩ := c0_lower hk
  have hc0 : ((2:ℝ) ^ X0 k)⁻¹ ≤ (τ / 2) ^ 3 := hc0l
  have hc0u' : (τ / 2) ^ 3 ≤ 1 / 8 := hc0u
  have hc0pos : 0 < (τ / 2) ^ 3 := lt_of_lt_of_le (by positivity) hc0
  have hPbig : 2 ^ (16 + 12 * 2 ^ s + 4 * X0 k) ≤ P := P_large hk hN hNP
  obtain ⟨hμ1, herr⟩ := errors hc0 (two_mul_le_two_pow s) hPbig
  rw [← hμ0_def] at hμ1 herr
  set α : ℝ := (τ / 2) ^ 3 / 4 with hα_def
  have hmgood : ∀ ω, good P N δ ω → |m ω| ≤ μ0 := by
    intro ω hg
    have h2 := hg.2
    unfold goodCell at h2
    rw [Finset.card_range] at h2
    have : m ω = (∑ x ∈ range P, eps P N δ ω x) / P := by
      rw [← hmsum]; field_simp
    rw [this, abs_div, abs_of_pos hPr, hμ0_def]
    exact div_le_div_of_nonneg_right h2 hPr.le
  -- cube quantities
  set C : ℝ := ((Fintype.card (ZMod P) * Fintype.card (ZMod P) ^ s : ℕ) : ℝ) with hC_def
  have hC : C = (P:ℝ) ^ (s + 1) := by
    rw [hC_def, ZMod.card]; push_cast; ring
  have hCpos : 0 < C := by rw [hC]; positivity
  have hY : ∀ ω, cubeMeanQ (P := P) s (fun x => gB P (Bset P N A ω) x.val) =
      cubeT s (fun y => F0 y + E y (ω y) - m ω) / C := by
    intro ω
    unfold cubeMeanQ
    refine (cm_eq (P := P) s (fun x => gB P (Bset P N A ω) x.val)).trans ?_
    rw [hC]
    congr 2
    funext y
    exact hkey ω y
  have hX0 : cubeMeanQ (P := P) s (fun x => iB N A x.val) = cubeT s F0 / C := by
    unfold cubeMeanQ
    refine (cm_eq (P := P) s (fun x => iB N A x.val)).trans ?_
    rw [hC]
  have hex : ∃ ω, good P N δ ω ∧
      α < cubeMeanQ (P := P) s (fun x => gB P (Bset P N A ω) x.val) := by
    by_contra hne
    push Not at hne
    have hXgood : ∀ ω, good P N δ ω → cubeT s (fun y => F0 y + E y (ω y)) ≤
        C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0) := by
      intro ω hg
      have hp' := cubeT_perturb s (fun y => F0 y + E y (ω y))
        (fun y => F0 y + E y (ω y) - m ω) hμ00 hμ1 (fun y => hFE y (ω y))
        (fun y => by
          rw [show F0 y + E y (ω y) - m ω - (F0 y + E y (ω y)) = -(m ω) by ring, abs_neg]
          exact hmgood ω hg)
      rw [← hC_def] at hp'
      have hy := hne ω hg
      rw [hY ω, div_le_iff₀ hCpos] at hy
      have := (abs_le.mp hp').1
      nlinarith
    have hXall : ∀ ω : ZMod P → Bool, cubeT s (fun y => F0 y + E y (ω y)) ≤
        C * (2:ℝ) ^ (2 ^ s) := by
      intro ω
      have := cubeT_upper s (fun y => F0 y + E y (ω y)) (fun y => hFE y (ω y))
      rwa [← hC_def] at this
    have hKnn : 0 ≤ C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0) := by positivity
    have hsplit : ∀ ω : ZMod P → Bool, wt δ ω * cubeT s (fun y => F0 y + E y (ω y)) ≤
        wt δ ω * (C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0)) +
          (if ¬ good P N δ ω then wt δ ω else 0) * (C * (2:ℝ) ^ (2 ^ s)) := by
      intro ω
      have hw := wt_nonneg hδ0 hδ1 ω
      by_cases hg : good P N δ ω
      · rw [if_neg (not_not.mpr hg), zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hXgood ω hg) hw
      · rw [if_pos hg]
        have h1 := mul_le_mul_of_nonneg_left (hXall ω) hw
        have h2 : 0 ≤ wt δ ω * (C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0)) :=
          mul_nonneg hw hKnn
        linarith
    have hbad := bad_prob (P := P) (N := N) hP2 hδ0 hδ1
    have hupper : ∑ ω : ZMod P → Bool, wt δ ω * cubeT s (fun y => F0 y + E y (ω y)) ≤
        C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0) +
          10 / (P:ℝ) ^ 3 * (C * (2:ℝ) ^ (2 ^ s)) := by
      calc _ ≤ ∑ ω : ZMod P → Bool, (wt δ ω * (C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0)) +
          (if ¬ good P N δ ω then wt δ ω else 0) * (C * (2:ℝ) ^ (2 ^ s))) :=
            Finset.sum_le_sum (fun ω _ => hsplit ω)
        _ = C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0) +
            (∑ ω : ZMod P → Bool, (if ¬ good P N δ ω then wt δ ω else 0)) *
              (C * (2:ℝ) ^ (2 ^ s)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, wt_sum, one_mul]
        _ ≤ _ := by
            have : 0 ≤ C * (2:ℝ) ^ (2 ^ s) := by positivity
            nlinarith
    have hlower := cube_expect hδ0 hδ1 s F0 E hE hF hFE
    have hdeg := card_degenerate (G := ZMod P) s
    rw [ZMod.card] at hdeg
    have hdegR : (((univ.filter (fun h : Fin s → ZMod P =>
        ¬ Function.Injective (fun w => csum w h))).card * Fintype.card (ZMod P) : ℕ) : ℝ) ≤
        4 ^ s * (P:ℝ) ^ s := by
      rw [ZMod.card]; exact_mod_cast hdeg
    have hF0T : C * ((τ / 2) ^ 3) ≤ cubeT s F0 := by
      have := hcube
      rw [hX0, le_div_iff₀ hCpos] at this
      linarith
    have hT1 : ((2:ℝ) ^ (2 ^ s) + 1) * (4 ^ s * (P:ℝ) ^ s) =
        C * (((2:ℝ) ^ (2 ^ s) + 1) * 4 ^ s / P) := by
      rw [hC]; field_simp; ring
    have hmain : C * ((τ / 2) ^ 3 - ((2:ℝ) ^ (2 ^ s) + 1) * 4 ^ s / P) ≤
        C * (α + ((2 ^ s : ℕ) : ℝ) * 3 ^ (2 ^ s) * μ0 + (2:ℝ) ^ (2 ^ s) * (10 / (P:ℝ) ^ 3)) := by
      have h1 : ((2:ℝ) ^ (2 ^ s) + 1) * (((univ.filter (fun h : Fin s → ZMod P =>
          ¬ Function.Injective (fun w => csum w h))).card * Fintype.card (ZMod P) : ℕ) : ℝ) ≤
          ((2:ℝ) ^ (2 ^ s) + 1) * (4 ^ s * (P:ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hdegR (by positivity)
      nlinarith
    have hmain' := le_of_mul_le_mul_left hmain hCpos
    rw [hα_def] at hmain'
    linarith
  obtain ⟨ω, hg, hαY⟩ := hex
  have hαpos : 0 < α := by rw [hα_def]; positivity
  have hα12 : α ≤ 1 / 2 := by rw [hα_def]; linarith
  refine ⟨Bset P N A ω, α, ?_, hαpos, hα12, hαY, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hA h)
      exact Finset.mem_range.mpr (by omega)
    · exact (Finset.mem_filter.mp h).1
  · have hα' : ((2:ℝ) ^ (X0 k + 2))⁻¹ ≤ α := by
      have e : ((2:ℝ) ^ (X0 k + 2))⁻¹ = ((2:ℝ) ^ X0 k)⁻¹ / 4 := by
        rw [pow_add, mul_inv]; norm_num; ring
      rw [e, hα_def]
      exact div_le_div_of_nonneg_right hc0 (by norm_num)
    exact beta_lower hk hα'
  · exact beta_upper hαpos hα12 s
  · intro a d L hd hsub
    dsimp only
    obtain ⟨i, hi, hieq⟩ := cell_normal hP0 hd hsub
    have hgc := hg.1 i hi (hieq ▸ hsub)
    rw [hieq] at hgc
    unfold goodCell at hgc
    have hdiff : (∑ x ∈ cellQ a d L, gB P (Bset P N A ω) x) - (∑ x ∈ cellQ a d L, iB N A x) =
        (∑ x ∈ cellQ a d L, eps P N δ ω x) - ((cellQ a d L).card : ℝ) * m ω := by
      rw [← Finset.sum_sub_distrib]
      calc _ = ∑ x ∈ cellQ a d L, (eps P N δ ω x - m ω) := by
            apply Finset.sum_congr rfl
            intro x hx
            have := gB_eq hA ω (Finset.mem_range.mp (hsub hx))
            rw [← hδ] at this
            rw [this]; simp only [m]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hdiff]
    calc |(∑ x ∈ cellQ a d L, eps P N δ ω x) - ((cellQ a d L).card : ℝ) * m ω|
        ≤ |∑ x ∈ cellQ a d L, eps P N δ ω x| + |((cellQ a d L).card : ℝ) * m ω| :=
          abs_sub _ _
      _ ≤ √(3 * ((cellQ a d L).card : ℝ) * log P) + ((cellQ a d L).card : ℝ) * μ0 := by
          apply add_le_add hgc
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hmgood ω hg) (Nat.cast_nonneg _)
      _ = _ := by rw [hμ0_def]; ring

end OMA.E138Round

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3.H2 :=
  OMA.E138Round.round_main

