import OMAReductions.R_erdos_1156_R3
-- Step H1 of reductions/erdos-1156.R3.lean, in one file: the regime split (R2.H1: L18 and L19 of the compiled proof)
-- and the dense high score alternative (R2.H3.R1.H1). Both proof scripts are those of Route B, unchanged.

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def width (n : ℕ) := powN n (1/100) / 3
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
def Short (n k l : ℕ) : Prop :=
  Win n l ∧ k < l ∧ (l : ℝ) ≤ (k : ℝ) + 1 + powN n (1/100)
variable {n : ℕ}
def pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
theorem L1 {A B : Graph n → Prop} (h : ∀ G, A G → B G) :
    pr n A ≤ pr n B := by
  unfold pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h G (Finset.mem_filter.mp hG).2⟩
theorem L2 (A B : Graph n → Prop) :
    pr n (fun G => A G ∨ B G) ≤ pr n A + pr n B := by
  unfold pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
  exact hG
theorem L3 (n : ℕ) (a : ℝ) :
    probNear n a (width n) = pr n (fun G => |(chi G : ℝ) - a| < width n) := by
  unfold probNear pr
  congr 2
theorem L4 {a : ℝ} (h : ∃ l : ℕ, Win n l ∧ |(l : ℝ) - a| < width n) :
    ∃ k : ℕ, Base n k ∧ ∀ l : ℕ, Win n l → |(l : ℝ) - a| < width n → Short n k l := by
  obtain ⟨hw, ha⟩ := Nat.find_spec h
  have ht := hw.1
  have he : Nat.find h - 1 + 1 = Nat.find h := by omega
  refine ⟨Nat.find h - 1, by unfold Base; rwa [he], ?_⟩
  intro l hl hl'
  have hm := Nat.find_min' h (show Win n l ∧ |(l : ℝ) - a| < width n from ⟨hl, hl'⟩)
  refine ⟨hl, by omega, ?_⟩
  have hc : ((Nat.find h - 1 : ℕ) : ℝ) + 1 = (Nat.find h : ℝ) := by exact_mod_cast he
  unfold width at ha hl'
  have hp : 0 ≤ powN n (1/100) := by unfold powN; positivity
  linarith! only [hc, hp, (abs_lt.mp ha).1, (abs_lt.mp hl').2]
abbrev Score (n : ℕ) := Graph n → ℕ → ℝ
def Necessary (U : Score n) (t : ℝ) : Prop :=
  pr n (fun G => Win n (chi G) ∧ U G (chi G) < -t) ≤ err n
def Stable (U : Score n) (t : ℝ) : Prop :=
  ∀ k l, Base n k → Short n k l → ∀ G, U G l ≤ U G k + t
def Enough (V : Score n) (t : ℝ) : Prop :=
  ∀ k, Base n k → pr n (fun G => t ≤ V G k ∧ k < chi G) ≤ err n
def Rare (U V : Score n) (t : ℝ) : Prop :=
  ∀ k, Base n k → pr n (fun G => -2*t ≤ U G k ∧ V G k < t) ≤ err n
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L11 (n : ℕ) : 0 ≤ err n := by
  have hh : 0 ≤ Real.log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold err
  exact le_min (by norm_num) (by positivity)
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def proper (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def allG (n : ℕ) : Finset (Graph n) := Finset.univ
def Dense (n b : ℕ) (y : ℝ) : Prop :=
  |(b : ℝ) - g n| ≤ 5 ∧ nu n b = powN n (1+y) ∧ -1/100 ≤ y ∧ y ≤ 51/100
def bins (S : Block n) (k a : ℕ) : Finset (Fam n) :=
  Finset.univ.filter fun P =>
    disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
def countK (n k : ℕ) (G : Graph n) :=
  num (bins (Finset.univ : Block n) k n) (proper G)
def lowK (n : ℕ) := ⌊(n : ℝ) / (g n + 1 / (2 * Real.sqrt (L n)))⌋₊
def highK (n : ℕ) := ⌈(n : ℝ) / (g n - 1 / (2 * Real.sqrt (L n)))⌉₊
def muChi (n : ℕ) := av (allG n) fun G => (chi G : ℝ)
def bal (n k : ℕ) (G : Graph n) : ℝ :=
  num (bins (Finset.univ : Block n) k n) fun P =>
    proper G P ∧ ∀ U ∈ P, n/k ≤ U.card ∧ U.card ≤ n/k + 1
theorem L12_aux1 (G : Graph n) (k : ℕ) : chi G ≤ k ↔ G.Colorable k := by
  constructor
  · intro h
    exact SimpleGraph.Colorable.mono h
      (SimpleGraph.colorable_chromaticNumber (SimpleGraph.colorable_of_fintype G))
  · intro h
    have H := ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_le_iff_colorable.mpr h)
      (ENat.natCast_ne_top k)
    rwa [ENat.toNat_natCast] at H
theorem L12_aux2 (G H : Graph n) (v : Fin n)
    (he : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → H.Adj a b) :
    (chi G : ℝ) ≤ chi H + 1 := by
  obtain ⟨c⟩ := (L12_aux1 H _).mp le_rfl
  have h : chi G ≤ chi H + 1 := by
    apply (L12_aux1 G _).mpr
    refine ⟨SimpleGraph.Coloring.mk
      (fun a => if a = v then Fin.last (chi H) else (c a).castSucc) ?_⟩
    intro a b hab
    by_cases ha : a = v
    · have hb : b ≠ v := fun e => hab.ne (ha.trans e.symm)
      simpa only [if_pos ha, if_neg hb] using (Fin.castSucc_ne_last (c b)).symm
    by_cases hb : b = v
    · simpa only [if_pos hb, if_neg ha] using Fin.castSucc_ne_last (c a)
    simp only [if_neg ha, if_neg hb]
    exact fun e => c.valid (he a b ha hb hab) (Fin.castSucc_injective _ e)
  exact_mod_cast h
theorem L12_aux3 {α : Type} [Fintype α] [Nonempty α] (X : α → ℝ)
    (h : ∀ x y, X x ≤ X y + 1) (t : ℝ) :
    Finset.univ.expect (fun x => Real.exp (t * (X x - Finset.univ.expect X))) ≤
      Real.exp (t^2 / 8) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ := (PMF.uniformOfFintype α).toMeasure
  have avg (f : α → ℝ) : (∫ x, f x ∂μ) = Finset.univ.expect f := by
    unfold μ
    rw [PMF.integral_eq_sum, Finset.expect_eq_sum_div_card]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, ← Finset.sum_mul, Finset.card_univ, div_eq_mul_inv, mul_comm]
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ X Finset.univ_nonempty
  have b : ∀ᵐ x ∂μ, X x ∈ Set.Icc (X a) (X a + 1) :=
    Filter.Eventually.of_forall fun x => ⟨ha x (Finset.mem_univ _), h x a⟩
  have H := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (measurable_of_countable X).aemeasurable b).mgf_le t
  unfold ProbabilityTheory.mgf at H
  simp only [avg, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
    Real.norm_eq_abs, add_sub_cancel_left, abs_one] at H
  convert H using 2
  ring
theorem L12_aux4 (B : Graph n → Graph n → Graph n)
    (hB : ∀ G H, B (B G H) (B H G) = G) (f : Graph n → ℝ) :
    (Finset.univ.expect fun G => Finset.univ.expect fun H => f (B G H)) =
      Finset.univ.expect f := by
  let T (p : Graph n × Graph n) := (B p.1 p.2, B p.2 p.1)
  have hT : Function.Involutive T := fun ⟨G,H⟩ => Prod.ext (hB G H) (hB H G)
  have h := Equiv.sum_comp (Function.Involutive.toPerm T hT) (fun p : Graph n × Graph n => f p.1)
  change (∑ p : Graph n × Graph n, f (B p.1 p.2)) = ∑ p : Graph n × Graph n, f p.1 at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_div, h, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ]
  field_simp
theorem L12_aux5 : ∃ B : Block n → Graph n → Graph n → Graph n,
    ∀ S G H u v, (B S G H).Adj u v = if max u v ∈ S then G.Adj u v else H.Adj u v := by
  let B (S : Block n) (G H : Graph n) : Graph n := {
    Adj := fun u v => if max u v ∈ S then G.Adj u v else H.Adj u v
    symm := by
      constructor
      intro u v
      rw [max_comm v u]
      split <;> exact fun h => h.symm
    loopless := by
      constructor
      intro u
      split <;> exact fun h => h.ne rfl }
  exact ⟨B, fun _ _ _ _ _ => rfl⟩
set_option maxHeartbeats 1500000 in
theorem L12_aux6 (t : ℝ) :
    Finset.univ.expect (fun G : Graph n => Real.exp (t * ((chi G : ℝ) - muChi n))) ≤
      Real.exp (n * (t^2 / 8)) := by
  obtain ⟨B, h⟩ := L12_aux5 (n := n)
  let X (S : Block n) (G : Graph n) :=
    Finset.univ.expect fun H => (chi (B S G H) : ℝ)
  have ex (S : Block n) (f : Graph n → ℝ) :
      (Finset.univ.expect fun G => Finset.univ.expect fun H => f (B S G H)) =
        Finset.univ.expect f := by
    apply L12_aux4
    intro G H
    apply SimpleGraph.ext
    funext a b
    simp only [h]
    split <;> rfl
  have key (S : Block n) :
      Finset.univ.expect (fun G => Real.exp (t * (X S G - muChi n))) ≤
        Real.exp (S.card * (t^2 / 8)) := by
    induction S using Finset.induction_on with
    | empty =>
      have hb (G H : Graph n) : B ∅ G H = H := by
        apply SimpleGraph.ext
        funext a b
        simp [h]
      have hx (G : Graph n) : X ∅ G = muChi n := by
        simp only [X, hb, Finset.expect_eq_sum_div_card, muChi, av, allG]
      simp [hx, Finset.expect_const Finset.univ_nonempty]
    | @insert i S hi ih =>
      let Z (G R : Graph n) := X (insert i S) (B {i} R G)
      have avg (G : Graph n) : Finset.univ.expect (Z G) = X S G := by
        have e (R H : Graph n) : B (insert i S) (B {i} R G) H = B S G (B {i} R H) := by
          apply SimpleGraph.ext
          funext a b
          by_cases he : max a b = i
          · simp [h, he, hi]
          simp [h, he]
        simp only [Z, X, e]
        exact ex {i} (fun H => (chi (B S G H) : ℝ))
      have bd (G R Q : Graph n) : Z G R ≤ Z G Q + 1 := by
        unfold Z X
        rw [← Finset.expect_const (Finset.univ_nonempty (α := Graph n)) (1 : ℝ),
          ← Finset.expect_add_distrib]
        apply Finset.expect_le_expect
        intro H _
        apply L12_aux2 _ _ i
        intro a b ha hb
        have he : max a b ≠ i := by rcases max_choice a b with e | e <;> simp [e, ha, hb]
        simp [h, he]
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Real.exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
      rw [← ex {i} (fun G => Real.exp (t * (X (insert i S) G - muChi n))),
          Finset.expect_comm, Finset.expect_mul]
      apply Finset.expect_le_expect
      intro G _
      have hg := L12_aux3 (Z G) (bd G) t
      rw [avg] at hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
      rw [Finset.mul_expect]
      apply Finset.expect_le_expect
      intro R _
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold Z
      exact le_of_eq (by ring)
  have hb (G H : Graph n) : B Finset.univ G H = G := by
    apply SimpleGraph.ext
    funext a b
    simp [h]
  simpa only [X, hb, Finset.expect_const Finset.univ_nonempty, Finset.card_univ,
    Fintype.card_fin] using key Finset.univ
theorem L12_aux7 (hn : cutoff ≤ n) : 2^200 ≤ L n ∧ 1 < n := by
  let f (x : ℕ) := 2^x
  have H (m : ℕ) : 10000 ≤ f^[m] 10000 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self (n := _) |>.le)
  have hm : 200 ≤ f^[3] 10000 := le_trans (by norm_num : 200 ≤ (10000:ℕ)) (H 3)
  have he : 2^(2^200) ≤ n := by
    refine le_trans ?_ hn
    change f (f 200) ≤ f^[5] 10000
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have hn' : 1 < n := lt_of_lt_of_le (by norm_num : 1 < (10000:ℕ)) ((H 5).trans hn)
  refine ⟨?_, hn'⟩
  have hr : (2:ℝ)^(2^200 : ℕ) ≤ n := by exact_mod_cast he
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl
theorem L12 (hn : cutoff ≤ n) (t : ℝ) (ht : 0 < t) :
    pr n (fun G => t ≤ |(chi G : ℝ) - muChi n|) ≤
      2 * Real.exp (-2*t^2/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans (L12_aux7 hn).2)
  let s := 4*t/n
  have hs : 0 < s := by unfold s; positivity
  let Z (G : Graph n) := (chi G : ℝ) - muChi n
  let A (G : Graph n) := t ≤ |Z G|
  have iden : pr n A = Finset.univ.expect (fun G => if A G then (1:ℝ) else 0) := by
    rw [Finset.expect_eq_sum_div_card, ← L7, Finset.card_univ]
    rfl
  change pr n A ≤ _
  rw [iden]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (s*t))
  calc
    _ ≤ Finset.univ.expect (fun G => Real.exp (s * Z G) + Real.exp (-s * Z G)) := by
      rw [Finset.expect_mul]
      apply Finset.expect_le_expect
      intro G _
      split_ifs with h
      · rw [one_mul]
        rcases le_abs.mp h with h' | h'
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hs.le)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact (Real.exp_le_exp.mpr (show s*t ≤ -s * Z G by nlinarith)).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
      · rw [zero_mul]
        positivity
    _ ≤ Real.exp (n * (s^2/8)) + Real.exp (n * ((-s)^2/8)) := by
      rw [Finset.expect_add_distrib]
      exact add_le_add (L12_aux6 s) (L12_aux6 (-s))
    _ = _ := by
      rw [neg_sq, ← two_mul, mul_assoc, ← Real.exp_add]
      congr 2
      unfold s
      field_simp
      ring
set_option maxHeartbeats 800000 in
theorem L13_aux1 (hn : cutoff ≤ n) :
    10^20 ≤ Real.sqrt (L n) ∧ 10^40 ≤ L n ∧
    0 ≤ Real.log (L n) ∧ (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) ∧
    Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 ∧
    Real.log n = L n * Real.log 2 ∧ (L n)^12 ≤ (n:ℝ) ∧ L n ≤ g n ∧ g n ≤ 2*L n-2 := by
  have hl : 10^40 ≤ L n := le_trans (by norm_num) (L12_aux7 hn).1
  have h1 : (1:ℝ) < n := by exact_mod_cast (L12_aux7 hn).2
  clear hn
  have hp : 0 < L n := by linarith
  have hq := Real.sqrt_pos_of_pos hp
  have hs := Real.sq_sqrt hp.le
  have hr : 10^20 ≤ Real.sqrt (L n) := by nlinarith
  have hy := Real.log_nonneg (show 1 ≤ L n by linarith)
  have hs' := Real.log_sqrt hp.le
  have hb := Real.pow_div_factorial_le_exp (Real.log (Real.sqrt (L n)))
    (Real.log_nonneg (by linarith)) 2
  rw [Real.exp_log hq, hs'] at hb
  norm_num at hb
  have hy2 : (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) := by
    nlinarith [sq_nonneg (Real.log (L n) - 10)]
  have hy' : Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 := by
    nlinarith [mul_le_mul_of_nonneg_right hr hq.le]
  have he : Real.log n = L n * Real.log 2 := by
    unfold L
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have ha := Real.log_two_gt_d9
  have h0 : 0 < Real.log 2 := by linarith
  have hh : Real.sqrt (L n) ≤ L n := by nlinarith
  refine ⟨hr, hl, hy, hy2, hy', he, ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow, he]
    norm_num
    nlinarith
  · unfold g
    have h : 2 * Real.log (L n) / Real.log 2 ≤ L n - 2 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith
  · unfold g
    linarith [div_nonneg (show 0 ≤ 2 * Real.log (L n) by positivity) h0.le]
theorem L13_aux2 (hn : cutoff ≤ n) :
    L n ≤ (n:ℝ) ∧ (1:ℝ) ≤ n ∧
    (1:ℝ) ≤ g n + 1 / (2 * Real.sqrt (L n)) ∧
    L n ≤ g n - 1 / (2 * Real.sqrt (L n)) + 1 ∧
    g n + 1 / (2 * Real.sqrt (L n)) ≤ 2*L n := by
  obtain ⟨hr, hl, _, _, _, _, hN, hg, hg'⟩ := L13_aux1 hn
  clear hn
  have h : L n ≤ (n:ℝ) :=
    by
      refine le_trans ?_ hN
      simpa using pow_le_pow_right₀ (show 1 ≤ L n by linarith) (by norm_num : 1 ≤ (12:ℕ))
  have hp : 0 < 2 * Real.sqrt (L n) := by linarith
  have h1 : 1 / (2 * Real.sqrt (L n)) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h0 : 0 < 1 / (2 * Real.sqrt (L n)) := by positivity
  exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩
theorem L13_aux3 {k : ℕ} (G : Graph n) (hk : k ≤ n) (hc : chi G ≤ k) :
    ∃ f : Fin n → Fin k, Function.Surjective f ∧
      ∀ u v, G.Adj u v → f u ≠ f v := by
  let A := Finset.univ.filter fun f : Fin n → Fin k => ∀ u v, G.Adj u v → f u ≠ f v
  let S (f : Fin n → Fin k) := Finset.univ.image f
  obtain ⟨c⟩ := (L12_aux1 G _).mp hc
  have hA : A.Nonempty :=
    ⟨fun x => c x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => c.valid h⟩⟩
  obtain ⟨f, hf, hm⟩ := Finset.exists_max_image A (fun f => (S f).card) hA
  have h := (Finset.mem_filter.mp hf).2
  refine ⟨f, ?_, h⟩
  intro i
  by_contra he
  have hi : i ∉ S f := by simpa [S] using he
  have hlt : (S f).card < (Finset.univ : Block n).card := by
    have H := Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ (S f))).mpr
      ⟨i, Finset.mem_univ _, hi⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at H ⊢
    omega
  have mem (x) : f x ∈ S f := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  obtain ⟨u, _, v, _, huv, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    hlt (f := f) (fun x _ => mem x)
  let g (x) := if x = u then i else f x
  have hg : g ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro a b hab
    have H (x) : f x ≠ i := fun hx => he ⟨x, hx⟩
    unfold g
    split_ifs with hu hv
    · exact (hab.ne (hu.trans hv.symm)).elim
    · exact (H _).symm
    · exact H _
    · exact h _ _ hab
  apply (not_lt_of_ge (hm _ hg))
  apply Finset.card_lt_card
  apply Finset.ssubset_iff.mpr
  refine ⟨i, hi, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [g]⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
  by_cases hx : x = u
  · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [g, huv.symm, hx, e]⟩
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp [g, hx]⟩
theorem L13_aux4 {k : ℕ} (G : Graph n) (f : Fin n → Fin k) (hs : Function.Surjective f)
    (hp : ∀ u v, G.Adj u v → f u ≠ f v) :
    ∃ P ∈ bins (Finset.univ : Block n) k n, proper G P ∧
      ∀ U ∈ P, ∃ i, U = Finset.univ.filter (fun v => f v = i) := by
  let B (i) := Finset.univ.filter fun v => f v = i
  let P := Finset.univ.image B
  have e (i v) : v ∈ B i ↔ f v = i := by simp [B]
  have hB (U) (h : U ∈ P) : ∃ i, U = B i := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, rfl⟩
  have inj : Function.Injective B := by
    intro i j h
    obtain ⟨v, hv⟩ := hs i
    exact hv.symm.trans ((e j v).mp (h ▸ (e i v).mpr hv))
  refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_, hB⟩
  · intro U hU V hV hne
    obtain ⟨i, rfl⟩ := hB _ hU
    obtain ⟨j, rfl⟩ := hB _ hV
    exact Finset.disjoint_left.mpr fun {v} hi hj =>
      hne (congrArg B (((e i v).mp hi).symm.trans ((e j v).mp hj)))
  · apply Finset.eq_univ_of_forall
    intro v
    exact Finset.mem_biUnion.mpr ⟨B (f v), Finset.mem_image.mpr
      ⟨f v, Finset.mem_univ _, rfl⟩, (e _ v).mpr rfl⟩
  · simp [P, Finset.card_image_of_injOn inj.injOn]
  · intro U hU
    obtain ⟨i, rfl⟩ := hB _ hU
    obtain ⟨v, hv⟩ := hs i
    exact ⟨Finset.card_pos.mpr ⟨v, (e i v).mpr hv⟩, by simpa using Finset.card_le_univ (B i)⟩
  · intro U hU
    obtain ⟨i, rfl⟩ := hB _ hU
    intro u hu v hv hadj
    exact hp u v hadj (((e i u).mp hu).trans ((e i v).mp hv).symm)
theorem L13 (hn : cutoff ≤ n) :
    pr n (fun G => chi G ≤ lowK n) ≤ av (allG n) (countK n (lowK n)) := by
  have hk : lowK n ≤ n := by
    have h := (L13_aux2 hn).2.2.1
    clear hn
    apply Nat.floor_le_of_le
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold pr av allG
  rw [Finset.card_univ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change num (Finset.univ : Finset (Graph n)) (fun G => chi G ≤ lowK n) ≤ _
  rw [L7]
  apply Finset.sum_le_sum
  intro G _
  split_ifs with hc
  · obtain ⟨f, hs, hp⟩ := L13_aux3 G hk hc
    obtain ⟨P, hP, h, _⟩ := L13_aux4 G f hs hp
    unfold countK num
    exact_mod_cast (show 1 ≤ _ from Finset.card_pos.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP, h⟩⟩)
  · unfold countK num
    positivity
theorem L14_aux1 (G : Graph n) (U : Block n) :
    indep G U ↔ ∀ e ∈ U.powersetCard 2, indep G e := by
  constructor
  · intro h e he u hu v hv
    have hsub := (Finset.mem_powersetCard.mp he).1
    exact h u (hsub hu) v (hsub hv)
  · intro h u hu v hv hadj
    have he : ({u,v} : Block n) ∈ U.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl <;> assumption
      · simp [hadj.ne]
    exact h _ he u (by simp) v (by simp) hadj
theorem L14_aux2 (G : Graph n) (u v : Fin n) :
    indep G {u,v} ↔ ¬ G.Adj u v := by
  constructor
  · exact fun h => h u (by simp) v (by simp)
  · intro h a ha b hb hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hadj.ne rfl
    · exact h hadj
    · exact h hadj.symm
    · exact hadj.ne rfl
theorem L14_aux3 (R : Fam n) (hr : ∀ e ∈ R, e.card = 2) :
    pr n (fun G => proper G R) = ((2:ℝ)^R.card)⁻¹ := by
  induction R using Finset.induction_on with
  | empty =>
    have h : (Finset.univ.filter fun G : Graph n => proper G ∅) = Finset.univ := by
      simp [proper]
    unfold pr
    rw [h, Finset.card_univ, div_self (by positivity)]
    simp
  | @insert e R he ih =>
    have hR (f) (hf : f ∈ R) := hr f (Finset.mem_insert_of_mem hf)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hr e (Finset.mem_insert_self _ _))
    let T (G : Graph n) : Graph n := {
      Adj := fun a b => if ({a,b} : Block n) = {u,v} then ¬ G.Adj a b else G.Adj a b
      symm := by
        constructor
        intro a b
        rw [Finset.pair_comm b a, G.adj_comm b a]
        exact id
      loopless := by
        constructor
        intro a
        have h : ({a,a} : Block n) ≠ {u,v} := by
          intro h
          have h' := congrArg Finset.card h
          simp [huv] at h'
        rw [if_neg h]
        exact fun ha => ha.ne rfl }
    have inv : Function.Involutive T := by
      intro G
      apply SimpleGraph.ext
      funext a b
      simp only [T]
      split <;> simp
    have hpr (G : Graph n) : proper (T G) R ↔ proper G R := by
      unfold proper
      apply forall_congr'
      intro f
      apply forall_congr'
      intro hf
      obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (hR f hf)
      have h : ({a,b} : Block n) ≠ {u,v} := fun eq => he (eq ▸ hf)
      simp only [L14_aux2, T, if_neg h]
    let X (G : Graph n) : ℝ := if proper G (insert {u,v} R) then 1 else 0
    have eq (G : Graph n) : X G + X (T G) = if proper G R then 1 else 0 := by
      have e (H : Graph n) : proper H (insert {u,v} R) ↔ ¬ H.Adj u v ∧ proper H R := by
        simp [proper, L14_aux2]
      simp only [X, e, hpr]
      have h : (T G).Adj u v ↔ ¬ G.Adj u v := by simp [T]
      simp only [h]
      by_cases hu : G.Adj u v <;> by_cases hp : proper G R <;> simp [hu, hp]
    have hs := Equiv.sum_comp (Function.Involutive.toPerm T inv) X
    change (∑ G, X (T G)) = ∑ G, X G at hs
    have hsum : 2 * num Finset.univ (fun G : Graph n => proper G (insert {u,v} R)) =
        num Finset.univ (fun G : Graph n => proper G R) := by
      rw [L7, L7]
      change 2 * (∑ G, X G) = _
      rw [two_mul]
      calc
        _ = (∑ G, X G) + ∑ G, X (T G) := by rw [hs]
        _ = _ := by rw [← Finset.sum_add_distrib]; simp only [eq]
    have hp : 2 * pr n (fun G => proper G (insert {u,v} R)) = pr n (fun G => proper G R) := by
      unfold pr
      rw [← mul_div_assoc]
      exact congrArg (fun x : ℝ => x / Fintype.card (Graph n)) hsum
    rw [ih hR] at hp
    rw [Finset.card_insert_of_notMem he, pow_succ, mul_inv_rev]
    linarith
theorem L14_aux4 {k : ℕ} :
    (bins (Finset.univ : Block n) k n).card * k.factorial ≤ k^n := by
  let A := bins (Finset.univ : Block n) k n
  have hc (P : ↥A) : P.val.card = k := (Finset.mem_filter.mp P.property).2.2.2.1
  let E (P : ↥A) := Fintype.equivFinOfCardEq (α := ↥P.val)
    (show Fintype.card ↥P.val = k by rw [Fintype.card_coe, hc])
  have hx (P : ↥A) (v : Fin n) : ∃ U : ↥P.val, v ∈ U.val := by
    have he : unionV P.val = Finset.univ := (Finset.mem_filter.mp P.property).2.2.1
    obtain ⟨U,hU,h⟩ := Finset.mem_biUnion.mp (show v ∈ P.val.biUnion id by
      change v ∈ unionV P.val
      rw [he]
      exact Finset.mem_univ _)
    exact ⟨⟨U,hU⟩,h⟩
  choose C hC using hx
  have hC' (P : ↥A) (v : Fin n) (U : ↥P.val) (hv : v ∈ U.val) : C P v = U := by
    apply Subtype.ext
    by_contra h
    have hd : disj P.val := (Finset.mem_filter.mp P.property).2.1
    exact Finset.disjoint_left.mp (hd (C P v).property U.property h) (hC P v) hv
  let F (p : ↥A × Equiv.Perm (Fin k)) (v : Fin n) := p.2 (E p.1 (C p.1 v))
  let B (f : Fin n → Fin k) (i : Fin k) := Finset.univ.filter fun v => f v = i
  have key (P : ↥A) (σ : Equiv.Perm (Fin k)) (U : ↥P.val) :
      B (F (P,σ)) (σ (E P U)) = U.val := by
    ext v
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, F, Equiv.apply_eq_iff_eq]
    exact ⟨fun h => h ▸ hC P v, hC' P v U⟩
  have recov (P : ↥A) (σ : Equiv.Perm (Fin k)) :
      Finset.univ.image (B (F (P,σ))) = P.val := by
    ext U
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,rfl⟩ := σ.surjective i
      obtain ⟨U,rfl⟩ := (E P).surjective j
      rw [key]
      exact U.property
    · intro h
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, key P σ ⟨U,h⟩⟩
  have hinj : Function.Injective F := by
    rintro ⟨P,σ⟩ ⟨Q,τ⟩ h
    have he : P = Q := Subtype.ext (by rw [← recov P σ, ← recov Q τ, h])
    subst Q
    have he : σ = τ := by
      ext i : 1
      obtain ⟨U,rfl⟩ := (E P).surjective i
      have hu : 1 ≤ U.val.card :=
        ((Finset.mem_filter.mp P.property).2.2.2.2 _ U.property).1
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hu
      have h' : σ (E P (C P v)) = τ (E P (C P v)) := congrFun h v
      rwa [hC' P v U hv] at h'
    rw [he]
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, A] using Fintype.card_le_of_injective F hinj
theorem L14_aux5 (m : ℕ) : (m.choose 2 : ℝ) = (m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring
theorem L14_aux6 {k : ℕ} {P : Fam n} (hP : P ∈ bins Finset.univ k n) :
    pr n (fun G => proper G P) = Real.exp (-(Real.log 2) * ∑ U ∈ P, d U.card) := by
  let D (U : Block n) := U.powersetCard 2
  have e : (fun G => proper G P) = fun G => proper G (P.biUnion D) := by
    funext G
    apply propext
    constructor
    · intro h f hf
      obtain ⟨U,hU,hf⟩ := Finset.mem_biUnion.mp hf
      exact (L14_aux1 G U).mp (h U hU) f hf
    · intro h U hU
      exact (L14_aux1 G U).mpr fun f hf =>
        h f (Finset.mem_biUnion.mpr ⟨U,hU,hf⟩)
  have hr (f) (hf : f ∈ P.biUnion D) : f.card = 2 := by
    obtain ⟨_,_,hf⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_powersetCard.mp hf).2
  have hd : (P : Set (Block n)).PairwiseDisjoint D := by
    intro U hU V hV hne
    have hd : disj P := (Finset.mem_filter.mp hP).2.1
    apply Finset.disjoint_left.mpr
    intro f hfu hfv
    obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hfu
    have hv := (Finset.mem_powersetCard.mp hfv).1
    obtain ⟨v,hv'⟩ := Finset.card_pos.mp (show 0 < f.card by omega)
    exact Finset.disjoint_left.mp (hd hU hV hne) (hu hv') (hv hv')
  have hc : ((P.biUnion D).card : ℝ) = ∑ U ∈ P, d U.card := by
    rw [Finset.card_biUnion hd]
    simp [D, d]
  rw [e, L14_aux3 _ hr, ← hc, neg_mul, mul_comm, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
theorem L14_aux7 {k : ℕ} (B : ℝ) (hb : 0 ≤ B) (hk : (k:ℝ)*B ≤ n)
    {P : Fam n} (hP : P ∈ bins Finset.univ k n) :
    (n:ℝ)*(B-1)/2 ≤ ∑ U ∈ P, d U.card := by
  obtain ⟨hd,hu,hc,_⟩ := (Finset.mem_filter.mp hP).2
  have hn : (∑ U ∈ P, (U.card:ℝ)) = n := by
    have h : (∑ U ∈ P, U.card) = n := by
      have h' : (P : Set (Block n)).PairwiseDisjoint id := hd
      have h := Finset.card_biUnion h'
      rw [show P.biUnion id = Finset.univ from hu, Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    exact_mod_cast h
  have hh : ∑ U ∈ P, ((2*B-1) * (U.card:ℝ) - B^2) ≤
      ∑ U ∈ P, 2 * d U.card := by
    apply Finset.sum_le_sum
    intro U _
    rw [d, L14_aux5]
    nlinarith [sq_nonneg ((U.card:ℝ)-B)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hn, Finset.sum_const,
    nsmul_eq_mul, hc, ← Finset.mul_sum] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hk hb]
theorem L14_aux8 (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (0:ℝ) < m := by exact_mod_cast hm
    have hp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hc : (0:ℝ) < m+1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1 h2
    rw [inv_div] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 h.le
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ h.ne'] at h3
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h4
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hc.ne' hp.ne']
    constructor <;> linarith
theorem L14_aux9 {k : ℕ} (B : ℝ) (hb : 0 ≤ B) (hk : (k:ℝ)*B ≤ n) (hp : (0:ℝ) < k) :
    av (allG n) (countK n k) ≤ Real.exp
      ((n:ℝ)*Real.log k - (k*Real.log k - k) - Real.log 2 * (n*(B-1)/2)) := by
  let A := bins (Finset.univ : Block n) k n
  have h : av (allG n) (countK n k) = ∑ P ∈ A, pr n (fun G => proper G P) := by
    unfold av allG countK pr
    simp only [L7, Finset.card_univ]
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [← L7]
    rfl
  have hb' : (A.card:ℝ) ≤ Real.exp ((n:ℝ)*Real.log k - (k*Real.log k - k)) := by
    have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hf' := (L14_aux8 k (by exact_mod_cast hp)).1
    have hA : (A.card:ℝ) * k.factorial ≤ (k:ℝ)^n := by exact_mod_cast L14_aux4
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hp]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le hf).mp hf')
      (Nat.cast_nonneg _)).trans hA
  rw [h, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro P hP
  rw [L14_aux6 hP, Real.exp_le_exp, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (L14_aux7 B hb hk hP)
    (Real.log_nonneg (by norm_num)))
theorem L14_aux10 (hn : cutoff ≤ n) :
    (L n)^3 ≤ (n:ℝ) ∧ 100 ≤ Real.log n ∧ Real.log n ≤ L n ∧
      Real.exp (-(L n)) ≤ err n / 2 := by
  obtain ⟨_,hl,_,_,_,he,hN,_,_⟩ := L13_aux1 hn
  clear hn
  have hl' : 1 ≤ L n := by linarith
  have h1 : 100 ≤ Real.log n := by rw [he]; nlinarith [Real.log_two_gt_d9]
  have h2 : Real.log n ≤ L n := by rw [he]; nlinarith [Real.log_two_lt_d9]
  have h3 := Real.pow_div_factorial_le_exp (L n) (by linarith) 2
  norm_num at h3
  refine ⟨(pow_le_pow_right₀ hl' (by norm_num : 3 ≤ (12:ℕ))).trans hN, h1, h2, ?_⟩
  have hm := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) h1
  rw [err, min_eq_right hm, Real.exp_neg, ← one_div, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
set_option maxHeartbeats 1000000 in
theorem L14_aux11 (hn : cutoff ≤ n) :
    let B := g n + 1 / (2 * Real.sqrt (L n))
    let k : ℝ := lowK n
    let s := Real.sqrt (L n)
    let a := Real.log 2
    let y := Real.log (L n)
    0 < k ∧ k*B ≤ n ∧ Real.log k ≤ L n*a-y-a+1/(100*s) ∧
    (n:ℝ)*a/2 - n/(100*s) - L n ≤ k*Real.log k - k := by
  intro B k s a y
  obtain ⟨hr,hl,hy,_,hy',he,hN,hg,_⟩ := L13_aux1 hn
  obtain ⟨hN',_,hlog,_⟩ := L14_aux10 hn
  have hB' : B ≤ 2*L n := (L13_aux2 hn).2.2.2.2
  clear hn
  change 10^20 ≤ s at hr
  change y+10 ≤ s/10^6 at hy'
  change 0 ≤ y at hy
  change Real.log n = L n * a at he
  have hs : 0 < s := by linarith
  have ha : 0.69 ≤ a := by unfold a; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.70 := by unfold a; linarith [Real.log_two_lt_d9]
  have ha0 : 0 < a := by linarith
  have hL : 0 < L n := by linarith
  have hss : s^2 = L n := Real.sq_sqrt hL.le
  have hsl : s ≤ L n := by nlinarith only [hr,hss]
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hN'
  have hB : L n ≤ B := hg.trans (le_add_of_nonneg_right (by change 0 ≤ 1/(2*s); positivity))
  have hB0 : 0 < B := hL.trans_le hB
  have hk : k ≤ (n:ℝ)/B := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/B)
  have hk' : (n:ℝ)/B < k + 1 := Nat.lt_floor_add_one _
  have hk2 : (n:ℝ)/(2*L n) - 1 ≤ k := by
    linarith only [hk', div_le_div_of_nonneg_left hn0.le hB0 hB']
  have hn3 : 6*L n ≤ (n:ℝ) := by
    have := pow_le_pow_right₀ (show 1 ≤ L n by linarith) (by norm_num : 2 ≤ (3:ℕ))
    nlinarith only [this,hN',hl]
  have hk3 : (n:ℝ)/(3*L n) ≤ k := by
    refine le_trans ?_ hk2
    field_simp
    linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk3
  refine ⟨hk0, (le_div_iff₀ hB0).mp hk, ?_, ?_⟩
  · have heB : 2*L n - B ≤ s/100 := by
      have hyB : 2*y/a ≤ 4*y := (div_le_iff₀ ha0).mpr (by nlinarith only [hy,ha])
      have hBdef : B = 2*L n - 2*y/a - 2 + 1/(2*s) := rfl
      linarith only [hyB, hBdef, hy', hy, (by positivity : 0 < 1/(2*s))]
    have hrB : Real.log (2*L n/B) ≤ 1/(100*s) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hB0.ne', div_le_div_iff₀ hB0 (by positivity)]
      linarith only [hB, hss, mul_le_mul_of_nonneg_right heB hs.le]
    rw [Real.log_div (by positivity) hB0.ne', Real.log_mul (by norm_num) hL.ne'] at hrB
    have hrk := Real.log_le_log hk0 hk
    rw [Real.log_div hn0.ne' hB0.ne'] at hrk
    change a + y - _ ≤ _ at hrB
    linarith only [hrB, hrk, he]
  · let z := L n * a - y - 3
    have hz : 0 ≤ z := by
      unfold z
      nlinarith only [hy', hsl, hl, ha]
    have hz' : z ≤ L n := by unfold z; linarith only [he, hy, hlog]
    have hkz : z ≤ Real.log k - 1 := by
      have h := Real.log_le_log (by positivity) hk3
      rw [Real.log_div hn0.ne' (by positivity), Real.log_mul (by norm_num) hL.ne'] at h
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
      unfold z y
      linarith only [h, h3, he]
    have hnum : (y+3)/(2*L n) ≤ 1/(100*s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hss, hs, hL, mul_le_mul_of_nonneg_right hy' hs.le]
    have hcalc : (n:ℝ)/(2*L n)*z = n*a/2 - (n:ℝ)*((y+3)/(2*L n)) := by
      unfold z
      field_simp
      ring
    have hbnd := mul_le_mul_of_nonneg_left hnum hn0.le
    rw [← mul_div_assoc _ 1, mul_one] at hbnd
    linarith only [hbnd, hcalc,
      mul_le_mul_of_nonneg_right hk2 hz, mul_le_mul_of_nonneg_left hkz hk0.le, hz']
theorem L14 (hn : cutoff ≤ n) :
    av (allG n) (countK n (lowK n)) ≤ err n / 2 := by
  let s := Real.sqrt (L n)
  let a := Real.log 2
  let y := Real.log (L n)
  let B := g n + 1 / (2 * s)
  have hb : 0 ≤ B := le_trans zero_le_one (L13_aux2 hn).2.2.1
  obtain ⟨hk, hkB, hu, hd⟩ := L14_aux11 hn
  obtain ⟨hN, _, _, he⟩ := L14_aux10 hn
  obtain ⟨hr, hl, _, _, _, _, _, _, _⟩ := L13_aux1 hn
  clear hn
  refine (L14_aux9 B hb hkB hk).trans ((Real.exp_le_exp.mpr ?_).trans he)
  change 10^20 ≤ s at hr
  have hs : 0 < s := by linarith
  have ha : 0.69 ≤ a := by unfold a; linarith [Real.log_two_gt_d9]
  have ha' : 0 < a := by linarith
  have hss : s^2 = L n := Real.sq_sqrt (by linarith)
  have hsl : s ≤ L n := by nlinarith only [hss,hr]
  have hE : 100*L n ≤ (n:ℝ)/s := by
    rw [le_div_iff₀ hs]
    have h := mul_le_mul_of_nonneg_left hsl (show 0 ≤ L n by linarith)
    have h' := mul_le_mul_of_nonneg_right (show 100 ≤ L n by linarith) (sq_nonneg (L n))
    linarith only [h,h',hN]
  have hdef : a * B = 2*L n*a - 2*y - 2*a + a/(2*s) := by
    change a * (2*L n - 2*y/a - 2 + 1/(2*s)) = _
    field_simp
  have hdel : 0.69*((n:ℝ)/s) ≤ a*((n:ℝ)/s) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  change (n:ℝ) * Real.log (lowK n) - _ - a * (n*(B-1)/2) ≤ _
  change Real.log (lowK n) ≤ L n*a-y-a+1/(100*s) at hu
  change (n:ℝ)*a/2 - n/(100*s) - L n ≤ _ at hd
  have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  have h2 := congrArg (fun x : ℝ => x*n) hdef
  simp only [div_eq_mul_inv, mul_inv_rev] at h1 h2 hd hdel hE ⊢
  linarith only [h1, h2, hd, hdel, hE, hl]
theorem L15_aux1 (hn : cutoff ≤ n) :
    0 < highK n ∧ highK n ≤ n ∧
    (highK n:ℝ) ≤ n / (g n - 1 / (2 * Real.sqrt (L n))) + 1 := by
  have hg := (L13_aux2 hn).2.2.2.1
  have hN := (L13_aux2 hn).2.1
  have hl := (L13_aux1 hn).2.1
  clear hn
  have h : 1 ≤ g n - 1 / (2 * Real.sqrt (L n)) := by linarith
  have hd : 0 < g n - 1 / (2 * Real.sqrt (L n)) := by linarith
  have h0 : (0:ℝ) < n := by linarith
  unfold highK
  exact ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr
    ((div_le_iff₀ hd).mpr (by nlinarith)), (Nat.ceil_lt_add_one (by positivity)).le⟩
theorem L15_aux4 (P Q : Fam n) :
    let E := fun R : Fam n => R.biUnion (fun U => U.powersetCard 2)
    pr n (fun G => proper G P ∧ proper G Q) =
    pr n (fun G => proper G P) * pr n (fun G => proper G Q) *
      (2:ℝ)^((E P ∩ E Q).card) := by
  intro E
  have eq (G : Graph n) (R : Fam n) : proper G R ↔ proper G (E R) := by
    constructor
    · intro h f hf
      obtain ⟨U,hU,hf⟩ := Finset.mem_biUnion.mp hf
      exact (L14_aux1 G U).mp (h U hU) f hf
    · intro h U hU
      exact (L14_aux1 G U).mpr fun f hf =>
        h f (Finset.mem_biUnion.mpr ⟨U,hU,hf⟩)
  have hr (R : Fam n) (f) (hf : f ∈ E R) : f.card = 2 := by
    obtain ⟨_,_,hf⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_powersetCard.mp hf).2
  have hp (R : Fam n) : pr n (fun G => proper G R) = ((2:ℝ)^(E R).card)⁻¹ := by
    rw [show (fun G => proper G R) = fun G => proper G (E R) from
      funext fun G => propext (eq G R), L14_aux3 _ (hr R)]
  have eu : (fun G => proper G P ∧ proper G Q) =
      fun G => proper G (E P ∪ E Q) := by
    funext G
    rw [eq G P, eq G Q]
    simp [proper]
    grind
  rw [hp P, hp Q, eu, L14_aux3]
  · have h := congrArg (fun d => (2:ℝ)^d) (Finset.card_union_add_card_inter (E P) (E Q))
    simp only [pow_add] at h
    field_simp
    linarith only [h]
  · intro f hf
    exact (Finset.mem_union.mp hf).elim (hr P f) (hr Q f)
theorem L15_aux5 {α : Type} (s : Finset α) (P : Graph n → α → Prop) :
    let Z := fun G => num s (P G)
    av (allG n) Z = ∑ U ∈ s, pr n (fun G => P G U) ∧
    av (allG n) (fun G => (Z G)^2) =
      ∑ U ∈ s, ∑ V ∈ s, pr n (fun G => P G U ∧ P G V) := by
  intro Z
  have eq (A : Graph n → Prop) :
      pr n A = (∑ G, if A G then (1:ℝ) else 0) / Fintype.card (Graph n) := by
    rw [← L7]
    rfl
  constructor
  · simp only [Z, av, allG, L7, Finset.card_univ, eq]
    rw [Finset.sum_comm, Finset.sum_div]
  have h (G) : (Z G)^2 = ∑ U ∈ s, ∑ V ∈ s, if P G U ∧ P G V then (1:ℝ) else 0 := by
    unfold Z
    rw [L7, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    split_ifs <;> norm_num <;> grind
  simp only [h, av, allG, Finset.card_univ, eq]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro V _
  congr 1
  apply Finset.sum_congr rfl
  intro G _
  split_ifs <;> rfl
section
open Finset Real
theorem L15_s1 {a b c:ℝ} (h:a≤b) (i:0≤c):c*a≤c*b:=mul_le_mul_of_nonneg_left h i
theorem L15_s2 {a b c:ℝ} (h:a≤b) (i:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h i
set_option maxHeartbeats 1000000 in
theorem L15_s3 (hn:cutoff≤n):
 10^40≤L n∧10^20≤√(L n)∧log (L n)+10≤√(L n)/10^6∧
 L n^8≤(n:ℝ)∧log n=L n*log 2∧(0:ℝ)<n∧
 0<highK n∧highK n≤n∧L n/2≤(n:ℝ)/highK n∧
 (n:ℝ)/highK n≤g n-1/(2*√(L n)):=by
 have c:0<log 2:=log_pos one_lt_two
 have d:log n=L n*log 2:=(div_mul_cancel₀ _ c.ne').symm
 have H (m:ℕ) (i:200≤ m) (h:(fun m:ℕ=>2^m)^[5] m≤n):10^40≤L n∧(0:ℝ)<n:=by
   have b:2^(2^m:ℕ)≤n:=Nat.lt_two_pow_self.le.trans
     (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans h))
   have x:=(Nat.cast_le (α:=ℝ)).mpr b
   rw[Nat.cast_pow,Nat.cast_ofNat] at x
   have y:=log_le_log (by positivity) x
   rw[log_pow,d] at y
   have t:(10:ℕ)^40≤2^m:=le_trans (by norm_num:(10:ℕ)^40≤2^200)
     (Nat.pow_le_pow_right (by decide) i)
   exact⟨le_trans (mod_cast t) (le_of_mul_le_mul_right y c),lt_of_lt_of_le (by positivity) x⟩
 obtain ⟨l,e⟩:=H 10000 (by decide) hn
 clear hn H
 have p:0<L n:=by linarith
 have s:=sq_sqrt p.le
 have t:10^20≤√(L n):=by nlinarith only[l,s,sqrt_nonneg (L n)]
 have a:1≤L n:=by linarith
 have u:=log_nonneg a
 have v:log (L n)+10≤√(L n)/10^6:=by
   have w:=pow_div_factorial_le_exp _ u 4
   rw[exp_log p] at w
   norm_num[Nat.factorial] at w
   have x:log (L n)^2≤5*√(L n):=by nlinarith only[w,s,l,t]
   nlinarith only[x,t,sq_nonneg (log (L n)-10^7)]
 have y:L n^8≤(n:ℝ):=by
   have w:=pow_div_factorial_le_exp _ (mul_pos p c).le 9
   rw[←d,exp_log e] at w
   norm_num[Nat.factorial] at w
   have x:L n≤2*log n:=by nlinarith only[d,p,log_two_gt_d9]
   linarith only[w,pow_le_pow_left₀ p.le x 9,
     L15_s1 l (show 0≤L n^8 by positivity)]
 have f:3*L n≤(n:ℝ):=by
   nlinarith only[l,y,pow_le_pow_right₀ a (by decide:2≤(8:ℕ))]
 let B:=g n-1/(2*√(L n))
 have z:3*L n/4≤B:=by
   have j:2*log (L n)/log 2≤4*log (L n):=by
     rw[div_le_iff₀ c]
     nlinarith only[u,log_two_gt_d9]
   have i:1/(2*√(L n))≤1:=(div_le_iff₀ (by linarith)).mpr (by linarith)
   unfold B g
   nlinarith only[i,j,v,l,s,sq_nonneg (√(L n)-1)]
 have o:0<B:=by linarith
 have k:0<highK n:=Nat.ceil_pos.mpr (div_pos e o)
 have m:(0:ℝ)<highK n:=mod_cast k
 refine⟨l,t,v,y,d,e,k,Nat.ceil_le.mpr ((div_le_iff₀ o).mpr (by nlinarith only[l,e,z])),?_,?_⟩
 · have q:(highK n:ℝ)≤n/(3*L n/4)+1:=
     (Nat.ceil_lt_add_one (div_pos e o).le).le.trans
       (by gcongr)
   rw[le_div_iff₀ m]
   refine (L15_s1 q (by positivity)).trans ?_
   field_simp;linarith
 rw[div_le_iff₀ m,mul_comm];exact (div_le_iff₀ o).mp (Nat.le_ceil _)
theorem L15_s4 (n:ℕ) (h:0<n):
 n*log n-n+1≤log n.factorial∧log n.factorial≤n*log n-n+1+log n:=by
 have H (a b:ℝ) (p:0<a) (q:0<b):a*(log b-log a)≤b-a:=by
   rw[←log_div q.ne' p.ne',mul_comm,←le_div_iff₀ p,sub_div,div_self p.ne']
   exact log_le_sub_one_of_pos (div_pos q p)
 induction n,h using Nat.le_induction with
 | base=>norm_num
 | succ n h ih=>
   have p:(0:ℝ)<n:=mod_cast h
   rw[Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
     (by positivity),Nat.cast_succ]
   constructor<;>linarith only[ih.1,ih.2,H n ((n:ℝ)+1) p (by positivity),H ((n:ℝ)+1) n (by positivity) p]
def L15_s5 (P:Fam n):=P.biUnion (·.powersetCard 2)
theorem L15_s6 (P:Fam n):
 pr n (fun G=>proper G P)=((2:ℝ)^#(L15_s5 P))⁻¹:=by
 let D:=(univ:Block n).powersetCard 2
 let F (G:Graph n):=D.filter fun U=>¬ indep G U
 have M (G:Graph n) (x y):({x,y}:Block n)∈F G↔G.Adj x y:=by
   by_cases h:x=y<;>simp[F,D,h,mem_powersetCard,indep,G.adj_comm y x]
 have R (T:Fam n) (h:T⊆D):∃ G,F G=T:=by
   let G:Graph n:={
     Adj:=fun x y=>({x,y}:Block n)∈T
     symm:=⟨fun x y h=>by rwa[pair_comm]⟩
     loopless:=⟨fun x hx=>by simpa using (mem_powersetCard.mp (h hx)).2⟩ }
   refine⟨G,?_⟩
   ext U
   by_cases u:U∈D
   · obtain⟨x,y,_,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp u).2
     exact M G _ _
   simp[F,u,show U∉T from fun v=>u (h v)]
 have K (A:Fam n) (ha:A⊆D):
     (@Finset.filter (Graph n) (fun G=>F G⊆A) (fun _=>propDecidable _) univ).card=2^#A:=by
   rw[←card_powerset];apply card_bij (fun G _=>F G)
   · simp
   · intro G _ H _ e;ext x y;rw[←M,←M,e]
   intro T hT
   obtain⟨G,rfl⟩:=R T ((mem_powerset.mp hT).trans ha)
   exact⟨G,by simpa using hT,rfl⟩
 have hD:L15_s5 P⊆D:=by simp[L15_s5,D,Finset.subset_iff,mem_biUnion]
 have A:(fun G=>proper G P)=fun G=>F G⊆D \ L15_s5 P:=by
   ext G;constructor
   · intro h U a
     obtain⟨d,b⟩:=mem_filter.mp a
     refine mem_sdiff.mpr ⟨d,fun e=>?_⟩
     obtain⟨V,v,f⟩:=mem_biUnion.mp e
     have i:=(mem_powersetCard.mp f).1
     exact b fun _ x _ y=>h V v _ (i x) _ (i y)
   intro h U u x a y b e;exact (mem_sdiff.mp (h ((M G x y).mpr e))).2 (mem_biUnion.mpr
     ⟨U,u,mem_powersetCard.mpr ⟨by intro z hz;simp at hz;grind,card_pair e.ne⟩⟩)
 have B:=K D Subset.rfl
 simp[F] at B
 rw[A,pr,K _ sdiff_subset,B,card_sdiff_of_subset hD]
 push_cast;rw[pow_sub₀ _ (by norm_num) (card_le_card hD)]
 field_simp
theorem L15_s7 (k:ℕ) (hk:0<k) (kn:k≤n):0<av (allG n) (bal n k):=by
 obtain⟨R,_,hR⟩:=exists_subset_card_eq
   (show n % k≤#(univ:Finset (Fin k)) by simpa using (Nat.mod_lt n hk).le)
 let m (i:Fin k):=(if i∈R then 1 else 0)+n/k
 have hm (i):n/k≤ m i∧m i≤n/k+1:=by unfold m;split<;>omega
 have h:Fintype.card (Σ i,Fin (m i))=n:=by
   simpa [m,sum_add_distrib,hR] using Nat.mod_add_div n k
 let E:=Fintype.equivFinOfCardEq h
 let U (i):=univ.image fun j:Fin (m i)=>E ⟨i,j⟩
 have hc (i):#(U i)=m i:=by
   unfold U;rw[card_image_of_injective _ (fun a b e=>by simpa using E.injective e)];simp
 have H (i v) (u:v∈U i):(E.symm v).1=i:=by obtain⟨j,_,rfl⟩:=mem_image.mp u;simp
 have h (i):1≤#(U i):=by rw[hc];exact (Nat.div_pos kn hk).trans_le (hm i).1
 have J:Function.Injective U:=by
   intro i j e
   obtain⟨v,hv⟩:=card_pos.mp (h i);exact (H i v hv).symm.trans (H j v (e ▸ hv))
 apply div_pos _ (by simp[allG];positivity);apply sum_pos' (fun _ _=>by unfold bal num;positivity)
 refine⟨⊥,mem_univ _,Nat.cast_pos.mpr (card_pos.mpr ⟨univ.image U,?_⟩)⟩
 simp only[bins,mem_filter]
 refine⟨⟨mem_univ _,?_,?_,by simp[card_image_of_injective _ J],?_⟩,
   by simp[proper,indep],?_⟩
 · intro X a Y b ne
   obtain⟨i,_,rfl⟩:=mem_image.mp a
   obtain⟨j,_,rfl⟩:=mem_image.mp b;exact disjoint_left.mpr fun x u v=>
     ne (congrArg U ((H i x u).symm.trans (H j x v)))
 · apply eq_univ_of_forall
   intro x
   obtain⟨⟨i,j⟩,rfl⟩:=E.surjective x
   simp[unionV,U,mem_biUnion]
 · simp only[forall_mem_image]
   exact fun i _=>⟨h i,by simpa using card_le_univ (U i)⟩
 simp only[forall_mem_image,hc];exact fun i _=>hm i
def L15_s8 (n u:ℕ):=let r:=(n:ℝ)/highK n;1+2/r-log 2*(u-r)/2
def L15_s9 (j:ℕ):ℝ:=if j=1 then 0 else 2^(j.choose 2)
set_option maxHeartbeats 2800000 in
theorem L15_s10 (hn:cutoff≤n) (U V:Block n)
 (hu:|(#U:ℝ)-(n:ℝ)/highK n|≤1)
 (hv:|(#V:ℝ)-(n:ℝ)/highK n|≤1):
 (∑ A∈U.powerset,L15_s9 #A*((#V).descFactorial #A:ℝ)*
   exp (#A*L15_s8 n #U)/(n:ℝ)^#A)≤exp (1/(2*n*L n^6)):=by
 obtain⟨l,s,y,_,e,p,_,_,a,b⟩:=L15_s3 hn
 clear hn
 set u:=#U
 set v:=#V
 set r:=(n:ℝ)/highK n
 have c:=log_two_gt_d9
 have d:=log_two_lt_d9
 have q:0<log 2:=by linarith
 have t:0<L n:=by linarith
 have h:=sq_sqrt t.le
 have z:=log_nonneg (show 1≤L n by linarith)
 have w:√(L n)≤L n:=by nlinarith only[s,h]
 rw[abs_le] at hu hv
 have m:0<r:=by linarith
 have B:r≤2*L n-2:=by
   unfold g at b;linarith only[b,show 0≤1/(2*√(L n)) by positivity,show 0≤2*log (L n)/log 2 by positivity]
 have i:(u:ℝ)≤2*L n:=by linarith
 have o:(v:ℝ)≤2*L n:=by linarith
 let H (j:ℕ):=L15_s9 j*(v.descFactorial j:ℝ)*exp (j*L15_s8 n u)/(n:ℝ)^j
 change (∑ A∈U.powerset,H #A)≤_;rw[sum_powerset]
 simp only[sum_powersetCard _ _ H,nsmul_eq_mul]
 rw[sum_range_succ',show (u.choose 0:ℝ)*H 0=1 by simp[H,L15_s9]]
 refine le_trans (add_le_add ?_ le_rfl) (add_one_le_exp _)
 refine (sum_le_card_nsmul _ _ (1/((n:ℝ)*L n^9)) ?_).trans ?_
 swap
 · rw[nsmul_eq_mul,card_range]
   field_simp
   nlinarith only[l,i,pow_le_pow_right₀ (show 1≤L n by linarith) (by decide:2≤(3:ℕ))]
 intro j hj
 by_cases j0:j=0
 · simp[j0,H,L15_s9];positivity
 let k:=j+1
 have ku:k≤u:=mem_range.mp hj
 have k2:2≤k:=by unfold k;omega
 change (u.choose k:ℝ)*H k≤_
 simp only[H,L15_s9,if_neg (by omega:k≠1)]
 by_cases kv:k≤v
 case neg=>
   simp[Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge kv)];positivity
 have K:2≤(k:ℝ):=mod_cast k2
 have I:(k:ℝ)≤u:=mod_cast ku
 have P:(0:ℝ)<k:=by linarith
 have A:0<(u.choose k:ℝ):=mod_cast Nat.choose_pos ku
 have C:0<(v.choose k:ℝ):=mod_cast Nat.choose_pos kv
 have D:0<(v.descFactorial k:ℝ):=mod_cast Nat.descFactorial_pos.mpr kv
 have R {a b j:ℕ} (p:0<(a:ℝ)) (h:a≤b^j) (g:(b:ℝ)≤2*L n):
     log a≤j*(log 2+log (L n)):=by
   have l:(a:ℝ)≤(b:ℝ)^j:=mod_cast h
   have m:=log_le_log p (l.trans (pow_le_pow_left₀ (by positivity) g j))
   rwa[log_pow,log_mul two_ne_zero t.ne'] at m
 have Z:=log_le_log P (I.trans i)
 rw[log_mul two_ne_zero t.ne'] at Z
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[log_mul,log_div,log_exp,log_pow,log_one,Nat.cast_ofNat,Nat.cast_choose_two,e]
 have T:(k:ℝ)*(2/r)≤8:=by rw[←mul_div_assoc,div_le_iff₀ m];linarith
 have G:0≤(k:ℝ)-1:=by linarith
 have E:=L15_s1 c.le G
 rw[show L15_s8 n u=1+2/r-log 2*(u-r)/2 from rfl]
 by_cases f:(k:ℝ)≤3*L n/2
 · have t':4*(log 2+log (L n))+20+9*log (L n)≤L n*log 2/4:=by
     nlinarith only[y,w,d,c,l]
   have h1:log 2*k/2≤3*(L n*log 2)/4:=by nlinarith only[q,f]
   have h2:0≤2*(log 2+log (L n))+10:=by positivity
   linarith only[R A (Nat.choose_le_pow u k) i,R D (Nat.descFactorial_le_pow v k) o,
     L15_s1 t' G,L15_s2 h1 G,
     L15_s2 h2 (sub_nonneg.mpr K),L15_s2 z (sub_nonneg.mpr K),
     L15_s1 (L15_s1 hu.1 q.le) P.le,T,
     L15_s1 d.le P.le,K]
 have x:=R A (show u.choose k≤u^(u-k) by rw[←Nat.choose_symm ku];exact Nat.choose_le_pow _ _) i
 have y':=R C (show v.choose k≤v^(v-k) by rw[←Nat.choose_symm kv];exact Nat.choose_le_pow _ _) o
 rw[Nat.cast_sub ku] at x;rw[Nat.cast_sub kv] at y'
 rw[Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
   log_mul (by positivity) C.ne']
 have g0:log 2*g n=2*L n*log 2-2*log (L n)-2*log 2:=by unfold g;field_simp
 have h1:2*(log 2+log (L n))≤((k:ℝ)-1)*log 2/2:=by linarith only[l,w,y,d,f,E]
 have h2:√(L n)/4≤((k:ℝ)-1)*log 2*(g n-r):=by
   refine le_trans ?_ (L15_s1 (show 1/(2*√(L n))≤g n-r by linarith)
     (mul_nonneg G q.le))
   rw[←mul_div_assoc,le_div_iff₀ (by positivity)];linarith only[h,f,l,E]
 linarith only[x,y',T,(L15_s4 k (by omega)).2,Z,L15_s1 Z P.le,h2,L15_s2 h1 (sub_nonneg.mpr I),
   L15_s1 (show (v:ℝ)≤u+2 by linarith) (add_nonneg q.le z),
   L15_s1 hu.1 q.le,g0,congrArg (fun x:ℝ=>k*x) g0,s,d,y]
theorem L15_s11 (hn:0<n) {s:ℕ} (hs:s≤n):
   log ((n-s).factorial)+s*log n≤
     log n.factorial+1+log n+s-((n:ℝ)-s)*s/n:=by
 have hn0:=(Nat.cast_pos (α:=ℝ)).mpr hn
 have hf:=(L15_s4 n hn).1
 have hn1:=log_natCast_nonneg n
 by_cases h:s=n
 · subst s
   rw[Nat.sub_self,sub_self,zero_mul,zero_div];norm_num
   linarith
 have hd:1≤n-s:=by omega
 have hd0:(0:ℝ)<(n-s:ℕ):=mod_cast hd
 have hf':=(L15_s4 _ hd).2
 have hh:=log_le_sub_one_of_pos (div_pos hd0 hn0)
 have hu:=log_le_log hd0 (Nat.cast_le.mpr (Nat.sub_le n s))
 rw[log_div hd0.ne' hn0.ne'] at hh
 rw[Nat.cast_sub hs] at hh hd0 hf' hu
 have hm:=L15_s1 hh hd0.le
 rw[mul_sub _ (_/_) _,←mul_div_assoc] at hm
 have he:((n:ℝ)-s)*((n:ℝ)-s)/n=((n:ℝ)-s)-((n:ℝ)-s)*s/n:=by
   field_simp
 linarith only[he,hf,hf',hm,hu]
variable {I:Type} [Fintype I]
set_option maxHeartbeats 2200000 in
theorem L15_s12 {P:Fam n}
   (hn:0<(n:ℝ)) (hk:0<(highK n:ℝ))
   (hP:P∈bins univ (highK n) n)
   (hp:∀ U∈P,|(#U:ℝ)-(n:ℝ)/highK n|≤1)
   (A U:I→Block n) (hu:∀ i,U i∈P) (ha:∀ i,A i⊆U i)
   (hd:(↑(univ:Finset I):Set I).PairwiseDisjoint A):
   let D:=univ.biUnion A
   ((n-#D).factorial:ℝ)≤(n.factorial:ℝ)*exp (1+log n)*
     ∏ i,(exp (#(A i)*L15_s8 n #(U i))/(n:ℝ)^#(A i)):=by
 intro D
 let r:=(n:ℝ)/highK n
 have hr:(highK n:ℝ)*r=n:=mul_div_cancel₀ _ hk.ne'
 have hD:#D=∑ i,#(A i):=card_biUnion hd
 have hD':(#D:ℝ)=∑ i,(#(A i):ℝ):=mod_cast hD
 have hDN:#D≤n:=by simpa using card_le_univ D
 let x:=∑ i,(#(A i):ℝ)*(#(U i)-r)
 let s:=(#D:ℝ)
 have d:x≤ s∧x≤n+highK n-s:=by
   unfold s;rw[hD']
   let s:=∑ i,(#(A i):ℝ)
   obtain⟨hdP,hun,hk,_⟩:=(mem_filter.mp hP).2
   have Hn:(∑ V∈P,(#V:ℝ))=n:=by
     have h':(P:Set (Block n)).PairwiseDisjoint id:=hdP
     unfold unionV at hun
     have a:=card_biUnion h'
     rw[hun,card_univ,Fintype.card_fin] at a;exact_mod_cast a.symm
   have hcap (V:Block n):(∑ i∈univ.filter (fun i=>U i=V),
       (#(A i):ℝ))≤#V:=by
     have he':(univ.filter fun i=>U i=V).biUnion A⊆V:=by
       intro x hx
       obtain⟨i,hi,hx⟩:=mem_biUnion.mp hx
       rw[←(mem_filter.mp hi).2];exact ha i hx
     have h:=card_le_card he'
     rw[card_biUnion (s:=univ.filter fun i=>U i=V) (t:=A)
       (by intro i _ j _;exact hd (mem_univ i) (mem_univ j))] at h
     exact_mod_cast h
   constructor
   · apply sum_le_sum
     intro i _;exact (L15_s1 (abs_le.mp (hp _ (hu i))).2
       (Nat.cast_nonneg _)).trans_eq (mul_one _)
   rw[le_sub_iff_add_le]
   have hsum:x+s=∑ i,(#(A i):ℝ)*(#(U i)-r+1):=by simp[x,s,mul_add,sum_add_distrib]
   rw[hsum,←sum_fiberwise_of_maps_to (fun i (_:i∈univ)=>hu i)]
   refine le_trans (b:=∑ V∈P,((#V:ℝ)+r*((#V:ℝ)-r)+1)) (sum_le_sum ?_) ?_
   · intro V hU
     have hh:=abs_le.mp (hp V hU)
     have hw:0≤(#V:ℝ)-r+1:=by linarith
     refine le_trans ?_ ((L15_s2 (hcap V) hw).trans ?_)
     · rw[sum_mul]
       exact le_of_eq (sum_congr rfl fun i hi=>by rw[(mem_filter.mp hi).2])
     · nlinarith[(sq_le_sq.mpr ((hp V hU).trans (le_abs_self _)))]
   simp only[sum_add_distrib,←mul_sum,sum_sub_distrib,Hn,sum_const,hk,nsmul_eq_mul]
   rw[hr];simp
 have e:s≤n:=Nat.cast_le.mpr hDN
 have p:0≤ s:=Nat.cast_nonneg _
 have u:(n:ℝ)*x≤2*((n:ℝ)-s)*s+s*highK n:=by
   linarith only[L15_s1 d.1 (sub_nonneg.mpr e),L15_s1 d.2 p]
 have j:log 2*x/2≤((n:ℝ)-s)*s/n+s*(2/r):=by
   unfold r;field_simp
   have b:=L15_s1 u (log_pos one_lt_two).le
   have f:=mul_nonneg (sub_nonneg.mpr e) p
   have g:=mul_nonneg p hk.le
   linarith only[b,g,f,L15_s2 log_two_lt_d9.le (add_nonneg (mul_nonneg zero_le_two f) g)]
 have hsum:(∑ i,#(A i)*L15_s8 n #(U i))=(#D)*(1+2/r)-log 2*x/2:=by
   rw[hD'];unfold x
   rw[sum_mul,mul_sum,sum_div,←sum_sub_distrib];apply sum_congr rfl
   intro i _;unfold L15_s8 r
   ring
 rw[prod_div_distrib,←exp_sum,prod_pow_eq_pow_sum,←hD]
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[log_mul,log_exp,log_div,log_pow,hsum]
 linarith only[j,L15_s11 (Nat.cast_pos.mp hn) hDN]
abbrev L15_s13 (n:ℕ):=Equiv.Perm (Fin n)
theorem L15_s14 (D:Block n) (F:I→L15_s13 n)
   (hF:Function.Injective F) (h:∀ a b:I,∀ x∈D,F a x=F b x):
   Fintype.card I≤(n-#D).factorial:=by
 rcases isEmpty_or_nonempty I with h|h
 · simp
 obtain⟨a⟩:=h
 let R:=univ \ D
 have hc:#R=n-#D:=by simp[R,card_sdiff_of_subset (subset_univ D)]
 have hr (b:I) (x:↥R):(F a).symm (F b x.1)∈R:=by
   refine mem_sdiff.mpr ⟨mem_univ _,?_⟩;intro hx
   have he:=h a b _ hx
   rw[Equiv.apply_symm_apply] at he
   exact (mem_sdiff.mp x.2).2 ((F b).injective he ▸ hx)
 let G (b:I):↥R ↪ ↥R:=
   ⟨fun x=>⟨_,hr b x⟩,fun x y he=>
     Subtype.ext ((F b).injective ((F a).symm.injective (congrArg Subtype.val he)))⟩
 have hg:Function.Injective G:=by
   intro b c he;apply hF
   ext x:1
   by_cases hx:x∈D
   · exact h b c x hx
   have hx':x∈R:=mem_sdiff.mpr ⟨mem_univ _,hx⟩
   exact (F a).symm.injective (congrArg (fun f:↥R ↪ ↥R=>(f ⟨x,hx'⟩).1) he)
 simpa only[Fintype.card_embedding_eq,Fintype.card_coe,hc,Nat.descFactorial_self]
   using Fintype.card_le_of_injective G hg
theorem L15_s15 (A V:I→Block n)
   (T:Finset (L15_s13 n)) (h:∀ z∈T,∀ i,∀ x∈A i,z x∈V i):
   (#T)≤(n-#(univ.biUnion A)).factorial*
     ∏ i,(#(V i)).descFactorial #(A i):=by
 let D:=univ.biUnion A
 let X:=∀ i,↥(A i) ↪ ↥(V i)
 let F (z:↥T):X:=fun i=>
   ⟨fun x=>⟨z.1 x.1,h z.1 z.2 i x.1 x.2⟩,
     fun _ _ e=>Subtype.ext (z.1.injective (congrArg Subtype.val e))⟩
 have hf (f:X):#(univ.filter fun z=>F z=f)≤(n-#D).factorial:=by
   let S:=univ.filter fun z=>F z=f
   let G (a:↥S):=a.1.1
   have hg:Function.Injective G:=fun _ _ e=>Subtype.ext (Subtype.ext e)
   rw[←Fintype.card_coe]
   apply L15_s14 D G hg;intro a b x hx
   obtain⟨i,_,hi⟩:=mem_biUnion.mp hx
   have he:F a.1=F b.1:=
     (mem_filter.mp a.2).2.trans (mem_filter.mp b.2).2.symm
   exact congrArg (fun g:X=>(g i ⟨x,hi⟩).1) he
 have hsum:=sum_le_sum (s:=univ) fun f _=>hf f
 rw[←card_eq_sum_card_fiberwise (f:=F) (s:=univ) (t:=univ) (fun _ _=>mem_univ _),sum_const,smul_eq_mul,
   card_univ,Fintype.card_coe,card_univ,mul_comm] at hsum
 simpa only[X,Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_coe] using hsum
def L15_s16 (n:ℕ):=(bins (univ:Block n) (highK n) n).filter fun P=>
 ∀ U∈P,n/highK n≤#U∧#U≤n/highK n+1
set_option maxHeartbeats 4000000 in
theorem L15_s17 (hn:cutoff≤n) {P Q:Fam n} (h:P∈L15_s16 n) (g:Q∈L15_s16 n):
 (∑ z:L15_s13 n,
   (2:ℝ)^#(L15_s5 P∩L15_s5 (Q.image (Finset.map z.symm.toEmbedding))))≤
   n.factorial*exp ((n:ℝ)/L n^6):=by
 obtain⟨l,_,_,y,e,p,k,m,_⟩:=L15_s3 hn
 have t:0<L n:=by linarith only[l]
 have q:(0:ℝ)<highK n:=mod_cast k
 have B (R:Fam n) (a:R∈L15_s16 n) (U) (u:U∈R):
     |(#U:ℝ)-(n:ℝ)/highK n|≤1:=by
   obtain⟨i,j⟩:=(mem_filter.mp a).2 U u
   have x:=Nat.lt_floor_add_one ((n:ℝ)/highK n)
   rw[Nat.floor_div_natCast,Nat.floor_natCast] at x
   rw[abs_le]
   constructor<;>linarith only[x,Nat.cast_div_le (α:=ℝ) (m:=n) (n:=highK n),
     (Nat.cast_le (α:=ℝ)).mpr i,show (#U:ℝ)≤((n/highK n:ℕ):ℝ)+1 by exact_mod_cast j]
 let I:=P ×ˢ Q
 let U (i:↥I):=i.1.1
 let V (i:↥I):=i.1.2
 have u (i:↥I):U i∈P:=(mem_product.mp i.2).1
 have v (i:↥I):V i∈Q:=(mem_product.mp i.2).2
 have H:=(mem_filter.mp h).1
 obtain⟨D,_,a,_⟩:=(mem_filter.mp H).2
 obtain⟨E,_,b,_⟩:=(mem_filter.mp (mem_filter.mp g).1).2
 let C (z:L15_s13 n) i:=U i∩(V i).map z.symm.toEmbedding
 let F z i:=if #(C z i)=1 then ∅ else C z i
 let S i:=(U i).powerset
 have X (z) (_:z∈univ):F z∈Fintype.piFinset S:=
   Fintype.mem_piFinset.mpr fun i=>mem_powerset.mpr (by
     unfold F C;split;exact empty_subset _;exact inter_subset_left)
 have Y (z:L15_s13 n) (_:z∈univ):
     (2:ℝ)^#(L15_s5 P∩L15_s5 (Q.image (Finset.map z.symm.toEmbedding)))≤
     ∏ i,L15_s9 #(F z i):=by
   let R i:=(C z i).powersetCard 2
   have sub:L15_s5 P∩L15_s5 (Q.image (Finset.map z.symm.toEmbedding))⊆univ.biUnion R:=by
     intro f hf
     simp only[L15_s5,mem_inter,mem_biUnion,mem_image,mem_powersetCard] at hf
     obtain⟨⟨A,hA,ha,he⟩,_,⟨B,hB,rfl⟩,hb,_⟩:=hf
     let i:↥I:=⟨(A,B),mem_product.mpr ⟨hA,hB⟩⟩
     exact mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨subset_inter ha hb,he⟩⟩
   refine (pow_le_pow_right₀ one_le_two
     ((card_le_card sub).trans card_biUnion_le)).trans_eq ?_
   rw[←prod_pow_eq_pow_sum];apply prod_congr rfl
   intro i _
   by_cases hi:#(C z i)=1<;>simp[R,F,L15_s9,hi]
 let M i (A:Block n):=L15_s9 #A*((#(V i)).descFactorial #A:ℝ)*
   exp (#A*L15_s8 n #(U i))/(n:ℝ)^#A
 let N:=(n.factorial:ℝ)*exp (1+log n)
 have W (j):0≤L15_s9 j:=by unfold L15_s9;split<;>positivity
 have M0 (i A):0≤M i A:=by have w:=W #A;unfold M;positivity
 have N0:0≤N:=by unfold N;positivity
 have Z (A) (ha:A∈Fintype.piFinset S):
     (∑ z∈univ.filter (fun z=>F z=A),∏ i,L15_s9 #(F z i))≤
       N*∏ i,M i (A i):=by
   let T:=univ.filter fun z=>F z=A
   refine le_trans (b:=(#T:ℝ)*∏ i,L15_s9 #(A i)) ?_ ?_
   · rw[←nsmul_eq_mul,←sum_const]
     apply sum_le_sum;intro z hz;rw[(mem_filter.mp hz).2]
   rcases T.eq_empty_or_nonempty with ht|ht
   · rw[ht,card_empty,Nat.cast_zero,zero_mul]
     exact mul_nonneg N0 (prod_nonneg fun i _=>M0 _ _)
   have A1 (i):A i⊆U i:=mem_powerset.mp (Fintype.mem_piFinset.mp ha i)
   have A2 (z) (hz:z∈T) (i) (x) (hx:x∈A i):z x∈V i:=by
     rw[←(mem_filter.mp hz).2] at hx;unfold F at hx
     split at hx
     · simp at hx
     simpa using mem_map_equiv.mp (mem_inter.mp hx).2
   obtain⟨z,hz⟩:=ht
   have hd:(↑(univ:Finset ↥I):Set ↥I).PairwiseDisjoint A:=by
     intro i _ j _ ij;apply disjoint_left.mpr
     intro x hx hy;exact ij (Subtype.ext (Prod.ext
       (byContradiction fun ne=>disjoint_left.mp (D (u i) (u j) ne) (A1 i hx) (A1 j hy))
       (byContradiction fun ne=>disjoint_left.mp (E (v i) (v j) ne) (A2 z hz i x hx) (A2 z hz j x hy))))
   have f:=L15_s12 p q H (B P h) A U u A1 hd
   have d:=(Nat.cast_le (α:=ℝ)).mpr (L15_s15 A V T A2)
   push_cast at d
   have z:=d.trans (L15_s2 f (prod_nonneg fun _ _=>Nat.cast_nonneg _))
   refine (L15_s2 z (prod_nonneg fun _ _=>W _)).trans_eq ?_
   simp only[M,N,prod_div_distrib,prod_mul_distrib];ring
 refine (sum_le_sum Y).trans ?_;rw[←sum_fiberwise_of_maps_to X]
 refine (sum_le_sum Z).trans ?_;rw[←mul_sum,←prod_univ_sum]
 have J:=prod_le_prod (s:=univ) (fun i _=>sum_nonneg fun A (_:A∈S i)=>M0 i A)
   fun i _=>L15_s10 hn (U i) (V i) (B P h _ (u i)) (B Q g _ (v i))
 refine (L15_s1 J N0).trans ?_;unfold N I
 rw[prod_const,card_univ,Fintype.card_coe,card_product,a,b,mul_assoc];apply L15_s1 _ (Nat.cast_nonneg _)
 rw[←exp_nat_mul,←exp_add,exp_le_exp]
 have c:1+log n≤(n:ℝ)/(2*L n^6):=by
   have d:(1+log n)*2≤L n^2:=by nlinarith only[e,l,log_two_lt_d9]
   rw[le_div_iff₀ (by positivity)]
   linarith only[y,L15_s2 d (show 0≤L n^6 by positivity)]
 refine (add_le_add c (L15_s2
   ((Nat.cast_le (α:=ℝ)).mpr (Nat.mul_le_mul m m)) (by positivity))).trans ?_
 push_cast
 field_simp;linarith
theorem L15_s18 (z:L15_s13 n) (Q:Fam n):
   (Q.image (Finset.map z.toEmbedding)).image (Finset.map z.symm.toEmbedding)=Q:=by
 rw[image_image,show Finset.map z.symm.toEmbedding∘Finset.map z.toEmbedding=id by ext;simp[mem_map_equiv],image_id]
theorem L15_s19 (z:L15_s13 n) (Q:Fam n):
   let F:=Finset.map z.toEmbedding
   let w:=fun P=>pr n (fun G=>proper G P)
   Q∈L15_s16 n→Q.image F∈L15_s16 n∧w (Q.image F)=w Q:=by
 intro F w hQ
 have hf:Function.Injective F:=map_injective z.toEmbedding
 obtain⟨h,hb⟩:=mem_filter.mp hQ
 obtain⟨hd,hu,hk,hsize⟩:=(mem_filter.mp h).2
 have h':Q.image F∈bins univ (highK n) n:=by
   refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
   · intro X hx Y hy he
     obtain⟨U,hU,rfl⟩:=mem_image.mp hx
     obtain⟨V,hV,rfl⟩:=mem_image.mp hy;exact (Finset.disjoint_map _).mpr (hd hU hV fun e=>he (congrArg F e))
   · ext x
     have h1:z.symm x∈unionV Q:=by simp[hu]
     simpa [unionV,F,mem_biUnion,mem_map_equiv] using h1
   · rw[card_image_of_injOn hf.injOn,hk]
   · simp only[forall_mem_image,F,card_map]
     exact hsize
 refine⟨mem_filter.mpr ⟨h',?_⟩,?_⟩
 · simp only[forall_mem_image,F,card_map]
   exact hb
 unfold w;rw[L15_s6,L15_s6]
 have he:L15_s5 (Q.image F)=(L15_s5 Q).image F:=by
   unfold L15_s5;rw[biUnion_image]
   ext W;simp[F,mem_biUnion,powersetCard_map,Finset.mem_map,-mem_powersetCard]
 rw[he,card_image_of_injOn hf.injOn]
theorem L15_s20 (hn:cutoff≤n):
   let A:=L15_s16 n
   let E:=@L15_s5 n
   let w:=fun P=>pr n (fun G=>proper G P)
   ∀ P∈A,(∑ Q∈A,w P*w Q*(2:ℝ)^#(E P∩E Q))≤
     ∑ Q∈A,w P*w Q*exp ((n:ℝ)/(L n)^6):=by
 intro A E w P hP
 let B (R:Fam n):=(2:ℝ)^#(E P∩E R)
 let F (z:L15_s13 n) (Q:Fam n):=Q.image (Finset.map z.toEmbedding)
 have hsum (z:L15_s13 n):
     (∑ Q∈A,w P*w Q*B (F z.symm Q))=∑ R∈A,w P*w R*B R:=by
   refine sum_bij' (fun Q _=>F z.symm Q) (fun R _=>F z R)
     (fun Q hQ=>(L15_s19 z.symm Q hQ).1) (fun R hR=>(L15_s19 z R hR).1)
     (fun Q _=>L15_s18 z.symm Q) (fun R _=>L15_s18 z R) ?_
   intro Q hQ;rw[show w (F z.symm Q)=w Q from (L15_s19 z.symm Q hQ).2]
 have hs:(n.factorial:ℝ)*(∑ Q∈A,w P*w Q*B Q)=
     ∑ Q∈A,∑ z:L15_s13 n,w P*w Q*B (F z.symm Q):=by
   rw[sum_comm (s:=A)]
   simp only[hsum,sum_const,card_univ,Fintype.card_perm,
     Fintype.card_fin,nsmul_eq_mul]
 apply le_of_mul_le_mul_left _ (by positivity:0<(n.factorial:ℝ))
 change (n.factorial:ℝ)*(∑ Q∈A,w P*w Q*B Q)≤_;rw[hs,mul_sum]
 apply sum_le_sum;intro Q hQ
 have h:=L15_s17 hn hP hQ
 have h0:0≤w P*w Q:=by unfold w pr;positivity
 rw[←mul_sum,mul_left_comm (n.factorial:ℝ)]
 exact L15_s1 h h0
end
open Finset in
set_option maxHeartbeats 1600000 in
theorem L15 (hn : cutoff ≤ n) :
    let Z := bal n (highK n)
    0 < av (allG n) Z ∧
    av (allG n) (fun G => (Z G)^2) ≤
      Real.exp ((n : ℝ) / (L n)^6) * (av (allG n) Z)^2 := by
 intro Z
 obtain⟨_,_,_,_,_,_,k,m,_⟩:=L15_s3 hn
 refine⟨L15_s7 _ k m,?_⟩
 let A:=L15_s16 n
 let w (P:Fam n):=pr n fun G=>proper G P
 let F (G:Graph n) P:=if proper G P then (1:ℝ) else 0
 have D (G):Z G=∑ P∈A,F G P:=by
   unfold F;rw[←L7]
   simp[Z,bal,A,L15_s16,num,filter_filter,and_comm]
 have H (R:Graph n→Prop):
     pr n R=(∑ G,if R G then (1:ℝ) else 0)/Fintype.card (Graph n):=by
   rw[←L7];rfl
 have E:av (allG n) Z=∑ P∈A,w P:=by
   simp only[av,D,allG,card_univ,w,H,F];rw[sum_comm,sum_div]
 rw[E]
 refine le_trans ?_ ((sum_le_sum (L15_s20 hn)).trans ?_)
 · apply le_of_eq
   simp only[av,allG,D,card_univ,sq,sum_mul,mul_sum];rw[sum_comm,sum_div]
   apply sum_congr rfl;intro P _
   rw[sum_comm,sum_div];apply sum_congr rfl
   intro Q _
   have J:(∑ G,F G Q*F G P)/Fintype.card (Graph n)=pr n (fun G=>proper G (P∪Q)):=by
     rw[H]
     congr 1;apply sum_congr rfl
     intro G _
     simp[F,proper];grind
   rw[J,L15_s6,L15_s6,L15_s6,show L15_s5 (P∪Q)=L15_s5 P∪L15_s5 Q by
     ext;simp[L15_s5,mem_biUnion];grind]
   have h:=congrArg (fun d=>(2:ℝ)^d) (card_union_add_card_inter (L15_s5 P) (L15_s5 Q))
   simp only[pow_add] at h
   field_simp;linarith only[h]
 simp only[←sum_mul,←mul_sum];exact le_of_eq (by unfold w A;ring)
theorem L16_aux1 (k : ℕ) (G : Graph n) (h : ¬ chi G ≤ k) :
    bal n k G = 0 := by
  unfold bal
  rw [L7]
  apply Finset.sum_eq_zero
  intro P hp
  apply if_neg
  rintro ⟨hg,_⟩
  obtain ⟨_,hu,hk,_⟩ := (Finset.mem_filter.mp hp).2
  have hv (v : Fin n) : ∃ U : ↥P, v ∈ U.val := by
    have h : v ∈ P.biUnion id := by
      change v ∈ unionV P
      rw [hu]
      exact Finset.mem_univ _
    obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp h
    exact ⟨⟨U,hU⟩, hv⟩
  choose f hf using hv
  let c : G.Coloring ↥P := SimpleGraph.Coloring.mk f (by
    intro a b hab he
    have hb := hf b
    rw [← he] at hb
    exact hg (f a) (f a).property a (hf a) b hb hab)
  apply h
  apply (L12_aux1 G _).mpr
  simpa [Fintype.card_coe, hk] using c.colorable
theorem L16_aux2 {k : ℕ} (a : ℝ)
    (hz : let Z := bal n k
          0 < av (allG n) Z ∧ av (allG n) (fun G => (Z G)^2) ≤
            Real.exp a * (av (allG n) Z)^2) :
    1 ≤ pr n (fun G => chi G ≤ k) * Real.exp a := by
  let Z := bal n k
  let I (G : Graph n) := if chi G ≤ k then (1:ℝ) else 0
  have hZ (G : Graph n) : I G * Z G = Z G := by
    by_cases h : chi G ≤ k
    · simp [I,h]
    simp [Z,L16_aux1 k G h]
  have hI (G : Graph n) : I G ^ 2 = I G := by
    unfold I
    split <;> norm_num
  have hp : pr n (fun G => chi G ≤ k) = av (allG n) I := by
    unfold pr av allG I
    rw [Finset.card_univ]
    congr 1
    rw [← Finset.sum_filter]
    simp
    congr 1
    ext
    simp
  have h : (av (allG n) Z)^2 ≤ av (allG n) I * av (allG n) (fun G => (Z G)^2) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (allG n) I Z
    simp only [hI,hZ] at hc
    unfold av
    rw [div_pow, div_mul_div_comm, sq ((allG n).card:ℝ)]
    exact div_le_div_of_nonneg_right hc (by positivity)
  rw [hp]
  have hin : 0 ≤ av (allG n) I := by rw [← hp]; unfold pr; positivity
  have hm := h.trans (mul_le_mul_of_nonneg_left hz.2 hin)
  apply le_of_mul_le_mul_right _ (show 0 < (av (allG n) Z)^2 from pow_pos hz.1 2)
  rw [one_mul, mul_assoc]
  exact hm
theorem L16_aux3 (hn : cutoff ≤ n) :
    let t := (n:ℝ)/(L n)^3
    let a := (n:ℝ)/(L n)^6
    0 < t ∧ 1 ≤ t ∧ L n ≤ a ∧ -2*t^2/n = -(2*a) ∧
      2 * Real.exp (-(2*a)) < Real.exp (-a) ∧
      2 * Real.exp (-(2*a)) ≤ err n / 2 := by
  intro t a
  obtain ⟨_,hl,_,_,_,_,hN,_,_⟩ := L13_aux1 hn
  obtain ⟨h3,_,_,he⟩ := L14_aux10 hn
  clear hn
  have hL : 1 ≤ L n := by linarith
  have hp : 0 < L n := by linarith
  have h0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h3
  have h1 : 1 ≤ t := (le_div_iff₀ (by positivity : 0 < (L n)^3)).mpr (by simpa using h3)
  have h2 : L n ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hL (by norm_num : 7 ≤ (12:ℕ))).trans hN
  have h4 : 2 * Real.exp (-(2*a)) < Real.exp (-a) := by
    rw [show -(2*a) = -a + -a by ring, Real.exp_add, ← mul_assoc]
    apply mul_lt_of_lt_one_left (Real.exp_pos _)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  refine ⟨by linarith, h1, h2, ?_, h4,
    h4.le.trans ((Real.exp_le_exp.mpr (neg_le_neg h2)).trans he)⟩
  unfold t a
  field_simp
set_option maxHeartbeats 1000000 in
theorem L16_aux4 (hn : cutoff ≤ n) (j : ℕ) (hlo : lowK n < j)
    (hhi : (j:ℝ) ≤ highK n + 2 * ((n:ℝ)/(L n)^3)) : Win n j := by
  let s := Real.sqrt (L n)
  let t := (n:ℝ)/(L n)^3
  let B := g n - 1/(2*s)
  let C := g n + 1/(2*s)
  obtain ⟨hr,hl,_,_,_,_,_,hg,hg'⟩ := L13_aux1 hn
  have h3 := (L14_aux10 hn).1
  have h1 : 1 ≤ t := (L16_aux3 hn).2.1
  have hK : (highK n:ℝ) ≤ n/B + 1 := (L15_aux1 hn).2.2
  have hC : C ≤ 2*L n := (L13_aux2 hn).2.2.2.2
  clear hn
  change 10^20 ≤ s at hr
  have hs : 0 < s := by linarith
  have hp : 0 < L n := by linarith
  have hss : s^2 = L n := Real.sq_sqrt hp.le
  have hsl : 24*s ≤ L n := by nlinarith only [hss,hr]
  have hn' : 2*L n < (n:ℝ) := by
    have hh := pow_le_pow_right₀ (show 1 ≤ L n by linarith) (by norm_num : 2 ≤ (3:ℕ))
    nlinarith only [hh,h3,hl]
  have h0 : (0:ℝ) < n := by linarith
  have hd : 1/(2*s) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hd' : 0 < 1/(2*s) := by positivity
  have hc : 0 < C := by unfold C; linarith
  have hb : 0 < B := by unfold B; linarith
  have hb' : B ≤ 2*L n := by unfold B; linarith
  have hlow : (n:ℝ)/C < j := by
    have h := Nat.lt_floor_add_one ((n:ℝ)/C)
    have h' : (↑⌊(n:ℝ)/C⌋₊:ℝ)+1 ≤ j := by exact_mod_cast hlo
    exact h.trans_le h'
  have hj : 1 < (j:ℝ) := lt_trans ((lt_div_iff₀ hc).mpr (by linarith)) hlow
  have hj0 : 0 < (j:ℝ) := by linarith
  have hupper : (n:ℝ)/j ≤ g n + 1/s := by
    have h := (div_lt_iff₀ hc).mp hlow
    rw [div_le_iff₀ hj0]
    have h' : C ≤ g n + 1/s := by
      unfold C
      gcongr
      linarith
    exact h.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h' hj0.le)
  have hlower : g n - 1/s ≤ (n:ℝ)/j := by
    have hu : (j:ℝ) ≤ n/B + 3*t := by linarith only [h1,hK,hhi]
    have hprod : 3*t*(2*L n)*(2*L n) ≤ (n:ℝ)/(2*s) := by
      unfold t
      field_simp
      nlinarith only [hsl]
    have hD : 1 ≤ g n - 1/s := by
      linarith only [hl,hg, (show 1/s ≤ 1 from (div_le_iff₀ hs).mpr (by linarith))]
    have hD' : g n - 1/s ≤ 2*L n := by linarith [show 0 < 1/s by positivity]
    have hprod' : 3*t*(g n-1/s)*B ≤ (n:ℝ)/(2*s) := by
      refine le_trans ?_ hprod
      have ht : 0 ≤ t := by linarith
      have hD0 : 0 ≤ g n - 1/s := by linarith
      gcongr
    rw [le_div_iff₀ hj0, mul_comm]
    refine (mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ g n - 1/s)).trans ?_
    apply le_of_mul_le_mul_right _ hb
    rw [add_mul, add_mul, mul_right_comm ((n:ℝ)/B), div_mul_cancel₀ _ hb.ne']
    unfold B at *
    simp only [div_eq_mul_inv, mul_inv_rev] at hprod' ⊢
    linarith only [hprod']
  have hD : 1 ≤ g n - 1/s := by
    linarith only [hl,hg, (show 1/s ≤ 1 from (div_le_iff₀ hs).mpr (by linarith))]
  refine ⟨show 1 < j by exact_mod_cast hj, ?_, ?_⟩
  · exact_mod_cast (show (j:ℝ) ≤ n from by simpa using (le_div_iff₀ hj0).mp (hD.trans hlower))
  · rw [abs_le]
    change - (1/s) ≤ _ ∧ _ ≤ 1/s
    constructor <;> linarith only [hupper,hlower]
theorem L16 (hn : cutoff ≤ n)
    (ht : ∀ t : ℝ, 0 < t → pr n (fun G => t ≤ |(chi G : ℝ) - muChi n|) ≤
      2 * Real.exp (-2*t^2/n))
    (hz : let Z := bal n (highK n)
          0 < av (allG n) Z ∧ av (allG n) (fun G => (Z G)^2) ≤
            Real.exp ((n : ℝ) / (L n)^6) * (av (allG n) Z)^2) :
    pr n (fun G => lowK n < chi G ∧ ¬ Win n (chi G)) ≤ err n / 2 := by
  let a := (n:ℝ)/(L n)^6
  let t := (n:ℝ)/(L n)^3
  obtain ⟨hp, _, _, he, hlt, herr⟩ := L16_aux3 hn
  have htail : pr n (fun G => t ≤ |(chi G : ℝ) - muChi n|) ≤
      2 * Real.exp (-(2*a)) := by
    have h := ht t hp
    unfold t at h
    rw [he] at h
    exact h
  have hm : muChi n ≤ highK n + t := by
    by_contra! hm
    have h : pr n (fun G => chi G ≤ highK n) ≤
        pr n (fun G => t ≤ |(chi G : ℝ) - muChi n|) := by
      apply L1
      intro G hG
      have h' : (chi G:ℝ) ≤ highK n := by exact_mod_cast hG
      exact le_abs.mpr (Or.inr (by linarith))
    have hh := (h.trans htail).trans_lt hlt
    have hx := mul_lt_mul_of_pos_right hh (Real.exp_pos a)
    change _ < Real.exp (-a) * Real.exp a at hx
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hx
    exact (not_lt_of_ge (L16_aux2 (k := highK n) a hz)) hx
  refine le_trans (L1 ?_) (htail.trans herr)
  intro G h
  by_contra! he'
  apply h.2
  apply L16_aux4 hn _ h.1
  change (chi G:ℝ) ≤ highK n + 2*t
  linarith only [hm, (abs_lt.mp he').2]
theorem L17 (hn : cutoff ≤ n) : pr n (fun G => ¬ Win n (chi G)) ≤ err n := by
  have h := (L13 hn).trans (L14 hn)
  have h' := L16 hn (L12 hn) (L15 hn)
  have hsum := (L2 _ _).trans (add_le_add h h')
  rw [add_halves] at hsum
  refine le_trans (L1 ?_) hsum
  exact fun G hw => or_iff_not_imp_left.mpr fun hc => ⟨lt_of_not_ge hc, hw⟩
theorem L18_aux2 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    1 ≤ m ∧ (m:ℝ)^2 + m ≤ n ∧ m ≤ 2 * L n ∧
    2 * L n - (m:ℝ) ≤ 4 * Real.log (L n) + 8 := by
  obtain ⟨_,hl,hy,_,_,_,_,hg,_⟩ := L13_aux1 hn
  have hn3 := (L14_aux10 hn).1
  clear hn
  have hp : 0 < L n := by linarith
  have ha := Real.log_two_gt_d9
  have ha0 : 0 < Real.log 2 := by linarith
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
    (show (2:ℝ)^6 ≤ L n by linarith)
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 : 12 ≤ 2 * Real.log (L n) / Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h3 : 2 * Real.log (L n) / Real.log 2 ≤ 4 * Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith)
  rw [abs_le] at hm
  have hm' : (1:ℝ) ≤ m := by linarith only [hm.1,hl,hg]
  have h4 : (m:ℝ) ≤ 2 * L n := by unfold g at hm; linarith
  refine ⟨by exact_mod_cast hm', ?_, h4, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right (show 6 ≤ L n by linarith) (sq_nonneg (L n))
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) h4 2
    nlinarith only [h5,h6,h4,hl,hn3]
  · unfold g at hm
    linarith only [hm.1,h3]
def VarianceBound (n a : ℕ) : Prop :=
  av (allG n) (Y a) = nu n a ∧
  av (allG n) (fun G => (Y a G - nu n a)^2) ≤
    1000 * ((L n)^4 / (n : ℝ)^2 * (nu n a)^2 + nu n a)
theorem L20_aux1 {a : ℕ} {U : Block n} (hU : U.card = a) :
    pr n (fun G => indep G U) = (2:ℝ)^(-d a) := by
  have he : (fun G : Graph n => indep G U) =
      fun G => proper G (U.powersetCard 2) := funext fun G => propext (L14_aux1 G U)
  rw [he, L14_aux3 _ (fun e he => (Finset.mem_powersetCard.mp he).2),
      Finset.card_powersetCard, hU, d, Real.rpow_neg (by norm_num), Real.rpow_natCast]
theorem L20_aux2 {a : ℕ} {U V : Block n} (hU : U.card = a) (hV : V.card = a) :
    pr n (fun G => indep G U ∧ indep G V) =
    ((2:ℝ)^(-d a))^2 * (2:ℝ)^((V ∩ U).card.choose 2) := by
  have h := L15_aux4 ({V} : Fam n) {U}
  have h1 : (V.powersetCard 2 ∩ U.powersetCard 2) = (V ∩ U).powersetCard 2 := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_powersetCard]
    grind
  have hh (W : Block n) (G : Graph n) : proper G {W} ↔ indep G W := by simp [proper]
  have hs (W : Block n) :
      ({W} : Fam n).biUnion (fun U => U.powersetCard 2) = W.powersetCard 2 := by
    ext e
    simp
  simp only [hh, hs, h1, Finset.card_powersetCard,
    L20_aux1 hU, L20_aux1 hV] at h
  rw [sq]
  have he : (fun G : Graph n => indep G U ∧ indep G V) =
      fun G => indep G V ∧ indep G U := funext fun _ => propext and_comm
  rw [he]
  exact h
theorem L20_aux3 {a : ℕ} {U : Block n} (hU : U.card = a) (i : ℕ) :
    let S := (Finset.univ : Block n).powersetCard a
    (S.filter (fun V => (V ∩ U).card = i)).card ≤
      a.choose i * (n-a).choose (a-i) := by
  intro S
  let X := (U.powersetCard i) ×ˢ ((Finset.univ \ U).powersetCard (a-i))
  have hc : X.card = a.choose i * (n-a).choose (a-i) := by
    simp [X, Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ U), hU]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun V => (V ∩ U, V \ U))
  · intro V hV
    obtain ⟨hV,h⟩ := Finset.mem_filter.mp hV
    have hv := (Finset.mem_powersetCard.mp hV).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,h⟩,
      Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    · have hk := Finset.card_sdiff_add_card_inter V U
      change (V \ U).card = a-i
      change (V ∩ U).card = i at h
      omega
  · intro V _ W _ e
    have h := congrArg (fun p : Block n × Block n => p.2 ∪ p.1) e
    simpa only [Finset.sdiff_union_inter] using h
theorem L20_aux4 {a i : ℕ} (hi : i ≤ a) (ha : 2*a ≤ n) :
    (a.choose i:ℝ) * ((n-a).choose (a-i):ℝ) ≤
      (n.choose a:ℝ) * (2*(a:ℝ)^2 / n)^i := by
  by_cases hz : n = 0
  · have hi' : i = 0 := by omega
    have ha' : a = 0 := by omega
    simp [hi',ha',hz]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hh : (n-a).choose (a-i) * (n+1-i)^i ≤ n.choose a * a^i := by
    refine le_trans (Nat.mul_le_mul (Nat.choose_le_choose _ (show n-a ≤ n-i by omega))
      (Nat.pow_sub_le_descFactorial n i)) ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      show (n-i).choose (a-i) * (i.factorial * n.choose i) =
        i.factorial * (n.choose i * (n-i).choose (a-i)) by ring,
      ← Nat.choose_mul hi, mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_pow] at hcast
  have hi' : (n:ℝ)/2 ≤ n+1-(i:ℝ) := by
    have h : (2:ℝ)*i ≤ n := by exact_mod_cast (show 2*i ≤ n by omega)
    linarith
  have hx : (a.choose i:ℝ) ≤ (a:ℝ)^i := by exact_mod_cast Nat.choose_le_pow a i
  have h0 := pow_le_pow_left₀ (by positivity) hi' i
  have h1 := (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)).trans hcast
  rw [show 2*(a:ℝ)^2/n = (a:ℝ)^2/(n/2) by field_simp,
      div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_assoc]
  refine (mul_le_mul hx h1 (by positivity) (by positivity)).trans ?_
  rw [← pow_mul, mul_comm 2 i, pow_mul, sq]
  exact le_of_eq (by ring)
theorem L20_aux5 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ)-g n| ≤ 6) :
    2 ≤ a ∧ 2*a ≤ n ∧ (a:ℝ) ≤ 2*L n ∧ 0 < (n:ℝ) ∧
    Real.log n = L n * Real.log 2 ∧
    3*Real.log a + 2*Real.log 2 ≤ L n * Real.log 2 / 4 := by
  obtain ⟨hm,h2,h3,_⟩ := L18_aux2 hn ha
  obtain ⟨hr,hl,hy,_,hy',he,_,hg,_⟩ := L13_aux1 hn
  clear hn
  have hp : 0 < L n := by linarith
  have ha0 : (0:ℝ) < a := by exact_mod_cast hm
  have h : 2 ≤ (a:ℝ) := by linarith only [(abs_le.mp ha).1,hg,hl]
  have h' : 2*(a:ℝ) ≤ n := by nlinarith only [h,h2]
  refine ⟨by exact_mod_cast h, by exact_mod_cast h', h3, by linarith, he, ?_⟩
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have hc := Real.log_le_log ha0 h3
  rw [Real.log_mul (by norm_num) hp.ne'] at hc
  linarith only [hc,hs,hy',hl,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hp.le]
set_option maxHeartbeats 600000 in
theorem L20_aux6 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ)-g n| ≤ 6)
    (i : ℕ) (hi : 2 ≤ i) (hi' : (i:ℝ) ≤ 3*L n/2) :
    let X := 128 * (L n)^4 / (n:ℝ)^2
    (2*(a:ℝ)^2 / n)^i * 2^(i.choose 2) ≤ X / a + if i = 2 then X else 0 := by
  intro X
  obtain ⟨ha2,_,ha',hn0,he,hl⟩ := L20_aux5 hn ha
  clear hn
  have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
  let b := 2*(a:ℝ)^2/n
  have hb : 0 < b := by unfold b; positivity
  have hX : b^2*2 ≤ X := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) ha' 4
    unfold b X
    field_simp
    linarith only [h]
  by_cases hi2 : i = 2
  · subst i
    rw [if_pos rfl, Nat.choose_self, pow_one]
    have h0 : 0 ≤ X/a := by unfold X; positivity
    exact hX.trans (le_add_of_nonneg_left h0)
  rw [if_neg hi2, add_zero, le_div_iff₀ ha0]
  refine le_trans ?_ hX
  have hi3 : 3 ≤ (i:ℝ) := by exact_mod_cast (show 3 ≤ i by omega)
  have ha1 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hb' : Real.log b = Real.log 2 + 2*Real.log a - Real.log n := by
    unfold b
    rw [Real.log_div (by positivity) hn0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    norm_num
  have hs : Real.log b + ((i:ℝ)+1)/2 * Real.log 2 ≤ -Real.log a := by
    linarith only [hb',he,hl,mul_le_mul_of_nonneg_right hi' h2.le,h2]
  change b^i * (2:ℝ)^(i.choose 2) * a ≤ _
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, L14_aux5, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (i:ℝ)-2 by linarith),
    mul_le_mul_of_nonneg_right hi3 ha1]
set_option maxHeartbeats 600000 in
theorem L20_aux7 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ)-g n| ≤ 6)
    (i : ℕ) (hi : i ≤ a) (hi' : 3*L n/2 < (i:ℝ)) :
    let T := (2:ℝ)^(a.choose 2)
    ((a:ℝ)*n)^(a-i) * 2^(i.choose 2) ≤ T / a + if i = a then T else 0 := by
  intro T
  obtain ⟨ha2,_,_,hn0,he,hl⟩ := L20_aux5 hn ha
  clear hn
  have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
  have ht : 0 < T := by unfold T; positivity
  by_cases hia : i = a
  · subst i
    rw [if_pos rfl, Nat.sub_self, pow_zero, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg hia, add_zero, le_div_iff₀ ha0]
  have hi1 : (i:ℝ) + 1 ≤ a := by exact_mod_cast (show i+1 ≤ a by omega)
  have ha1 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hs : Real.log a + Real.log n - ((a:ℝ)+i-1)/2 * Real.log 2 ≤ -Real.log a := by
    linarith only [he,hl,mul_le_mul_of_nonneg_right hi'.le h2.le,
      mul_le_mul_of_nonneg_right hi1 h2.le,h2,ha1]
  apply (Real.log_le_log_iff (by positivity) ht).mp
  unfold T
  rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul ha0.ne' hn0.ne', Nat.cast_sub hi, Real.log_pow, L14_aux5,
    Real.log_pow, L14_aux5]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (a:ℝ)-i by linarith),
    mul_le_mul_of_nonneg_right hi1 ha1]
set_option maxHeartbeats 800000 in
theorem L20_aux8 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ)-g n| ≤ 6)
    {U : Block n} (hU : U.card = a) (i : ℕ) (hi : i ≤ a) :
    let S := (Finset.univ : Block n).powersetCard a
    let X := (n.choose a:ℝ) * (128 * (L n)^4 / (n:ℝ)^2)
    let T := (2:ℝ)^(a.choose 2)
    (∑ V ∈ S.filter fun V => (V ∩ U).card = i,
      ((2:ℝ)^((V ∩ U).card.choose 2) - 1)) ≤
      (X/a + if i = 2 then X else 0) + (T/a + if i = a then T else 0) := by
  intro S X T
  let C := S.filter fun V => (V ∩ U).card = i
  have hx : 0 ≤ X := by unfold X; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hx' : 0 ≤ X/a + if i = 2 then X else 0 := by split <;> positivity
  have ht' : 0 ≤ T/a + if i = a then T else 0 := by split <;> positivity
  have h : (∑ V ∈ C, ((2:ℝ)^((V ∩ U).card.choose 2)-1)) =
      C.card * ((2:ℝ)^(i.choose 2)-1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro V hV
    rw [(Finset.mem_filter.mp hV).2]
  rw [h]
  by_cases hi2 : i < 2
  · rw [Nat.choose_eq_zero_of_lt hi2, pow_zero, sub_self, mul_zero]
    exact add_nonneg hx' ht'
  have hc : (C.card:ℝ) ≤ (a.choose i:ℝ) * ((n-a).choose (a-i):ℝ) := by
    exact_mod_cast L20_aux3 hU i
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)) ?_
  by_cases hb : (i:ℝ) ≤ 3*L n/2
  · refine le_trans ?_ (le_add_of_nonneg_right ht')
    have h1 := hc.trans (L20_aux4 hi (L20_aux5 hn ha).2.1)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [mul_assoc]
    have h2 := L20_aux6 hn ha i (by omega) hb
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans ?_
    unfold X
    split_ifs <;> exact le_of_eq (by ring)
  · refine le_trans ?_ (le_add_of_nonneg_left hx')
    have hc' : (C.card:ℝ) ≤ ((a:ℝ)*n)^(a-i) := by
      have h0 : (a.choose i) ≤ a^(a-i) := by
        simpa [Nat.choose_symm hi] using Nat.choose_le_pow a (a-i)
      have h1 : (n-a).choose (a-i) ≤ n^(a-i) :=
        (Nat.choose_le_choose _ (Nat.sub_le n a)).trans (Nat.choose_le_pow _ _)
      rw [mul_pow]
      exact hc.trans (by exact_mod_cast Nat.mul_le_mul h0 h1)
    exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
      (L20_aux7 hn ha i hi (lt_of_not_ge hb))
theorem L20_aux9 {a : ℕ} (h : 1 ≤ a) (X : ℝ) (hx : 0 ≤ X) (j : ℕ) :
    (∑ i ∈ Finset.range (a+1), (X/a + if i = j then X else 0)) ≤ 3*X := by
  have ha : (1:ℝ) ≤ a := by exact_mod_cast h
  have hp : (0:ℝ) < a := by linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq']
  have he : ((a:ℝ)+1)*(X/a) ≤ 2*X := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  split_ifs <;> linarith
theorem L20_aux10 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ)-g n| ≤ 6)
    {U : Block n} (hU : U.card = a) :
    let S := (Finset.univ : Block n).powersetCard a
    let X := (n.choose a:ℝ) * (128 * (L n)^4 / (n:ℝ)^2)
    let T := (2:ℝ)^(a.choose 2)
    (∑ V ∈ S, ((2:ℝ)^((V ∩ U).card.choose 2) - 1)) ≤ 3*X + 3*T := by
  intro S X T
  have h : 1 ≤ a := le_trans (by norm_num) (L20_aux5 hn ha).1
  have hx : 0 ≤ X := by unfold X; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have hm (V) (_ : V ∈ S) : (V ∩ U).card ∈ Finset.range (a+1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_right).trans_eq hU)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (add_le_add (L20_aux9 h X hx 2) (L20_aux9 h T ht a))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => L20_aux8 hn ha hU i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
theorem L20_aux11 (Z : Graph n → ℝ) (m : ℝ) (hm : av (allG n) Z = m) :
    av (allG n) (fun G => (Z G - m)^2) = av (allG n) (fun G => (Z G)^2) - m^2 := by
  have h (G) : (Z G - m)^2 = Z G ^ 2 - (2*m)*Z G + m^2 := by ring
  have hp : (0:ℝ) < (allG n).card := by simp [allG]; positivity
  unfold av at hm ⊢
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, (div_eq_iff hp.ne').mp hm]
  field_simp
  ring
theorem L20_aux12 (n a : ℕ) :
    let S := (Finset.univ : Block n).powersetCard a
    let p := (2:ℝ)^(-d a)
    av (allG n) (Y a) = nu n a ∧
    av (allG n) (fun G => (Y a G - nu n a)^2) =
      p^2 * (∑ U ∈ S, ∑ V ∈ S, ((2:ℝ)^((V ∩ U).card.choose 2)-1)) := by
  intro S p
  have hz : Y (n := n) a = fun G => num S (indep G) := by
    funext G
    unfold Y family num
    congr 2
    ext U
    simp [S, Finset.mem_powersetCard]
  have hc : S.card = n.choose a := by simp [S, Finset.card_powersetCard]
  have hU (U) (hu : U ∈ S) : U.card = a := (Finset.mem_powersetCard.mp hu).2
  obtain ⟨h1,h2⟩ := L15_aux5 (n := n) S indep
  rw [hz]
  have hm : av (allG n) (fun G => num S (indep G)) = nu n a := by
    rw [h1]
    calc
      _ = ∑ _U ∈ S, p := Finset.sum_congr rfl fun U hu => L20_aux1 (hU U hu)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]; rfl
  refine ⟨hm, ?_⟩
  rw [L20_aux11 _ _ hm, h2]
  have hh : (∑ U ∈ S, ∑ V ∈ S, pr n (fun G => indep G U ∧ indep G V)) =
      ∑ U ∈ S, ∑ V ∈ S, p^2*(2:ℝ)^((V ∩ U).card.choose 2) := by
    apply Finset.sum_congr rfl
    intro U hu
    exact Finset.sum_congr rfl fun V hv => L20_aux2 (hU U hu) (hU V hv)
  rw [hh]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    hc, nu, p]
  ring
theorem L20 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a : ℝ) - g n| ≤ 6) :
    VarianceBound n a := by
  let S := (Finset.univ : Block n).powersetCard a
  let X := (n.choose a:ℝ) * (128 * (L n)^4 / (n:ℝ)^2)
  let T := (2:ℝ)^(a.choose 2)
  let p := (2:ℝ)^(-d a)
  obtain ⟨hm,hv⟩ := L20_aux12 n a
  refine ⟨hm, ?_⟩
  rw [hv]
  have hc : S.card = n.choose a := by simp [S, Finset.card_powersetCard]
  have hb : (∑ U ∈ S, ∑ V ∈ S, ((2:ℝ)^((V ∩ U).card.choose 2)-1)) ≤
      ∑ _U ∈ S, (3*X+3*T) := by
    exact Finset.sum_le_sum fun U hu => L20_aux10 hn ha (Finset.mem_powersetCard.mp hu).2
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hb
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg p)).trans ?_
  have hid : p*T = 1 := by
    unfold p T d
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have he : nu n a = (n.choose a:ℝ)*p := rfl
  have hx : 0 ≤ (L n)^4 / (n:ℝ)^2 * (nu n a)^2 := by positivity
  have h0 : 0 ≤ nu n a := by unfold nu; positivity
  have heq : p^2 * ((n.choose a:ℝ) * (3*X+3*T)) =
      384 * ((L n)^4/(n:ℝ)^2 * (nu n a)^2) + 3 * nu n a * (p*T) := by
    rw [he]
    unfold X
    ring
  rw [heq, hid]
  linarith only [hx,h0]
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
abbrev Profile := ℕ → ℕ
def shapes (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
  (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
    (P.filter fun U => U.card = i).card = r i
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def SubGaussian (M K c : ℕ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
    Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
def Catalog (n : ℕ) : Prop :=
  ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
    SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
theorem L21_aux1 (hn : cutoff ≤ n) :
    0 < (n : ℝ) ∧ 10000 ≤ L n ∧ 100 ≤ g n ∧ g n ≤ 2 * L n := by
  have h : 2 ^ 10000 ≤ n := by
    have hm : Monotone (fun m => (fun a : ℕ => 2 ^ a)^[m]) :=
      Function.monotone_iterate_of_id_le (fun _ => Nat.lt_two_pow_self.le)
    exact le_trans (hm (show 1 ≤ 5 by decide) 10000) hn
  have h' : (2 : ℝ) ^ 10000 ≤ n := by exact_mod_cast h
  have ht : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : 10000 ≤ L n := by
    unfold L
    apply (le_div_iff₀ ht).mpr
    have ha := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at ha
    push_cast at ha
    exact ha
  have hb : Real.log (L n) ≤ L n / 4 + 4 := by
    have he := Real.log_le_sub_one_of_pos (by linarith only [hl] : 0 < L n / 4)
    rw [Real.log_div (by linarith only [hl]) (by norm_num)] at he
    linarith only [he, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hu : 2 * Real.log (L n) / Real.log 2 ≤ L n := by
    apply (div_le_iff₀ ht).mpr
    nlinarith only [hl, hb, Real.log_two_gt_d9]
  have hd : 0 ≤ 2 * Real.log (L n) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hl]))) ht.le
  refine ⟨lt_of_lt_of_le (by positivity) h', hl, ?_, ?_⟩ <;> unfold g <;>
    linarith only [hl,hu,hd]
theorem L21_aux2 {z : ℝ} (hz : 0 < z) (i : ℕ) : 0 < wt z i := by
  have h := Nat.factorial_pos i
  unfold wt
  positivity
theorem L21_aux3 {z : ℝ} {c : ℕ} (hz : 0 < z) (hc : 1 ≤ c) : 0 < Hpoly c z :=
  Finset.sum_pos (fun i _ => L21_aux2 hz i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hc⟩⟩
theorem L21_aux4 {c : ℕ} (hc : 1 ≤ c) (r t : ℝ) :
    (∑ i ∈ Finset.Icc 1 c, (i : ℝ) * distSize c (Real.exp t) i) = r ↔
    (∑ i ∈ Finset.Icc 1 c,
      ((i : ℝ) - r) * wt 1 i * Real.exp (((i : ℝ) - r) * t)) = 0 := by
  have h : 0 < Hpoly c (Real.exp t) := L21_aux3 (Real.exp_pos _) hc
  simp only [distSize, ← mul_div_assoc, ← Finset.sum_div]
  have e (x : ℝ) : x = 0 ↔ x / Real.exp (r*t) = 0 := by
    simp [div_eq_zero_iff, (Real.exp_pos _).ne']
  rw [div_eq_iff h.ne', ← sub_eq_zero, e]
  unfold Hpoly
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine iff_of_eq (congrArg (fun x : ℝ => x = 0) ?_)
  apply Finset.sum_congr rfl
  intro i hi
  rw [sub_mul _ _ t, Real.exp_sub, Real.exp_nat_mul]
  simp only [wt, one_pow]
  ring
theorem L21_aux5 {s : Finset ℕ} (w a : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (il ih : ℕ) (hl : il ∈ s) (hh : ih ∈ s) (hal : a il < 0) (hah : 0 < a ih) :
    ∃! t : ℝ, (∑ i ∈ s, a i * w i * Real.exp (a i * t)) = 0 := by
  let f (i : ℕ) (t : ℝ) := a i * w i * Real.exp (a i * t)
  let F (t : ℝ) := ∑ i ∈ s, f i t
  have hm (i : ℕ) : Monotone (f i) := by
    intro x y hxy
    unfold f
    rcases le_total 0 (a i) with hi|hi
    · exact mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left hxy hi))
        (mul_nonneg hi (hw i).le)
    exact mul_le_mul_of_nonpos_left (Real.exp_monotone (mul_le_mul_of_nonpos_left hxy hi))
      (mul_nonpos_of_nonpos_of_nonneg hi (hw i).le)
  have hs : StrictMono F := by
    intro x y hxy
    apply Finset.sum_lt_sum (fun i _ => hm i hxy.le)
    exact ⟨ih, hh, mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hah)) (mul_pos hah (hw ih))⟩
  let q (i : ℕ) := a i * w i * a i
  have hql : 0 < q il := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hal (hw il)) hal
  have hqh : 0 < q ih := mul_pos (mul_pos hah (hw ih)) hah
  let l := -|F 0| / q il
  let u := |F 0| / q ih
  have hl0 : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hql.le
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hqh.le
  have hFl : F l ≤ 0 := by
    have h1 := Finset.single_le_sum (s := s) (f := fun i => f i 0 - f i l)
      (fun i _ => sub_nonneg.mpr (hm i hl0)) hl
    rw [Finset.sum_sub_distrib] at h1
    change f il 0 - f il l ≤ F 0 - F l at h1
    have he := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (a il * l))
      (mul_neg_of_neg_of_pos hal (hw il)).le
    have hq : q il * l = -|F 0| := mul_div_cancel₀ _ hql.ne'
    unfold q at hq
    unfold f at h1
    rw [mul_zero, Real.exp_zero] at h1
    linarith only [h1, he, hq, le_abs_self (F 0)]
  have hFu : 0 ≤ F u := by
    have h1 := Finset.single_le_sum (s := s) (f := fun i => f i u - f i 0)
      (fun i _ => sub_nonneg.mpr (hm i hu0)) hh
    rw [Finset.sum_sub_distrib] at h1
    change f ih u - f ih 0 ≤ F u - F 0 at h1
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a ih * u))
      (mul_pos hah (hw ih)).le
    have hq : q ih * u = |F 0| := mul_div_cancel₀ _ hqh.ne'
    unfold q at hq
    unfold f at h1
    rw [mul_zero, Real.exp_zero] at h1
    linarith only [h1, he, hq, neg_le_abs (F 0)]
  have hcont : Continuous F := continuous_finsetSum s (fun i _ => by unfold f; fun_prop)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (hl0.trans hu0) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F l) (F u) from ⟨hFl,hFu⟩)
  exact ⟨t, ht, fun _ hy => hs.injective (hy.trans ht.symm)⟩
theorem L21 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c) :
    ∃! z, Saddle M K c z := by
  have h := (L21_aux1 hn).2.2.1
  obtain ⟨_,_,_,hm,hl,_⟩ := hp
  rw [abs_le] at hm
  have hr : 1 < (M : ℝ) / K := by linarith only [hm,h]
  have hc : 1 ≤ c := by
    exact_mod_cast (show (1 : ℝ) ≤ c by linarith only [hr,hl])
  obtain ⟨t,ht,hu⟩ := L21_aux5 (wt 1) (fun i => (i : ℝ) - M / (K : ℝ))
    (L21_aux2 one_pos) 1 c (Finset.mem_Icc.mpr ⟨le_rfl,hc⟩)
    (Finset.mem_Icc.mpr ⟨hc,le_rfl⟩) (by simp; linarith only [hr]) (by linarith only [hl])
  refine ⟨Real.exp t, ⟨Real.exp_pos _, (L21_aux4 hc _ _).mpr ht⟩, ?_⟩
  intro z hz
  have he := (L21_aux4 hc (M / (K : ℝ)) (Real.log z)).mp (by rw [Real.exp_log hz.1]; exact hz.2)
  rw [← hu _ he, Real.exp_log hz.1]
theorem L22_aux1 (z : ℝ) (i : ℕ) :
    wt z (i+1) * ((i:ℝ)+1) * 2^i = wt z i * z := by
  have he : d (i+1) = (i:ℝ) + d i := by
    unfold d
    rw [Nat.choose_succ_succ i 1, Nat.choose_one_right, Nat.cast_add]
  have hf : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  unfold wt
  rw [he, neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
theorem L22_aux2 (k : ℕ) :
    ((k:ℝ)+2)^2 - 1 ≤ (if k = 0 then (3:ℝ)/2 else 2) * 2^(k+1) := by
  by_cases hk : k = 0
  · norm_num [hk]
  rw [if_neg hk]
  have hk' : 1 ≤ k := by omega
  clear hk
  induction k, hk' using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.cast_succ, pow_succ _ (k+1)]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
theorem L22_aux3 {z : ℝ} (hz : 0 < z) {c : ℕ} (hc : 1 ≤ c) (r t : ℝ)
    (i j : ℕ) (hij : i+2 ≤ j) :
    let w (l : ℕ) := distSize c z l * Real.exp (t * ((l:ℝ) - r))
    w i * w j * (((j:ℝ)-i)^2-1) ≤
      w (i+1) * w (j-1) * (if i+1 = j-1 then (3:ℝ)/2 else 2) := by
  intro w
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i+2+k-1 = i+1+k by omega]
  have hpos (l : ℕ) : 0 < w l :=
    mul_pos (div_pos (L21_aux2 hz l) (L21_aux3 hz hc)) (Real.exp_pos _)
  have hrec (l : ℕ) :
      w (l+1) * ((l:ℝ)+1) * 2^l = w l * (z * Real.exp t) := by
    unfold w distSize
    rw [Nat.cast_succ, show t * ((l:ℝ) + 1 - r) = t * ((l:ℝ)-r) + t by ring,
      Real.exp_add, ← mul_assoc (wt z l / Hpoly c z * _) z _, mul_right_comm _ _ z,
      div_mul_eq_mul_div (wt z l) _ z, ← L22_aux1]
    ring
  have hpair : w i * w (i+2+k) * 2^(k+1) ≤ w (i+1) * w (i+1+k) := by
    apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+k+2) * 2^i by positivity)
    have he := hrec (i+1+k)
    rw [show i+1+k+1 = i+2+k by omega, show i+1+k = i+(k+1) by omega,
      pow_add] at he
    push_cast at he
    calc
      _ = w i * (w (i+2+k) * ((i:ℝ)+(k+1)+1) * (2^i*2^(k+1))) := by ring
      _ = w (i+1) * w (i+1+k) * (((i:ℝ)+1)*2^i) := by
        rw [he, ← Nat.add_assoc i k 1, Nat.add_right_comm i k 1]
        linear_combination -w (i+1+k) * hrec i
      _ ≤ _ := by gcongr <;> first | exact (mul_pos (hpos _) (hpos _)).le | exact (hpos _).le | positivity | linarith
  have h := L22_aux2 k
  simp only [show i+1 = i+1+k ↔ k = 0 by omega]
  push_cast
  rw [show (i:ℝ)+2+k-i = k+2 by ring]
  exact (mul_le_mul_of_nonneg_left h (mul_pos (hpos i) (hpos _)).le).trans (by
    rw [mul_comm (if k = 0 then (3:ℝ)/2 else 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpair (by split <;> norm_num))
set_option maxHeartbeats 800000 in
theorem L22_aux4 (c : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ i j : ℕ, i+2 ≤ j → w i * w j * (((j:ℝ)-i)^2-1) ≤
      w (i+1) * w (j-1) * (if i+1 = j-1 then (3:ℝ)/2 else 2)) :
    (∑ i ∈ Finset.Icc 1 c, ∑ j ∈ Finset.Icc 1 c,
      w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0 := by
  let s := Finset.Icc 1 c
  let D := s ×ˢ s
  let A (i j : ℕ) := w i * w j * (((j:ℝ)-i)^2-1)
  let B (i j : ℕ) := w i * w j * (if i = j then (3:ℝ)/2 else 2)
  let S₁ := D.filter fun p => p.1+2 ≤ p.2
  let S₂ := D.filter fun p => p.1 ≤ p.2
  let f (p : ℕ × ℕ) := (p.1+1,p.2-1)
  have hm : S₁.image f ⊆ S₂ := by
    rintro p hp
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
    simp only [S₁, S₂, D, s, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij ⊢
    omega
  have hinj : Set.InjOn f ↑S₁ := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    simp only [Finset.mem_coe, S₁, Finset.mem_filter, f, Prod.mk.injEq] at *
    omega
  have hsum : ∑ p ∈ S₁, A p.1 p.2 ≤ ∑ p ∈ S₂, B p.1 p.2 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hm ?_)
    · rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum (fun p hp => h _ _ (Finset.mem_filter.mp hp).2)
    · intro p _ _
      exact mul_nonneg (mul_pos (hw _) (hw _)).le (by split <;> norm_num)
  let G (i j : ℕ) := (if i+2 ≤ j then A i j else 0) - (if i ≤ j then B i j else 0)
  have hG : (∑ i ∈ s, ∑ j ∈ s, G i j) ≤ 0 := by
    rw [← Finset.sum_product']
    unfold G
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    exact sub_nonpos.mpr hsum
  have he (i j : ℕ) : w i * w j * (((j:ℝ)-i)^2-3) = G i j + G j i := by
    unfold G A B
    rcases lt_trichotomy i j with hl|hl|hl
    · by_cases hd : i+2 ≤ j
      · simp only [if_pos hd, if_pos hl.le, if_neg (by omega : ¬ j+2 ≤ i),
          if_neg hl.ne, if_neg hl.not_ge]; ring
      · obtain rfl : j = i+1 := by omega
        simp [Nat.cast_succ]; ring
    · subst j; simp; ring
    · by_cases hd : j+2 ≤ i
      · simp only [if_pos hd, if_pos hl.le, if_neg (by omega : ¬ i+2 ≤ j),
          if_neg hl.ne, if_neg hl.not_ge]; ring
      · obtain rfl : i = j+1 := by omega
        simp [Nat.cast_succ]; ring
  simp_rw [he, Finset.sum_add_distrib]
  exact add_nonpos hG (by rw [Finset.sum_comm]; exact hG)
theorem L22_aux5 (c : ℕ) (r : ℝ) (w : ℕ → ℝ)
    (h : (∑ i ∈ Finset.Icc 1 c, ∑ j ∈ Finset.Icc 1 c,
      w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0) :
    let a (i : ℕ) := (i:ℝ) - r
    let s := Finset.Icc 1 c
    (∑ i ∈ s, w i * a i * a i) * (∑ i ∈ s, w i) -
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * a i) ≤
      3/2 * (∑ i ∈ s, w i)^2 := by
  intro a s
  have he (i j : ℕ) :
      w i * w j * (((j:ℝ)-i)^2-3) =
      w i * a i * a i * w j + w i * (w j * a j * a j) -
      2 * (w i * a i * (w j * a j)) - 3 * (w i * w j) := by unfold a; ring
  change (∑ i ∈ s, ∑ j ∈ s, w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0 at h
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith only [h]
theorem L22_aux6 (F G H : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (G t) t)
    (hG : ∀ t, HasDerivAt G (H t) t) (hp : ∀ t, 0 < F t)
    (h0 : F 0 = 1) (hg : G 0 = 0)
    (h : ∀ t, H t * F t - G t * G t ≤ 3/2 * (F t)^2) :
    ∀ t, F t ≤ Real.exp (3*t^2/4) := by
  let Q (t : ℝ) := G t / F t - 3/2 * t
  let P (t : ℝ) := Real.log (F t) - 3*t^2/4
  have hQ (t : ℝ) : HasDerivAt Q
      ((H t * F t - G t * G t) / (F t)^2 - 3/2 * 1) t :=
    ((hG t).fun_div (hF t) (hp t).ne').sub ((hasDerivAt_id' t).const_mul (3/2))
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    unfold P Q
    convert ((hF t).log (hp t).ne').sub
      ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const 4) using 1 <;> first | rfl | skip
    ring
  have hq0 : Q 0 = 0 := by simp [Q,hg]
  have hp0 : P 0 = 0 := by simp [P,h0]
  have hq : Antitone Q := by
    refine antitone_of_deriv_nonpos (fun x => (hQ x).differentiableAt) (fun x => ?_)
    rw [(hQ x).deriv, mul_one, sub_nonpos, div_le_iff₀ (pow_pos (hp x) 2)]
    exact h x
  have hd : Differentiable ℝ P := fun t => (hP t).differentiableAt
  intro t
  apply (Real.log_le_iff_le_exp (hp t)).mp
  suffices P t ≤ P 0 by rw [hp0] at this; exact sub_nonpos.mp this
  rcases le_total t 0 with ht|ht
  · have hm : MonotoneOn P (Set.Iic 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_)
      rw [(hP x).deriv, ← hq0]
      exact hq (Set.mem_Iic.mp (interior_subset hx))
    exact hm ht (Set.mem_Iic.mpr le_rfl) ht
  · have hm : AntitoneOn P (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_)
      rw [(hP x).deriv, ← hq0]
      exact hq (Set.mem_Ici.mp (interior_subset hx))
    exact hm (Set.mem_Ici.mpr le_rfl) ht ht
theorem L22_aux7 {c : ℕ} {z : ℝ} (hz : 0 < z) (hc : 1 ≤ c) :
    (∑ i ∈ Finset.Icc 1 c, distSize c z i) = 1 := by
  unfold distSize
  rw [← Finset.sum_div]
  exact div_self (L21_aux3 hz hc).ne'
theorem L22 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) : SubGaussian M K c := by
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  have hK := hp.2.2.1
  have hC := hp.2.2.2.2.1
  have hc : 1 ≤ c := by
    exact_mod_cast (show (1:ℝ) ≤ c by linarith only [hC, show 0 ≤ (M:ℝ)/K by positivity])
  let s := Finset.Icc 1 c
  let z := zeta M K c
  let r := (M:ℝ)/K
  let a (i : ℕ) := (i:ℝ) - r
  let w (t : ℝ) (i : ℕ) := distSize c z i * Real.exp (t * a i)
  let F (t : ℝ) := ∑ i ∈ s, w t i
  let G (t : ℝ) := ∑ i ∈ s, w t i * a i
  let H (t : ℝ) := ∑ i ∈ s, w t i * a i * a i
  have hw (t : ℝ) (i : ℕ) : 0 < w t i :=
    mul_pos (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc)) (Real.exp_pos _)
  have hd (t : ℝ) (i : ℕ) : HasDerivAt (fun x => w x i) (w t i * a i) t := by
    unfold w
    convert (((hasDerivAt_id' t).mul_const (a i)).exp.const_mul (distSize c z i)) using 1 <;> first | rfl | skip
    ring
  have hF (t : ℝ) : HasDerivAt F (G t) t :=
    HasDerivAt.fun_sum (A := fun i x => w x i) (fun i _ => hd t i)
  have hG (t : ℝ) : HasDerivAt G (H t) t :=
    HasDerivAt.fun_sum (A := fun i x => w x i * a i) (fun i _ => (hd t i).mul_const (a i))
  have hp' (t : ℝ) : 0 < F t :=
    Finset.sum_pos (fun i _ => hw t i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hc⟩⟩
  have h0 : F 0 = 1 := by simpa [F, s, w, z] using L22_aux7 hs.1 hc
  have hg : G 0 = 0 := by
    have he : (∑ i ∈ s, (i:ℝ) * distSize c z i) = r := hs.2
    simp only [G,w,a,zero_mul, sub_self, Real.exp_zero,mul_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [show (∑ i ∈ s, distSize c z i) = 1 from L22_aux7 hs.1 hc, one_mul, sub_eq_zero, ← he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact L22_aux6 F G H hF hG hp' h0 hg (fun t =>
    L22_aux5 c r (w t) (L22_aux4 c (w t) (hw t) (L22_aux3 hs.1 hc r t)))
theorem L23_aux1 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c) :
    100 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 3 * L n ∧ (c:ℝ)^40 ≤ K ∧ K ≤ n ∧
    (M:ℝ)/K ≤ (c:ℝ) - 1 ∧ (c:ℝ) - 3 ≤ (M:ℝ)/K := by
  obtain ⟨hn',hl,hg,hg'⟩ := L21_aux1 hn
  obtain ⟨hb,hm,hk,hw,ha,hd⟩ := hp
  rw [abs_le] at hw
  have hc : 100 ≤ (c:ℝ) := by linarith only [hg,hw,ha]
  have hc' : (c:ℝ) ≤ 3 * L n := by linarith only [hg',hl,hw,hd]
  have kc : 0 < (K:ℝ) := by exact_mod_cast hk
  have hm1 := (le_div_iff₀ kc).mp (show 1 ≤ (M:ℝ)/K by linarith only [hg,hw])
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast hm
  refine ⟨hc, hc', ?_, by exact_mod_cast (show (K:ℝ) ≤ n by linarith only [hm1,hmn]),
    by linarith only [ha], by linarith only [hd]⟩
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hlog : Real.log c ≤ L n / 100 := by
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (c:ℝ)/1024)
    rw [Real.log_div hcp.ne' (by norm_num),
        show (1024:ℝ) = 2^10 by norm_num, Real.log_pow] at hu
    push_cast at hu
    linarith only [hu, hc',hl,Real.log_two_lt_d9]
  have hpow : (c:ℝ)^42 ≤ n := by
    rw [← Real.log_le_log_iff (by positivity) hn', Real.log_pow]
    have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    push_cast
    nlinarith only [hl,hlog,he,Real.log_two_gt_d9]
  have hb' : 85 * (n:ℝ) ≤ 100 * (M:ℝ) := by exact_mod_cast hb
  have hmc := (div_le_iff₀ kc).mp (show (M:ℝ)/K ≤ c by linarith only [ha])
  apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ)^2 by positivity)
  calc
    _ = (c:ℝ)^42 := by ring
    _ ≤ n := hpow
    _ ≤ 2 * (c * (K:ℝ)) := by linarith only [hb',hmc,hn']
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_pos hcp kc).le, mul_pos hcp kc]
theorem L23_aux2 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) :
    (∃ i ∈ Finset.Icc 1 c, c ≤ i+3 ∧ 1 ≤ 8 * c * distSize c z i) ∧
    (∃ i ∈ Finset.Icc 1 c, i < c ∧ 1 ≤ 2 * (c:ℝ)^2 * distSize c z i) := by
  obtain ⟨hc,_,_,_,hr,hr'⟩ := L23_aux1 hn hp
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hc1 : 1 ≤ c := by exact_mod_cast (show 1 ≤ (c:ℝ) by linarith only [hc])
  let p := distSize c z
  let s := Finset.Icc 1 c
  have hp' (i : ℕ) : 0 < p i := div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1)
  have h1 : ∑ i ∈ s, p i = 1 := L22_aux7 hs.1 hc1
  have h2 : ∑ i ∈ s, (i:ℝ) * p i = (M:ℝ) / K := hs.2
  have h3 : (∑ _i ∈ s, (1:ℝ)) = c := by simp [s,Nat.card_Icc]
  constructor
  · by_contra! h
    have h4 : (∑ i ∈ s, 2 * (c:ℝ) * ((i:ℝ) * p i - (c-4:ℝ)*p i)) ≤ c := by
      refine le_trans (Finset.sum_le_sum ?_) h3.le
      intro i hi
      have hic : (i:ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      by_cases hm : c ≤ i+3
      · have ht : 8 * (c:ℝ) * p i < 1 := h i hi hm
        linarith only [ht, mul_le_mul_of_nonneg_right hic (mul_pos hcp (hp' i)).le]
      have he : (i:ℝ) + 4 ≤ c := by exact_mod_cast (show i+4 ≤ c by omega)
      linarith only [mul_le_mul_of_nonneg_right he (mul_pos hcp (hp' i)).le]
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,h1,h2] at h4
    nlinarith only [h4,hr',hcp]
  · by_contra! h
    have h4 : (∑ i ∈ s, 2 * (c:ℝ) * ((c:ℝ)*p i - (i:ℝ) * p i)) ≤ c := by
      refine le_trans (Finset.sum_le_sum ?_) h3.le
      intro i hi
      have hic : i ≤ c := (Finset.mem_Icc.mp hi).2
      rcases hic.eq_or_lt with he|hlt
      · subst i; simp
      have ht : 2 * (c:ℝ)^2 * p i < 1 := h i hi hlt
      linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (mul_pos hcp (hp' i)).le]
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,h1,h2] at h4
    nlinarith only [h4,hr,hcp]
set_option maxHeartbeats 800000 in
theorem L23_aux3 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) :
    ∀ i : ℕ, c ≤ i+3 → i < c →
    distSize c z i ≤ (c:ℝ)^5 * distSize c z (i+1) ∧
    distSize c z (i+1) ≤ (c:ℝ)^5 * distSize c z i := by
  obtain ⟨hc,_,_,_,_,_⟩ := L23_aux1 hn hp
  have hc' : 100 ≤ c := by exact_mod_cast hc
  let p := distSize c z
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hp' (i : ℕ) : 0 < p i := div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 (by omega))
  have hu (i : ℕ) (hi : i ∈ Finset.Icc 1 c) : p i ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun l _ => (hp' l).le) hi).trans_eq
      (L22_aux7 hs.1 (by omega))
  have recu (i : ℕ) : p (i+1) * ((i:ℝ)+1) * 2^i = p i * z := by
    unfold p distSize
    rw [div_mul_eq_mul_div (wt z i) _ z, ← L22_aux1]
    ring
  obtain ⟨⟨a,ha,ha',hpa⟩,⟨b,hb,hb',hpb⟩⟩ := L23_aux2 hn hp hs
  change 1 ≤ 8 * (c:ℝ) * p a at hpa
  change 1 ≤ 2 * (c:ℝ)^2 * p b at hpb
  obtain ⟨ha1,hac⟩ := Finset.mem_Icc.mp ha
  have hz : (2:ℝ)^c ≤ 128 * c * z := by
    have hpow : (2:ℝ)^c ≤ 2^(a-1) * 16 := by
      have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show c ≤ a-1+4 by omega)
      rw [pow_add] at e
      norm_num at e
      exact e
    have hr := recu (a-1)
    rw [Nat.sub_add_cancel ha1] at hr
    have he : p a * 2^(a-1) ≤ z := by
      calc
        _ ≤ p a * (((a-1:ℕ):ℝ)+1) * 2^(a-1) := by
          gcongr
          all_goals first | exact (hp' _).le | exact le_mul_of_one_le_right (hp' a).le (by simp)
        _ = _ := hr
        _ ≤ z := mul_le_of_le_one_left hs.1.le (hu _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
    linarith only [hpow, mul_le_mul_of_nonneg_right hpa
      (show (0:ℝ) ≤ 2^(a-1) by positivity), mul_le_mul_of_nonneg_left he hcp.le]
  have hz' : z ≤ 2 * (c:ℝ)^3 * 2^c := by
    have he : p b * z ≤ (c:ℝ) * 2^c := by
      rw [← recu]
      have he1 := hu (b+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have he2 : (b:ℝ)+1 ≤ c := by exact_mod_cast hb'
      have he3 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb'.le
      exact mul_le_mul (by nlinarith only [he1,he2, Nat.cast_nonneg (α := ℝ) b])
        he3 (by positivity) hcp.le
    linarith only [mul_le_mul_of_nonneg_right hpb hs.1.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg (c:ℝ))]
  intro i hi hi'
  have hic : (i:ℝ)+1 ≤ c := by exact_mod_cast hi'
  have ht : (2:ℝ)^c ≤ 2^i * 8 := by
    have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    rw [pow_add] at e
    norm_num at e
    exact e
  have ht' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi'.le
  have he : ((i:ℝ)+1) * 2^i ≤ (c:ℝ)^5 * z := by
    have h5 : 128 * (c:ℝ)^2 ≤ (c:ℝ)^5 := by
      have e : 128 ≤ (c:ℝ)^3 := by
        exact le_trans (by norm_num : (128:ℝ) ≤ 100^3) (pow_le_pow_left₀ (by norm_num) hc 3)
      linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (c:ℝ))]
    calc
      _ ≤ (c:ℝ) * 2^c := mul_le_mul hic ht' (by positivity) hcp.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hz hcp.le, mul_le_mul_of_nonneg_right h5 hs.1.le]
  have he' : z ≤ (c:ℝ)^5 * (((i:ℝ)+1) * 2^i) := by
    have h5 : 16 * (c:ℝ)^3 ≤ (c:ℝ)^5 := by
      have e : 16 ≤ (c:ℝ)^2 := by nlinarith only [hc]
      linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (c:ℝ)^3 by positivity)]
    have h6 : 16 * (c:ℝ)^3 ≤ (c:ℝ)^5 * ((i:ℝ)+1) :=
      h5.trans (le_mul_of_one_le_right (by positivity) (by simp))
    linarith only [hz',mul_le_mul_of_nonneg_left ht (show 0 ≤ (c:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_right h6 (show 0 ≤ (2:ℝ)^i by positivity)]
  change p i ≤ (c:ℝ)^5 * p (i+1) ∧ p (i+1) ≤ (c:ℝ)^5 * p i
  constructor
  · apply le_of_mul_le_mul_right _ hs.1
    linarith only [recu i, mul_le_mul_of_nonneg_left he (hp' (i+1)).le]
  · apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1) * 2^i by positivity)
    linarith only [recu i, mul_le_mul_of_nonneg_left he' (hp' i).le]
theorem L23_aux3a {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) (j : ℕ) (hj : c ≤ j+3) (hj' : j ≤ c) :
    1 ≤ (c:ℝ)^32 * distSize c z j := by
  obtain ⟨hc,_,_,_,_,_⟩ := L23_aux1 hn hp
  have hc1 : (1:ℝ) ≤ c := by linarith only [hc]
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  let p := distSize c z
  let B := (c:ℝ)^5
  have hB : 1 ≤ B := one_le_pow₀ hc1
  have hp' (i : ℕ) : 0 < p i :=
    div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 (by exact_mod_cast hc1))
  have chain (i : ℕ) (hi : i ≤ c) (he : c ≤ i+3) :
      p i ≤ B^(c-i) * p c ∧ p c ≤ B^(c-i) * p i := by
    induction hi using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      obtain ⟨h₃,h₄⟩ := L23_aux3 hn hp hs i he hi
      rw [show c-i = c-(i+1)+1 by omega, pow_succ]
      constructor
      · exact h₃.trans (by rw [mul_comm (B^_) B, mul_assoc]
                           exact mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hB))
      · exact h₂.trans (by rw [mul_assoc]
                           exact mul_le_mul_of_nonneg_left h₄ (pow_nonneg (zero_le_one.trans hB) _))
  obtain ⟨a,ha,ha',hpa⟩ := (L23_aux2 hn hp hs).1
  have hb (i : ℕ) (hi : c ≤ i+3) := pow_le_pow_right₀ hB (show c-i ≤ 3 by omega)
  have h₁ : p a ≤ B^3 * p c :=
    (chain a (Finset.mem_Icc.mp ha).2 ha').1.trans (mul_le_mul_of_nonneg_right (hb a ha') (hp' c).le)
  have h₂ : p c ≤ B^3 * p j :=
    (chain j hj' hj).2.trans (mul_le_mul_of_nonneg_right (hb j hj) (hp' j).le)
  have he : p a ≤ (c:ℝ)^30 * p j :=
    h₁.trans ((mul_le_mul_of_nonneg_left h₂ (pow_nonneg (zero_le_one.trans hB) 3)).trans_eq
      (by unfold B; ring))
  change 1 ≤ 8 * (c:ℝ) * p a at hpa
  change 1 ≤ (c:ℝ)^32 * p j
  have hx : 8 * (c:ℝ)^31 ≤ (c:ℝ)^32 := by
    linarith only [mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ c by linarith only [hc])
      (show 0 ≤ (c:ℝ)^31 by positivity)]
  linarith only [hpa, mul_le_mul_of_nonneg_left he hcp.le, mul_le_mul_of_nonneg_right hx (hp' j).le]
theorem L23_aux4 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) (j : ℕ) (hj : c ≤ j+3) (hj' : j ≤ c) :
    2 * (c:ℝ)^2 ≤ (K:ℝ) * distSize c z j := by
  obtain ⟨hc,_,hk,_,_,_⟩ := L23_aux1 hn hp
  have hc1 : 1 ≤ c := by exact_mod_cast (show 1 ≤ (c:ℝ) by linarith only [hc])
  have ht := L23_aux3a hn hp hs j hj hj'
  have hp' : 0 < distSize c z j := div_pos (L21_aux2 hs.1 j) (L21_aux3 hs.1 hc1)
  have hx : 2 * (c:ℝ)^34 ≤ K := by
    refine le_trans ?_ hk
    have h6 : 2 ≤ (c:ℝ)^6 :=
      (show (2:ℝ) ≤ 100^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hc 6)
    linarith only [mul_le_mul_of_nonneg_right h6 (show 0 ≤ (c:ℝ)^34 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (c:ℝ)),mul_le_mul_of_nonneg_right hx hp'.le]
theorem L23_aux5 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    (hg : SubGaussian M K c) {i : ℕ} (hi : i ∈ Finset.Icc 1 c)
    (hs : Saddle M K c (zeta M K c))
    (h : 1 ≤ (K:ℝ) * distSize c (zeta M K c) i) :
    |(i:ℝ) - (M:ℝ)/K| ≤ 10 * Real.sqrt (L n) := by
  obtain ⟨hc,_,_,hkn,_,_⟩ := L23_aux1 hn hp
  obtain ⟨hn',hl,_,_⟩ := L21_aux1 hn
  have he : Real.log n ≤ L n := by
    have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    nlinarith only [hl,he,Real.log_two_lt_d9]
  let u := (i:ℝ) - (M:ℝ)/K
  let p := distSize c (zeta M K c)
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have h1 : p i * Real.exp (u * u) ≤ Real.exp (3*u^2/4) :=
    (Finset.single_le_sum (f := fun j => p j * Real.exp (u * ((j:ℝ) - M/(K:ℝ))))
      (fun j _ => (mul_pos (div_pos (L21_aux2 hs.1 j) (L21_aux3 hs.1 hc1)) (Real.exp_pos _)).le)
      hi).trans (hg u)
  have hk : (K:ℝ) ≤ n := by exact_mod_cast hkn
  have h2 : Real.exp (u*u) ≤ Real.exp (Real.log n + 3*u^2/4) := by
    rw [Real.exp_add,Real.exp_log hn']
    change 1 ≤ (K:ℝ) * p i at h
    linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (u*u)).le,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) K),
      mul_le_mul_of_nonneg_right hk (Real.exp_pos (3*u^2/4)).le]
  have h3 := Real.exp_le_exp.mp h2
  change |u| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [h3,he,hl,Real.sq_sqrt (show 0 ≤ L n by linarith only [hl]),
    Real.sqrt_nonneg (L n)]
theorem L23_aux6 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c) :
    1 ≤ M/K ∧ M/K + 1 ≤ c ∧ c ≤ M/K + 3 := by
  obtain ⟨hc,_,_,_,hr,hr'⟩ := L23_aux1 hn hp
  have hk := hp.2.2.1
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have ha : ((M/K:ℕ):ℝ) ≤ (M:ℝ)/K := Nat.cast_div_le
  have hb : (M:ℝ)/K < ((M/K:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ hk', mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ M hk
  have hlo : 1 ≤ ((M/K:ℕ):ℝ) := by linarith only [hc,hr',hb]
  have hhi : ((M/K:ℕ):ℝ) + 1 ≤ c := by linarith only [hr,ha]
  have hdiff : (c:ℝ) < ((M/K:ℕ):ℝ) + 4 := by linarith only [hr', hb]
  have hc' : c < M/K + 4 := by exact_mod_cast hdiff
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by omega⟩
set_option maxHeartbeats 1200000 in
theorem L23_aux7 {M K c a : ℕ} (q : ℕ → ℝ)
    (hc : 100 ≤ (c:ℝ)) (ha : 1 ≤ a) (hb : a+1 ≤ c)
    (hq : ∀ i, 0 < q i) (h1 : (∑ i ∈ Finset.Icc 1 c, q i) = K)
    (h2 : (∑ i ∈ Finset.Icc 1 c, (i:ℝ)*q i) = M)
    (h3 : 2 * (c:ℝ)^2 ≤ q a) (h4 : 2 * (c:ℝ)^2 ≤ q (a+1)) :
    ∃ r : Profile, (∑ i ∈ Finset.Icc 1 c, r i) = K ∧
      (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
      (∀ i, i ≠ a → i ≠ a+1 → r i = ⌊q i⌋₊) ∧
      (∀ i, |(r i:ℝ) - q i| ≤ (c:ℝ)^2 + 1) := by
  let s := Finset.Icc 1 c
  let f (i : ℕ) := ⌊q i⌋₊
  let D : ℤ := (K:ℤ) - ∑ i ∈ s, (f i:ℤ)
  let E : ℤ := (M:ℤ) - ∑ i ∈ s, (i:ℤ) * (f i:ℤ)
  have hf (i : ℕ) : (f i:ℝ) ≤ q i := Nat.floor_le (hq i).le
  have hf' (i : ℕ) : q i < (f i:ℝ)+1 := Nat.lt_floor_add_one (q i)
  have hD : (D:ℝ) = ∑ i ∈ s, (q i - (f i:ℝ)) := by
    unfold D s
    rw [Finset.sum_sub_distrib,h1]
    push_cast
    rfl
  have hE : (E:ℝ) = ∑ i ∈ s, ((i:ℝ)*q i - (i:ℝ)*f i) := by
    unfold E s
    rw [Finset.sum_sub_distrib,h2]
    push_cast
    rfl
  have hD' : 0 ≤ (D:ℝ) ∧ (D:ℝ) ≤ c := by
    rw [hD]
    refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hf i)), ?_⟩
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun i _ => by linarith only [hf' i])) ?_
    simp [s,Nat.card_Icc]
  have hE' : 0 ≤ (E:ℝ) ∧ (E:ℝ) ≤ (c:ℝ)^2 := by
    rw [hE]
    constructor
    · exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (hf i) (Nat.cast_nonneg i)))
    refine le_trans (Finset.sum_le_sum (g := fun _ => (c:ℝ)) ?_) ?_
    · intro i hi
      have hi' : (i:ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      linarith only [hi',mul_le_mul_of_nonneg_left (hf' i).le (Nat.cast_nonneg (α := ℝ) i)]
    simp [s,Nat.card_Icc,nsmul_eq_mul,sq]
  let X : ℤ := ((a:ℤ)+1)*D - E
  let Y : ℤ := E - (a:ℤ)*D
  have ha' : (a:ℝ)+1 ≤ c := by exact_mod_cast hb
  have hX : |(X:ℝ)| ≤ (c:ℝ)^2 ∧ |(Y:ℝ)| ≤ (c:ℝ)^2 := by
    have hd := mul_le_mul ha' hD'.2 hD'.1 (Nat.cast_nonneg c)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hD'.1
    unfold X Y
    push_cast
    simp only [abs_le]
    constructor <;> constructor <;> linarith only [hD',hE',hd,he]
  let u (i : ℕ) : ℤ := (f i:ℤ) + (if i = a then X else 0) + (if i = a+1 then Y else 0)
  have hu (i : ℕ) : 0 ≤ u i ∧ |(u i:ℝ) - q i| ≤ (c:ℝ)^2 + 1 := by
    have hx := abs_le.mp hX.1
    have hy := abs_le.mp hX.2
    have hh : 0 ≤ (u i:ℝ) ∧ |(u i:ℝ) - q i| ≤ (c:ℝ)^2 + 1 := by
      have hF := hf i
      have hF' := hf' i
      have hq' := Nat.cast_nonneg (α := ℝ) (f i)
      unfold u
      by_cases hi : i = a
      · subst i
        simp only [if_true, if_neg (by omega : a ≠ a+1), add_zero,Int.cast_add,
          Int.cast_natCast, abs_le]
        exact ⟨by nlinarith only [h3,hF',hx,hc],by constructor <;> linarith only [hF,hF',hx]⟩
      by_cases hi' : i = a+1
      · subst i
        simp only [if_true, if_neg hi, add_zero, Int.cast_add,Int.cast_natCast,abs_le]
        exact ⟨by nlinarith only [h4,hF',hy,hc],by constructor <;> linarith only [hF,hF',hy]⟩
      simp only [if_neg hi,if_neg hi',add_zero,Int.cast_natCast,abs_le]
      exact ⟨hq',by constructor <;> linarith only [hF,hF',sq_nonneg (c:ℝ)]⟩
    exact ⟨by exact_mod_cast hh.1,hh.2⟩
  let r : Profile := fun i => (u i).toNat
  have hr (i : ℕ) : (r i:ℤ) = u i := Int.toNat_of_nonneg (hu i).1
  have ham : a ∈ s := Finset.mem_Icc.mpr ⟨ha, by omega⟩
  have hbm : a+1 ∈ s := Finset.mem_Icc.mpr ⟨by omega, hb⟩
  refine ⟨r,?_,?_,?_,?_⟩
  · suffices (∑ i ∈ s, (r i:ℤ)) = K by exact_mod_cast this
    simp_rw [hr,u,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', ham,hbm,if_true]
    unfold X Y D
    ring
  · suffices (∑ i ∈ s, (i:ℤ)*(r i:ℤ)) = M by exact_mod_cast this
    simp_rw [hr,u,mul_add,Finset.sum_add_distrib]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq', ham,hbm,if_true]
    unfold X Y E
    push_cast
    ring
  · intro i hi hi'
    have he : (r i:ℤ) = f i := by rw [hr]; simp [u,hi,hi']
    exact_mod_cast he
  · intro i
    have he := (hu i).2
    rw [← hr i, Int.cast_natCast] at he
    exact he
theorem L23 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) (hg : SubGaussian M K c) :
    ∃ r, Rounded n M K c r := by
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  obtain ⟨hc,hc',_,_,_,_⟩ := L23_aux1 hn hp
  obtain ⟨ha,hb,hd⟩ := L23_aux6 hn hp
  have hk : 0 < (K:ℝ) := by exact_mod_cast hp.2.2.1
  have hc1 : 1 ≤ c := by omega
  let q (i : ℕ) := (K:ℝ)*distSize c (zeta M K c) i
  have hq (i : ℕ) : 0 < q i :=
    mul_pos hk (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1))
  have h1 : (∑ i ∈ Finset.Icc 1 c, q i) = K := by
    unfold q
    rw [← Finset.mul_sum,L22_aux7 hs.1 hc1,mul_one]
  have h2 : (∑ i ∈ Finset.Icc 1 c, (i:ℝ)*q i) = M := by
    unfold q
    simp_rw [mul_left_comm _ (K:ℝ), ← Finset.mul_sum,hs.2,mul_div_cancel₀ _ hk.ne']
  have h3 : 2 * (c:ℝ)^2 ≤ q (M/K) := L23_aux4 hn hp hs _ hd (by omega)
  have h4 : 2 * (c:ℝ)^2 ≤ q (M/K+1) := L23_aux4 hn hp hs _ (by omega) hb
  obtain ⟨r,hr,hr',hf,he⟩ := L23_aux7 q hc ha hb hq h1 h2 h3 h4
  refine ⟨r, hr, hr', ?_, fun i _ => hf i, ?_⟩
  · intro i hi hir
    apply L23_aux5 hn hp hg hi hs
    change 1 ≤ q i
    by_cases hai : i = M/K
    · rw [hai]; nlinarith only [hc,h3]
    by_cases hbi : i = M/K+1
    · rw [hbi]; nlinarith only [hc,h4]
    have hir' : 1 ≤ (r i:ℝ) := by exact_mod_cast hir
    rw [hf _ hai hbi] at hir'
    exact hir'.trans (Nat.floor_le (hq i).le)
  · refine le_trans (Finset.sum_le_sum (g := fun _ => (c:ℝ)^2 + 1) (fun i _ => he i)) ?_
    rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    have hl := (L21_aux1 hn).2.1
    calc
      _ ≤ 3 * L n * ((3 * L n)^2 + 1) := by gcongr
      _ ≤ (L n)^4 := by
        have hl' : 0 < L n := by linarith only [hl]
        nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (L n)^3 by positivity),
          mul_le_mul_of_nonneg_right (show 1 ≤ (L n)^2 by nlinarith only [hl]) hl'.le,hl']
theorem L24_aux1 (m : ℕ) :
    (m:ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos m).ne')]
    rcases eq_or_ne m 0 with hm|hm
    · subst m; norm_num
    have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hq : 0 < (m:ℝ)+1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hq.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h1
    rw [Real.log_div hp.ne' hq.ne', le_sub_iff_add_le, le_div_iff₀ hq] at h2
    constructor <;> linarith only [h1,h2,ih]
theorem L24_aux2 (m : ℕ) {q l : ℝ} (hq : 0 < q) (hl : 1 ≤ l) (hm : Real.log m ≤ l)
    (hg : q < (m:ℝ) → 1 ≤ q) :
    |Real.log m.factorial - ((m:ℝ) * Real.log q - m)| ≤
      (l+1) * (|(m:ℝ)-q| + 1) := by
  obtain ⟨h1,h2⟩ := L24_aux1 m
  have h3 := abs_nonneg ((m:ℝ)-q)
  have h4 := le_abs_self ((m:ℝ)-q)
  have h5 := neg_le_abs ((m:ℝ)-q)
  have he := mul_le_mul_of_nonneg_right hl h3
  rw [abs_le]
  rcases eq_or_ne m 0 with hm'|hm'
  · subst m
    simp only [Nat.cast_zero,zero_mul,sub_zero] at *
    constructor <;> nlinarith only [h1,h2,he,h3,hl,hm]
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm'
  constructor
  · have hb := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at hb
    linarith only [hb,h1,h3,h5,he,hl]
  rcases le_or_gt (m:ℝ) q with h|h
  · linarith only [h2, hm,he,h3, mul_le_mul_of_nonneg_left (Real.log_le_log hp h) hp.le]
  have hb := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', le_sub_iff_add_le, le_div_iff₀ hq] at hb
  have hl' : Real.log m - Real.log q ≤ l := by linarith only [hm,Real.log_nonneg (hg h)]
  linarith only [hb,h2,hm,h4,mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h.le)]
set_option maxHeartbeats 800000 in
theorem L24_aux3 {M K c : ℕ} {r : Profile} (hs : Saddle M K c (zeta M K c))
    (hk : 0 < K) (hc : 1 ≤ c) (hr : Rounded n M K c r) :
    let q (i : ℕ) := (K:ℝ) * distSize c (zeta M K c) i
    Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c =
      Real.log M.factorial - ((M:ℝ) * Real.log M - M) -
        ∑ i ∈ Finset.Icc 1 c, (Real.log (r i).factorial - ((r i:ℝ) * Real.log (q i) - r i)) := by
  intro q
  let z := zeta M K c
  let s := Finset.Icc 1 c
  have hz : 0 < z := hs.1
  have hH := L21_aux3 hz hc
  have hf (i : ℕ) : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have h1 : ∑ i ∈ s, (r i:ℝ) = K := by exact_mod_cast hr.1
  have h2 : ∑ i ∈ s, (i:ℝ) * r i = M := by exact_mod_cast hr.2.1
  have hq (i : ℕ) : Real.log (q i) = Real.log K + (i:ℝ) * Real.log z -
      d i * Real.log 2 - Real.log i.factorial - Real.log (Hpoly c z) := by
    change Real.log ((K:ℝ) * (wt z i / Hpoly c z)) = _
    rw [Real.log_mul (by positivity) (div_pos (L21_aux2 hz i) hH).ne',
      Real.log_div (L21_aux2 hz i).ne' hH.ne']
    unfold wt
    rw [Real.log_div (by positivity) (hf i).ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    ring
  have he (i : ℕ) :
      Real.log (r i).factorial - ((r i:ℝ)*Real.log (q i) - r i) =
      Real.log ((i.factorial:ℝ)^(r i)*(r i).factorial) +
        ((r i:ℝ)*d i)*Real.log 2 - (r i:ℝ)*Real.log K -
        ((i:ℝ)*r i)*Real.log z + (r i:ℝ)*Real.log (Hpoly c z) + r i := by
    rw [hq,Real.log_mul (pow_pos (hf i) _).ne' (hf _).ne',Real.log_pow]
    ring
  have hprod (i : ℕ) (_ : i ∈ s) :
      (i.factorial:ℝ)^(r i)*(r i).factorial ≠ 0 :=
    (mul_pos (pow_pos (hf _) _) (hf _)).ne'
  have e : Real.log (multiplicity M c r) = Real.log M.factorial -
      ∑ i ∈ s, Real.log ((i.factorial:ℝ)^(r i)*(r i).factorial) := by
    unfold multiplicity
    rw [Real.log_div (hf M).ne' (Finset.prod_ne_zero_iff.mpr hprod),Real.log_prod hprod]
  rw [e]
  unfold edgesIn S
  change _ - (∑ i ∈ s, (r i:ℝ) * d i) * Real.log 2 -
    ((M:ℝ) * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z) =
      _ - ∑ i ∈ s, _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h1,h2]
  ring
theorem L24 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) {r : Profile} (hr : Rounded n M K c r) :
    ProfileOK n M K c r := by
  refine ⟨hr,?_⟩
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  obtain ⟨hc,hc',_,hkn,_,_⟩ := L23_aux1 hn hp
  obtain ⟨ha,hb,hd⟩ := L23_aux6 hn hp
  have hk := hp.2.2.1
  have hc1 : 1 ≤ c := by omega
  have hl := (L21_aux1 hn).2.1
  have hl' : 1 ≤ L n := by linarith only [hl]
  have hnlog : Real.log n ≤ L n := by
    have he : L n * Real.log 2 = Real.log n :=
      div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    nlinarith only [hl,he,Real.log_two_lt_d9]
  let q (i : ℕ) := (K:ℝ)*distSize c (zeta M K c) i
  let E (i : ℕ) := Real.log (r i).factorial - ((r i:ℝ)*Real.log (q i) - r i)
  let s := Finset.Icc 1 c
  have hlog (m : ℕ) (hm : m ≤ n) : Real.log m ≤ L n := by
    by_cases h : m = 0
    · rw [h,Nat.cast_zero,Real.log_zero]; linarith only [hl]
    have hp' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (Real.log_le_log hp' (by exact_mod_cast hm : (m:ℝ) ≤ n)).trans hnlog
  have he (i : ℕ) (hi : i ∈ s) :
      |E i| ≤ (L n + 1) * (|(r i:ℝ) - q i| + 1) := by
    have hq : 0 < q i :=
      mul_pos (by positivity) (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1))
    have hrK : r i ≤ K :=
      (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hi).trans_eq hr.1
    apply L24_aux2 _ hq hl' (hlog _ (hrK.trans hkn))
    intro h
    by_cases hia : i = M/K
    · exact (show (1:ℝ) ≤ 2 * (c:ℝ)^2 by nlinarith only [hc]).trans
        (L23_aux4 hn hp hs i (by omega) (by omega))
    by_cases hib : i = M/K+1
    · exact (show (1:ℝ) ≤ 2 * (c:ℝ)^2 by nlinarith only [hc]).trans
        (L23_aux4 hn hp hs i (by omega) (by omega))
    rw [hr.2.2.2.1 i hi hia hib] at h
    exact False.elim ((not_lt.mpr (Nat.floor_le hq.le)) h)
  have hEs : |∑ i ∈ s, E i| ≤ (L n + 1) * ((L n)^4 + 3 * L n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum he).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add hr.2.2.2.2 (by simpa [s,Nat.card_Icc] using hc'))
      (by linarith only [hl])
  have hM : |Real.log M.factorial - ((M:ℝ)*Real.log M - M)| ≤ L n + 1 := by
    obtain ⟨h1,h2⟩ := L24_aux1 M
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith only [h2,hlog M hp.2.1]
  rw [L24_aux3 hs hk hc1 hr]
  have hbnd : L n + 1 + (L n + 1) * ((L n)^4 + 3 * L n) ≤ (L n)^8 := by
    have hpow (i : ℕ) (hi : i ≤ 5) := pow_le_pow_right₀ hl' hi
    have h6 : 10 * (L n)^5 ≤ (L n)^6 := by
      linarith only [mul_le_mul_of_nonneg_right (show 10 ≤ L n by linarith only [hl])
        (pow_nonneg (zero_le_one.trans hl') 5)]
    have h8 := pow_le_pow_right₀ hl' (show 6 ≤ 8 by decide)
    linarith only [hpow 0 (by decide), hpow 1 (by decide), hpow 2 (by decide),
      hpow 4 (by decide),h6,h8]
  rw [abs_le] at hM hEs ⊢
  change _ ≤ _ - (∑ i ∈ s, E i) ∧ _ - (∑ i ∈ s, E i) ≤ _
  constructor <;> linarith only [hM,hEs,hbnd]
theorem L25 (hn : cutoff ≤ n) : Catalog n := by
  intro M K c hp
  have hz := L21 hn M K c hp
  have hg := L22 hn M K c hp hz
  obtain ⟨r, hr⟩ := L23 hn M K c hp hz hg
  exact ⟨hz, hg, r, L24 hn M K c hp hz hr⟩
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def Trial.Z (T : Trial n) (G : Graph n) := ∑ i ∈ T.C, T.term i G
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def matchings (H : Fam n) (j : ℕ) := H.powerset.filter fun P => P.card = j ∧ disj P
variable {A b k : ℕ} {x y : ℝ}
variable {H : Fam n} {j : ℕ} {r : Profile}
theorem L47a_aux1 (hn : cutoff ≤ n) :
    1 ≤ (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  have inc (i : ℕ) : 10000 ≤ (fun m : ℕ => 2^m)^[i] 10000 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  have aux (m : ℕ) (hm : 2 ^ 100 ≤ m) (t : 2 ^ m ≤ n) :
      1 ≤ (n:ℝ) ∧ 10^25 ≤ Real.log n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.two_pow_pos m).trans_le t
    have he : (2:ℝ)^m ≤ n := by exact_mod_cast t
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hl
    have hm' : (2:ℝ)^100 ≤ m := by exact_mod_cast hm
    exact ⟨h1, by nlinarith only [hl, hm',Real.log_two_gt_d9]⟩
  have gen (i : ℕ) (hi : 2 ≤ i) (hg : (fun m : ℕ => 2^m)^[i] 10000 ≤ n) :
      1 ≤ (n:ℝ) ∧ 10^25 ≤ Real.log n := by
    cases i with
    | zero => contradiction
    | succ i =>
      rw [Function.iterate_succ_apply'] at hg
      apply aux _ _ hg
      cases i with
      | zero => contradiction
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact Nat.pow_le_pow_right (by decide) ((by decide : 100 ≤ 10000).trans (inc i))
  exact gen 5 (by decide) hn
theorem L47a_aux2 (hn : cutoff ≤ n) :
    Real.log n ≤ L n ∧ L n ≤ 2 * Real.log n ∧
    2 ≤ Real.log (L n) ∧ Real.log (L n) ≤ Real.log n / 1000000 ∧
    err n = 1 / Real.log n := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  clear hn
  have hl' : 100 ≤ Real.log n := by linarith
  have ha : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have h0 : 0 ≤ L n := div_nonneg (by linarith) ha.le
  have h2 : Real.log n ≤ L n := by nlinarith [Real.log_two_lt_d9]
  have h3 : L n ≤ 2 * Real.log n := by nlinarith [Real.log_two_gt_d9]
  refine ⟨h2,h3,?_,?_,min_eq_right (one_div_le_one_div_of_le (by norm_num) hl')⟩
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by linarith : (2:ℝ)^4 ≤ L n)
    rw [Real.log_pow] at hm
    norm_num at hm
    linarith [Real.log_two_gt_d9]
  · have hm := Real.log_le_sub_one_of_pos (by linarith : 0 < L n / 10000000)
    rw [Real.log_div (by linarith : L n ≠ 0) (by norm_num)] at hm
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 10000000)]
theorem L47a_aux3 (hn : cutoff ≤ n) :
    100000000 * Real.log n ^ 6 ≤ powN n (1/10000) := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  have hu := (L47a_aux2 hn).2.2.2.1
  have hm := Real.log_le_log (by linarith only [hl] : 0 < Real.log n) (L47a_aux2 hn).1
  clear hn
  have ht : 0 < Real.log n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  unfold powN
  rw [Real.rpow_def_of_pos hp, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 100000000)]
theorem L47a_aux4 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ) - g n| ≤ 5) :
    3 ≤ a ∧ (a:ℝ) ≤ 4 * Real.log n ∧
    2 * (a:ℝ) ≤ n ∧ powN n (19999/10000) ≤ (2:ℝ)^a ∧ (2:ℝ)^a ≤ (n:ℝ)^2 ∧
    2884/1000 * Real.log n ≤ a := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  obtain ⟨_,_,hd,hu,_⟩ := L47a_aux2 hn
  have hb := L47a_aux3 hn
  clear hn
  have ht : 1 ≤ Real.log n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
    unfold g L
    field_simp
  obtain ⟨hx,hy⟩ := abs_le.mp ha
  have hlow : 19999/10000 * Real.log n ≤ a * Real.log 2 := by
    linarith [mul_le_mul_of_nonneg_right hx h2.le, Real.log_two_lt_d9]
  have hhi : (a:ℝ) * Real.log 2 ≤ 2 * Real.log n := by
    linarith [mul_le_mul_of_nonneg_right hy h2.le, Real.log_two_lt_d9]
  have hhi' : (a:ℝ) ≤ 4 * Real.log n := by
    nlinarith [Real.log_two_gt_d9]
  have hlow' : 2884/1000 * Real.log n ≤ a := by
    nlinarith [Real.log_two_lt_d9]
  refine ⟨?_,hhi',?_,?_,?_,hlow'⟩
  · exact_mod_cast (show (3:ℝ) ≤ a by linarith)
  · have hn' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/10000 ≤ 1)
    rw [Real.rpow_one] at hn'
    unfold powN at hb
    have hm := pow_le_pow_right₀ ht (by decide : 1 ≤ 6)
    linarith
  · unfold powN
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hp, Real.log_pow]
    exact hlow
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact hhi
theorem L47a_aux5 (n a : ℕ) :
    nu n (a+1) * (a+1 : ℝ) * (2:ℝ)^a = nu n a * ((n-a : ℕ):ℝ) := by
  have hd : d (a+1) = d a + a := by
    unfold d
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
  have hc : (n.choose (a+1):ℝ) * (a+1 : ℝ) = (n.choose a : ℝ) * ((n-a:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n a
  unfold nu
  rw [hd, neg_add_rev, Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (a:ℝ), Real.rpow_natCast]
  field_simp
  linarith only [hc]
theorem L49_aux1 (P : Fam n) :
    pr n (fun G => proper G P) ≤ (2:ℝ)^(-((inside P).card:ℝ)) := by
  let C := (allG n).filter (fun G => proper G P)
  let D := (inside P).powerset
  let put (z : Graph n × Fam n) : Graph n :=
    { Adj := fun u v => z.1.Adj u v ∨ (u ≠ v ∧ {u,v} ∈ z.2)
      symm := ⟨by
        intro u v h
        rw [Finset.pair_comm]
        exact h.imp SimpleGraph.Adj.symm (fun a => ⟨a.1.symm,a.2⟩)⟩
      loopless := ⟨fun _ h => h.elim z.1.irrefl (fun a => a.1 rfl)⟩ }
  have miss {z : Graph n × Fam n} (hz : z ∈ C ×ˢ D) {u v : Fin n}
      (hp : ({u,v} : Block n) ∈ inside P) : ¬ z.1.Adj u v := by
    obtain ⟨U,hU,he⟩ := Finset.mem_biUnion.mp hp
    have sub := (Finset.mem_powersetCard.mp he).1
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2 U hU
      u (sub (by simp)) v (sub (by simp))
  have sub {z : Graph n × Fam n} (hz : z ∈ C ×ˢ D) : z.2 ⊆ inside P :=
    Finset.mem_powerset.mp (Finset.mem_product.mp hz).2
  have recover {z w : Graph n × Fam n} (hz : z ∈ C ×ˢ D) (hw : w ∈ C ×ˢ D)
      (he : put z = put w) : z.2 ⊆ w.2 := by
    intro e h
    have hh := sub hz h
    obtain ⟨U,hU,hs⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨u,v,hne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have ha : (put z).Adj u v := Or.inr ⟨hne,h⟩
    rw [he] at ha
    exact (ha.resolve_left (miss hw hh)).2
  have incl {z w : Graph n × Fam n} (hz : z ∈ C ×ˢ D) (hw : w ∈ C ×ˢ D)
      (he : put z = put w) {u v : Fin n} (ha : z.1.Adj u v) : w.1.Adj u v := by
    have hh : (put z).Adj u v := Or.inl ha
    rw [he] at hh
    exact hh.resolve_right (fun h => miss hz (sub hw h.2) ha)
  have hc : (C ×ˢ D).card ≤ (allG n).card := by
    apply Finset.card_le_card_of_injOn put (fun _ _ => Finset.mem_univ _)
    intro z hz w hw he
    refine Prod.ext (SimpleGraph.ext ?_) (Finset.ext fun e =>
      ⟨fun h => recover hz hw he h, fun h => recover hw hz he.symm h⟩)
    funext u v
    exact propext ⟨incl hz hw he, incl hw hz he.symm⟩
  unfold D allG at hc
  rw [Finset.card_product, Finset.card_powerset, Finset.card_univ] at hc
  change (C.card:ℝ) / (Fintype.card (Graph n):ℝ) ≤ _
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hc
theorem L49_aux2 (P : Fam n) (h : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → (U ∩ V).card ≤ 1) :
    ((inside P).card : ℝ) = ∑ U ∈ P, d U.card := by
  have hd : (P : Set (Block n)).PairwiseDisjoint pairs := by
    intro U hU V hV hne
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    have hs : e ⊆ U ∩ V := fun u hu => Finset.mem_inter.mpr
      ⟨(Finset.mem_powersetCard.mp he).1 hu, (Finset.mem_powersetCard.mp hf).1 hu⟩
    have he' := (Finset.card_le_card hs).trans (h U hU V hV hne)
    rw [(Finset.mem_powersetCard.mp he).2] at he'
    contradiction
  unfold inside
  rw [Finset.card_biUnion hd, Nat.cast_sum]
  simp only [d,pairs,Finset.card_powersetCard]
theorem L49_aux3 {P : Fam n} (hd : disj P) :
    ((inside P).card : ℝ) = ∑ U ∈ P, d U.card := by
  refine L49_aux2 P fun U hU V hV hne => ?_
  rw [Finset.disjoint_iff_inter_eq_empty.mp (hd hU hV hne)]
  simp
theorem L49_aux27 {P : Fam n} {b : ℕ} (hd : disj P) (hs : ∀ U ∈ P, U.card = b) :
    (unionV P).card = b * P.card := by
  have hh : (P : Set (Block n)).PairwiseDisjoint id := hd
  unfold unionV
  rw [Finset.card_biUnion hh]
  calc
    _ = ∑ _U ∈ P, b := Finset.sum_congr rfl hs
    _ = b * P.card := by rw [Finset.sum_const]; simp [mul_comm]
structure Row where
  rho : ℕ
  lam : ℕ
  u : ℕ
  off : ℕ
def row (y : ℝ) : Row :=
  if y ≤ 75/1000 then ⟨54,167,0,0⟩ else
  if y ≤ 16/100 then ⟨77,238,4300,2724⟩ else
  if y ≤ 25/100 then ⟨89,276,4000,2634⟩ else
  if y ≤ 33/100 then ⟨102,317,3730,2554⟩ else
  if y ≤ 40/100 then ⟨118,369,3540,2484⟩ else
  if y ≤ 46/100 then ⟨128,402,3350,2424⟩ else ⟨140,442,3200,2374⟩
def rho (y : ℝ) := ((row y).rho : ℝ)/1000
def lam (y : ℝ) := ((row y).lam : ℝ)/1000
def pad (y : ℝ) := rho y + 2/1000
def margin (y : ℝ) : Prop :=
  0 < rho y ∧ pad y ≤ 142/1000 ∧
  -2*Real.log (1-pad y)/Real.log 2 < lam y ∧ lam y - y ≤ 177/1000 ∧
  235/1000 ≤ (1+y)/2-1/100-max y (lam y)
def entropyRow (y : ℝ) : Prop :=
  let p := rho y - 1/1000
  let u := ((row y).u : ℝ)/1000
  let off := ((row y).off : ℝ)/1000
  let w := fun i : ℕ => u^i * (2 : ℝ)^(-d i)
  let R := ∑ i ∈ Finset.Icc (1 : ℕ) 10, w i
  let h := p*off / (3/2*(1-p))
  off < 2/Real.log 2 - y ∧
  (∑ i ∈ Finset.Icc (1 : ℕ) 10, ((i : ℝ)-off)*w i) + 2*(11-off)*w 11 < 0 ∧
  1 < p*R ∧
  p*Real.log (1/(p*R)) - (1-p)*Real.log (1-p) - p*h*off + (1-p)*3/4*h^2 < -3/1000
theorem L52_aux1 (t : ℝ) (ht : 0 ≤ t) :
    1 + t + t^2/2 + t^3/6 + t^4/24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]
theorem L52_aux2 (r l : ℝ) (hl : 0 < l) (hr : 0 < 1-r)
    (h : let t := l * (693147/1000000) / 2
         (1-r)⁻¹ ≤ 1 + t + t^2/2 + t^3/6 + t^4/24) :
    -2 * Real.log (1-r) / Real.log 2 < l := by
  have ht := h.trans (L52_aux1 _ (by positivity))
  have hm := (Real.log_le_iff_le_exp (by positivity : 0 < (1-r)⁻¹)).mpr ht
  rw [Real.log_inv] at hm
  apply (div_lt_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
  nlinarith only [hm,hl,Real.log_two_gt_d9]
set_option maxHeartbeats 6000000 in
theorem L52_aux3 (lo : -1/100 ≤ y) (hi : y ≤ 51/100) : margin y := by
  unfold margin pad rho lam row
  split_ifs <;> refine ⟨by norm_num,by norm_num,L52_aux2 _ _ (by norm_num) (by norm_num)
    (by norm_num),?_,?_⟩
  all_goals
    first
    | rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
      constructor <;> norm_num <;> linarith
    | norm_num; linarith
theorem L52 (h : Dense n b y) : margin y := by
  exact L52_aux3 h.2.2.1 h.2.2.2
theorem L53_aux1 (p R off : ℝ) (hp : 0 < p) (hp' : p < 1) (hr : 1 < p * R)
    (h : let t := p / (1-p/2) + 1/2000
         (1-p)⁻¹ ≤ 1 + t + t^2/2 + t^3/6 + t^4/24)
    (e : let t := p / (1-p/2) + 1/2000
         let w := p*off / (3/2*(1-p))
         p * (2/(p*R)-1-693147/1000000) + (1-p)*t - p*w*off +
           (1-p)*3/4*w^2 < -3/1000) :
    let w := p*off / (3/2*(1-p))
    p*Real.log (1/(p*R)) - (1-p)*Real.log (1-p) - p*w*off + (1-p)*3/4*w^2 < -3/1000 := by
  have hp0 : 0 < 1-p := by linarith
  have ht : 0 < 1-p/2 := by linarith
  have hm := (Real.log_le_iff_le_exp (by positivity : 0 < (1-p)⁻¹)).mpr
    (h.trans (L52_aux1 _ (by positivity)))
  rw [Real.log_inv] at hm
  have hr0 : 0 < p*R := by linarith
  have hl : Real.log (1/(p*R)) ≤ 2/(p*R)-1-693147/1000000 := by
    have hb := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<2) hr0)
    rw [Real.log_div (by norm_num) hr0.ne'] at hb
    rw [Real.log_div one_pos.ne' hr0.ne',Real.log_one]
    linarith only [hb, Real.log_two_gt_d9]
  dsimp only at e ⊢
  linarith only [mul_le_mul_of_nonneg_left hm hp0.le,mul_le_mul_of_nonneg_left hl hp.le,e]
theorem L53_aux2 (u : ℝ) (i : ℕ) :
    u^i * (2:ℝ)^(-d i) = u^i / (2:ℝ)^(i*(i-1)/2) := by
  rw [d, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
    Nat.choose_two_right, div_eq_mul_inv]
set_option maxHeartbeats 6000000 in
theorem L53_aux3 (hi : y ≤ 51/100) (hy : 75/1000 < y) : entropyRow y := by
  have h2 : 2885/1000 < 2 / Real.log 2 :=
    (lt_div_iff₀ (by linarith [Real.log_two_gt_d9])).mpr (by linarith [Real.log_two_lt_d9])
  have hc : Finset.Icc (1:ℕ) 10 = {1,2,3,4,5,6,7,8,9,10} := by decide
  unfold entropyRow rho row
  simp only [if_neg (not_le.mpr hy)]
  split_ifs
  all_goals
    dsimp only
    refine ⟨by norm_num; linarith, ?_, ?_, ?_⟩
    · simp only [L53_aux2]
      norm_num [hc, Finset.sum_insert]
    · simp only [L53_aux2]
      norm_num [hc, Finset.sum_insert]
    · apply L53_aux1
      all_goals try simp only [L53_aux2]
      all_goals norm_num [hc, Finset.sum_insert]
theorem L53 (h : Dense n b y) (hy : 75/1000 < y) : entropyRow y := by
  exact L53_aux3 h.2.2.2 hy
def available (b : ℕ) (H : Fam n) := H ∪
  (Finset.univ.filter fun U : Block n => U.card = b+1 ∧ U.powersetCard b ⊆ H)
def packs (b : ℕ) (H : Fam n) (p : ℝ) :=
  (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
def logWt (b k : ℕ) (P : Fam n) := S (leftV P).card (k-P.card) (b-1)
def ZZ (b k : ℕ) (H : Fam n) (p : ℝ) :=
  ∑ P ∈ packs b H p, Real.exp (logWt b k P)
def Zscore (n b : ℕ) (p : ℝ) : Score n := fun G k => Real.log (ZZ b k (family b G) p)
def bigT (n : ℕ) := powN n (21/100)
def scarce (b : ℕ) (G : Graph n) : Prop :=
  family (b+2) G = ∅ ∧ Y (b+1) G ≤ powN n (53/100) ∧
  ((available b (family b G) \ family b G).card : ℝ) ≤ powN n (53/100)
def Can (b k : ℕ) (p : ℝ) (G : Graph n) := ∃ P ∈ packs b (family b G) p,
  ∃ Q ∈ bins (leftV P) (k-P.card) (b-1), proper G Q
def FitOpt (n b : ℕ) (y : ℝ) : Prop :=
  pr n (fun G => Win n (chi G) ∧ ¬ Can b (chi G) (rho y) G) ≤ err n/2
def kCross (n b : ℕ) (k : ℕ) : Prop :=
  Win n k ∧ powN n (4/5) ≤ S n k (b-1) ∧ S n k (b-1) ≤ powN n (4/5) + (L n)^3
def ManyBig (b k : ℕ) (y : ℝ) (G : Graph n) : Prop :=
  ∃ P ∈ bins (Finset.univ : Block n) k (b+1), proper G P ∧
    num P (fun U => U.card = b+1) ≤ powN n (53/100) ∧
    (rho y - 1/1000)*k ≤ num P (fun U => U.card = b)
theorem L54_aux1 (a : ℕ) {t : ℝ} (ht : 0 < t) :
    pr n (fun G => t ≤ Y a G) ≤ nu n a / t := by
  let T := (Finset.univ : Block n).powersetCard a
  let F := fun (G : Graph n) (U : Block n) => if indep G U then (1:ℝ) else 0
  have hsum (G : Graph n) : Y a G = ∑ U ∈ T, F G U := by
    have hh : family a G = T.filter (indep G) := by
      ext U
      simp [family,T,Finset.mem_powersetCard]
    rw [Y,hh]
    exact L7 T (indep G)
  have hu (U : Block n) (h : U ∈ T) :
      (∑ G : Graph n, F G U) / Fintype.card (Graph n) ≤ (2:ℝ)^(-d a) := by
    have hc := (Finset.mem_powersetCard.mp h).2
    have hb := L49_aux1 ({U} : Fam n)
    have he : inside ({U} : Fam n) = pairs U := by simp [inside]
    rw [he,pairs,Finset.card_powersetCard,hc] at hb
    have heq : pr n (fun G => indep G U) ≤ (2:ℝ)^(-d a) := by
      refine (L1 ?_).trans hb
      intro G hG V hV
      rwa [Finset.mem_singleton.mp hV]
    change num Finset.univ (fun G : Graph n => indep G U) / Fintype.card (Graph n) ≤ _ at heq
    rw [L7] at heq
    exact heq
  apply (le_div_iff₀ ht).mpr
  change num (allG n) (fun G => t ≤ Y a G) / Fintype.card (Graph n) * t ≤ _
  rw [L7,div_mul_eq_mul_div,Finset.sum_mul]
  have hsum' : ∀ G ∈ allG n, (if t ≤ Y a G then (1:ℝ) else 0) * t ≤ ∑ U ∈ T, F G U := by
    intro G _
    rw [← hsum]
    split
    · rwa [one_mul]
    rw [zero_mul]
    unfold Y
    positivity
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hsum') (by positivity)).trans ?_
  rw [Finset.sum_comm,Finset.sum_div]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  simp [T,Finset.card_powersetCard,nu]
theorem L54_aux2 (hb : 2 ≤ b) (G : Graph n) :
    available b (family b G) \ family b G ⊆ family (b+1) G := by
  intro U hU
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hU
  have hs := (Finset.mem_union.mp hh).resolve_left hn
  obtain ⟨hc,hs⟩ := (Finset.mem_filter.mp hs).2
  unfold family
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hc, ?_⟩
  intro u hu v hv
  have hw : 0 < ((U.erase u).erase v).card := by
    by_cases he : u = v
    · subst v
      simp [Finset.card_erase_of_mem hu,hc]
      omega
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm he,hv⟩),
      Finset.card_erase_of_mem hu,hc]
    omega
  obtain ⟨w,hw'⟩ := Finset.card_pos.mp hw
  obtain ⟨hv',hw'⟩ := Finset.mem_erase.mp hw'
  obtain ⟨hu',hw'⟩ := Finset.mem_erase.mp hw'
  have hm : U.erase w ∈ family b G := hs (Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hw',hc,Nat.add_sub_cancel]⟩)
  unfold family at hm
  simp only [Finset.mem_filter] at hm
  exact hm.2.2 u (Finset.mem_erase.mpr ⟨Ne.symm hu',hu⟩)
    v (Finset.mem_erase.mpr ⟨Ne.symm hv',hv⟩)
theorem L54_aux3 {a : ℕ} (h1 : 1 ≤ (n:ℝ)) (he : powN n (19999/10000) ≤ (2:ℝ)^a)
    {z : ℝ} (h : nu n a ≤ powN n z) :
    nu n (a+1) ≤ powN n (z-9999/10000) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 ≤ nu n (a+1) := by unfold nu; positivity
  apply le_of_mul_le_mul_right _ (by unfold powN; positivity : 0 < powN n (19999/10000))
  calc
    _ ≤ nu n (a+1) * (a+1:ℝ) * (2:ℝ)^a :=
      mul_le_mul (by nlinarith) he (by unfold powN; positivity) (by positivity)
    _ = _ := L47a_aux5 n a
    _ ≤ powN n z * n := mul_le_mul h (by exact_mod_cast Nat.sub_le n a)
      (by positivity) (by unfold powN; positivity)
    _ = _ := by
      unfold powN
      rw [← Real.rpow_add hp,show z-9999/10000 + 19999/10000 = z + 1 by ring,
        Real.rpow_add hp,Real.rpow_one]
theorem L54_aux4 (hn : cutoff ≤ n) (a : ℕ) {u v : ℝ}
    (h : nu n a ≤ powN n u) (hu : u+1/10000 ≤ v) :
    pr n (fun G => powN n v ≤ Y a G) ≤ err n/32 := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  have he := (L47a_aux2 hn).2.2.2.2
  have hm := L47a_aux3 hn
  clear hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 1 ≤ Real.log n := by linarith
  have hc : 32*Real.log n ≤ powN n (1/10000) := by
    linarith [pow_le_pow_right₀ ht (by decide : 1 ≤ 6)]
  have hv : 0 < powN n v := by unfold powN; positivity
  refine (L54_aux1 _ hv).trans ?_
  rw [he,div_le_iff₀ hv]
  have hh : nu n a * (32*Real.log n) ≤ powN n v := by
    refine (mul_le_mul h hc (by linarith) (by unfold powN; positivity)).trans ?_
    unfold powN
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le h1 hu
  have hz : 0 < Real.log n := by linarith
  field_simp
  linarith only [hh]
theorem L54 (hn : cutoff ≤ n) (h : Dense n b y) :
    pr n (fun G => ¬ scarce b G) ≤ err n/16 := by
  have h1 := (L47a_aux1 hn).1
  obtain ⟨hb,_,_,he,_⟩ := L47a_aux4 hn h.1
  have h' := L54_aux3 h1 he h.2.1.le
  have he' := he.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ b))
  have h'' := L54_aux3 h1 he' h'
  have htop := L54_aux4 hn _ (v := 0) h'' (by linarith only [h.2.2.2])
  have hmid := L54_aux4 hn _ (v := 53/100) h' (by linarith only [h.2.2.2])
  have hm := (L2 _ _).trans (add_le_add htop hmid)
  refine (L1 ?_).trans (hm.trans (by linarith))
  intro G hG
  by_cases hz : family (b+2) G = ∅
  · right
    by_contra! hh
    have hc : ((available b (family b G) \ family b G).card:ℝ) ≤ Y (b+1) G :=
      Nat.cast_le.mpr (Finset.card_le_card (L54_aux2 (by omega : 2 ≤ b) G))
    exact hG ⟨hz,hh.le,hc.trans hh.le⟩
  left
  rw [powN,Real.rpow_zero,Y]
  exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
theorem L55_aux1 (n b j : ℕ) :
    let T := (Finset.univ : Block n).powersetCard b
    (matchings T (j+1)).card * (j+1) ≤
      (matchings T j).card * (n-b*j).choose b := by
  intro T
  let S := matchings T (j+1)
  let R := matchings T j
  let E := fun P : Fam n => (leftV P).powersetCard b
  have he (P : Fam n) (hp : P ∈ R) : (E P).card = (n-b*j).choose b := by
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hp
    have hs := Finset.mem_powerset.mp h1
    have hc := L49_aux27 (b := b) h3 (fun U hu => (Finset.mem_powersetCard.mp (hs hu)).2)
    unfold E leftV
    rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      hc,h2,Finset.card_univ,Fintype.card_fin]
  let erase : (Σ _ : Fam n, Block n) → (Σ _ : Fam n, Block n) :=
    fun z => ⟨z.1.erase z.2,z.2⟩
  have into : Set.MapsTo erase (S.sigma (fun P => P)) (R.sigma E) := by
    rintro ⟨P,U⟩ hp
    obtain ⟨hP,hU⟩ := Finset.mem_sigma.mp hp
    change P ∈ S at hP
    change U ∈ P at hU
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hP
    have hs := Finset.mem_powerset.mp h1
    refine Finset.mem_sigma.mpr ⟨?_,?_⟩
    · change P.erase U ∈ R
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (fun _ h => hs (Finset.mem_of_mem_erase h)),?_,?_⟩
      · rw [Finset.card_erase_of_mem hU,h2,Nat.add_sub_cancel]
      · exact fun _ hv _ hw => h3 (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw)
    · change U ∈ E (P.erase U)
      refine Finset.mem_powersetCard.mpr ⟨?_,(Finset.mem_powersetCard.mp (hs hU)).2⟩
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he => ?_⟩
      obtain ⟨V,hV,hv'⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hne,hV⟩ := Finset.mem_erase.mp hV
      exact Finset.disjoint_left.mp (h3 hV hU hne) hv' hv
  have inj : Set.InjOn erase (S.sigma (fun P => P)) := by
    let back : (Σ _ : Fam n, Block n) → (Σ _ : Fam n, Block n) :=
      fun z => ⟨insert z.2 z.1,z.2⟩
    have key : ∀ z ∈ S.sigma (fun P => P), back (erase z) = z := by
      rintro ⟨P,U⟩ h
      have hu : U ∈ P := (Finset.mem_sigma.mp h).2
      simp [back,erase,Finset.insert_erase hu]
    intro z hz w hw heq
    exact (key _ hz).symm.trans ((congrArg back heq).trans (key _ hw))
  have hc := Finset.card_le_card_of_injOn erase into inj
  rw [Finset.card_sigma, Finset.card_sigma] at hc
  have ht : (∑ P ∈ S, P.card) = S.card * (j+1) := by
    calc
      _ = ∑ _P ∈ S, (j+1) := Finset.sum_congr rfl fun P hP => (Finset.mem_filter.mp hP).2.1
      _ = S.card * (j+1) := by simp
  rw [ht, Finset.sum_congr rfl he, Finset.sum_const] at hc
  simpa using hc
theorem L55_aux2 (m a : ℕ) (hn : 0 < (n:ℝ)) (hle : m+a ≤ n) :
    ((n-m).choose a : ℝ) ≤ n.choose a * Real.exp (-((m:ℝ)/n)*a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hlo : a ≤ n-m := by omega
    have hr : a ≤ n := by omega
    have hm : m ≤ n := by omega
    have hlin : ((n-m-a : ℕ):ℝ) ≤ ((n-a : ℕ):ℝ) * Real.exp (-((m:ℝ)/n)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
      rw [Nat.cast_sub hlo,Nat.cast_sub hr,Nat.cast_sub hm]
      have hpos : 0 ≤ (m:ℝ)*a := by positivity
      field_simp
      linarith only [hpos]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((a+1:ℕ):ℝ))
    rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
    refine (mul_le_mul (ih (by omega)) hlin (by positivity) (by positivity)).trans ?_
    have he : ((n.choose (a+1):ℝ))*((a+1:ℕ):ℝ) =
        (n.choose a:ℝ) * ((n-a:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n a
    rw [Nat.cast_add,Nat.cast_one] at he ⊢
    rw [mul_add (-((m:ℝ)/n)), mul_one, Real.exp_add]
    apply le_of_eq
    linear_combination -Real.exp (-((m:ℝ)/n)*a) * Real.exp (-((m:ℝ)/n)) * he
theorem L55_aux3 (b j : ℕ) (hn : 0 < (n:ℝ)) (h : b*j ≤ n) :
    let T := (Finset.univ : Block n).powersetCard b
    ((matchings T j).card:ℝ) * j.factorial ≤ (n.choose b:ℝ)^j *
      Real.exp (-((b:ℝ)^2 * j * ((j:ℝ)-1) / (2*n))) := by
  intro T
  induction j with
  | zero =>
    have sub : matchings T 0 ⊆ {∅} := by
      intro P hP
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hP).2.1)
    have hh := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hh
    simpa using hh
  | succ j ih =>
    have h1 : b*j + b ≤ n := by rwa [← Nat.mul_succ]
    have hb : ((matchings T (j+1)).card:ℝ) * ((j+1:ℕ):ℝ) ≤
        (matchings T j).card * ((n-b*j).choose b:ℝ) := by
      exact_mod_cast L55_aux1 n b j
    have hc := L55_aux2 (b*j) b hn h1
    rw [Nat.cast_mul] at hc
    have he : -((b:ℝ)^2 * ((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ)-1) / (2*n)) =
        -((b:ℝ)^2 * j * ((j:ℝ)-1) / (2*n)) + -((b:ℝ)*j/n)*b := by
      push_cast
      ring
    rw [Nat.factorial_succ,Nat.cast_mul, ← mul_assoc, pow_succ, he,Real.exp_add]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul (ih (by omega)) hc (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
set_option maxHeartbeats 900000 in
theorem L55_aux4 (b j : ℕ) (hn : 0 < (n:ℝ)) (h : b*j ≤ n) :
    pr n (fun G => (matchings (family b G) j).Nonempty) ≤
      (nu n b)^j / j.factorial * Real.exp (-((b:ℝ)^2*j*((j:ℝ)-1)/(2*n))) := by
  let T := (Finset.univ : Block n).powersetCard b
  let D := matchings T j
  let E := fun G : Graph n => (matchings (family b G) j).Nonempty
  have ha : ∀ G ∈ allG n, (@ite ℝ (E G) (Classical.propDecidable _) 1 0) ≤
      ∑ P ∈ D, if proper G P then (1:ℝ) else 0 := by
    intro G _
    have hz : ∀ P ∈ D, (0:ℝ) ≤ if proper G P then 1 else 0 := by
      intro _ _; split <;> norm_num
    split
    next hG =>
      obtain ⟨P,hP⟩ := hG
      obtain ⟨hs,hc,hd⟩ := Finset.mem_filter.mp hP
      have hp : ∀ U ∈ P, U.card = b ∧ indep G U := by
        intro U hU
        have hh := Finset.mem_powerset.mp hs hU
        unfold family at hh
        simp only [Finset.mem_filter] at hh
        exact hh.2
      have hD : P ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun U hu => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (hp U hu).1⟩),hc,hd⟩
      have hQ : proper G P := fun U hu => (hp U hu).2
      simpa only [if_pos hQ] using Finset.single_le_sum hz hD
    next => exact Finset.sum_nonneg hz
  have hb : ∀ P ∈ D, (∑ G ∈ allG n, if proper G P then (1:ℝ) else 0) /
      Fintype.card (Graph n) ≤ ((2:ℝ)^(-d b))^j := by
    intro P hP
    obtain ⟨hs,hc,hd⟩ := Finset.mem_filter.mp hP
    have he : ((inside P).card:ℝ) = j * d b := by
      rw [L49_aux3 hd, ← hc, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun U hu => ?_
      rw [(Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hs hu)).2]
    have hh := L49_aux1 P
    rw [he,← mul_neg, mul_comm (j:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hh
    change num (allG n) (fun G => proper G P) / Fintype.card (Graph n) ≤ _ at hh
    rw [L7] at hh
    exact hh
  change num (allG n) E / Fintype.card (Graph n) ≤ _
  rw [L7]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum ha) (by positivity)).trans ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul,nu,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hc := L55_aux3 b j hn h
  unfold D T
  linarith only [mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ ((2:ℝ)^(-d b))^j)]
set_option maxHeartbeats 900000 in
theorem L55_aux5 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 75/1000)
    (j : ℕ) (hj : (53/1000:ℝ)*n ≤ (b:ℝ)*j) :
    (nu n b)^j / j.factorial * Real.exp (-((b:ℝ)^2*j*((j:ℝ)-1)/(2*n))) ≤ err n/8 := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  obtain ⟨_,hb,_,_,_,hb'⟩ := L47a_aux4 hn h.1
  have he := (L47a_aux2 hn).2.2.2.2
  have hm := L47a_aux3 hn
  clear hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 1 ≤ Real.log n := by linarith
  have hz : 100000000 * Real.log n ≤ powN n (1/10000) := by
    linarith only [hm,pow_le_pow_right₀ ht (by decide : 1 ≤ 6)]
  have hs := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/10000 ≤ 1)
  rw [Real.rpow_one] at hs
  change powN n _ ≤ (n:ℝ) at hs
  have hj' : (2000:ℝ) ≤ j := by
    by_contra! h'
    have hbk := mul_le_mul_of_nonneg_left h'.le (by positivity : (0:ℝ) ≤ b)
    linarith only [hj,hbk,hb,hz,hs,hp]
  have hc : (n:ℝ) ≤ j * powN n (1/10000) := by
    have hh : (b:ℝ) ≤ 53/1000 * powN n (1/10000) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ j),hj]
  have hv : nu n b ≤ (j:ℝ) * Real.exp (Real.log n * (751/10000)) := by
    rw [h.2.1, ← Real.rpow_def_of_pos hp]
    have hx : powN n (1+y) ≤ powN n (1+75/1000) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [hy])
    have hc' := mul_le_mul_of_nonneg_right hc (by unfold powN; positivity : 0 ≤ powN n (75/1000))
    unfold powN at hc' hx
    rw [mul_assoc, ← Real.rpow_add hp] at hc'
    rw [Real.rpow_add hp 1 (75/1000),Real.rpow_one] at hx
    norm_num at hc' hx ⊢
    exact hx.trans hc'
  have hloss : 762/10000 * Real.log n * j ≤ (b:ℝ)^2*j*((j:ℝ)-1)/(2*n) := by
    have hr : 529/10000 * (n:ℝ) ≤ (b:ℝ)*(j-1:ℝ) := by linarith
    have hmul := mul_le_mul hb' hr (by positivity) (by positivity)
    have aux : 762/10000 * Real.log n * (2*n) ≤ (b:ℝ)^2*(j-1:ℝ) := by
      linarith only [hmul, mul_nonneg (by linarith only [hl] : 0 ≤ Real.log n) hp.le]
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right aux (by positivity : (0:ℝ) ≤ j)]
  have hcost : (nu n b)^j / j.factorial ≤
      Real.exp ((j:ℝ) + j * (Real.log n * (751/10000))) := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold nu; positivity) hv j)
      (by positivity)).trans ?_
    rw [mul_pow,Real.exp_add,Real.exp_nat_mul]
    have ht' := Real.pow_div_factorial_le_exp (j:ℝ) (by positivity) j
    rw [mul_comm ((j:ℝ)^j),mul_div_assoc, mul_comm (Real.exp (j:ℝ))]
    exact mul_le_mul_of_nonneg_left ht' (pow_nonneg (Real.exp_pos _).le j)
  refine (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply le_trans (b := Real.exp (-Real.log n))
  · apply Real.exp_le_exp.mpr
    have hh : 1 ≤ Real.log n / 10000 := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ j)
    have hhh := mul_le_mul_of_nonneg_left hj' (by linarith only [hl] : 0 ≤ Real.log n)
    linarith only [hh',hhh,hloss,ht]
  · rw [Real.exp_neg, Real.exp_log hp, he, ← one_div]
    have hw : 0 < Real.log n := by linarith
    field_simp
    linarith only [hz,hs,ht]
theorem L55 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 75/1000) :
    pr n (fun G => ∃ P ∈ (family b G).powerset, disj P ∧
      (53/1000 : ℝ)*n ≤ ((unionV P).card : ℝ)) ≤ err n/8 := by
  let j := ⌈(53/1000:ℝ)*n/b⌉₊
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (by have := (L47a_aux4 hn h.1).1; omega)
  have hj : (53/1000:ℝ)*n ≤ (b:ℝ)*j := by
    rw [mul_comm (b:ℝ)]
    exact (div_le_iff₀ hb).mp (Nat.le_ceil _)
  let E := fun G : Graph n => (matchings (family b G) j).Nonempty
  have hs (G : Graph n) {P : Fam n} (hp : P ⊆ family b G) :
      ∀ U ∈ P, U.card = b := by
    intro U hU
    have hh := hp hU
    unfold family at hh
    simp only [Finset.mem_filter] at hh
    exact hh.2.1
  refine (L1 (B := E) ?_).trans ?_
  · rintro G ⟨P,hP,hd,hc⟩
    have hp := Finset.mem_powerset.mp hP
    rw [L49_aux27 hd (hs G hp),Nat.cast_mul,mul_comm (b:ℝ)] at hc
    have hl : j ≤ P.card := Nat.ceil_le.mpr ((div_le_iff₀ hb).mpr hc)
    obtain ⟨Q,hQ⟩ := Finset.powersetCard_nonempty.mpr hl
    obtain ⟨hq,hq'⟩ := Finset.mem_powersetCard.mp hQ
    exact ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hU => hp (hq hU)),hq',
      fun _ hU _ hV => hd (hq hU) (hq hV)⟩⟩
  by_cases hl : b*j ≤ n
  · have hn' : 0 < (n:ℝ) := by linarith only [(L47a_aux1 hn).1]
    exact (L55_aux4 b j hn' hl).trans (L55_aux5 hn h hy j hj)
  have he : ∀ G, ¬ E G := by
    rintro G ⟨P,hP⟩
    obtain ⟨hp,hc,hd⟩ := Finset.mem_filter.mp hP
    have hle := Finset.card_le_univ (unionV P)
    rw [L49_aux27 hd (hs G (Finset.mem_powerset.mp hp)),hc,Fintype.card_fin] at hle
    exact hl hle
  unfold pr
  simp [he]
  exact div_nonneg (L11 n) (by norm_num)
theorem L56_aux1 (hn : cutoff ≤ n) :
    1 ≤ (n : ℝ) ∧ 10^24 ≤ Real.log n := by
  let f : ℕ → ℕ := fun t => 2 ^ t
  have hstep (t : ℕ) : t ≤ f t := Nat.lt_two_pow_self.le
  have bound (a m : ℕ) : a ≤ f^[m] a := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  have hex : ∃ m : ℕ, 10^25 ≤ m ∧ 2^m ≤ n := by
    have hs (i : ℕ) (hi : 100 ≤ i) : 10^25 ≤ f i :=
      le_trans (show 10^25 ≤ (2 : ℕ)^100 by norm_num)
        (Nat.pow_le_pow_right (by decide) hi)
    refine ⟨f 10000,hs _ (by decide),?_⟩
    have hh : f^[3] (f (f 10000)) ≤ n := by
      unfold cutoff at hn
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hn
      exact hn
    exact (bound _ 3).trans hh
  obtain ⟨m,hm,ht⟩ := hex
  have hr : (2 : ℝ) ^ m ≤ n := by exact_mod_cast ht
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    exact (show (1 : ℝ) ≤ 2^0 by simp).trans (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _))
  have hl := Real.log_le_log (by linarith only [hp] : 0 < (2 : ℝ) ^ m) hr
  rw [Real.log_pow] at hl
  have hm' : (10:ℝ)^25 ≤ m := by exact_mod_cast hm
  exact ⟨hp.trans hr, by linarith only [hl, hm',
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)]⟩
theorem L56_aux2 (hn : cutoff ≤ n) :
    10000 * (Real.log n)^3 ≤ powN n (1/100) := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  have hp : 0 < Real.log n := by linarith
  have ha := Real.pow_div_factorial_le_exp (Real.log n * (1/100)) (by positivity) 4
  norm_num [Nat.factorial] at ha
  unfold powN
  rw [Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ))]
  linarith only [ha, mul_le_mul_of_nonneg_right hl (show 0 ≤ (Real.log n)^3 by positivity),
    show 0 ≤ (Real.log n)^3 by positivity]
theorem L56_aux3 (hn : cutoff ≤ n) :
    10^24 ≤ L n ∧ L n ≤ 2 * Real.log n ∧
    19/10 * L n ≤ g n ∧ g n ≤ 2 * L n ∧ 1 / Real.sqrt (L n) ≤ 1/10000 := by
  have hl := (L56_aux1 hn).2
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm : 10^24 ≤ L n := by
    unfold L
    rw [le_div_iff₀ h2]
    linarith [Real.log_two_lt_d9]
  have hu : L n ≤ 2 * Real.log n := by
    unfold L
    rw [div_le_iff₀ h2]
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ Real.log n by linarith)]
  have hlp : 0 < L n := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < L n / 1000 by positivity)
  rw [Real.log_div hlp.ne' (by norm_num)] at hlog
  have hg : 2 * Real.log (L n) / Real.log 2 ≤ L n / 20 := by
    rw [div_le_iff₀ h2]
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 1000),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hlp.le]
  have hlog' := Real.log_nonneg (show 1 ≤ L n by linarith)
  have hsq : 10000 ≤ Real.sqrt (L n) :=
    (Real.le_sqrt (by norm_num) hlp.le).mpr (by linarith)
  exact ⟨hm,hu,by unfold g; linarith,by unfold g; linarith [show 0 ≤ 2 * Real.log (L n) / Real.log 2 by positivity],
    one_div_le_one_div_of_le (by norm_num) hsq⟩
theorem L56_aux4 (hn : cutoff ≤ n) (h : Dense n b y) :
    2 ≤ b ∧ ((b : ℝ)+1) * powN n (53/100) ≤ (n : ℝ) / 10000 := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  obtain ⟨hm,hu,hg,hg',_⟩ := L56_aux3 hn
  have hb := abs_le.mp h.1
  have hl1 : 1 ≤ Real.log n := by linarith
  have hl2 := pow_le_pow_right₀ hl1 (by decide : 1 ≤ 3)
  rw [pow_one] at hl2
  have hb' : (b : ℝ)+1 ≤ 5 * (Real.log n)^3 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hz : 10000 * ((b : ℝ)+1) ≤ powN n (47/100) := by
    have hl3 : 10000 * (Real.log n)^3 ≤ powN n (1/100) := L56_aux2 hn
    have hx : 5 ≤ powN n (1/100) := by linarith
    have hz' : powN n (1/100) * powN n (1/100) ≤ powN n (47/100) := by
      unfold powN
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    exact le_trans (by linarith only [hb', mul_le_mul hl3 hx (by norm_num) (show 0 ≤ powN n (1/100) by linarith)]) hz'
  have he : powN n (47/100) * powN n (53/100) = n := by
    unfold powN
    rw [← Real.rpow_add hn0, show (47/100 : ℝ)+53/100 = 1 by norm_num, Real.rpow_one]
  have ha : (2 : ℝ) ≤ b := by linarith
  exact ⟨by exact_mod_cast ha, by linarith only [he, mul_le_mul_of_nonneg_right hz (show 0 ≤ powN n (53/100) by unfold powN; positivity)]⟩
theorem L56_aux5 (G : Graph n) (hs : scarce b G) :
    ∃ P ∈ bins (Finset.univ : Block n) (chi G) (b+1), proper G P := by
  obtain ⟨C⟩ : G.Colorable (chi G) := SimpleGraph.colorable_chromaticNumber
    (SimpleGraph.colorable_of_fintype G)
  let F := fun i : Fin (chi G) => Finset.univ.filter fun v : Fin n => C v = i
  let P := Finset.univ.image fun v : Fin n => F (C v)
  have mem (i : Fin (chi G)) (v : Fin n) : v ∈ F i ↔ C v = i := by simp [F]
  have mv (v : Fin n) : F (C v) ∈ P := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have prop : proper G P := by
    intro U hU u hu v hv ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hU
    exact C.valid ha (((mem _ _).mp hu).trans ((mem _ _).mp hv).symm)
  have hd : disj P := by
    intro U hU V hV ne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ne (congrArg F (((mem _ _).mp hx).symm.trans ((mem _ _).mp hy)))
  have hu : unionV P = Finset.univ := by
    ext x
    exact iff_of_true (Finset.mem_biUnion.mpr ⟨F (C x),mv x,(mem _ _).mpr rfl⟩)
      (Finset.mem_univ _)
  have hle : P.card ≤ chi G := by
    have hsub : P ⊆ Finset.univ.image F := by
      intro U hU
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_image.mpr ⟨C v, Finset.mem_univ _, rfl⟩
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  have hge : chi G ≤ P.card := by
    let e := Fintype.equivFin ↥P
    have hc : G.Colorable (Fintype.card ↥P) := by
      refine ⟨SimpleGraph.Coloring.mk (fun x => e ⟨F (C x), mv x⟩) ?_⟩
      intro u v ha he
      have he' : F (C u) = F (C v) := congrArg Subtype.val (e.injective he)
      exact C.valid ha ((mem _ _).mp (he' ▸ (mem (C u) u).mpr rfl))
    have hm := ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc)
      (by simp)
    simpa [chi] using hm
  refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hu,le_antisymm hle hge,?_⟩,prop⟩
  intro U hU
  constructor
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.card_pos.mpr ⟨v,(mem _ _).mpr rfl⟩
  · by_contra! hn
    obtain ⟨V, hV, he⟩ := Finset.exists_subset_card_eq (show b+2 ≤ U.card by omega)
    have hv : V ∈ family (b+2) G := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he,fun u hu v hv => prop U hU u (hV hu) v (hV hv)⟩
    simp [hs.1] at hv
theorem L56_aux5a {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    num s p = ((s.filter p).card : ℝ) := by
  unfold num
  congr 2
  ext x
  simp
theorem L56_aux6 {G : Graph n} {P : Fam n} (hs : scarce b G)
    (hp : proper G P) : num P (fun U => U.card = b+1) ≤ powN n (53/100) := by
  refine le_trans ?_ hs.2.1
  rw [L56_aux5a]
  unfold Y
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro U hU
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hU
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hp U hu⟩
set_option maxHeartbeats 800000 in
theorem L56_aux7 (hn : cutoff ≤ n) (h : Dense n b y)
    {G : Graph n} {P : Fam n} (hs : scarce b G)
    (hP : P ∈ bins (Finset.univ : Block n) k (b+1)) (hp : proper G P)
    (hc : ¬ Can b k (rho y) G) :
    rho y * n < num P (fun U => U.card = b) * b + (n : ℝ)/10000 := by
  obtain ⟨hb,hb'⟩ := L56_aux4 hn h
  obtain ⟨_,hd,hu,hk,hsize⟩ := Finset.mem_filter.mp hP
  let B := P.filter fun U => b ≤ U.card
  have hsB : B ⊆ P := Finset.filter_subset _ _
  have ha : B ⊆ available b (family b G) := by
    intro U hU
    obtain ⟨hU,hbU⟩ := Finset.mem_filter.mp hU
    have hm := (hsize U hU).2
    apply Finset.mem_union.mpr
    by_cases he : U.card = b
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hp U hU⟩)
    refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,?_⟩)
    intro V hv
    obtain ⟨hv,he⟩ := Finset.mem_powersetCard.mp hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he,fun u h1 v h2 => hp U hU u (hv h1) v (hv h2)⟩
  have hm : rho y * n < ((unionV B).card : ℝ) := by
    by_contra! hm
    have hq : P \ B ⊆ P := fun _ hU => (Finset.mem_sdiff.mp hU).1
    apply hc
    refine ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,
      fun _ hu _ hv => hd (hsB hu) (hsB hv),hm⟩,P \ B,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hu _ hv => hd (hq hu) (hq hv),
      ?_,by rw [Finset.card_sdiff_of_subset hsB,hk],?_⟩,fun _ hU => hp _ (hq hU)⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hU,hnB⟩ := Finset.mem_sdiff.mp hU
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        intro hx'
        obtain ⟨V,hV,hx'⟩ := Finset.mem_biUnion.mp hx'
        exact Finset.disjoint_left.mp (hd hU (hsB hV) (by rintro rfl; contradiction)) hx hx'
      · intro hx
        have hmem : x ∈ unionV P := hu.symm ▸ Finset.mem_univ _
        obtain ⟨U,hU,hx'⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_sdiff.mpr ⟨hU,
          fun hB => (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨U,hB,hx'⟩)⟩,hx'⟩
    · intro U hU
      obtain ⟨hU,hno⟩ := Finset.mem_sdiff.mp hU
      have hlo : ¬ b ≤ U.card := fun hg => hno (Finset.mem_filter.mpr ⟨hU,hg⟩)
      exact ⟨(hsize U hU).1,by omega⟩
  have ht : ((unionV B).card : ℝ) ≤ ∑ U ∈ B, (U.card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr Finset.card_biUnion_le
  have he : (∑ U ∈ B, (U.card : ℝ)) =
      num P (fun U => U.card = b) * b + num P (fun U => U.card = b+1) * ((b:ℝ)+1) := by
    unfold B
    rw [Finset.sum_filter, L7, L7, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    have hm' := (hsize U hU).2
    split_ifs <;> first | omega | (norm_num; all_goals norm_cast)
  rw [he] at ht
  have ht' := mul_le_mul_of_nonneg_right (L56_aux6 hs hp)
    (show 0 ≤ (b:ℝ)+1 by positivity)
  linarith only [ht,ht',hm,hb']
theorem L56 (hn : cutoff ≤ n) (h : Dense n b y) (hy : y ≤ 75/1000)
    (hs : pr n (fun G => ¬ scarce b G) ≤ err n/16)
    (hc : pr n (fun G => ∃ P ∈ (family b G).powerset, disj P ∧
      (53/1000 : ℝ)*n ≤ ((unionV P).card : ℝ)) ≤ err n/8) : FitOpt n b y := by
  unfold FitOpt
  refine le_trans (L1 ?_) ((L2 _ _).trans ((add_le_add hs hc).trans ?_))
  · intro G hG
    by_cases hg : scarce b G
    · right
      obtain ⟨P,hP,hp⟩ := L56_aux5 G hg
      have hu := L56_aux7 hn h hg hP hp hG.2
      let B := P.filter fun U => U.card = b
      have hd : disj B := fun _ hU _ hV => (Finset.mem_filter.mp hP).2.1
        (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hV).1
      refine ⟨B,Finset.mem_powerset.mpr ?_,hd,?_⟩
      · intro U hU
        obtain ⟨hU,he⟩ := Finset.mem_filter.mp hU
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hp _ hU⟩
      · have he : (unionV B).card = B.card * b := by
          unfold unionV
          rw [Finset.card_biUnion (show (B : Set (Block n)).PairwiseDisjoint id from hd)]
          exact (Finset.sum_congr rfl (g := fun _ => b)
            (fun U hU => (Finset.mem_filter.mp hU).2)).trans (by simp [B])
        rw [he, Nat.cast_mul]
        have hr : rho y = 54/1000 := by unfold rho row; rw [if_pos hy]; norm_num
        rw [L56_aux5a] at hu
        change rho y * n < (B.card : ℝ) * b + (n : ℝ)/10000 at hu
        rw [hr] at hu
        linarith only [hu,Nat.cast_nonneg (α := ℝ) n]
    exact Or.inl hg
  · linarith only [L11 n]
theorem L57_aux1 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  have h := Real.log_le_sub_one_of_pos (show 0 < v/u by positivity)
  rw [Real.log_div hv.ne' hu.ne'] at h
  linarith only [mul_le_mul_of_nonneg_left h hu.le, mul_div_cancel₀ v hu.ne']
theorem L57_aux2 (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m + 1 ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    have hp' : (0:ℝ) < m.factorial := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul (by positivity) hp'.ne']
    constructor
    · linarith only [ih.1,L57_aux1 hp (show 0 < (m:ℝ)+1 by positivity)]
    · linarith only [ih.2,L57_aux1 (show 0 < (m:ℝ)+1 by positivity) hp]
theorem L57_aux3 {z : ℝ} (hz : 0 < z) (i : ℕ) :
    0 < wt z i ∧ Real.log (wt z i) =
      i * Real.log z - (i:ℝ) * (i-1) / 2 * Real.log 2 - Real.log i.factorial := by
  unfold wt d
  constructor
  · positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by norm_num), Nat.cast_choose_two]
  ring
theorem L57_aux4 {c : ℕ} (hc : 1 ≤ c) {z : ℝ} (hz : 0 < z) :
    0 < Hpoly c z ∧ ∑ i ∈ Finset.Icc 1 c, distSize c z i = 1 := by
  have hp : 0 < Hpoly c z := Finset.sum_pos (fun i _ => (L57_aux3 hz i).1)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hc⟩⟩
  refine ⟨hp,?_⟩
  unfold distSize
  rw [← Finset.sum_div]
  exact div_self hp.ne'
theorem L57_aux5 {M K c : ℕ} (hc : 1 ≤ c) {z : ℝ} (hz : Saddle M K c z)
    {q : ℕ → ℝ} (hq : ∀ i ∈ Finset.Icc 1 c, 0 < q i)
    (hs : ∑ i ∈ Finset.Icc 1 c, q i = 1) {u v : ℝ}
    (hu : ∀ i ∈ Finset.Icc 1 c, Real.log (wt z i) - Real.log (q i) ≤ u + i*v) :
    Real.log (Hpoly c z) ≤ u + ((M:ℝ)/K)*v := by
  obtain ⟨hp,ht⟩ := L57_aux4 hc hz.1
  have hsum : (∑ i ∈ Finset.Icc 1 c, (distSize c z i * (Real.log (Hpoly c z) - u)
        - (i * distSize c z i) * v)) ≤ ∑ i ∈ Finset.Icc 1 c, (q i - distSize c z i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hw := (L57_aux3 hz.1 i).1
    have hd : 0 < distSize c z i := by unfold distSize; positivity
    have hl : Real.log (distSize c z i) = Real.log (wt z i) - Real.log (Hpoly c z) :=
      Real.log_div hw.ne' hp.ne'
    have h := L57_aux1 hd (hq i hi)
    rw [hl] at h
    linarith only [h,mul_le_mul_of_nonneg_left (hu i hi) hd.le]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ht, hz.2,
    Finset.sum_sub_distrib,hs,ht] at hsum
  linarith
theorem L57_aux6 {M K c : ℕ} (hc : 1 ≤ c) {z : ℝ} (hz : Saddle M K c z)
    {w : ℝ} (hw : 0 < w) :
    Real.log (Hpoly c z) ≤ Real.log (Hpoly c w) + ((M:ℝ)/K)*(Real.log z - Real.log w) := by
  obtain ⟨hp,ht⟩ := L57_aux4 hc hw
  refine L57_aux5 hc hz ?_ ht ?_
  · intro i _
    exact div_pos (L57_aux3 hw i).1 hp
  intro i _
  unfold distSize
  rw [Real.log_div (L57_aux3 hw i).1.ne' hp.ne', (L57_aux3 hw i).2, (L57_aux3 hz.1 i).2]
  exact le_of_eq (by ring)
set_option maxHeartbeats 600000 in
theorem L57_aux7 {M K c : ℕ} (hc : 1 ≤ c) {z : ℝ} (hz : Saddle M K c z)
    {t : ℝ} (ht : t = (M:ℝ)/K) (ht1 : 1 ≤ t) (htc : t < c) :
    |Real.log (Hpoly c z) - t * Real.log z + t * Real.log t - t +
      t * (t-1)/2 * Real.log 2| ≤ Real.log c + 4 := by
  have hp : (0:ℝ) < c := by exact_mod_cast hc
  have ht0 : 0 < t := by linarith
  let u := Real.log z - Real.log t - (t-1/2)*Real.log 2
  let w := t^2/2*Real.log 2 + t
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [abs_le]
  constructor
  · obtain ⟨i,hi,hs,hu⟩ : ∃ i ∈ Finset.Icc 1 c, |(i:ℝ)-t| ≤ 1 ∧ 0 ≤ ((i:ℝ)-t)*u := by
      have hfl := Nat.floor_le ht0.le
      have hfl' := Nat.lt_floor_add_one t
      have hm : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht1
      have hm' : ⌊t⌋₊ < c := Nat.cast_lt.mp (hfl.trans_lt htc)
      rcases le_total u 0 with hu|hu
      · exact ⟨⌊t⌋₊,Finset.mem_Icc.mpr ⟨hm,hm'.le⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
          by nlinarith⟩
      · refine ⟨⌊t⌋₊+1,Finset.mem_Icc.mpr ⟨by omega,hm'⟩,?_,?_⟩
        · push_cast
          rw [abs_le]
          constructor <;> linarith
        · push_cast
          exact mul_nonneg (by linarith) hu
    obtain ⟨hi1,hic⟩ := Finset.mem_Icc.mp hi
    have hip : (0:ℝ) < i := by exact_mod_cast hi1
    have hlog := Real.log_le_log hip (Nat.cast_le.mpr hic)
    have hw := Real.log_le_log (L57_aux3 hz.1 i).1 (Finset.single_le_sum
      (f := wt z) (fun j _ => (L57_aux3 hz.1 j).1.le) hi)
    rw [(L57_aux3 hz.1 i).2] at hw
    have hs2 : ((i:ℝ)-t)^2 ≤ 1 := by
      rw [abs_le] at hs
      nlinarith
    have ha := mul_le_mul_of_nonneg_left (L57_aux1 ht0 hip) hip.le
    have hb : (i:ℝ) * (Real.log i - Real.log t) ≤ (i:ℝ)-t + 1 := by
      apply le_of_mul_le_mul_left _ ht0
      linarith only [ha,hs2,ht1]
    unfold u at hu
    unfold Hpoly
    linarith only [hu,hb,hw,(L57_aux2 i hi1).2,hlog,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_right hs2 h2.le]
  · have hq : ∑ _i ∈ Finset.Icc 1 c, (1:ℝ)/c = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_div_cancel₀ _ hp.ne']
    have ha : Real.log (Hpoly c z) ≤ (w + Real.log c) + ((M:ℝ)/K)*u := by
      refine L57_aux5 hc hz (fun _ _ => by positivity) hq ?_
      intro i hi
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hip : (0:ℝ) < i := by exact_mod_cast hi1
      rw [(L57_aux3 hz.1 i).2, Real.log_div one_ne_zero hp.ne',Real.log_one]
      unfold w u
      linarith only [L57_aux1 hip ht0, (L57_aux2 i hi1).1,
        mul_nonneg (sq_nonneg ((i:ℝ)-t)) h2.le]
    rw [← ht] at ha
    unfold w u at ha
    linarith only [ha]
theorem L57_aux8 (hn : cutoff ≤ n) :
    10^12 ≤ Real.sqrt (L n) ∧ Real.sqrt (L n)^2 = L n ∧
    2 ≤ Real.log (L n) ∧ Real.log (L n) ≤ Real.sqrt (L n)/10^6 ∧
    Real.log n = L n * Real.log 2 ∧
    Real.log n = g n * Real.log 2/2 + Real.log (2 * L n) := by
  have hl := (L56_aux3 hn).1
  have hp : 0 < L n := by linarith
  have hs : 10^12 ≤ Real.sqrt (L n) :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have ha := Real.log_le_log (by positivity : 0 < (2:ℝ)^3) (show (2:ℝ)^3 ≤ L n by linarith)
  rw [Real.log_pow] at ha
  push_cast at ha
  have hsp : 0 < Real.sqrt (L n) := by linarith
  have hb := Real.log_le_self (show 0 ≤ Real.sqrt (L n) / (10:ℝ)^7 by positivity)
  rw [Real.log_div hsp.ne' (by positivity),Real.log_sqrt hp.le,Real.log_pow] at hb
  push_cast at hb
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : Real.log n = L n * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
  refine ⟨hs,Real.sq_sqrt hp.le,by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 10)],he,?_⟩
  rw [Real.log_mul (by norm_num) hp.ne']
  unfold g
  linarith only [he,div_mul_cancel₀ (2 * Real.log (L n)) h2.ne']
theorem L57_aux9 (hn : cutoff ≤ n) {t : ℝ} (ht : |t - g n| ≤ 5) :
    L n ≤ t ∧ t ≤ 2*L n ∧ 2*L n - t ≤ Real.sqrt (L n)/10000 ∧
    0 ≤ Real.log (2*L n) - Real.log t ∧
    t * (Real.log (2*L n) - Real.log t) ≤ Real.sqrt (L n)/10000 ∧
    Real.log t ≤ Real.sqrt (L n)/10000 := by
  obtain ⟨hl,_,hg,_,_⟩ := L56_aux3 hn
  obtain ⟨hs,_,hlog,hlog',_,_⟩ := L57_aux8 hn
  rw [abs_le] at ht
  have ht1 : L n ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 0 < L n := by linarith
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha : 3 ≤ 2*Real.log (L n)/Real.log 2 := by
    rw [le_div_iff₀ h2]
    linarith [Real.log_two_lt_d9]
  have hb : 2*Real.log (L n)/Real.log 2 ≤ Real.sqrt (L n)/20000 := by
    rw [div_le_iff₀ h2]
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Real.sqrt_nonneg (L n))]
  unfold g at ht
  have ht2 : t ≤ 2*L n := by linarith
  have ht3 : 2*L n - t ≤ Real.sqrt (L n)/10000 := by linarith
  have he := Real.log_le_log ht0 ht2
  refine ⟨ht1,ht2,ht3,sub_nonneg.mpr he,(L57_aux1 ht0 (by positivity)).trans ht3,?_⟩
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  linarith [Real.log_two_lt_d9]
theorem L57_aux10 (hn : cutoff ≤ n) : 1000 * (L n)^3 ≤ powN n (1/100) ∧
    1000 * (L n)^3 ≤ (n:ℝ) := by
  obtain ⟨h1,hl⟩ := L56_aux1 hn
  obtain ⟨hp,hu,_⟩ := L56_aux3 hn
  have ha := pow_le_pow_left₀ (by linarith : 0 ≤ L n) hu 3
  have hb : 1000 * (L n)^3 ≤ powN n (1/100) := by
    linarith only [ha,L56_aux2 hn,show 0 ≤ (Real.log n)^3 by positivity]
  refine ⟨hb,hb.trans ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/100 ≤ 1)).trans_eq
    (Real.rpow_one _)
theorem L57_aux11 (hn : cutoff ≤ n) (h : Dense n b y) :
    (b:ℝ) * Real.log n - Real.log b.factorial - 1 ≤ Real.log (n.choose b) ∧
    Real.log (n.choose b) ≤ (b:ℝ) * Real.log n - Real.log b.factorial ∧ b ≤ n := by
  have hp := (L56_aux3 hn).1
  have he := (L57_aux10 hn).2
  obtain ⟨hl,hu,_⟩ := L57_aux9 hn h.1
  have hb0 : 0 < (b:ℝ) := by linarith
  have hsq := pow_le_pow_left₀ hb0.le hu 2
  have hh : (b:ℝ)^2 + b ≤ n := by
    linarith only [hsq,hu,he, hp, mul_le_mul_of_nonneg_right hp (sq_nonneg (L n)),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ L n by linarith)]
  have hbn : b ≤ n := Nat.cast_le.mp (by linarith [sq_nonneg (b:ℝ)] : (b:ℝ) ≤ n)
  have hn0 : 0 < (n:ℝ) := by linarith [(L56_aux1 hn).1]
  have hc : 0 < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hf : 0 < (b.factorial : ℝ) := by positivity
  have hm : 0 < ((n+1-b : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : b ≤ n+1)]
    push_cast
    linarith [sq_nonneg (b:ℝ)]
  have h1 := Nat.pow_sub_le_descFactorial n b
  have h2 := Nat.descFactorial_le_pow n b
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1 h2
  have hl' := Real.log_le_log (pow_pos hm b) (show (((n+1-b : ℕ):ℝ))^b ≤
    (b.factorial:ℝ) * (n.choose b:ℝ) by exact_mod_cast h1)
  have hu' := Real.log_le_log (mul_pos hf hc) (show (b.factorial:ℝ) * (n.choose b:ℝ) ≤
    (n:ℝ)^b by exact_mod_cast h2)
  rw [Real.log_pow,Real.log_mul hf.ne' hc.ne'] at hl' hu'
  have hs : (b:ℝ) * (Real.log n - Real.log (n+1-b:ℕ)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm
    have ha := mul_le_mul_of_nonneg_left (L57_aux1 hm hn0) hb0.le
    rw [Nat.cast_sub (by omega : b ≤ n+1), Nat.cast_add, Nat.cast_one] at ha ⊢
    linarith only [ha, hh,hb0]
  exact ⟨by linarith,by linarith,hbn⟩
set_option maxHeartbeats 800000 in
theorem L57_aux12 (hn : cutoff ≤ n) (h : Dense n b y) :
    |(b:ℝ) - g n + y - 2/Real.log 2| ≤ 1/1000000 := by
  have hl := (L56_aux3 hn).1
  obtain ⟨hs,hsq,_,_,hnl,hng⟩ := L57_aux8 hn
  obtain ⟨hb,hb',hd,hd',hd'',hlog⟩ := L57_aux9 hn h.1
  obtain ⟨hc,hc',hbn⟩ := L57_aux11 hn h
  have hh := L57_aux2 b (by have := (L56_aux4 hn h).1; omega)
  have hp : (0:ℝ) < n := by linarith [(L56_aux1 hn).1]
  have hbp : (0:ℝ) < b := by linarith
  have ha : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha' : 0 < Real.log 2 := by linarith
  have hv := congrArg Real.log h.2.1
  unfold nu powN d at hv
  rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hbn)).ne' (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow hp, Nat.cast_choose_two] at hv
  have hy0 := h.2.2.1
  have hy1 := h.2.2.2
  have hy' : 0 ≤ (1+y)*Real.log 2 := mul_nonneg (by linarith) ha'.le
  have hy'' : (1+y)*Real.log 2 ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ 1+y by linarith)]
  have hu := mul_le_mul_of_nonneg_left hy'' (show 0 ≤ 2*L n - b by linarith)
  have hm := mul_nonneg (show 0 ≤ 2*L n - b by linarith) hy'
  have hw : |(b:ℝ) * (1 + (g n - b - y)*Real.log 2/2)| ≤ Real.sqrt (L n)/1000 := by
    rw [abs_le]
    have he := mul_nonneg hbp.le hd'
    constructor <;> linarith only [hv,hc,hc',hh,he,hd'',hlog,hs,hd,hu,hm,
      congrArg (fun t => (b:ℝ)*t) hng,congrArg (fun t => (1+y)*t) hnl]
  have hh' := mul_le_mul_of_nonneg_left ha.le hbp.le
  have hws : Real.sqrt (L n) * 1000000 ≤ L n := by
    linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (L n))]
  rw [abs_le] at hw ⊢
  have ht : 0 < (b:ℝ) * Real.log 2 := by positivity
  have ht' := congrArg (fun x : ℝ => (b:ℝ) * x) (div_mul_cancel₀ 2 ha'.ne')
  constructor <;> apply le_of_mul_le_mul_left _ ht <;>
    linarith only [ht',hw,hh',hws,hb,hs]
theorem L57_aux13 (hn : cutoff ≤ n) (h : Dense n b y) :
    237/100 ≤ (b:ℝ) - g n ∧ (b:ℝ) - g n ≤ 291/100 := by
  have hb := abs_le.mp (L57_aux12 hn h)
  have ha : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 2/Real.log 2 ≤ 289/100 := (div_le_iff₀ ha).mpr (by linarith [Real.log_two_gt_d9])
  have hl : 2885/1000 ≤ 2/Real.log 2 := (le_div_iff₀ ha).mpr (by linarith [Real.log_two_lt_d9])
  constructor <;> linarith [h.2.2.1,h.2.2.2]
theorem L57_aux14 (hn : cutoff ≤ n) (h : Dense n b y) {M K : ℕ} (hk : 0 < K)
    {t : ℝ} (ht : t = (M:ℝ)/K) (hw : -1 ≤ t-g n ∧ t-g n ≤ 1/100)
    (hm : 85*n ≤ 100*M) (hm' : M ≤ n) :
    Params n M K (b-1) ∧ 1 ≤ b-1 ∧ 1 ≤ t ∧ t+1 ≤ ((b-1:ℕ):ℝ) ∧
    ((b-1:ℕ):ℝ) ≤ 2*L n := by
  have hb := (L56_aux4 hn h).1
  have hh := L57_aux13 hn h
  have he : ((b-1:ℕ):ℝ) = (b:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hl := (L56_aux3 hn).1
  have hg := (L56_aux3 hn).2.2.1
  have hu := (L57_aux9 hn h.1).2.1
  have hw' : |t-g n| ≤ 1 := abs_le.mpr ⟨hw.1,by linarith [hw.2]⟩
  exact ⟨⟨hm,hm',hk,ht ▸ hw',by linarith,by linarith⟩,by omega,by linarith,by linarith,
    by linarith⟩
set_option maxHeartbeats 800000 in
theorem L57_aux15 (hn : cutoff ≤ n) {M K c : ℕ} (hc : 1 ≤ c)
    {t : ℝ} (ht : t = (M:ℝ)/K) (ht1 : 1 ≤ t) (htc : t+1 ≤ (c:ℝ))
    (hc' : (c:ℝ) ≤ 2*L n) {z : ℝ} (hz : Saddle M K c z) :
    Real.log (Hpoly c z) ≤ 30 * (L n)^2 := by
  have hl := (L56_aux3 hn).1
  have ht0 : 0 < t := by linarith
  have hp : (0:ℝ) < c := by linarith
  have ha := (abs_le.mp (L57_aux7 hc hz ht ht1 (by linarith))).2
  have hh := Real.log_le_log (L57_aux3 hz.1 c).1 (Finset.single_le_sum (f := wt z)
    (fun j _ => (L57_aux3 hz.1 j).1.le) (Finset.mem_Icc.mpr ⟨hc,le_rfl⟩))
  rw [(L57_aux3 hz.1 c).2] at hh
  unfold Hpoly at ha
  have hb := Real.log_le_self hp.le
  have hd : ((c:ℝ)-t)*((c:ℝ)+t-1)/2 * Real.log 2 ≤ ((c:ℝ)-t)*(2*L n) := by
    have hv : ((c:ℝ)+t-1)/2 * Real.log 2 ≤ 2*L n := by
      linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show 0 ≤ (c:ℝ)+t-1 by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (c:ℝ)-t by linarith)]
  have hu : Real.log z ≤ 10 * L n := by
    apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ)-t by linarith)
    linarith only [hh,ha,hd,(L57_aux2 c hc).2,L57_aux1 ht0 hp,hb,hc',hl,
      mul_le_mul_of_nonneg_left htc (show 0 ≤ L n by linarith),
      mul_le_mul_of_nonneg_left (hb.trans hc') (show 0 ≤ (c:ℝ)-t by linarith)]
  unfold Hpoly
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : 0 ≤ t * (t-1)/2 * Real.log 2 := by
    have : 0 ≤ t-1 := by linarith
    positivity
  linarith only [ha,h1,mul_nonneg ht0.le (Real.log_nonneg ht1),hb,hc',htc,
    mul_le_mul_of_nonneg_left hu ht0.le, mul_le_mul_of_nonneg_right
      (show t ≤ 2*L n by linarith) (show 0 ≤ L n by linarith),hl,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ L n by linarith)]
theorem L57_aux16 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n)
    {M K J : ℕ} (hk : 0 < K) (hkj : K ≤ J)
    (hw : -1 ≤ (M:ℝ)/K - g n ∧ (M:ℝ)/K - g n ≤ 1/100)
    (hw' : -1 ≤ (M:ℝ)/J - g n ∧ (M:ℝ)/J - g n ≤ 1/100)
    (hm : 85*n ≤ 100*M) (hm' : M ≤ n) :
    S M J (b-1) ≤ S M K (b-1) + ((J:ℝ)-K)*(31*(L n)^2) := by
  have hj : 0 < J := hk.trans_le hkj
  obtain ⟨hp,hc,h1,h2,h3⟩ := L57_aux14 hn h hk rfl hw hm hm'
  have hp' := (L57_aux14 hn h hj rfl hw' hm hm').1
  let z := zeta M K (b-1)
  let w := zeta M J (b-1)
  have hz : Saddle M K (b-1) z := Classical.epsilon_spec (cat _ _ _ hp).1.exists
  have hs : Saddle M J (b-1) w := Classical.epsilon_spec (cat _ _ _ hp').1.exists
  have hu := L57_aux15 hn hc rfl h1 h2 h3 hz
  have ht := L57_aux6 hc hs hz.1
  have hj' := (Nat.cast_pos (α := ℝ)).mpr hj
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hd : (K:ℝ) ≤ J := Nat.cast_le.mpr hkj
  have ha := mul_le_mul_of_nonneg_left ht hj'.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hj'.ne'] at ha
  have hg := mul_le_mul hd (Real.log_le_log (by linarith) hd) (Real.log_nonneg hk') hj'.le
  have hl := (L56_aux3 hn).1
  have hb : Real.log (Hpoly (b-1) z) + 1 ≤ 31*(L n)^2 := by
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ L n by linarith)]
  unfold S
  dsimp only
  unfold z w at ha
  unfold z at hb
  linarith only [ha,hg,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd)]
set_option maxHeartbeats 800000 in
theorem L57_aux17 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n)
    (hk : 0 < k) {t : ℝ} (ht : t = (n:ℝ)/k) (hw : |t - g n| ≤ 1/100) :
    |S n k (b-1) - k * ((t-1) * (g n - t) * Real.log 2/2)| ≤
      k * (Real.sqrt (L n) / 1000) := by
  obtain ⟨hp,hc,h1,h2,h3⟩ := L57_aux14 hn h hk ht (by have := abs_le.mp hw; constructor <;> linarith) (by omega) le_rfl
  have hz : Saddle n k (b-1) (zeta n k (b-1)) :=
    Classical.epsilon_spec (cat _ _ _ hp).1.exists
  have hu := abs_le.mp (L57_aux7 hc hz ht h1 (by linarith))
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht0 : 0 < t := by linarith
  have he : t * k = (n:ℝ) := by rw [ht,div_mul_cancel₀ _ hk0.ne']
  obtain ⟨hs,_,_,_,_,hng⟩ := L57_aux8 hn
  have hb : Real.log (b-1:ℕ) ≤ Real.sqrt (L n) / 10000 := by
    have hb0 : (0:ℝ) < (b-1:ℕ) := by exact_mod_cast hc
    exact (Real.log_le_log hb0 (Nat.cast_le.mpr (by omega : b-1 ≤ b))).trans
      (L57_aux9 hn h.1).2.2.2.2.2
  have hlog := Real.log_mul ht0.ne' hk0.ne'
  rw [he] at hlog
  obtain ⟨_,_,_,hd,hd',_⟩ := L57_aux9 hn (show |t - g n| ≤ 5 by linarith)
  let v := t*Real.log n - t - Real.log k + 1 + Real.log (Hpoly (b-1) (zeta n k (b-1))) -
    t * Real.log (zeta n k (b-1))
  have hv : S n k (b-1) = (k:ℝ)*v := by
    unfold v S
    dsimp only
    linarith only [he,congrArg (fun x => x * Real.log n) he,
      congrArg (fun x => x * Real.log (zeta n k (b-1))) he]
  rw [hv,← mul_sub,abs_mul,abs_of_nonneg hk0.le]
  apply mul_le_mul_of_nonneg_left _ hk0.le
  unfold v
  rw [abs_le]
  constructor <;> linarith only [hu,hb,hs,hd,hd',hlog,hng,
    mul_nonneg (sub_nonneg.mpr h1) hd,congrArg (fun x => t * x) hlog,
    congrArg (fun x => t * x) hng]
theorem L57_aux18 (hn : cutoff ≤ n) (hk : 0 < k) (ht : (n:ℝ)/k ≤ 3 * L n) :
    100*(L n)^2 ≤ (k:ℝ) ∧ 2 ≤ k-1 ∧
    (n:ℝ)/(k-1:ℕ) ≤ (n:ℝ)/k + (1 / Real.sqrt (L n))/2 ∧
    powN n (4/5) ≤ k := by
  have hl := (L56_aux3 hn).1
  have hl0 : 0 < L n := by linarith
  have hs := (L57_aux8 hn).1
  have hs0 : 0 < Real.sqrt (L n) := by linarith
  have hs' : Real.sqrt (L n) ≤ L n := by
    linarith [(L57_aux8 hn).2.1,mul_le_mul_of_nonneg_left hs hs0.le]
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnk := (div_le_iff₀ hk0).mp ht
  have hk' : 100*(L n)^2 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_left _ hl0
    linarith only [hnk, (L57_aux10 hn).2,show 0 ≤ (L n)^3 by positivity]
  have h2 : 2 ≤ k-1 := by
    have : 3 ≤ (k:ℝ) := by linarith [mul_le_mul_of_nonneg_left hl hl0.le]
    have : 3 ≤ k := by exact_mod_cast this
    omega
  refine ⟨hk',h2,?_,?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,div_le_iff₀ (by
      have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith : 0 < (k:ℝ)-1)]
    have hm : (n:ℝ)/k ≤ 1 / Real.sqrt (L n) / 2 * ((k:ℝ)-1) := by
      apply le_of_mul_le_mul_left _ hs0
      have he := congrArg (fun x => x * ((k:ℝ)-1)) (mul_div_cancel₀ 1 hs0.ne')
      linarith only [he,mul_le_mul_of_nonneg_left ht hs0.le,
        mul_le_mul_of_nonneg_right hs' hl0.le,hk',hl,mul_le_mul_of_nonneg_left hl hl0.le]
    linarith only [hm,div_mul_cancel₀ (n:ℝ) hk0.ne']
  · apply le_of_mul_le_mul_left _ (show 0 < 3*L n by positivity)
    apply le_trans _ hnk
    have hu : 3*L n ≤ powN n (1/5) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (L56_aux1 hn).1
        (by norm_num : (1:ℝ)/100 ≤ 1/5))
      change 3*L n ≤ powN n (1/100)
      linarith [(L57_aux10 hn).1, pow_le_pow_right₀ (by linarith : 1 ≤ L n) (by decide : 1 ≤ 3)]
    apply le_trans (mul_le_mul_of_nonneg_right hu
      (show 0 ≤ powN n (4/5) by unfold powN; positivity))
    unfold powN
    rw [← Real.rpow_add (show 0 < (n:ℝ) by linarith [(L56_aux1 hn).1]),
      show (1/5:ℝ) + 4/5 = 1 by norm_num,Real.rpow_one]
theorem L57_aux19 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n)
    (hk : 0 < k) {t : ℝ} (ht : t = (n:ℝ)/k) (hw : |t - g n| ≤ 1 / Real.sqrt (L n)) :
    (t ≤ g n - (1 / Real.sqrt (L n))/2 → powN n (4/5) ≤ S n k (b-1)) ∧
    (g n + (1 / Real.sqrt (L n))/2 ≤ t → S n k (b-1) < powN n (4/5)) := by
  obtain ⟨hl,_,hg,hg',he⟩ := L56_aux3 hn
  obtain ⟨hs,hsq,_⟩ := L57_aux8 hn
  have hs0 : 0 < Real.sqrt (L n) := by linarith
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha := abs_le.mp hw
  have hu := abs_le.mp (L57_aux17 hn h cat hk ht (by linarith))
  have hb := (L57_aux18 hn hk (by linarith)).2.2.2
  have hm : Real.sqrt (L n) / 20 ≤
      (t-1) * ((1 / Real.sqrt (L n))/2) * Real.log 2 / 2 := by
    have ht' : L n / 2 ≤ t-1 := by linarith
    have hd : Real.sqrt (L n) / 4 ≤ (t-1) * ((1 / Real.sqrt (L n))/2) := by
      apply le_of_mul_le_mul_left _ hs0
      linarith only [congrArg (fun x => (t-1)*x) (mul_div_cancel₀ 1 hs0.ne'),ht',hsq]
    linarith only [mul_le_mul hd Real.log_two_gt_d9.le (by norm_num)
      (by linarith),hs]
  have ht' : 0 ≤ t-1 := by linarith
  have hp : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm' : (k:ℝ) * (Real.sqrt (L n) / 20) ≤
      k * ((t-1)*((1 / Real.sqrt (L n))/2)*Real.log 2/2) :=
    mul_le_mul_of_nonneg_left hm hk0.le
  constructor
  · intro hd
    have hx := mul_nonneg (mul_nonneg (mul_nonneg hk0.le ht') hp)
      (show 0 ≤ g n - t - (1 / Real.sqrt (L n))/2 by linarith)
    linarith only [hu,hx,hm',hb,hk0,mul_le_mul_of_nonneg_left hs hk0.le]
  · intro hd
    have hx := mul_nonneg (mul_nonneg (mul_nonneg hk0.le ht') hp)
      (show 0 ≤ t - g n - (1 / Real.sqrt (L n))/2 by linarith)
    have hn0 : 0 < (n:ℝ) := by linarith [(L56_aux1 hn).1]
    have hp' : 0 < powN n (4/5) := Real.rpow_pos_of_pos hn0 _
    linarith only [hu,hx,hm',hp',hk0,mul_le_mul_of_nonneg_left hs hk0.le]
theorem L57 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y) (cat : Catalog n) :
    ∃ k, kCross n b k := by
  obtain ⟨hl,_,hg,hg',he⟩ := L56_aux3 hn
  let e := 1 / Real.sqrt (L n)
  have he' : e ≤ 1/10000 := he
  have he0 : 0 < e := by
    have : 0 < L n := by linarith
    unfold e
    positivity
  have hn1 : 1 ≤ n := by exact_mod_cast (L56_aux1 hn).1
  have hex : ∃ j : ℕ, 2 ≤ j ∧ (n:ℝ)/j ≤ g n + e ∧
      ((n:ℝ)/j ≤ g n - e/2 ∨ powN n (4/5) ≤ S n j (b-1)) := by
    have hn2 : (2:ℝ) ≤ n := by
      linarith [(L57_aux10 hn).2,
        pow_le_pow_right₀ (by linarith : 1 ≤ L n) (by decide : 1 ≤ 3)]
    refine ⟨n,by exact_mod_cast hn2,?_⟩
    rw [div_self (by linarith : (n:ℝ) ≠ 0)]
    exact ⟨by linarith,Or.inl (by linarith)⟩
  let j := Nat.find hex
  obtain ⟨hj,hu,hd⟩ := Nat.find_spec hex
  change 2 ≤ j at hj
  have hj0 : 0 < j := by omega
  have hjn : j ≤ n := by
    apply Nat.find_min' hex
    rw [div_self (by linarith [(L56_aux1 hn).1] : (n:ℝ) ≠ 0)]
    refine ⟨?_,by linarith,Or.inl (by linarith)⟩
    have hn2 : (2:ℝ) ≤ n := by
      linarith [(L57_aux10 hn).2,
        pow_le_pow_right₀ (by linarith : 1 ≤ L n) (by decide : 1 ≤ 3)]
    exact_mod_cast hn2
  change (n:ℝ)/j ≤ g n + e at hu
  change (n:ℝ)/j ≤ g n - e/2 ∨ powN n (4/5) ≤ S n j (b-1) at hd
  obtain ⟨_,hj',hstep,_⟩ := L57_aux18 hn hj0 (by linarith)
  change (n:ℝ)/(j-1:ℕ) ≤ (n:ℝ)/j + e/2 at hstep
  have hmin := Nat.find_min hex (show j-1 < j by omega)
  have hlow : g n - e/2 < (n:ℝ)/(j-1:ℕ) := by
    by_contra! hh
    exact hmin ⟨hj',by linarith,Or.inl hh⟩
  have hw : |(n:ℝ)/j - g n| ≤ e := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨ha,hb⟩ := L57_aux19 hn h cat hj0 rfl hw
  have hs : powN n (4/5) ≤ S n j (b-1) := hd.elim ha id
  have hprev : (n:ℝ)/(j-1:ℕ) ≤ g n + e := by
    by_contra! hh
    exact (hb (show g n + e/2 ≤ (n:ℝ)/j by linarith)).not_ge hs
  have hlt : S n (j-1) (b-1) < powN n (4/5) :=
    lt_of_not_ge fun hh => hmin ⟨hj',hprev,Or.inr hh⟩
  have hm := L57_aux16 hn h cat (show 0 < j-1 by omega) (show j-1 ≤ j by omega)
    (by constructor <;> linarith) (by constructor <;> linarith) (by omega) (le_rfl : n ≤ n)
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hm
  refine ⟨j,⟨hj,hjn,hw⟩,hs,?_⟩
  linarith only [hm,hlt,mul_le_mul_of_nonneg_left (show 31 ≤ L n by linarith) (sq_nonneg (L n))]
theorem L58_aux10 {R : Block n} {P : Fam n} {K c : ℕ} (hP : P ∈ bins R (K+1) c)
    {U : Block n} (hu : U ∈ P) : P.erase U ∈ bins (R \ U) K c := by
  obtain ⟨_,hd,he,hk,hs⟩ := Finset.mem_filter.mp hP
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ hv _ hw => hd (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hw).2,
    ?_,by rw [Finset.card_erase_of_mem hu,hk]; omega,
    fun V hv => hs V (Finset.mem_erase.mp hv).2⟩
  rw [← he]
  ext x
  constructor
  · intro hx
    obtain ⟨V,hv,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨V,hv,hx⟩,
      Finset.disjoint_left.mp (hd hv hu hne) hx⟩
  · intro hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨V,hv,hxV⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨V,Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hxV,hv⟩,hxV⟩
theorem L58_aux11 {G : Graph n} {P : Fam n} {R U : Block n} {c : ℕ}
    (hP : P ∈ bins R k c) (hp : proper G P) (hd : Disjoint U R)
    (hs : 1 ≤ U.card ∧ U.card ≤ c) (hu : indep G U) :
    insert U P ∈ bins (U ∪ R) (k+1) c ∧ proper G (insert U P) := by
  obtain ⟨_,hd',he,hk,hsize⟩ := Finset.mem_filter.mp hP
  have hsub (V) (hv : V ∈ P) : V ⊆ R := by
    rw [← he]
    exact fun x hx => Finset.mem_biUnion.mpr ⟨V,hv,hx⟩
  have hnot : U ∉ P := by
    intro h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs.1
    exact Finset.disjoint_left.mp hd hx (hsub U h hx)
  have hd'' : disj (insert U P) := by
    unfold disj
    rw [Finset.coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hd',fun V hv _ => hd.mono_right (hsub _ hv)⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd'',?_,
    by rw [Finset.card_insert_of_notMem hnot,hk],?_⟩,?_⟩
  · unfold unionV at he ⊢
    rw [Finset.biUnion_insert,he]
    rfl
  · intro V hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hs
    exact hsize _ hv
  · intro V hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hu
    exact hp _ hv
theorem L58_aux28 {R : Block n} {P : Fam n} {K c : ℕ} (hP : P ∈ bins R K c) (a : ℝ) :
    (K:ℝ)*a = ∑ i ∈ Finset.Icc 1 c, ∑ U ∈ R.powersetCard i, if U ∈ P then a else 0 := by
  obtain ⟨_,_,he,hk,hs⟩ := Finset.mem_filter.mp hP
  have hh : ∀ U ∈ P, U.card ∈ Finset.Icc 1 c := fun U hU => Finset.mem_Icc.mpr (hs U hU)
  calc
    _ = ∑ _U ∈ P, a := by rw [Finset.sum_const,nsmul_eq_mul,hk]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hh]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have hh' : P.filter (fun U => U.card = i) =
          (R.powersetCard i).filter (fun U => U ∈ P) := by
        ext U
        simp only [Finset.mem_filter,Finset.mem_powersetCard]
        constructor
        · rintro ⟨hu,hi⟩
          refine ⟨⟨?_,hi⟩,hu⟩
          rw [← he]
          exact fun x hx => Finset.mem_biUnion.mpr ⟨U,hu,hx⟩
        exact fun h => ⟨h.2,h.1.2⟩
      rw [hh']
section
open Finset Real
variable {P Q:Fam n}{U R:Block n}{i j c m M K:ℕ}{t z w:ℝ}{B:Finset (Fam n)}{s:Profile}
lemma L58_s1:0<log 2:=log_pos (by norm_num)
lemma L58_s2{a b c:ℝ}(p:a<=b)(q:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right p q
lemma L58_s3{a b c:ℝ}(p:a<=b)(q:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left p q
lemma L58_s4{x y:ℝ}(a:0<x)(b:0<y):x*(log y-log x)<=y-x:=by
 have h:=log_le_sub_one_of_pos (div_pos b a);rw[log_div b.ne' a.ne'] at h
 have l:=L58_s3 h a.le;rwa [mul_sub x (y/x),mul_div_cancel₀ _ a.ne',mul_one] at l
lemma L58_s5(i:ℕ)(a:1<=i):(i:ℝ)*log i-i+1<=log i.factorial∧log i.factorial<=i*log i-i+1+log i:=by
 induction i,a using Nat.le_induction with
 | base=>norm_num
 | succ i a ih=>
  have h:(0:ℝ)< i:=mod_cast a;have u:=L58_s4 h (show (0:ℝ)< i+1 by positivity)
  have v:=L58_s4 (show (0:ℝ)< i+1 by positivity) h
  rw[Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul (by positivity) (by positivity)]
  constructor<;>linarith
lemma L58_s6(h:0<z)(i:ℕ):0<wt z i∧log (wt z i)=i*log z-(i:ℝ)*((i:ℝ)-1)/2*log 2-log i.factorial:=by
 unfold wt d
 refine ⟨by positivity,?_⟩
 rw[log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_rpow (by norm_num),Nat.cast_choose_two];ring
lemma L58_s7(a:1<=c)(h:0<z):0<Hpoly c z:=sum_pos (fun i _=>(L58_s6 h i).1) ⟨1,mem_Icc.mpr ⟨le_rfl,a⟩⟩
lemma L58_s8(d:1<=c)(h:Saddle n k c z)(g:t=(n:ℝ)/k)(f:0<w):log (Hpoly c z)+t*(log w-log z)<=log (Hpoly c w):=by
 have a:=L58_s7 d h.1
 have b:=L58_s7 d f
 let x:=log w-log z
 have e:(∑ i∈Icc 1 c,(i:ℝ)*wt z i)=t*Hpoly c z:=by
  have u:=h.2;unfold distSize at u;simp_rw[<-mul_div_assoc] at u;rw[<-sum_div,<-g,div_eq_iff a.ne'] at u;exact u
 rw[le_log_iff_exp_le b,exp_add,exp_log a];apply le_of_mul_le_mul_right _ (exp_pos (-t*x))
 rw[mul_assoc,<-exp_add,show t*(log w-log z)+-t*x=0 by unfold x;ring,exp_zero,mul_one]
 have p (i:ℕ)(_hi:i∈Icc 1 c):(i:ℝ)*wt z i*x-wt z i*(t*x)+wt z i<=wt w i*exp (-t*x):=by
  have u:=L58_s6 h.1 i;have v:=L58_s6 f i
  have l:=L58_s3 (add_one_le_exp ((i:ℝ)*x-t*x)) u.1.le
  convert l using 1
  ·ring
  ·rw[<-exp_log (mul_pos v.1 (exp_pos (-t*x))),<-exp_log (mul_pos u.1 (exp_pos ((i:ℝ)*x-t*x)))]
   congr 1
   rw[log_mul v.1.ne' (by positivity),log_mul u.1.ne' (by positivity),log_exp,log_exp,u.2,v.2];unfold x;ring
 have l:=sum_le_sum p;rw[sum_add_distrib,sum_sub_distrib,<-sum_mul,<-sum_mul,<-sum_mul,e] at l;unfold Hpoly at *;linarith only[l]
lemma L58_s9(e:1<=c)(h:Saddle n k c z)(f:t=(n:ℝ)/k)(p:0<t):log (Hpoly c z)-t*log z<=-(t*(t-1)/2*log 2)-(t*log t-t)+log c:=by
 let x:=(t-1/2)*log 2+log t
 let b:=t^2/2*log 2+t
 have u:=L58_s8 e h f (exp_pos x);rw[log_exp] at u
 have l:0<(c:ℝ):=mod_cast e
 have v:Hpoly c (exp x)<=c*exp b:=by
  have q(i:ℕ)(g:i∈Icc 1 c):wt (exp x) i<=exp b:=by
   obtain ⟨a,d⟩:=L58_s6 (exp_pos x) i;rw[<-log_le_iff_le_exp a,d,log_exp]
   have r:=(mem_Icc.mp g).1;have s:(0:ℝ)< i:=mod_cast r;unfold b x;linarith only[L58_s4 s p,(L58_s5 i r).1,mul_nonneg (sq_nonneg ((i:ℝ)-t)) L58_s1.le]
  simpa[Hpoly,Nat.card_Icc] using sum_le_sum q
 have a:=log_le_log (L58_s7 e (exp_pos x)) v;rw[log_mul l.ne' (by positivity),log_exp] at a;unfold b at a;unfold x at u;linarith only[a,u]
lemma L58_s10{G:Graph n}(g:P∈bins (univ:Block n) k c)(h:proper G P):chi G<=k:=by
 obtain ⟨_,_,i,j,_⟩:=mem_filter.mp g
 have a (x:Fin n):∃ U:↥P,x∈U.val:=by
  obtain ⟨U,l,m⟩:=mem_biUnion.mp (show x∈unionV P by rw[i];exact mem_univ _)
  exact ⟨⟨U,l⟩,m⟩
 choose f d using a
 let e:=Fintype.equivFin ↥P
 have o:G.Colorable (Fintype.card ↥P):=by
  refine ⟨SimpleGraph.Coloring.mk (fun x=>e (f x)) ?_⟩;intro u v p q;have b:f u=f v:=e.injective q;exact h _ (f v).property u (b ▸ d u) v (d v) p
 have r:=ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_le_iff_colorable.mpr o) (by simp);simpa[chi,j] using r
lemma L58_s11(G:Graph n) (u v:Fin n):indep G {u,v}↔¬G.Adj u v:=by
 constructor
 ·intro h
  exact h u (by simp) v (by simp)
 intro h x b y c a;simp only[mem_insert,mem_singleton] at b c
 rcases b with rfl|rfl<;>rcases c with rfl|rfl
 ·exact a.ne rfl
 ·exact h a
 ·exact h a.symm
 ·exact a.ne rfl
lemma L58_s12(U:Block n)(c:#U=2):∃ F:Graph n->Graph n,(∀ G,F (F G)=G)∧(∀ G,indep (F G) U↔¬indep G U)∧(∀ G (V:Block n),#V=2->V≠U->(indep (F G) V↔indep G V)):=by
 let F:Graph n->Graph n:=fun G=>
  {Adj:=fun x y=>x≠y∧(if ({x,y}:Block n)=U then ¬G.Adj x y else G.Adj x y)
   symm:=by
    constructor
    intro x y h
    refine ⟨h.1.symm,?_⟩;rw[pair_comm,G.adj_comm];exact h.2
   loopless:=by
    constructor
    exact fun x h=>h.1 rfl}
 refine ⟨F,?_,?_,?_⟩
 ·intro G
  ext x y
  by_cases b:x=y
  ·subst x
   simp[F]
  by_cases h:({x,y}:Block n)=U<;>simp[F,b,h]
 ·intro G
  obtain ⟨x,y,a,b⟩:=card_eq_two.mp c;rw[b,L58_s11,L58_s11];simp[F,b,a]
 ·intro G V d e
  obtain ⟨x,y,a,rfl⟩:=card_eq_two.mp d;rw[L58_s11,L58_s11];simp[F,e,a]
lemma L58_s13(T:Fam n)(c:∀ U∈T,#U=2):(2:ℝ)^#T*num (allG n) (fun G=>proper G T)=(#(allG n):ℝ):=by
 induction T using Finset.induction_on with
 | empty=>simp[num,proper]
 | @insert U T e ih=>
  have a (V)(b:V∈T):#V=2:=c _ (mem_insert.mpr (Or.inr b))
  obtain ⟨F,d,f,g⟩:=L58_s12 U (c _ (mem_insert.mpr (Or.inl rfl)))
  have h (G):proper (F G) T↔proper G T:=by
   unfold proper
   exact forall_congr' (fun V=>forall_congr' (fun b=>
    g G V (a V b) (by rintro rfl;contradiction)))
  let W:=fun G=>if proper G (insert U T) then (1:ℝ) else 0
  have i (G:Graph n):proper G (insert U T)↔indep G U∧proper G T:=by
   simp[proper]
  have j:(∑ G∈allG n,W G)=∑ G∈allG n,W (F G):=by
   symm
   exact Fintype.sum_bijective F (Function.Involutive.bijective d) (fun G=>W (F G)) W (fun _=>rfl)
  have l:2*num (allG n) (fun G=>proper G (insert U T))=num (allG n) (fun G=>proper G T):=by
   rw[L7,L7]
   change 2*(∑ G∈allG n,W G)=_;rw[two_mul]
   conv_lhs=>rhs;rw[j]
   rw[<-sum_add_distrib];apply sum_congr rfl;intro G _
   by_cases m:indep G U<;>by_cases o:proper G T<;>
    simp[W,i,h,f,m,o]
  rw[card_insert_of_notMem e,pow_succ,mul_assoc,l,ih a]
lemma L58_s14(G:Graph n)(P:Fam n):proper G (inside P)↔proper G P:=by
 constructor
 ·intro a U b x c y d e
  have g:({x,y}:Block n)∈inside P:=by
   apply mem_biUnion.mpr;exact ⟨U,b,mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨c,singleton_subset_iff.mpr d⟩,card_pair e.ne⟩⟩
  exact (L58_s11 G x y).mp (a _ g) e
 ·intro a V h x c y d
  obtain ⟨U,b,i⟩:=mem_biUnion.mp h;have f:=(mem_powersetCard.mp i).1;exact a U b x (f c) y (f d)
lemma L58_s15(P Q:Fam n):let w:=fun (G:Graph n)(A:Fam n)=> if proper G A then (2:ℝ)^#(inside A) else 0;(∑ G∈allG n,w G P*w G Q)=
   (#(allG n):ℝ)*(2:ℝ)^#(inside P∩inside Q):=by
 intro w
 have b (A:Fam n):∀ U∈inside A,#U=2:=by
  intro U a;obtain ⟨_,_,e⟩:=mem_biUnion.mp a;exact (mem_powersetCard.mp e).2
 have f:=L58_s13 (inside P∪inside Q) (by
  intro U a;exact (mem_union.mp a).elim (b P U) (b Q U))
 rw[<-f,L7,mul_sum,sum_mul];apply sum_congr rfl;intro G _
 have h:proper G (inside P∪inside Q)↔proper G P∧proper G Q:=by
  rw[<-L58_s14 G P,<-L58_s14 G Q];simp[proper,or_imp,forall_and]
 by_cases c:proper G P
 ·by_cases d:proper G Q
  ·simp only[w,h,c,d,and_self,if_true,mul_one]
   rw[<-pow_add,<-pow_add,card_union_add_card_inter]
  simp[w,h,d]
 simp[w,h,c]
lemma L58_s16{C:Finset (Fam n)}(b:C.Nonempty)(l:C⊆bins (univ:Block n) j c){B:ℝ}(d:∀ P∈C,(∑ Q∈C,(2:ℝ)^#(inside P∩inside Q))<=(#C:ℝ)*B):
  1<=pr n (fun G=>chi G<=j)*B:=by
 let W (G:Graph n)(P:Fam n):=if proper G P then (2:ℝ)^#(inside P) else 0
 let Z (G:Graph n):=∑ P∈C,W G P
 have m:(∑ G∈allG n,Z G)=(#C:ℝ)*(#(allG n):ℝ):=by
  unfold Z;rw[sum_comm,<-nsmul_eq_mul,<-sum_const];apply sum_congr rfl;intro P _;simpa[W,inside,proper] using L58_s15 P ∅
 have f:(∑ G∈allG n,Z G^2)<=(#(allG n):ℝ)*(#C:ℝ)^2*B:=by
  unfold Z;simp_rw[pow_two,sum_mul_sum];rw[sum_comm]
  trans ∑ _P∈C,(#(allG n):ℝ)*((#C:ℝ)*B)
  ·apply sum_le_sum
   intro P g;rw[sum_comm]
   refine le_trans ?_ (L58_s3 (d P g) (by positivity:(0:ℝ)<=#(allG n)));rw[mul_sum];exact (sum_congr rfl (fun Q _=>L58_s15 P Q)).le
  rw[sum_const,nsmul_eq_mul];exact le_of_eq (by ring)
 let I:=fun G:Graph n=>if chi G<=j then (1:ℝ) else 0
 have q:(∑ G∈allG n,I G*Z G)=∑ G∈allG n,Z G:=by
  apply sum_congr rfl;intro G _
  by_cases h:chi G<=j
  ·simp[I,h]
  have e:Z G=0:=by
   apply sum_eq_zero;intro P g;exact if_neg (fun r=>h (L58_s10 (l g) r))
  rw[e,mul_zero]
 have i:(∑ G∈allG n,I G^2)=num (allG n) (fun G=>chi G<=j):=by
  rw[L7];apply sum_congr rfl;intro G _
  by_cases h:chi G<=j<;>simp[I,h]
 have a:=sum_mul_sq_le_sq_mul_sq (allG n) I Z;rw[q,m,i] at a
 have s:=a.trans (L58_s3 f (show 0<=num (allG n) (fun G=>chi G<=j) by unfold num;positivity))
 have t:0<(#(allG n):ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨⊥,mem_univ _⟩)
 have u:0<(#C:ℝ):=Nat.cast_pos.mpr (card_pos.mpr b)
 change 1<=num (allG n) (fun G=>chi G<=j)/(#(allG n):ℝ)*B;rw[div_mul_eq_mul_div,le_div_iff₀ t]
 apply le_of_mul_le_mul_left _ (show 0<(#C:ℝ)^2*(#(allG n):ℝ) by positivity)
 linarith only[s]
lemma L58_s17(d:disj P)(h:H⊆P):unionV (P\H)=unionV P\unionV H:=by
 ext x;simp only[unionV,mem_biUnion,id,Finset.mem_sdiff]
 constructor
 ·rintro ⟨U,⟨a,b⟩,c⟩
  refine ⟨⟨U,a,c⟩,?_⟩
  rintro ⟨V,e,f⟩
  exact disjoint_left.mp (d a (h e) (by rintro rfl;contradiction)) c f
 rintro ⟨⟨U,a,b⟩,e⟩
 exact ⟨U,⟨a,fun u=>e ⟨U,u,b⟩⟩,b⟩
lemma L58_s18(h:P∈bins R (K+1) c)(f:U∈P):P.erase U∈bins (R\U) K c:=by
 obtain ⟨_,g,i,j,l⟩:=mem_filter.mp h
 refine mem_filter.mpr ⟨mem_univ _,fun _ a _ m=>g (mem_erase.mp a).2 (mem_erase.mp m).2,?_,by rw[card_erase_of_mem f,j];omega,fun V a=>l V (mem_erase.mp a).2⟩
 rw[<-i,<-sdiff_singleton_eq_erase,L58_s17 g (singleton_subset_iff.mpr f)];simp[unionV]
lemma L58_s19(o:P∈bins R k c)(l:Disjoint U R)(m:1<=#U∧#U<=c):U∉P∧insert U P∈bins (U∪R) (k+1) c:=by
 obtain ⟨_,i,j,p,b⟩:=mem_filter.mp o
 have a (V)(d:V∈P):V⊆R:=by
  rw[<-j];exact fun x g=>mem_biUnion.mpr ⟨V,d,g⟩
 have e:U∉P:=by
  intro h;obtain ⟨x,g⟩:=card_pos.mp m.1;exact disjoint_left.mp l g (a U h g)
 have f:disj (insert U P):=by
  unfold disj;rw[coe_insert,Set.pairwise_insert_of_symm];exact ⟨i,fun V d _=>l.mono_right (a _ d)⟩
 refine ⟨e,mem_filter.mpr ⟨mem_univ _,f,?_,by rw[card_insert_of_notMem e,p],?_⟩⟩
 ·unfold unionV at j ⊢
  rw[biUnion_insert,j];rfl
 ·intro V d
  rcases mem_insert.mp d with rfl|d
  ·exact m
  exact b _ d
lemma L58_s20(o:i∈Icc 1 c)(d:U∈R.powersetCard i)(p:∀ j∈Icc 1 c,r j=s j+if i=j then 1 else 0):
  ((shapes R (K+1) c r).filter (fun P=>U∈P)).card=#(shapes (R\U) K c s):=by
 obtain ⟨v,g⟩:=mem_powersetCard.mp d
 have q (P)(a:P∈shapes (R\U) K c s):U∉P∧insert U P∈bins R (K+1) c:=by
  simp only[shapes,mem_filter] at a
  have m:=L58_s19 a.1 (U:=U) (disjoint_left.mpr fun _ x y=>(mem_sdiff.mp y).2 x) (by rw[g];exact mem_Icc.mp o)
  rwa[union_sdiff_of_subset v] at m
 have t (P:Fam n)(f:U∉P)(j:ℕ):((insert U P).filter (fun V=>V.card=j)).card=(P.filter (fun V=>V.card=j)).card+if i=j then 1 else 0:=by
  rw[filter_insert,g]
  split
  ·rw[card_insert_of_notMem (fun h=>f (mem_filter.mp h).1)]
  simp
 refine card_bij' (fun P _=>P.erase U) (fun P _=>insert U P) ?_ ?_ ?_ ?_
 ·intro P a
  obtain ⟨a,d⟩:=mem_filter.mp a;simp only[shapes,mem_filter] at a ⊢
  refine ⟨L58_s18 a.1 d,?_⟩;intro j b;have w:=t (P.erase U) (notMem_erase _ _) j
  rw[insert_erase d,a.2 j b,p _ b] at w;exact (Nat.add_right_cancel w).symm
 ·intro P a
  obtain ⟨l,u⟩:=q P a;simp only[shapes,mem_filter] at a ⊢
  refine ⟨⟨u,?_⟩,mem_insert.mpr (Or.inl rfl)⟩;intro j b;rw[t _ l,a.2 _ b,p j b]
 ·intro P a
  exact insert_erase (mem_filter.mp a).2
 ·intro P a
  exact erase_insert (q P a).1
lemma L58_s21(e:unionV P=R)(i:ℕ):(R.powersetCard i).filter (fun U=>U∈P)=P.filter (fun U=>#U=i):=by
 subst R;ext U;simp only[mem_filter,mem_powersetCard];exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨fun _ a=>mem_biUnion.mpr ⟨U,h.1,a⟩,h.2⟩,h.1⟩⟩
lemma L58_s22(b:i∈Icc 1 c)(d:∀ j∈Icc 1 c,r j=s j+if i=j then 1 else 0):(shapes R (K+1) c r).card*r i=∑ U∈R.powersetCard i,#(shapes (R\U) K c s):=by
 let C:=shapes R (K+1) c r
 have e (P:Fam n)(a:P∈C):(∑ U∈R.powersetCard i,if U∈P then 1 else 0)=r i:=by
  simp only[C,shapes,bins,mem_filter] at a;rw[<-sum_filter,L58_s21 a.1.2.2.1];simpa using a.2 i b
 calc
  _=∑ P∈C,∑ U∈R.powersetCard i,if U∈P then 1 else 0:=by
   rw[sum_congr rfl e];simp[C]
  _=_:=by
   rw[sum_comm];apply sum_congr rfl;intro U f;rw[<-sum_filter];simpa[C] using L58_s20 (K:=K) b f d
lemma L58_s23(a:i∈Icc 1 c)(b:i<=m)(d:∀ j∈Icc 1 c,r j=s j+if i=j then 1 else 0):multiplicity m c r*r i=(m.choose i:ℝ)*multiplicity (m-i) c s:=by
 let f:=fun (t:Profile)(j:ℕ)=>(j.factorial:ℝ)^t j*(t j).factorial
 have g:(∏ j∈Icc 1 c,f r j)=(∏ j∈Icc 1 c,f s j)*((i.factorial:ℝ)*r i):=by
  have l:(∏ j∈Icc 1 c,if i=j then (i.factorial:ℝ)*r i else 1)=(i.factorial:ℝ)*r i:=by rw[prod_ite_eq,if_pos a]
  rw[<-l,<-prod_mul_distrib];apply prod_congr rfl;intro j o
  by_cases h:i=j
  ·subst j
   have e:r i=s i+1:=by simpa using d i a
   unfold f;rw[if_pos rfl,e,pow_succ,Nat.factorial_succ,Nat.cast_mul];ring
  have e:r j=s j:=by simpa[h] using d j o
  simp[f,h,e]
 have p:(0:ℝ)<r i:=Nat.cast_pos.mpr (by have:=d i a;simp at this;omega)
 have q:0<(∏ j∈Icc 1 c,f s j):=prod_pos (by intro j _;unfold f;positivity);unfold multiplicity
 change (m.factorial:ℝ)/(∏ j∈Icc 1 c,f r j)*(r i:ℝ)=(m.choose i:ℝ)*(((m-i).factorial:ℝ)/(∏ j∈Icc 1 c,f s j));rw[g,Nat.cast_choose ℝ b];field_simp
set_option maxHeartbeats 600000 in
lemma L58_s24(m:∑ i∈Icc 1 c,r i=K)(o:∑ i∈Icc 1 c,i*r i=#R):(#(shapes R K c r):ℝ)=multiplicity #R c r:=by
 induction K generalizing R r with
 | zero=>
  have f:=(sum_eq_zero_iff_of_nonneg (fun i _=>Nat.zero_le (r i))).mp m
  have a:R=∅:=card_eq_zero.mp (o.symm.trans (sum_eq_zero (fun i b=>by rw[f _ b,mul_zero])))
  subst R
  have p:shapes (∅:Block n) 0 c r={∅}:=by
   ext P;rw[mem_singleton]
   constructor
   ·intro h
    simp only[shapes,bins,mem_filter] at h;exact card_eq_zero.mp h.1.2.2.2.1
   rintro rfl
   simp only[shapes,bins,mem_filter];exact ⟨⟨mem_univ _,by simp[disj],by simp[unionV],rfl,by simp⟩,fun i b=>by simp[f i b]⟩
  have d:(∏ i∈Icc 1 c,(i.factorial:ℝ)^r i*(r i).factorial)=1:=prod_eq_one fun i b=>by simp[f i b]
  simp[p,multiplicity,d]
 | succ K ih=>
  obtain ⟨i,b,g⟩:=exists_ne_zero_of_sum_ne_zero (show ∑ i∈Icc 1 c,r i≠0 by omega)
  let s:Profile:=fun j=>r j-if i=j then 1 else 0
  have e (j)(_:j∈Icc 1 c):r j=s j+if i=j then 1 else 0:=by
   unfold s
   by_cases a:i=j
   ·subst j
    simp;omega
   simp[a]
  have l:(∑ j∈Icc 1 c,s j)=K:=by
   have a:=sum_congr rfl e;rw[sum_add_distrib,sum_ite_eq,if_pos b,m] at a;omega
  have q:(∑ j∈Icc 1 c,j*s j)+i=#R:=by
   have a:(∑ j∈Icc 1 c,j*r j)=∑ j∈Icc 1 c,(j*s j+if i=j then j else 0):=by
    apply sum_congr rfl;intro j t;rw[e j t,mul_add]
    split<;>simp
   rw[sum_add_distrib,sum_ite_eq,if_pos b,o] at a;exact a.symm
  apply (mul_right_cancel₀ (show (r i:ℝ)≠0 by exact_mod_cast g))
  rw[<-Nat.cast_mul,L58_s22 b e,L58_s23 b (by omega:i<=#R) e,Nat.cast_sum]
  trans ∑ _U∈R.powersetCard i,multiplicity (#R-i) c s
  ·apply sum_congr rfl
   intro U u;obtain ⟨v,w⟩:=mem_powersetCard.mp u
   have a:=card_sdiff_of_subset v;rw[w] at a;exact (ih l (show (∑ j∈Icc 1 c,j*s j)=#(R\U) by omega)).trans (by rw[a])
  rw[sum_const,nsmul_eq_mul,card_powersetCard]
lemma L58_s25{α β:Type}{A:Finset α}{B:Finset β} {f:α->ℝ}{g:β->ℝ}(i:α->β)(c:∀ x∈A,i x∈B)(d:Set.InjOn i ↑A)(e:∀ x∈B,0<=g x)(a:∀ x∈A,f x<=g (i x)):
  ∑ x∈A,f x<=∑ y∈B,g y:=by
 have h:A.image i⊆B:=by
  intro x b;obtain ⟨y,j,rfl⟩:=mem_image.mp b;exact c _ j
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun x b _=>e x b));rw[sum_image d];exact sum_le_sum a
lemma L58_s26(i:disj P)(j:U∈P)(V:Block n):(inside P∩pairs V).card<=(#(V∩U)).choose 2+(inside P∩pairs (V\U)).card:=by
 have b:inside P∩pairs V⊆pairs (V∩U)∪(inside P∩pairs (V\U)):=by
  intro e l;obtain ⟨m,o⟩:=mem_inter.mp l
  obtain ⟨W,g,c⟩:=mem_biUnion.mp m;have a:=(mem_powersetCard.mp c).1
  obtain ⟨d,h⟩:=mem_powersetCard.mp o;apply mem_union.mpr
  by_cases p:W=U
  ·subst W
   exact Or.inl (mem_powersetCard.mpr ⟨fun x f=>mem_inter.mpr ⟨d f,a f⟩,h⟩)
  refine Or.inr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨W,g,c⟩,mem_powersetCard.mpr ⟨?_,h⟩⟩)
  exact fun x f=>mem_sdiff.mpr ⟨d f,disjoint_left.mp (i g j p) (a f)⟩
 simpa only[pairs,card_powersetCard] using (card_le_card b).trans (card_union_le _ _)
lemma L58_s27(b:disj P)(c:U∈P)(V:Block n):(#(inside P∩pairs V):ℝ)<=d #V-(#(V∩U):ℝ)*#(V\U):=by
 have e:#(V\U)+#(V∩U)=#V:=card_sdiff_add_card_inter _ _
 have f:d #(V∩U)+d #(V\U)=d #V-(#(V∩U):ℝ)*#(V\U):=by
  unfold d;rw[<-e,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_add];ring
 rw[<-f]
 have a:=card_le_card (show inside P∩pairs (V\U)⊆pairs (V\U) from inter_subset_right);rw[pairs,card_powersetCard] at a;unfold d;rw[<-Nat.cast_add]
 exact Nat.cast_le.mpr ((L58_s26 b c V).trans (Nat.add_le_add (le_refl _) a))
lemma L58_s28(p:disj P)(q:U∈P)(x:Fin n) (i a:ℕ)(H:a<=i) {B:Fam n}(l:∀ V∈B,V⊆R∧#V=i+1∧x∈V∩U∧(V∩U).card=a+1∧∀ W∈P,(#(V∩W):ℝ)<=14/10*L n)(r:0<t)
  (e:let A:=(R.powersetCard (i-a)).filter (fun V=>∀ W∈P,(#(V∩W):ℝ)<=14/10*L n);(∑ V∈A,exp (t*#(inside P∩pairs V)))<=
    ((#R:ℝ)+#R*powN n (-55/100))^(i-a)/(i-a).factorial):
  (∑ V∈B,exp (t*#(inside P∩pairs V)))<=(#U:ℝ)^a*exp (t*d (a+1))*(((#R:ℝ)+#R*powN n (-55/100))^(i-a)/(i-a).factorial):=by
 let A:=(R.powersetCard (i-a)).filter (fun V=> ∀ W∈P,(#(V∩W):ℝ)<=14/10*L n)
 let D:=U.powersetCard a
 let F:=fun V:Block n=>((V∩U).erase x,V\U)
 let g:=fun w:Block n × Block n=>exp (t*d (a+1))*exp (t*#(inside P∩pairs w.2))
 have f (V)(b:V∈B):F V∈D×ˢA:=by
  obtain ⟨s,I,u,c,v⟩:=l V b
  refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
  ·exact fun y h=>(mem_inter.mp (mem_erase.mp h).2).2
  ·change #((V∩U).erase x)=a
   rw[card_erase_of_mem u,c];omega
  ·exact fun y h=>s (mem_sdiff.mp h).1
  ·change #(V\U)=i-a
   have:=card_sdiff_add_card_inter V U
   omega
  ·intro W m
   refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (v W m);intro y h;obtain ⟨z,C⟩:=mem_inter.mp h;exact mem_inter.mpr ⟨(mem_sdiff.mp z).1,C⟩
 have j:Set.InjOn F ↑B:=by
  have c (V)(b:V∈B):(F V).2∪insert x (F V).1=V:=by
   unfold F
   dsimp only;rw[insert_erase (l V b).2.2.1,sdiff_union_inter]
  intro V b W m o;rw[<-c _ b,o,c _ m]
 trans ∑ w∈D×ˢA,g w
 ·refine L58_s25 F f j (fun _ _=>by unfold g;positivity) ?_
  intro V b;have c:=L58_s26 p q V;rw[(l _ b).2.2.2.1] at c;unfold g F d
  rw[<-exp_add,exp_le_exp,<-mul_add,<-Nat.cast_add];exact L58_s3 (Nat.cast_le.mpr c) r.le
 rw[sum_product];unfold g;simp only[sum_const,nsmul_eq_mul,<-mul_sum]
 have E:(#D:ℝ)<=(#U:ℝ)^a:=by
  unfold D;rw[card_powersetCard]
  exact_mod_cast Nat.choose_le_pow #U a
 rw[<-mul_assoc];exact mul_le_mul (L58_s2 E (exp_pos _).le) e (sum_nonneg fun _ _=>(exp_pos _).le) (by positivity)
lemma L58_s29(Q:Fam n) (f o:Block n->ℝ)(h:∀ V,0<=f V)(i:∀ V,0<=o V){a d e:ℝ}(j:(#Q:ℝ)*d<=e+((#Q:ℝ)-1)*a):(#Q:ℝ)*(∏ V∈Q,f V*exp (d*o V))<=
   ∑ V∈Q,f V*exp (e*o V)*(∏ W∈Q.erase V,f W*exp (a*o W)):=by
 let X:=∑ V∈Q,o V
 have l:0<=X:=sum_nonneg (fun _ _=>i _)
 let F:=∏ V∈Q,f V
 have m:0<=F:=prod_nonneg (fun _ _=>h _)
 have p:(#Q:ℝ)<=∑ V∈Q,exp (e*o V+a*(X-o V)-d*X):=by
  refine le_trans ?_ (sum_le_sum (fun V _=>add_one_le_exp _))
  rw[sum_add_distrib,sum_sub_distrib,sum_add_distrib,<-mul_sum,<-mul_sum,sum_sub_distrib,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  unfold X at *;linarith only[L58_s2 j l]
 have c:=L58_s2 p (mul_nonneg m (exp_pos (d*X)).le);rw[sum_mul] at c;rw[prod_mul_distrib,<-exp_sum,<-mul_sum]
 refine c.trans_eq (sum_congr rfl ?_);intro V g
 have b:∑ W∈Q.erase V,o W=X-o V:=by
  unfold X;linarith only[sum_erase_add Q o g]
 have q:F=(∏ W∈Q.erase V,f W)*f V:=(prod_erase_mul Q f g).symm;rw[prod_mul_distrib,<-exp_sum,<-mul_sum,b,q,exp_sub,exp_add];field_simp
lemma L58_s30(e:P∈bins R K c):K<=#R∧#R<=K*c∧(∑ V∈P,#V)=#R:=by
 obtain ⟨_,i,j,b,d⟩:=mem_filter.mp e
 have a:(∑ V∈P,#V)=#R:=by
  rw[<-j];exact (card_biUnion (show (P:Set (Block n)).PairwiseDisjoint id from i)).symm
 have l:=sum_le_sum (s:=P) (f:=fun _=>1) (g:=fun V=>#V) (fun U h=>(d U h).1)
 have m:=sum_le_sum (s:=P) (f:=fun V=>#V) (g:=fun _=>c) (fun U h=>(d U h).2);exact ⟨by simpa[a,b] using l,by simpa[a,b] using m,a⟩
lemma L58_s31(f g:Block n->ℝ)(b:∀ U,0<=f U)(d:∀ U,0<=g U)(U:Block n):(∑ P∈bins R (K+1) c,if U∈P then f U*(∏ V∈P.erase U,g V) else 0)<=
   f U*∑ P∈bins (R\U) K c,∏ V∈P,g V:=by
 rw[<-sum_filter,mul_sum];apply L58_s25 (fun P=>P.erase U)
 ·intro P a
  exact L58_s18 (mem_filter.mp a).1 (mem_filter.mp a).2
 ·intro P a Q e h
  have i:=insert_erase (mem_filter.mp a).2;have j:=insert_erase (mem_filter.mp e).2;exact i.symm.trans ((congrArg (insert U) h).trans j)
 ·exact fun P _=>mul_nonneg (b U) (prod_nonneg (fun _ _=>d _))
 exact fun _ _=>le_rfl
set_option maxHeartbeats 800000 in
lemma L58_s32(c:ℕ)(F:ℕ->ℝ)(w:∀ i,0<=F i) (f o:Block n->ℝ)(x:∀ V,0<=f V)(z:∀ V,0<=o V) (d e:ℕ->ℝ)(A:∀ k:ℕ,((k:ℝ)+1)*d (k+1)<=e (k+1)+k*d k)
  (b:∀ (R:Block n) (i k:ℕ),i∈Icc 1 c->k<=#R->(∑ U∈R.powersetCard i,f U*exp (e k*o U))<=((#R).choose i:ℝ)*F i)
  (R:Block n)(K:ℕ):
  (∑ P∈bins R K c,∏ V∈P,f V*exp (d K*o V))<=((#R).factorial:ℝ)/K.factorial*(∑ i∈Icc 1 c,F i/(i.factorial:ℝ))^K:=by
 let T:=∑ i∈Icc 1 c,F i/(i.factorial:ℝ)
 have B:0<=T:=sum_nonneg (fun i _=>div_nonneg (w i) (by positivity))
 let W:=fun (t:ℝ)(U:Block n)=>f U*exp (t*o U)
 have j t U:0<=W t U:=mul_nonneg (x _) (exp_pos _).le
 induction K generalizing R with
 | zero=>
  have l:bins R 0 c⊆{∅}:=by
   intro P m;exact mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp m).2.2.2.1)
  refine le_trans (sum_le_sum_of_subset_of_nonneg l (fun P _ _=>prod_nonneg (fun _ _=>j _ _))) ?_
  simpa using (show (1:ℝ)<=(#R).factorial by exact_mod_cast Nat.factorial_pos #R)
 | succ K ih=>
  by_cases h:(bins R (K+1) c).Nonempty
  case neg=>
   rw[not_nonempty_iff_eq_empty.mp h,sum_empty];exact mul_nonneg (by positivity) (pow_nonneg B _)
  obtain ⟨P,m⟩:=h;have C:=(L58_s30 m).1
  let H:=fun (U:Block n)(P:Fam n)=> W (e (K+1)) U*∏ V∈P.erase U,W (d K) V
  have p (i:ℕ)(q:i∈Icc 1 c):(∑ U∈R.powersetCard i,∑ P∈bins R (K+1) c,if U∈P then H U P else 0)<=((#R).factorial:ℝ)/K.factorial*T^K*(F i/i.factorial):=by
   calc
    _<=∑ U∈R.powersetCard i,W (e (K+1)) U*(((#R-i).factorial:ℝ)/K.factorial*T^K):=by
     apply sum_le_sum;intro U D
     obtain ⟨l,E⟩:=mem_powersetCard.mp D
     refine (L58_s31 _ _ (j (e (K+1))) (j (d K)) U).trans ?_;rw[<-E,<-card_sdiff_of_subset l];exact L58_s3 (ih _) (j _ _)
    _<=_:=by
     rw[<-sum_mul]
     refine (L58_s2 (b R i _ q C) (by positivity:0<=(((#R-i).factorial:ℝ)/K.factorial*T^K))).trans ?_
     by_cases q:i<=#R
     ·rw[Nat.cast_choose ℝ q]
      apply le_of_eq;field_simp
     rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul];exact mul_nonneg (by positivity) (div_nonneg (w _) (by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(K+1:ℕ) by positivity)
  rw[mul_sum]
  trans ∑ i∈Icc 1 c,((#R).factorial:ℝ)/K.factorial*T^K*(F i/i.factorial)
  ·refine le_trans ?_ (sum_le_sum p)
   simp_rw[sum_comm (t:=bins R (K+1) c)];apply sum_le_sum;intro Q r
   have a:=(mem_filter.mp r).2.2.2.1
   have u:(#Q:ℝ)*d (K+1)<=e (K+1)+((#Q:ℝ)-1)*d K:=by
    rw[a,Nat.cast_succ];linarith only[A K]
   have y:=L58_s29 Q f o x z u;rw[a] at y
   refine y.trans_eq ?_
   have v (i:ℕ):(∑ U∈R.powersetCard i,if U∈Q then H U Q else 0)=∑ U∈Q with #U=i,H U Q:=by
    rw[<-sum_filter,L58_s21 (mem_filter.mp r).2.2.1]
   simp_rw[v];exact (sum_fiberwise_of_maps_to (g:=card) (fun U I=>mem_Icc.mpr ((mem_filter.mp r).2.2.2.2 U I)) (fun U=>H U Q)).symm
  ·rw[<-mul_sum,Nat.factorial_succ,Nat.cast_mul,pow_succ]
   unfold T;apply le_of_eq;field_simp
lemma L58_s33(P:Fam n)(f:disj Q):(∑ V∈Q,(#(inside P∩pairs V):ℝ))=#(inside P∩inside Q):=by
 let F:=fun V=>inside P∩pairs V
 have g:(Q:Set (Block n)).PairwiseDisjoint F:=by
  intro U h V i a;apply disjoint_left.mpr;intro e b c;obtain ⟨j,m⟩:=mem_powersetCard.mp (mem_inter.mp b).2
  have l:=(mem_powersetCard.mp (mem_inter.mp c).2).1;obtain ⟨x,d⟩:=card_pos.mp (show 0<#e by omega)
  exact disjoint_left.mp (f h i a) (j d) (l d)
 have b:inside P∩inside Q=Q.biUnion F:=by
  ext e;simp only[inside,F,mem_inter,mem_biUnion]
  grind
 rw[b,card_biUnion g,Nat.cast_sum]
lemma L58_s34(a:Q∈shapes R K c r)(f:ℕ->ℝ):(∑ V∈Q,f #V)=∑ i∈Icc 1 c,(r i:ℝ)*f i:=by
 simp only[shapes,bins,mem_filter] at a;rw[<-sum_fiberwise_of_maps_to (g:=card) (fun V b=>mem_Icc.mpr (a.1.2.2.2.2 V b))];apply sum_congr rfl
 intro i d;rw[<-a.2 i d,<-nsmul_eq_mul,<-sum_const];exact sum_congr rfl (fun V b=>congrArg f (mem_filter.mp b).2)
set_option maxHeartbeats 800000 in
lemma L58_s35{D X:Fam n}(f:Block n->Block n)(W:Block n->ℝ)(s:∀ V,0<=W V){C:ℝ}(o:∀ Q∈B,Q⊆X∧Q.image f=D∧Set.InjOn f ↑Q)(e:∀ U∈D,(∑ V∈X with f V=U,W V)<=C):
  (∑ Q∈B,∏ V∈Q,W V)<=C^#D:=by
 let g (Q:Fam n)(u:Block n):=Classical.epsilon (fun x=>x∈Q∧f x=u)
 have a {Q} (h:Q∈B) {u} (i:u∈D):g Q u∈Q∧f (g Q u)=u:=Classical.epsilon_spec (mem_image.mp ((o Q h).2.1.symm ▸ i: u∈Q.image f))
 have b {Q} (h:Q∈B):D.image (g Q)=Q:=by
  ext V
  constructor
  ·intro v
   obtain ⟨u,i,rfl⟩:=mem_image.mp v;exact (a h i).1
  intro v;have i:f V∈D:=(o Q h).2.1 ▸ mem_image_of_mem f v;exact mem_image.mpr ⟨_,i,(o Q h).2.2 (a h i).1 v (a h i).2⟩
 trans ∏ u∈D,∑ V∈X with f V=u,W V
 ·rw[Finset.prod_sum]
  refine L58_s25 (fun Q u _=>g Q u) ?_ ?_ ?_ ?_
  ·exact fun Q h=>mem_pi.mpr fun u i=>mem_filter.mpr ⟨(o Q h).1 (a h i).1,(a h i).2⟩
  ·intro Q h R j l
   rw[<-b h,<-b j];exact image_congr (fun u i=>congrArg (fun p:∀ v,v∈D->Block n=>p u i) l)
  ·exact fun _ _=>prod_nonneg fun _ _=>s _
  intro Q h;have i:Set.InjOn (g Q) ↑D:=fun _ u _ v l=>(a h u).2.symm.trans ((congrArg f l).trans (a h v).2)
  have t:(∏ V∈D.image (g Q),W V)=∏ u∈D,W (g Q u):=prod_image i;rw[b h] at t;exact t.le.trans_eq (prod_attach D (fun u=>W (g Q u))).symm
 exact (prod_le_prod (fun _ _=>sum_nonneg fun _ _=>s _) e).trans_eq (by rw[prod_const])
lemma L58_s36(e:disj Q){A:Fam n}(b:A⊆Q):(∑ V∈A,(#V:ℝ))=#(unionV A):=by
  rw[<-Nat.cast_sum];exact congrArg (fun x:ℕ=>(x:ℝ)) (card_biUnion (show (A:Set (Block n)).PairwiseDisjoint id from
    fun _ o _ p=>e (b o) (b p))).symm
lemma L58_s37(d:0<k)(e:disj Q)(f:(∑ V∈Q,exp (t-#V))<=(k:ℝ)*exp (77/100)) {A:Fam n}(b:A⊆Q)(g:0<#A):t*#A-(#(unionV A):ℝ)<=(#A:ℝ)*(log k-log #A+77/100):=by
 let l:=log k-log #A+77/100
 have i:(0:ℝ)<k:=mod_cast d
 have a:(0:ℝ)<#A:=mod_cast g
 have j:(#A:ℝ)*exp l=k*exp (77/100):=by
  unfold l;rw[exp_add,exp_sub,exp_log i,exp_log a,<-mul_assoc,mul_div_cancel₀ _ a.ne']
 have h:(∑ V∈A,((t-#V-l)+1))*exp l<=k*exp (77/100):=by
  rw[sum_mul]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg b (fun V _ _=>(exp_pos (t-#V)).le)).trans f);apply sum_le_sum;intro V _
  refine (L58_s2 (add_one_le_exp _) (exp_pos l).le).trans_eq ?_;rw[<-exp_add]
  congr 1
  ring
 rw[<-j] at h
 have c:=le_of_mul_le_mul_right h (exp_pos l)
 have m:=L58_s36 e b;rw[sum_add_distrib,sum_sub_distrib,sum_sub_distrib,m,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at c
 unfold l at c;linarith only[c]
lemma L58_s38(d:disj Q){t e:ℝ}(c:∀ U∈Q,t-e<=#U∧(#U:ℝ)<=t+e) {A:Fam n}(a:A⊆Q):(t-e)*#A<=(#(unionV A):ℝ)∧(#(unionV A):ℝ)<=(t+e)*#A:=by
 have f:=L58_s36 d a;rw[<-f,mul_comm (t-e),mul_comm (t+e),<-nsmul_eq_mul,<-nsmul_eq_mul,<-sum_const,<-sum_const]
 exact ⟨sum_le_sum (fun U b=>(c _ (a b)).1),sum_le_sum (fun U b=>(c _ (a b)).2)⟩
lemma L58_s39{x y:ℝ}(l:0<x)(b:0<y)(m:y<=x):(64/100*x<=y->69/100*(x-y)<=y*(log x-log y))∧(y<=64/100*x->43/100<=log x-log y)∧
  (95/100*x<=y->95/100*(x-y)<=y*(log x-log y)):=by
 rw[<-log_div l.ne' b.ne']
 have g:0<x/y:=by positivity
 have h:1<=x/y:=(le_div_iff₀ b).mpr (by linarith)
 have i (a:ℝ)(d:x/y<=2)(o:0<=a)(p:a<=1)(q:a*(1+3/4*(a*(x/y-1)))<=1):a*(x-y)<=y*log (x/y):=by
  let u:=a*(x/y-1);have e:0<=u:=mul_nonneg o (by linarith)
  have f:u<=1:=by
   unfold u;exact (L58_s2 p (by linarith:0<=x/y-1)).trans (by linarith)
  have c:=exp_bound' e f (by decide:0<2);norm_num [sum_range_succ,Nat.factorial] at c
  have j:u<=log (x/y):=by
   apply (le_log_iff_exp_le g).mpr;unfold u at c;linarith only[c,L58_s2 q (sub_nonneg.mpr h)]
  unfold u at j;linarith only[L58_s3 j b.le,congrArg (fun t=>a*t) (mul_div_cancel₀ x b.ne')]
 refine ⟨?_,?_,?_⟩
 ·intro c
  have:x/y<=100/64:=(div_le_iff₀ b).mpr (by linarith)
  exact i _ (by linarith) (by norm_num) (by norm_num) (by linarith)
 ·intro c
  apply (le_log_iff_exp_le g).mpr
  have r:=exp_bound' (by norm_num:(0:ℝ)<=43/100) (by norm_num) (by decide:0<4);norm_num [sum_range_succ,Nat.factorial] at r
  exact le_trans (by linarith:exp (43/100)<=100/64) ((le_div_iff₀ b).mpr (by linarith))
 ·intro c
  have:x/y<=100/95:=(div_le_iff₀ b).mpr (by linarith)
  exact i _ (by linarith) (by norm_num) (by norm_num) (by linarith)
lemma L58_s40(d:0<k){a:ℝ}(c:0<a):(k.choose m:ℝ)<=exp (m*(log k-log a)+a):=by
 have b:0<(k:ℝ):=mod_cast d
 refine (Nat.choose_le_pow_div m k).trans ?_;rw[exp_add,exp_nat_mul,exp_sub,exp_log b,exp_log c,div_pow]
 refine le_trans ?_ (L58_s3 (pow_div_factorial_le_exp _ c.le m) (by positivity:0<=(k:ℝ)^m/a^m));field_simp;exact le_rfl
lemma L58_s41(l:Q∈bins (univ:Block n) k c)(h:H⊆Q)(u:#H=m)(v:m+K=k):Q\H∈bins (leftV H) K c∧(unionV (Q\H)).card+#(unionV H)=n:=by
 obtain ⟨_,i,o,w,d⟩:=mem_filter.mp l
 have b:Q\H⊆Q:=sdiff_subset
 have j:unionV (Q\H)=leftV H:=by rw[L58_s17 i h,o];rfl
 refine ⟨mem_filter.mpr ⟨mem_univ _,fun _ s _ t=>i (b s) (b t),j,by rw[card_sdiff_of_subset h];omega,fun U e=>d U (b e)⟩,?_⟩
 rw[j,leftV,card_sdiff_add_card_eq_card (subset_univ _)];simp
lemma L58_s42(a:Q∈shapes R k c r):Q∈bins R k c:=by
 simp only[shapes,mem_filter] at a;exact a.1
lemma L58_s43{α:Type}[Fintype α][Nonempty α] (x:α->ℝ)(c:∀ i j,x i<=x j+1){a:ℝ}(o:0<=a)(q:2*a<=1):(∑ i,exp (a*x i))<=(Fintype.card α:ℝ)*
   exp (a*((∑ i,x i)/(Fintype.card α:ℝ))+2*a^2):=by
 let n:ℝ:=Fintype.card α
 let m:=(∑ i,x i)/n
 have b:0<n:=by unfold n;positivity
 have p:m*n=∑ i,x i:=div_mul_cancel₀ _ b.ne'
 have h (i:α):exp (a*x i)<=(1+a*x i-a*m+2*a^2)*exp (a*m):=by
  have l:=sum_le_sum (s:=univ) (fun j _=>c i j);have u:=sum_le_sum (s:=univ) (fun j _=>c j i)
  simp only[sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,<-p] at l u
  have d:x i<=m+1:=by
   apply le_of_mul_le_mul_left _ b;unfold n at *;linarith only[l]
  have e:m<=x i+1:=by
   apply le_of_mul_le_mul_left _ b;unfold n at *;linarith only[u]
  rw[<-div_le_iff₀ (exp_pos _),<-exp_sub];let y:=a*x i-a*m
  have g:y<=a:=by unfold y;linarith only[L58_s3 d o]
  have f:-a<=y:=by unfold y;linarith only[L58_s3 e o]
  apply le_of_mul_le_mul_left _ (show 0<exp (-y) by positivity)
  rw[<-exp_add,show -y+(a*x i-a*m)=0 by unfold y;ring,exp_zero]
  rw[show 1+a*x i-a*m+2*a^2=1+y+2*a^2 by unfold y;ring]
  refine le_trans ?_ (L58_s2 (add_one_le_exp (-y)) (by linarith[sq_nonneg a]))
  nlinarith only[mul_nonneg (sq_nonneg a) (show 0<=1-2*y by linarith),mul_nonneg (sub_nonneg.mpr g) (show 0<=a+y by linarith)]
 refine (sum_le_sum (s:=univ) (fun i _=>h i)).trans ?_;rw[<-sum_mul,sum_add_distrib,sum_sub_distrib,sum_add_distrib,<-mul_sum]
 conv_lhs=>rw[<-p]
 simp only[sum_const,card_univ,nsmul_eq_mul,exp_add];unfold m n at *
 linarith only[L58_s3 (add_one_le_exp (2*a^2)) (show 0<=(Fintype.card α:ℝ)*exp (a*((∑ i,x i)/(Fintype.card α:ℝ))) by positivity)]
lemma L58_s44{G H:Graph n}{i:Fin n}(h:∀ u v,u≠i->v≠i->G.Adj u v->H.Adj u v):(chi G:ℝ)<=chi H+1:=by
 have e:H.Colorable (Fintype.card (Fin n)):=SimpleGraph.chromaticNumber_le_iff_colorable.mp SimpleGraph.chromaticNumber_le_card
 obtain ⟨C⟩:=SimpleGraph.colorable_chromaticNumber e
 let f:Fin n->Fin (chi H+1):=fun u=> if u=i then Fin.last _ else (C u).castSucc
 have g:G.Colorable (chi H+1):=by
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩;intro u v a
  by_cases b:u=i
  ·have c:v≠i:=by rintro rfl;exact a.ne b
   simp only[f,b,c];exact (Fin.castSucc_ne_last _).symm
  by_cases c:v=i
  ·simp only[f,b,c]
   exact Fin.castSucc_ne_last _
  simp only[f,b,c];exact fun d=>C.valid (h u v b c a) (Fin.castSucc_injective _ d)
 have d:=ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_le_iff_colorable.mpr g) (by simp);rw[ENat.toNat_natCast] at d
 exact_mod_cast (show chi G<=chi H+1 from d)
lemma L58_s45(n:ℕ):∃ D:Block n->Graph n->Graph n->Graph n,∀ S G H u v,(D S G H).Adj u v ↔if min u v∈S then G.Adj u v else H.Adj u v:=by
 refine ⟨fun S G H=>
  {Adj:=fun u v=>if min u v∈S then G.Adj u v else H.Adj u v
   symm:=by
    constructor
    intro u v h;rw[min_comm,G.adj_comm,H.adj_comm];exact h
   loopless:=by
    constructor
    intro u
    split<;>simp},fun _ _ _ _ _=>Iff.rfl⟩
section
variable {D:Block n->Graph n->Graph n->Graph n}(hd:∀ S G H u v,(D S G H).Adj u v ↔if min u v∈S then G.Adj u v else H.Adj u v)
include hd
lemma L58_s46(S:Block n)(f:Graph n->ℝ):(∑ G:Graph n,∑ H:Graph n,f (D S G H))=(Fintype.card (Graph n):ℝ)*(∑ G,f G):=by
 let e:=fun z:Graph n × Graph n=>(D S z.1 z.2,D S z.2 z.1)
 have h (G H:Graph n):D S (D S G H) (D S H G)=G:=by
  ext u v
  by_cases c:min u v∈S<;>simp[hd,c]
 have d:Function.Involutive e:=by
  rintro ⟨G,H⟩
  exact Prod.ext (h G H) (h H G)
 have a:=Fintype.sum_bijective e d.bijective (fun z=>f (D S z.1 z.2)) (fun z=>f z.1) (fun _=>rfl);rw[Fintype.sum_prod_type,Fintype.sum_prod_type] at a
 simpa only[sum_const,card_univ,nsmul_eq_mul,<-mul_sum] using a
lemma L58_s47(S:Block n)(i:Fin n)(G:Graph n)(f:Graph n->ℝ):let N:=(Fintype.card (Graph n):ℝ);let M:=fun T X=>(∑ H,f (D T X H))/N
  (∑ H,M (insert i S) (D S G H))/N=M S G:=by
 intro N M
 have b (H J:Graph n):D (insert i S) (D S G H) J=D S G (D (insert i S) H J):=by
  ext u v
  by_cases c:min u v∈S<;>simp[hd,c]
 have d:N≠0:=by unfold N;positivity
 unfold M;simp only[b];rw[<-sum_div,L58_s46 hd (insert i S) (fun X=>f (D S G X))]
 change (N*(∑ H,f (D S G H)))/N/N=_;rw[mul_div_cancel_left₀ _ d]
lemma L58_s48(f:Graph n->ℝ)(d:∀ (i:Fin n) (G H:Graph n),(∀ u v,u≠i->v≠i->(G.Adj u v↔H.Adj u v))->f G<=f H+1)(S:Block n)(i:Fin n) (G A B:Graph n):
  let N:=(Fintype.card (Graph n):ℝ);let M:=fun T X=>(∑ H,f (D T X H))/N
  M (insert i S) (D S G A)<=M (insert i S) (D S G B)+1:=by
 intro N M
 have e (J:Graph n):f (D (insert i S) (D S G A) J)<=f (D (insert i S) (D S G B) J)+1:=by
  apply d i;intro u v l m
  have g:min u v≠i:=by
   rcases le_total u v with h|h
   ·rwa [min_eq_left h]
   rwa [min_eq_right h]
  by_cases j:min u v∈S<;>simp[hd,j,g]
 have a:0<N:=by unfold N;positivity
 have b:=sum_le_sum (s:=univ) (fun J _=>e J);rw[sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at b;unfold M
 rw[div_le_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne',one_mul];exact b
end
set_option maxHeartbeats 800000 in
lemma L58_s49(f:Graph n->ℝ)(l:∀ (i:Fin n) (G H:Graph n),(∀ u v,u≠i->v≠i->(G.Adj u v↔H.Adj u v))->f G<=f H+1) {a:ℝ}(m:0<=a)(d:2*a<=1):
  (∑ G,exp (a*f G))<=(Fintype.card (Graph n):ℝ)*exp (a*av (allG n) f+n*(2*a^2)):=by
 obtain ⟨D,b⟩:=L58_s45 n
 let N:=(Fintype.card (Graph n):ℝ)
 have j:0<N:=by unfold N;positivity
 let M:=fun T X=>(∑ H,f (D T X H))/N
 have e (G H:Graph n):D ∅ G H=H:=by
  ext u v;simp[b]
 have g (G H:Graph n):D univ G H=G:=by
  ext u v;simp[b]
 have o (G:Graph n):M ∅ G=av (allG n) f:=by
  simp[M,N,av,allG,e]
 have p (G:Graph n):M univ G=f G:=by
  unfold M;simp only[g,sum_const,nsmul_eq_mul,card_univ];exact mul_div_cancel_left₀ _ j.ne'
 have q (S:Block n):(∑ G,exp (a*M S G))<=N*exp (a*av (allG n) f+#S*(2*a^2)):=by
  induction S using Finset.induction_on with
  | empty=>simp[o,N]
  | @insert i S r ih=>
   have d (G:Graph n):(∑ H,exp (a*M (insert i S) (D S G H)))<=N*exp (a*M S G+2*a^2):=by
    have c:=L58_s43 (fun H=>M (insert i S) (D S G H)) (L58_s48 b f l S i G) m d
    have t:(∑ H,M (insert i S) (D S G H))/(Fintype.card (Graph n):ℝ)=M S G:=L58_s47 b S i G f;rw[t] at c;exact c
   have h:=sum_le_sum (s:=univ) (fun G _=>d G);rw[L58_s46 b S (fun X=>exp (a*M (insert i S) X)),<-mul_sum] at h;have c:=le_of_mul_le_mul_left h j
   refine c.trans ?_;simp only[exp_add,<-sum_mul];rw[card_insert_of_notMem r,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
   rw[exp_add] at ih;exact (L58_s2 ih (exp_pos _).le).trans_eq (by ring)
 simpa only[p,card_univ,Fintype.card_fin] using q univ
variable (Z:cutoff<=n)
include Z
lemma L58_s50:1<=(n:ℝ)∧10^40<=log n:=by
 have h:(10^41:ℕ)<=2^10000:=le_trans (b:=2^150) (by decide) (Nat.pow_le_pow_right (by decide) (by decide))
 have m (i:ℕ):i<=2^i:=(Nat.lt_two_pow_self).le
 have v (i:ℕ):2^(2^i)<=(fun m:ℕ=>2^m)^[5] i:=by
  change 2^(2^i)<=2^(2^(2^(2^(2^i))));exact (m _).trans ((m _).trans (m _))
 have a:2^(2^10000)<=n:=(v 10000).trans Z
 have b:(2:ℝ)^(2^10000:ℕ)<=n:=mod_cast a
 have c:(10^41:ℝ)<=((2^10000:ℕ):ℝ):=mod_cast h
 have d:=log_le_log (by positivity) b;rw[log_pow] at d
 exact ⟨(one_le_pow₀ (by norm_num)).trans b,by linarith[mul_le_mul c log_two_gt_d9.le (by norm_num) (by positivity)]⟩
lemma L58_s51:0<(n:ℝ):=by linarith[(L58_s50 Z).1]
lemma L58_s52:10^40<=L n∧10^20<=sqrt (L n)∧sqrt (L n)^2=L n∧log (L n)<=sqrt (L n)/10^7∧L n*log 2=log n∧0<=log (L n):=by
 have e:L n*log 2=log n:=div_mul_cancel₀ _ L58_s1.ne'
 have a:10^40<=L n:=by
  apply le_of_mul_le_mul_right _ L58_s1;linarith only[e,log_two_lt_d9,(L58_s50 Z).2]
 have l:0<L n:=by linarith
 have u:=sq_sqrt l.le
 have b:10^20<=sqrt (L n):=by
  by_contra! h
  linarith only[a,u,mul_pos (sub_pos.mpr h) (show 0<10^20+sqrt (L n) by positivity)]
 have s:=sqrt_pos.2 l
 have v:=sqrt_pos.2 s
 have w:=log_le_sub_one_of_pos v;rw[log_sqrt s.le,log_sqrt l.le] at w
 refine ⟨a,b,u,?_,e,log_nonneg (by linarith)⟩;linarith only[w,b,sq_sqrt s.le,sq_nonneg (sqrt (sqrt (L n))-10^8)]
lemma L58_s53:1000*(L n)^3<=powN n (1/100)∧1000*(L n)^3<=(n:ℝ):=by
 obtain ⟨a,b,c,d,e,f⟩:=L58_s52 Z
 obtain ⟨g,h⟩:=L58_s50 Z
 have l:0<L n:=by linarith
 have p:0<(n:ℝ):=by linarith
 have t:1000*(L n)^3<=powN n (1/100):=by
  unfold powN;apply (log_le_log_iff (by positivity) (by positivity)).mp;rw[log_mul (by norm_num) (by positivity),log_pow,log_rpow p];push_cast
  linarith[log_le_sub_one_of_pos (by norm_num:(0:ℝ)<1000),L58_s3 b (sqrt_nonneg (L n)),L58_s3 log_two_gt_d9.le l.le]
 exact ⟨t,t.trans (by unfold powN;exact (rpow_le_rpow_of_exponent_le g (show (1:ℝ)/100<=1 by norm_num)).trans_eq (rpow_one _))⟩
lemma L58_s54:100*L n<=powN n (1/100):=by
 have l:=(L58_s52 Z).1;linarith[(L58_s53 Z).1,pow_le_pow_right₀ (by linarith:1<=L n) (by decide:1<=3)]
lemma L58_s55(h:|t-g n|<=5):1999/1000*L n<=t∧t<=2*L n∧0<t∧t*(345/1000)<=log n∧log n<=t*(348/1000):=by
 obtain ⟨a,b,c,d,e,f⟩:=L58_s52 Z
 have l:0<L n:=by linarith
 have u:log (L n)/log 2<=L n/10^6:=by
  rw[div_le_iff₀ L58_s1];linarith[L58_s3 b (sqrt_nonneg (L n)),L58_s3 log_two_gt_d9.le l.le]
 have v:2<=log (L n)/log 2:=by
  rw[le_div_iff₀ L58_s1,<-show log ((2:ℝ)^2)=2*log 2 by rw[log_pow];norm_num]
  exact log_le_log (by norm_num) (by linarith)
 unfold g at h;rw[mul_div_assoc (2:ℝ) (log (L n))] at h;rw[abs_le] at h
 have i:=L58_s3 log_two_gt_d9.le l.le
 have j:=L58_s3 log_two_lt_d9.le l.le
 refine ⟨?_,?_,?_,?_,?_⟩<;>linarith
lemma L58_s56(g:0<k)(f:(n:ℝ)/k<=3*L n):powN n (4/5)<=k:=by
 have a:0<(k:ℝ):=by positivity
 rw[div_le_iff₀ a] at f
 have b:=(L58_s52 Z).1
 have l:0<L n:=by linarith
 have m:3*L n<=powN n (1/100):=by
  linarith[L58_s54 Z]
 have c:=(L58_s50 Z).1
 have d:(0:ℝ)<n:=by linarith
 unfold powN at *;apply le_of_mul_le_mul_left _ (rpow_pos_of_pos d (1/100));rw[<-rpow_add d]
 exact (rpow_le_rpow_of_exponent_le c (by norm_num:(1:ℝ)/100+4/5<=1)).trans ((rpow_one _).le.trans (f.trans (L58_s2 m a.le)))
lemma L58_s57:0<log n∧0<L n∧log (2*L n)<=log n/1000000∧sqrt (L n)<=L n/10^10∧sqrt (L n)*log (2*L n)<=L n/100000:=by
 have h:=(L58_s52 Z).1
 obtain ⟨_,e,f,a,i,d⟩:=L58_s52 Z
 have c:0<L n:=by linarith
 have g:sqrt (L n)<=L n/10^10:=by
  linarith[L58_s3 e (sqrt_nonneg (L n))]
 rw[log_mul (by norm_num) c.ne']
 refine ⟨by linarith[(L58_s50 Z).2],c,?_,g,?_⟩
 ·linarith[L58_s2 log_two_gt_d9.le c.le,log_two_lt_d9]
 linarith[L58_s3 a (sqrt_nonneg (L n)),L58_s3 log_two_lt_d9.le (sqrt_nonneg (L n))]
set_option maxHeartbeats 1000000 in
lemma L58_s58(h:Dense n b y):232/100<=(b:ℝ)-g n∧(b:ℝ)-g n<=291/100:=by
 obtain ⟨a,m,p,j,k⟩:=L58_s55 Z h.1
 obtain ⟨l,_,_,_,e,_⟩:=L58_s52 Z
 have f:0<L n:=by linarith
 have u:10000*(b:ℝ)<=n:=by
  linarith only[m,(L58_s53 Z).2,L58_s3 (show 20<=(L n)^2 by linarith only[l,sq_nonneg (L n-1)]) f.le]
 have v:b<=n:=by exact_mod_cast (show (b:ℝ)<=n by linarith)
 have w:(0:ℝ)<n:=by linarith
 have q:=L58_s1
 have r:log b<=log 2+log (L n):=by
  rw[<-log_mul (by norm_num) f.ne'];exact log_le_log p m
 have s:log 2+log (L n)-1/1000<=log b:=by
  have z:=L58_s4 p (show 0<2*L n by positivity);rw[log_mul (by norm_num) f.ne'] at z
  apply le_of_mul_le_mul_left _ p;linarith only[a,z,p]
 have P:=L58_s5 b (Nat.cast_pos.mp p)
 have C:(0:ℝ)<n.choose b:=mod_cast Nat.choose_pos v
 have V:=h.2.1;unfold nu d powN at V
 have D:=congrArg log V;rw[log_mul C.ne' (by positivity),log_rpow (by norm_num),log_rpow w,Nat.cast_choose_two] at D
 have F:(0:ℝ)<b.factorial:=by positivity
 have y1:=(h.2.2.1)
 have y2:=h.2.2.2
 have N:=log_le_log (mul_pos F C) (show (b.factorial:ℝ)*n.choose b<=(n:ℝ)^b by
  have W:=Nat.descFactorial_le_pow n b;rw[Nat.descFactorial_eq_factorial_mul_choose] at W;exact_mod_cast W)
 rw[log_mul F.ne' C.ne',log_pow] at N
 have I:0<((n+1-b:ℕ):ℝ):=mod_cast (show 0<n+1-b by omega)
 have J:log n-1/1000<=log ((n+1-b:ℕ):ℝ):=by
  have i:=L58_s4 I w;apply le_of_mul_le_mul_left _ I;rw[Nat.cast_sub (by omega:b<=n+1),Nat.cast_add,Nat.cast_one] at i ⊢;linarith only[i,u,p]
 have W:=Nat.pow_sub_le_descFactorial n b;rw[Nat.descFactorial_eq_factorial_mul_choose] at W
 have H:=log_le_log (pow_pos I b) (show ((n+1-b:ℕ):ℝ)^b<=(b.factorial:ℝ)*n.choose b by exact_mod_cast W)
 rw[log_pow,log_mul F.ne' C.ne'] at H
 have R:log b<=(b:ℝ)/1000:=by linarith[(L58_s57 Z).2.2.1,log_le_log p m]
 have Z':g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g;linarith only[e,div_mul_cancel₀ (2*log (L n)) q.ne']
 have d:=congrArg (fun x=>(b:ℝ)*x) Z'
 have L1:=L58_s3 log_two_gt_d9.le p.le
 have L2:=L58_s3 log_two_lt_d9.le p.le
 have B:10000<=(b:ℝ):=by linarith
 have nw:=log_pos (show 1<(n:ℝ) by linarith)
 constructor<;>apply le_of_mul_le_mul_left _ (mul_pos p q)
 ·linarith only[D,H,P.2,d,L58_s3 J p.le,L58_s3 r p.le,L58_s2 y2 nw.le,L2,k,B,R]
 linarith only[D,N,P.1,d,L58_s3 s p.le,L58_s2 y1 nw.le,L1,j,B]
lemma L58_s59(h:Dense n b y)(i:0<k)(j:|(n:ℝ)/k-g n|<=1/1000):Params n n k (b-1)∧1<=b-1∧1<=(n:ℝ)/k∧(n:ℝ)/k+1<=((b-1:ℕ):ℝ)∧((b-1:ℕ):ℝ)<=2*L n:=by
 obtain ⟨a,b'⟩:=L58_s58 Z h
 obtain ⟨c,d,_⟩:=L58_s55 Z h.1
 have m:=(L58_s52 Z).1
 have v:2<=b:=by exact_mod_cast (show (2:ℝ)<=b by linarith)
 have e:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw[Nat.cast_sub (by omega:1<=b),Nat.cast_one]
 have p:=abs_le.mp j;exact ⟨⟨by omega,le_rfl,i,by linarith,by linarith,by linarith⟩,by omega,by linarith,by linarith,by linarith⟩
lemma L58_s60:log n<=L n∧L n<=(L n)^3∧(L n)^2<=(L n)^3∧(∀ x:ℝ,1/100<=x->1000*(L n)^3<=powN n x):=by
 have d:=(L58_s52 Z).1
 have a:1<=L n:=by linarith
 have h:=L58_s55 Z (show |g n-g n|<=5 by norm_num)
 refine ⟨by linarith[h.2.1,h.2.2.2.2],?_,pow_le_pow_right₀ a (by decide),?_⟩
 ·simpa using pow_le_pow_right₀ a (show 1<=3 by decide)
 intro x c;exact (L58_s53 Z).1.trans (rpow_le_rpow_of_exponent_le (L58_s50 Z).1 c)
set_option maxHeartbeats 600000 in
set_option maxHeartbeats 800000 in
lemma L58_s61{M i a u:ℕ}(h:powN n (73/100)<=M)(j:(i:ℝ)<=2*L n)(l:(u:ℝ)<=2*L n)(m:1<=a)(b:a<=i)(o:(a:ℝ)+1<=14/10*L n):let D:=(M:ℝ)+M*powN n (-55/100)
  (u:ℝ)^a*exp (101/100*log 2*d (a+1))*(D^(i-a)/(i-a).factorial)<=D^i/i.factorial*powN n (-56/100):=by
 intro D
 have g:(M:ℝ)<=D:=by unfold D;exact le_add_of_nonneg_right (by unfold powN;positivity)
 have p:0<=D:=le_trans (by positivity) g
 have c:(i.factorial:ℝ)<=(i:ℝ)^a*(i-a).factorial:=by
  have c:=Nat.mul_le_mul_left (i-a).factorial (Nat.descFactorial_le_pow i a);rw[Nat.factorial_mul_descFactorial b,Nat.mul_comm] at c
  exact_mod_cast c
 have s:=(L58_s52 Z).1
 have e:(u:ℝ)^a<=(2*L n)^(a+1):=(pow_le_pow_left₀ (by positivity) l a).trans (pow_le_pow_right₀ (by linarith) (by omega))
 have H:(2*L n)^(a+1)*exp (101/100*log 2*d (a+1))*(i:ℝ)^a<=(M:ℝ)^a*powN n (-56/100):=by
  have c:=L58_s51 Z
  obtain ⟨e,z,q,_⟩:=L58_s57 Z
  have w:(0:ℝ)<M:=lt_of_lt_of_le (rpow_pos_of_pos c _) h
  have hi:(0:ℝ)< i:=mod_cast (show 0< i by omega)
  have f:=log_le_log (rpow_pos_of_pos c _) h;rw[log_rpow c] at f
  have j:=log_le_log hi j
  have l:(1:ℝ)<=a:=mod_cast m
  have b:(0:ℝ)<=a:=by positivity
  have x:=L58_s1
  have y:(101/100*log 2*(((a:ℝ)+1)*a/2))<=(72/100*(a:ℝ)-57/100)*log n:=by
   by_cases m:60<=(a:ℝ)
   ·have r:=L58_s2 o x.le
    rw[show 14/10*L n*log 2=14/10*log n by
     linarith only[(L58_s52 Z).2.2.2.2.1]] at r
    linarith only[L58_s2 r b,L58_s2 m e.le,e]
   have o:((a:ℝ)+1)*log 2<=log n/100:=by
    linarith[(L58_s50 Z).2,L58_s3 log_two_lt_d9.le (show 0<=(a:ℝ)+1 by positivity)]
   linarith only[L58_s2 o b,L58_s2 l e.le,e]
  unfold powN d;apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
   log_exp,log_rpow c,Nat.cast_choose_two,Nat.cast_add,Nat.cast_one]
  linarith only[y,L58_s3 f b,L58_s3 (j.trans q) b,L58_s3 q (show 0<=(a:ℝ)+1 by positivity),mul_nonneg b e.le,e]
 have q:=(L58_s2 (L58_s2 e (exp_pos (101/100*log 2*d (a+1))).le) (show 0<=(i:ℝ)^a by positivity)).trans ((H).trans (L58_s2 (pow_le_pow_left₀ (by positivity) g a)
    (show 0<=powN n (-56/100) by unfold powN;positivity)))
 have r:D^i=D^a*D^(i-a):=by rw[<-pow_add,show a+(i-a)=i by omega]
 rw[r,<-mul_div_assoc,div_mul_eq_mul_div _ _ (powN n (-56/100)),div_le_div_iff₀ (by positivity) (by positivity)]
 refine le_trans (L58_s3 c (by positivity)) ?_;linarith only[L58_s2 q (show 0<=D^(i-a)*((i-a).factorial:ℝ) by positivity)]
set_option maxHeartbeats 800000 in
lemma L58_s62(O:disj P)(Q:∀ U∈P,(#U:ℝ)<=2*L n)(c:unionV P=univ)(T:powN n (73/100)<=#R)(i:ℕ)(X:(i:ℝ)<=2*L n):let A:=(R.powersetCard i).filter (fun V=>
    ∀ W∈P,(#(V∩W):ℝ)<=14/10*L n)
  (∑ V∈A,exp (101/100*log 2*#(inside P∩pairs V)))<=((#R:ℝ)+#R*powN n (-55/100))^i/i.factorial:=by
 let t:=101/100*log 2
 let F:=fun V:Block n=>exp (t*#(inside P∩pairs V))
 let D:=(#R:ℝ)+#R*powN n (-55/100)
 have hD:0<=D:=by unfold D powN;positivity
 have Y (V):0<F V:=exp_pos _
 have ht:0<t:=by unfold t;linarith[log_two_gt_d9]
 have v:=L58_s51 Z
 induction i using Nat.strong_induction_on with
 | h i ih=>
  intro A
  change (∑ V∈A,F V)<=D^i/i.factorial
  have m (V)(e:V∈A):V⊆R∧#V=i∧∀ W∈P,(#(V∩W):ℝ)<=14/10*L n:=by
   simp only[A,mem_filter,mem_powersetCard] at e;exact ⟨e.1.1,e.1.2,e.2⟩
  cases i with
  | zero=>
   have f:A⊆{∅}:=fun V e=> mem_singleton.mpr (card_eq_zero.mp (m _ e).2.1)
   refine le_trans (sum_le_sum_of_subset_of_nonneg f (fun V _ _=>(Y V).le)) ?_
   have w:pairs (∅:Block n)=∅:=card_eq_zero.mp (by simp[pairs,card_powersetCard]);simp[F,w]
  | succ i=>
   push_cast at X
   have j:(i:ℝ)<=2*L n:=by linarith
   let Z':=D^i/(i.factorial:ℝ)
   have J:0<=Z':=by unfold Z';positivity
   have hc:(i:ℝ)*powN n (-56/100)<=powN n (-55/100):=by
    have hl:=(L58_s52 Z).1
    have y:2*L n<=powN n (1/100):=by
     linarith[L58_s54 Z]
    refine le_trans (L58_s2 (j.trans y) (show 0<=powN n (-56/100) by unfold powN;positivity)) ?_
    unfold powN;rw[<-rpow_add v];norm_num
   have u (x:Fin n):(∑ V∈A with x∈V,F V)<=Z'*(1+powN n (-55/100)):=by
    obtain ⟨U,z,u⟩:=mem_biUnion.mp (show x∈unionV P by simp[c]);let B:=A.filter fun V=>x∈V
    let g:=fun V:Block n=>#(V∩U)-1
    have K (V)(b:V∈B):1<=#(V∩U)∧#(V∩U)<=i+1:=by
     obtain ⟨b,l⟩:=mem_filter.mp b;exact ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨l,u⟩⟩,(card_le_card inter_subset_left).trans_eq (m V b).2.1⟩
    have hg:∀ V∈B,g V∈range (i+1):=by
     intro V b
     have:=K V b
     rw[mem_range];unfold g;omega
    change (∑ V∈B,F V)<=_;rw[<-sum_fiberwise_of_maps_to hg]
    trans ∑ a∈range (i+1),if a=0 then Z' else Z'*powN n (-56/100)
    ·apply sum_le_sum
     intro a E;have hai:=mem_range.mp E
     let C:=B.filter (fun V=>g V=a)
     have H (V)(b:V∈C):V⊆R∧#V=i+1∧x∈V∩U∧(V∩U).card=a+1∧∀ W∈P,(#(V∩W):ℝ)<=14/10*L n:=by
      obtain ⟨b,I⟩:=mem_filter.mp b
      have:=K V b
      obtain ⟨b,l⟩:=mem_filter.mp b;obtain ⟨h1,h2,h3⟩:=m V b;unfold g at I;exact ⟨h1,h2,mem_inter.mpr ⟨l,u⟩,by omega,h3⟩
     have o:((i-a:ℕ):ℝ)<=2*L n:=(Nat.cast_le.mpr (Nat.sub_le _ _)).trans j
     have p:=L58_s28 O z x i a (by omega) H ht (ih (i-a) (by omega) o)
     by_cases h0:a=0
     ·subst a
      simpa[d,Z',D,F,t,C] using p
     rw[if_neg h0]
     by_cases q:C.Nonempty
     ·obtain ⟨V,b⟩:=q
      have N:=(H V b).2.2.2.2 U z;rw[(H V b).2.2.2.1,Nat.cast_add,Nat.cast_one] at N;exact p.trans (L58_s61 Z T j (Q U z) (by omega) (by omega) N)
     change (∑ V∈C,F V)<=_;rw[not_nonempty_iff_eq_empty.mp q,sum_empty];exact mul_nonneg J (by unfold powN;positivity)
    ·rw[sum_range_succ']
     simp only[Nat.succ_ne_zero,if_false,if_true,sum_const,card_range,nsmul_eq_mul];linarith only[L58_s3 hc J]
   have I (V)(e:V∈A):(∑ x∈R,if x∈V then F V else 0)=((i:ℝ)+1)*F V:=by
    have f:R.filter (fun x=>x∈V)=V:=by
     ext x;exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨(m V e).1 h,h⟩⟩
    rw[<-sum_filter,f,sum_const,nsmul_eq_mul,(m V e).2.1,Nat.cast_add,Nat.cast_one]
   have f:=sum_le_sum (s:=R) (fun x _=>u x);simp_rw[sum_filter] at f;rw[sum_comm,sum_congr rfl I,<-mul_sum,sum_const,nsmul_eq_mul] at f
   rw[Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];apply le_of_mul_le_mul_left _ (show (0:ℝ)< i+1 by positivity)
   refine f.trans_eq ?_;unfold Z' D;field_simp
lemma L58_s63(f:powN n (73/100)<=M)(l:(i:ℝ)<=2*L n):((M:ℝ)+M*powN n (-55/100))^i/i.factorial<=(M.choose i:ℝ)*exp (i*(3*powN n (-55/100))):=by
 obtain ⟨a,_⟩:=L58_s50 Z
 have b:0<(n:ℝ):=by linarith
 have m:=(L58_s52 Z).1
 have o:0<L n:=by linarith
 let x:=powN n (-55/100)
 have d:0<x:=rpow_pos_of_pos b _
 have g:10*L n<=powN n (1/100):=by
  linarith[L58_s54 Z]
 have p:10*L n<=(M:ℝ):=(g.trans (rpow_le_rpow_of_exponent_le a (by norm_num))).trans f
 have q:i<=M:=Nat.cast_le.mp (show (i:ℝ)<=M by linarith)
 have r:powN n (18/100)<=M*x:=by
  refine le_trans ?_ (L58_s2 f d.le);unfold x powN;rw[<-rpow_add b,show (73/100:ℝ)+-55/100=18/100 by norm_num]
 have e:=g.trans ((rpow_le_rpow_of_exponent_le a (by norm_num:(1:ℝ)/100<=18/100)).trans r)
 have h:(M:ℝ)+M*x<=((M+1-i:ℕ):ℝ)*exp (3*x):=by
  rw[Nat.cast_sub (by omega:i<=M+1),Nat.cast_add,Nat.cast_one]
  linarith only[L58_s3 (add_one_le_exp (3*x)) (show (0:ℝ)<=M+1-i by linarith),e,l,d,L58_s2 (show (i:ℝ)*3<=M by linarith) d.le,m]
 rw[exp_nat_mul,div_le_iff₀ (by positivity)]
 have s:(((M+1-i:ℕ):ℝ))^i<=i.factorial*(M.choose i:ℝ):=by
  have j:=Nat.pow_sub_le_descFactorial M i;rw[Nat.descFactorial_eq_factorial_mul_choose] at j
  exact_mod_cast j
 refine (pow_le_pow_left₀ (by positivity) h i).trans ?_;rw[mul_pow];exact (L58_s2 s (by positivity:0<=exp (3*x)^i)).trans_eq (by unfold x;ring)
set_option maxHeartbeats 2000000 in
lemma L58_s64(A:disj P)(C:∀ U∈P,(#U:ℝ)<=2*L n)(a:unionV P=univ)(D:powN n (74/100)<=K)(E:(c:ℝ)<=2*L n)(z:ℝ)(H:0<z)(I:B⊆bins R K c)
  (J:∀ Q∈B,∀ V∈Q,∀ U∈P,(#(V∩U):ℝ)<=14/10*L n):
  (∑ Q∈B,∏ V∈Q,z^#V*(2:ℝ)^(-d #V)*exp (log 2*#(inside P∩pairs V)))<=((#R).factorial:ℝ)/K.factorial*(Hpoly c z*exp (c*(3*powN n (-55/100))))^K:=by
 let f:=fun V:Block n=>if ∀ W∈P,(#(V∩W):ℝ)<=14/10*L n
   then z^#V*(2:ℝ)^(-d #V) else 0
 let o:=fun V:Block n=>log 2*#(inside P∩pairs V)
 let F:=fun i:ℕ=>z^i*(2:ℝ)^(-d i)*exp (i*(3*powN n (-55/100)))
 let s:=fun j:ℕ=>max (0:ℝ) (101/100*j-K/100)
 let t:=fun j:ℕ=>s j/j
 let e:=fun j:ℕ=>if (K:ℝ)<101*j then (101/100:ℝ) else 0
 have u (j:ℕ):(j:ℝ)*t j=s j:=by
  by_cases h:j=0
  ·subst j
   have v:=Nat.cast_nonneg (α:=ℝ) K;simp[s];positivity
  exact mul_div_cancel₀ _ (mod_cast h:(j:ℝ)≠0)
 have w (j:ℕ):((j:ℝ)+1)*t (j+1)<=e (j+1)+j*t j:=by
  rw[<-Nat.cast_succ,u,u];unfold s e;push_cast
  split<;>apply max_le<;>linarith[le_max_left (0:ℝ) (101/100*j-K/100),le_max_right (0:ℝ) (101/100*j-K/100)]
 have N:=(L58_s50 Z).1
 have g:0<(n:ℝ):=by linarith
 have l:0<(K:ℝ):=lt_of_lt_of_le (rpow_pos_of_pos g _) D
 have q:t K=1:=by
  unfold t s;rw[show (101/100:ℝ)*K-K/100=K by ring,max_eq_right l.le,div_self l.ne']
 have m (S:Block n) (i j:ℕ)(b:i∈Icc 1 c)(O:j<=#S):(∑ U∈S.powersetCard i,f U*exp (e j*o U))<=((#S).choose i:ℝ)*F i:=by
  have r:=(Nat.cast_le.mpr (mem_Icc.mp b).2).trans E
  have G:e j=0∨(e j=101/100∧powN n (73/100)<=#S):=by
   unfold e
   split
   next w=>
    have v:101<=powN n (1/100):=by
     have h:=(L58_s52 Z).1;linarith[L58_s54 Z]
    have Z':101*powN n (73/100)<=powN n (74/100):=by
     refine le_trans (L58_s2 v (show 0<=powN n (73/100) by unfold powN;positivity)) ?_
     unfold powN;rw[<-rpow_add g];norm_num
    exact Or.inr ⟨rfl,by linarith[show (j:ℝ)<=#S by exact_mod_cast O]⟩
   next=>exact Or.inl rfl
  let H':=fun V:Block n=>∀ W∈P,(#(V∩W):ℝ)<=14/10*L n
  let X:=(S.powersetCard i).filter H'
  have p:(∑ U∈S.powersetCard i,f U*exp (e j*o U))=(z^i*(2:ℝ)^(-d i))*∑ V∈X,exp (e j*o V):=by
   unfold X;rw[sum_filter,mul_sum];apply sum_congr rfl;intro V q
   have b:=(mem_powersetCard.mp q).2
   by_cases h:H' V
   ·simp[f,b]
   unfold H' at h;simp[f,h]
  unfold F;rw[p,mul_left_comm ((#S).choose i:ℝ)];apply L58_s3 _ (by positivity)
  rcases G with G|⟨G,Y⟩
  ·rw[G]
   have r:#X<=(#S).choose i:=by
    rw[<-card_powersetCard (s:=S)];exact card_filter_le _ _
   have t:0<=(i:ℝ)*(3*powN n (-55/100)):=by unfold powN;positivity
   have u:1<=exp ((i:ℝ)*(3*powN n (-55/100))):=by
    rw[<-exp_zero,exp_le_exp];exact t
   simpa using mul_le_mul (Nat.cast_le.mpr r) u zero_le_one (by positivity)
  ·rw[G];simp only[o,<-mul_assoc (101/100:ℝ) (log 2)]
   exact (L58_s62 Z A C a Y i r).trans (L58_s63 Z Y r)
 have x (U):0<=f U:=by unfold f;split<;>positivity
 have T (U):0<=o U:=by unfold o;positivity
 have y (i):0<=F i:=by unfold F;positivity
 have b:=L58_s32 c F y f o x T t e w m R K;rw[q] at b
 refine le_trans ?_ (b.trans ?_)
 ·refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg I (fun Q _ _=>prod_nonneg (fun V _=>mul_nonneg (x V) (exp_pos _).le)))
  apply sum_le_sum;intro Q X;apply le_of_eq;apply prod_congr rfl;intro U Y;unfold f o;rw[if_pos (J Q X U Y),one_mul]
 apply L58_s3 _ (by positivity);apply pow_le_pow_left₀ (sum_nonneg fun i _=>div_nonneg (y i) (by positivity));unfold Hpoly;rw[sum_mul]
 apply sum_le_sum;intro i b;unfold F wt;rw[mul_div_right_comm];apply L58_s3 _ (by positivity)
 exact exp_le_exp.mpr (L58_s2 (Nat.cast_le.mpr (mem_Icc.mp b).2) (by unfold powN;positivity))
set_option maxHeartbeats 600000 in
lemma L58_s65(m:disj P)(o:∀ U∈P,(#U:ℝ)<=2*L n)(a:unionV P=univ)(j:powN n (74/100)<=K)(p:1<=#R)(b:1<=c)(q:(c:ℝ)<=2*L n)(e:0<z)(l:B⊆bins R K c)
  (r:∀ Q∈B,∀ V∈Q,∀ U∈P,(#(V∩U):ℝ)<=14/10*L n):
  let M:=(#R:ℝ)
  (∑ Q∈B,∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=exp (M*log M-M-K*log K+K+K*log (Hpoly c z) - M*log z+log M+K*c*(3*powN n (-55/100))):=by
 intro M
 have f:=L58_s51 Z
 have g:0<(K:ℝ):=(rpow_pos_of_pos f _).trans_le j
 have h:1<=K:=Nat.cast_pos.mp g
 have s:=L58_s7 b e;apply le_of_mul_le_mul_left _ (pow_pos e #R);rw[mul_sum]
 refine le_trans ?_ ((L58_s64 Z m o a j q z e l r).trans ?_)
 ·apply sum_le_sum
  intro Q t;have u:=(L58_s30 (l t)).2.2;rw[<-u,<-prod_pow_eq_pow_sum,<-prod_mul_distrib]
  exact le_of_eq (prod_congr rfl (by
   intro U _;rw[mul_assoc,rpow_def_of_pos (by norm_num:(0:ℝ)<2),<-exp_add]
   congr 2
   ring))
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),log_pow,log_mul s.ne' (by positivity),log_exp,
  log_mul (by positivity) (by positivity),log_pow,log_exp]
 unfold M;linarith only[(L58_s5 #R p).2,(L58_s5 K h).1]
set_option maxHeartbeats 2000000 in
lemma L58_s66(r:disj P)(t:U∈P)(u:19/10*L n<=(#U:ℝ))(f:#U<=b)(v:(b:ℝ)<=2*L n)(x:log (2*L n)<=w)(l:w<=27/100*log n) {A:Fam n}(o:∀ V∈A,14/10*L n<=(#(V∩U):ℝ)∧#V<=b):
  (∑ V∈A,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)+w*(#V-(#U:ℝ))))<=exp (20*(L n)^3*exp (-w)):=by
 let W:=fun V:Block n=>exp (log 2*((#(inside P∩pairs V):ℝ) - d #V)+w*(#V-(#U:ℝ)))
 have y:W U<=1:=by
  have p:=card_le_card (show inside P∩pairs U⊆pairs U from inter_subset_right);rw[pairs,card_powersetCard] at p
  have z:(#(inside P∩pairs U):ℝ)<=d #U:=Nat.cast_le.mpr p;unfold W;rw[<-exp_zero,exp_le_exp];linarith[L58_s3 z L58_s1.le]
 let S:=range (b+1)×ˢrange (b+1)
 let g:=fun V:Block n=>(#(U\V),#(V\U))
 have B (V)(e:V∈A.erase U):g V∈S:=by
  have C:=(o V (mem_erase.mp e).2).2;exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans f)),
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans C))⟩
 have c:(∑ V∈A.erase U,W V)<=20*(L n)^3*exp (-w):=by
  rw[<-sum_fiberwise_of_maps_to B]
  trans ∑ _i∈S,2*L n*exp (-w)
  ·apply sum_le_sum
   intro i _
   let a:=i.1
   let s:=i.2
   let A:=(A.erase U).filter fun V=>g V=i
   have dg (V)(e:V∈A):14/10*L n<=(#(V∩U):ℝ)∧V≠U∧#(U\V)=a∧#(V\U)=s:=by
    obtain ⟨e,q⟩:=mem_filter.mp e
    obtain ⟨m,e⟩:=mem_erase.mp e;exact ⟨(o V e).1,m,congrArg Prod.fst q,congrArg Prod.snd q⟩
   let f':=fun V:Block n=>(U\V,V\U)
   have D:∀ V∈A,f' V∈U.powersetCard a×ˢ(univ:Block n).powersetCard s:=by
    intro V r;exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,(dg V r).2.2.1⟩,mem_powersetCard.mpr ⟨subset_univ _,(dg V r).2.2.2⟩⟩
   have e:Set.InjOn f' ↑A:=by
    intro X _ Y _ u;have m:U\X=U\Y:=congrArg Prod.fst u
    have o:X\U=Y\U:=congrArg Prod.snd u;ext x
    have a:x∈U\X↔x∈U\Y:=by rw[m]
    have b:x∈X\U↔x∈Y\U:=by rw[o]
    simp only[Finset.mem_sdiff] at a b;tauto
   have vv:=card_le_card_of_injOn f' (s:=A) (t:=U.powersetCard a×ˢ(univ:Block n).powersetCard s) (fun _ h=>D _ h) e
   rw[card_product,card_powersetCard,card_powersetCard,card_univ,Fintype.card_fin] at vv
   have p:(#A:ℝ)<=(2*L n)^a*(n:ℝ)^s:=by
    have g:=vv.trans (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _))
    refine le_trans (mod_cast g:(#A:ℝ)<=(#U:ℝ)^a*(n:ℝ)^s) ?_
    exact L58_s2 (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr f).trans v) a) (by positivity)
   change (∑ V∈A,W V)<=_
   trans ∑ _V∈A,exp (log (2*L n)-w - a*log (2*L n)-s*log n)
   ·apply sum_le_sum
    intro V E;obtain ⟨F,H,m,o⟩:=dg V E
    have g:log 2*((#(inside P∩pairs V):ℝ)-d #V)+w*(#V-(#U:ℝ))<=log (2*L n)-w - #(U\V)*log (2*L n)-#(V\U)*log n:=by
     have v:=L58_s27 r t V
     have y:(#(V\U):ℝ)+#(V∩U)=#V:=by
      exact_mod_cast card_sdiff_add_card_inter V U
     have i:(#(U\V):ℝ)+#(V∩U)=#U:=by
      rw[inter_comm]
      exact_mod_cast card_sdiff_add_card_inter U V
     have b:=L58_s1
     have z:=(L58_s57 Z).1
     have A:=(L58_s52 Z).2.2.2.2.1
     have o:log n+w-log 2*#(V∩U)<=0:=by
      linarith[L58_s3 F b.le]
     have p:=L58_s3 v b.le
     have c:=congrArg (fun x=>w*x) y
     have a:=congrArg (fun x=>w*x) i
     by_cases h:#(U\V)=0
     ·have j:(1:ℝ)<=#(V\U):=by
       have B:V\U≠∅:=by
        intro l;exact H (le_antisymm (sdiff_eq_empty_iff_subset.mp l) (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)))
       exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr B)
      simp only[h,Nat.cast_zero,zero_mul,zero_add] at i a ⊢
      have C:log n+w-log 2*#(V∩U)<=-w:=by
       linarith only[L58_s3 u b.le,A,l,z,congrArg (fun x=>log 2*x) i]
      have m:0<=log (2*L n):=log_nonneg (by linarith[(L58_s52 Z).1]);linarith only[mul_le_mul_of_nonpos_right j o,C,c,a,p,m]
     have j:(1:ℝ)<=#(U\V):=mod_cast (show 1<=#(U\V) by omega)
     linarith only[p,c,a,L58_s3 o (Nat.cast_nonneg (α:=ℝ) #(V\U)),L58_s2 j (sub_nonneg.mpr x)]
    rw[m,o] at g;exact exp_le_exp.mpr g
   rw[sum_const,nsmul_eq_mul]
   refine (L58_s2 p (exp_pos _).le).trans_eq ?_
   have q:=L58_s51 Z
   have I:0<2*L n:=by linarith[(L58_s52 Z).1]
   rw[exp_sub,exp_sub,sub_eq_add_neg,exp_add,exp_nat_mul,exp_nat_mul,exp_log I,exp_log q];field_simp
  unfold S;rw[sum_const,nsmul_eq_mul,card_product,card_range];push_cast;have H:=(L58_s52 Z).1
  have D:=pow_le_pow_left₀ (by positivity:(0:ℝ)<=b+1) (by linarith:(b:ℝ)+1<=3*L n) 2
  have E:=(L58_s57 Z).2.1
  have F:((b:ℝ)+1)*((b:ℝ)+1)*(2*L n)<=20*(L n)^3:=by
   linarith[L58_s2 D (show 0<=L n by linarith),show 0<=(L n)^3 by positivity]
  rw[<-mul_assoc];exact L58_s2 F (exp_pos _).le
 change (∑ V∈A,W V)<=_
 by_cases h:U∈A
 ·rw[<-sum_erase_add _ _ h]
  exact (add_le_add c y).trans (add_one_le_exp _)
 rw[erase_eq_of_notMem h] at c;linarith[add_one_le_exp (20*(L n)^3*exp (-w))]
set_option maxHeartbeats 800000 in
lemma L58_s67(N:disj P)(E:∀ U∈P,19/10*L n<=(#U:ℝ)∧#U<=c)(F:(c:ℝ)<=2*L n)(O:log (2*L n)<=w)(H:w<=27/100*log n)(q:∀ Q∈B,disj Q∧#Q=m∧
   ∀ V∈Q,#V<=c∧∃ U∈P,14/10*L n<=(#(V∩U):ℝ))
  {D:ℝ}(hD:∀ Q∈B,∀ T⊆P,#T=m->(#(unionV T):ℝ)-#(unionV Q)<=D):
  (∑ Q∈B,∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=((#P).choose m:ℝ)*exp (m*(20*(L n)^3*exp (-w))+w*D):=by
 let X:=B.biUnion id
 have R (V:Block n)(o:V∈X):#V<=c∧∃ U∈P,14/10*L n<=(#(V∩U):ℝ):=by
  obtain ⟨Q,b,i⟩:=mem_biUnion.mp o;exact (q Q b).2.2 V i
 let f:=fun V:Block n=>Classical.epsilon (fun U=>U∈P∧14/10*L n<=(#(V∩U):ℝ))
 have y (V)(o:V∈X):f V∈P∧14/10*L n<=(#(V∩f V):ℝ):=Classical.epsilon_spec (R V o).2
 have z (Q)(j:Q∈B):Q⊆X:=fun V o=>mem_biUnion.mpr ⟨Q,j,o⟩
 have I (Q)(j:Q∈B):Set.InjOn f ↑Q:=by
  intro V i W Y J
  by_contra hh
  have Z':=y _ (z Q j i);have h2:=y _ (z Q j Y);rw[<-J] at h2
  have p:Disjoint (V∩f V) (W∩f V):=((q Q j).1 i Y hh).mono_left (show V∩f V⊆V from inter_subset_left) |>.mono_right (show W∩f V⊆W from inter_subset_left)
  have e:V∩f V∪W∩f V⊆f V:=union_subset inter_subset_right inter_subset_right
  have r:=(card_le_card e).trans (E _ Z'.1).2;rw[card_union_of_disjoint p] at r
  have s:(#(V∩f V):ℝ)+#(W∩f V)<=c:=mod_cast r;linarith[(L58_s52 Z).1,Z'.2,h2.2]
 have t (Q)(j:Q∈B):Q.image f∈P.powersetCard m:=by
  apply mem_powersetCard.mpr
  refine ⟨?_,(card_image_of_injOn (I Q j)).trans (q Q j).2.1⟩;intro U u;obtain ⟨V,i,rfl⟩:=mem_image.mp u;exact (y V (z Q j i)).1
 let W:=fun V:Block n=>exp (log 2*((#(inside P∩pairs V):ℝ) - d #V)+w*(#V-(#(f V):ℝ)))
 let A:=20*(L n)^3*exp (-w)
 have v (U)(u:U∈P):(∑ V∈X with f V=U,W V)<=exp A:=by
  refine le_trans ?_ (L58_s66 Z N u (E U u).1 (E U u).2 F O H (A:=X.filter (fun V=>f V=U)) ?_)
  ·apply sum_le_sum
   intro V i;unfold W;rw[(mem_filter.mp i).2]
  intro V i;obtain ⟨o,rfl⟩:=mem_filter.mp i;exact ⟨(y V o).2,(R V o).1⟩
 have x:(∑ Q∈B,∏ V∈Q,W V)<=((#P).choose m:ℝ)*exp (m*A):=by
  rw[<-sum_fiberwise_of_maps_to (g:=fun Q:Fam n=>Q.image f) t]
  trans ∑ _T∈P.powersetCard m,exp (m*A)
  ·apply sum_le_sum
   intro T hT;obtain ⟨e,F⟩:=mem_powersetCard.mp hT;rw[exp_nat_mul,<-F]
   refine L58_s35 f W (fun _=>(exp_pos _).le) ?_ (fun U h=>v U (e h));intro Q b;obtain ⟨b,J⟩:=mem_filter.mp b;exact ⟨z Q b,J,I Q b⟩
  rw[sum_const,nsmul_eq_mul,card_powersetCard]
 rw[exp_add,<-mul_assoc]
 refine le_trans ?_ (L58_s2 x (exp_pos _).le);rw[sum_mul];apply sum_le_sum;intro Q b
 obtain ⟨r,s⟩:=mem_powersetCard.mp (t Q b)
 have l:=hD Q b _ r s;unfold unionV at l
 have p:((Q.image f:Fam n):Set (Block n)).PairwiseDisjoint id:=fun _ ha _ q=>N (r ha) (r q)
 rw[card_biUnion p,card_biUnion (show (Q:Set (Block n)).PairwiseDisjoint id
  from (q Q b).1),Nat.cast_sum,Nat.cast_sum,sum_image (I _ b)] at l
 simp only[id] at l
 have K:0<=w:=(log_nonneg (by linarith[(L58_s52 Z).1]:1<=2*L n)).trans O;unfold W
 rw[<-exp_sum,<-exp_sum,<-exp_add,exp_le_exp,sum_add_distrib,<-mul_sum (a:=w),sum_sub_distrib];linarith only[L58_s3 l K]
lemma L58_s68(E:t=(n:ℝ)/k)(s:|t-g n|<=1/1000)(F:t+1<=(c:ℝ))(K:(c:ℝ)<=t+2)(u:(c:ℝ)<=2*L n)(q:Saddle n k c z):log n+2<=log z∧log z+1-log n<=352/1000*t:=by
 obtain ⟨e,H,b,v,l⟩:=L58_s55 Z (show |t-g n|<=5 by linarith)
 have A:=(L58_s52 Z).1
 have B:0<(c:ℝ):=by linarith
 have m:1<=c:=Nat.cast_pos.mp B
 have o:log c<=log n/1000000:=(log_le_log B u).trans (L58_s57 Z).2.2.1
 have C:=L58_s9 m q E b
 have w (i:ℕ)(d:1<=i)(a:i<=c):((i:ℝ)-t)*(log z-log i-((i:ℝ)+t-1)/2*log 2)<=2*log c+6:=by
  have p:(0:ℝ)< i:=mod_cast d
  have s:=log_le_log (L58_s6 q.1 i).1 (single_le_sum (f:=wt z) (fun j _=>(L58_s6 q.1 j).1.le) (mem_Icc.mpr ⟨d,a⟩))
  rw[(L58_s6 q.1 i).2] at s;have x:=L58_s4 b p;unfold Hpoly at C;linarith only[C,s,(L58_s5 i d).2,x,log_le_log p (Nat.cast_le.mpr a)]
 have N:=L58_s1
 have D:0<=log c:=log_nonneg (by linarith)
 constructor
 ·let i:=⌊t⌋₊-1
  have d:1<=i:=by
   have w:=Nat.lt_floor_add_one t
   have h:2<=⌊t⌋₊:=by exact_mod_cast (show (2:ℝ)<=⌊t⌋₊ by linarith)
   unfold i;omega
  have I:t-2<=i∧(i:ℝ)<=t-1:=by
   have x:1<=⌊t⌋₊:=Nat.floor_pos.mpr (by linarith);unfold i;rw[Nat.cast_sub x,Nat.cast_one]
   constructor<;>linarith[Nat.floor_le b.le,Nat.lt_floor_add_one t]
  have a:=Nat.cast_le.mp (show (i:ℝ)<=c by linarith)
  have y:log i+((i:ℝ)+t-1)/2*log 2≥6/10*t:=by
   linarith[log_nonneg (show (1:ℝ)<=i by exact_mod_cast d),L58_s3 log_two_gt_d9.le (show 0<=(i:ℝ)+t-1 by linarith)]
  by_contra! h
  linarith only[w i d a,o,e,A,l,y,h,mul_nonneg (show 0<=t-1-i by linarith) (show 0<=log i+((i:ℝ)+t-1)/2*log 2-log z by linarith)]
 ·have J:((c:ℝ)+t-1)/2*log 2<=694/1000*t:=by
   linarith[L58_s3 log_two_lt_d9.le (show 0<=(c:ℝ)+t-1 by linarith)]
  by_contra! h
  linarith only[w c m le_rfl,J,h,o,v,l,e,A,mul_nonneg (show 0<=(c:ℝ)-t-1 by linarith) (show 0<=log z-log c-((c:ℝ)+t-1)/2*log 2 by linarith)]
lemma L58_s69(h:Rounded n n k c r)(l:t=(n:ℝ)/k)(m:|t-g n|<=1/1000)(b:Q∈shapes (univ:Block n) k c r):∀ V∈Q,19/10*L n<=(#V:ℝ)∧#V<=c∧
   t-10*sqrt (L n)<=#V∧(#V:ℝ)<=t+10*sqrt (L n):=by
 intro V d;simp only[shapes,bins,mem_filter] at b
 have e:=b.1.2.2.2.2 V d
 have f:#V∈Icc 1 c:=mem_Icc.mpr e
 have i:0<r #V:=by
  rw[<-b.2 #V f];exact card_pos.mpr ⟨V,mem_filter.mpr ⟨d,rfl⟩⟩
 have o:=abs_le.mp (h.2.2.1 #V f i)
 have p:=(L58_s57 Z).2.2.2.1
 have j:=(L58_s55 Z (show |t-g n|<=5 by linarith)).1
 exact ⟨by linarith[(L58_s57 Z).2.1],e.2,by linarith,by linarith⟩
lemma L58_s70:10^8*(L n)^9<=powN n (3/100):=by
 obtain ⟨c,_⟩:=L58_s50 Z
 have d:0<(n:ℝ):=by linarith
 have e:=(L58_s57 Z).2.1
 have b:=pow_le_pow_left₀ (by positivity) (L58_s53 Z).1 3;unfold powN at *
 rw[<-rpow_mul_natCast d.le,show (1/100:ℝ)*(↑(3:ℕ):ℝ)=3/100 by norm_num] at b
 linarith only[b,show 0<=(L n)^9 by positivity]
set_option maxHeartbeats 800000 in
lemma L58_s71(h:0<k)(p:t=(n:ℝ)/k)(E:|t-g n|<=1/1000)(q:Rounded n n k c r)(v:SubGaussian n k c)(s:0<zeta n k c)(w:Q∈shapes (univ:Block n) k c r):
  (∑ V∈Q,exp (t-#V))<=(k:ℝ)*exp (77/100):=by
 have a:(0:ℝ)<k:=mod_cast h
 have x:t<=((n/k:ℕ):ℝ)+1:=by
  rw[p,div_le_iff₀ a,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n h).le
 let z:=zeta n k c
 let l:=fun i=>k*distSize c z i
 have y (i:ℕ)(A:i∈Icc 1 c):(r i:ℝ)*exp (t-i)<=(k:ℝ)*(distSize c z i*exp (t-i))+|(r i:ℝ)-l i| *3:=by
  by_cases m:(r i:ℝ)<=l i
  ·have u:=L58_s2 m (exp_pos (t-i)).le
   unfold l at *;linarith[abs_nonneg ((r i:ℝ)-k*distSize c z i)]
  have d:t-i<=1:=by
   by_cases B:i=n/k
   ·subst i;linarith
   by_cases o:i=n/k+1
   ·subst i;push_cast;linarith
   have e:=q.2.2.2.1 i A B o
   exfalso
   apply m;rw[e];apply Nat.floor_le;unfold distSize;exact mul_nonneg a.le (div_nonneg (L58_s6 s i).1.le (sum_nonneg (fun j _=>(L58_s6 s j).1.le)))
  have e:exp (t-i)<=3:=(exp_le_exp.mpr d).trans (by linarith[exp_one_lt_d9])
  have u:=L58_s3 e (sub_nonneg.mpr (le_of_not_ge m));have f:=le_abs_self ((r i:ℝ)-l i);unfold l at *;linarith only[u,f]
 rw[L58_s34 w (fun i=>exp (t-i))]
 refine (sum_le_sum y).trans ?_;rw[sum_add_distrib,<-mul_sum,<-sum_mul]
 have f:=v (-1);simp only[show ∀ i:ℕ,(-1:ℝ)*((i:ℝ)-(n:ℝ)/k)=t-i by intro i;rw[p];ring,show (3*(-1:ℝ)^2/4)=3/4 by norm_num] at f
 have e:exp (3/4)+1/100<=exp (77/100):=by
  rw[show (77/100:ℝ)=3/4+2/100 by norm_num,exp_add]
  linarith[L58_s3 (add_one_le_exp (2/100)) (exp_pos (3/4)).le,add_one_le_exp (3/4)]
 have F:=(L58_s52 Z).1
 have C:powN n (3/100)<=k:=by
  have d:=(L58_s55 Z (show |t-g n|<=5 by linarith)).2.1
  exact (rpow_le_rpow_of_exponent_le (L58_s50 Z).1 (by norm_num:(3:ℝ)/100<=4/5)).trans (L58_s56 Z h (by linarith))
 have D:3*(L n)^4<=(k:ℝ)/100:=by
  linarith only[L58_s70 Z,C,a,pow_le_pow_right₀ (by linarith:1<=L n) (by decide:4<=9)]
 unfold l z;linarith only[D,q.2.2.2.2,L58_s3 f a.le,L58_s3 e a.le]
lemma L58_s72(A:0<k)(j:k<=n)(r:powN n (74/100)<=K)(B:m+K=k)(I:|t-g n|<=1/1000):let l:=log k-log K;let w:=4*log (2*L n)+l
  log (2*L n)<=w∧w<=27/100*log n∧
  m*(20*(L n)^3*exp (-w))+w*(20*sqrt (L n)*(min m K:ℕ))<=t*(2/1000*(min m K:ℕ)+1/1000*K*l):=by
 intro l w
 obtain ⟨J,s,u,C,o⟩:=L58_s57 Z
 have v:=(L58_s52 Z).1
 have e:(0:ℝ)<k:=mod_cast A
 have d:=L58_s51 Z
 have b:(0:ℝ)<K:=(rpow_pos_of_pos d _).trans_le r
 have x:(m:ℝ)+K=k:=mod_cast B
 have c:0<=l:=sub_nonneg.mpr (log_le_log b (by linarith[(Nat.cast_nonneg (α:=ℝ) m)]))
 have D:l<=26/100*log n:=by
  have y:=log_le_log (rpow_pos_of_pos d _) r;rw[log_rpow d] at y;unfold l;linarith only[y,log_le_log e (Nat.cast_le.mpr j)]
 have E:0<=log (2*L n):=log_nonneg (by linarith)
 refine ⟨by unfold w;linarith,by unfold w;linarith,?_⟩
 let a:=((min m K:ℕ):ℝ)
 have f:0<=a:=by unfold a;positivity
 have p:a<=(K:ℝ):=Nat.cast_le.mpr (min_le_right _ _)
 have z:=(L58_s55 Z (show |t-g n|<=5 by linarith)).1
 have F:exp (-w)=K/((k:ℝ)*(2*L n)^4):=by
  unfold w l;rw[exp_neg,exp_add,exp_sub,exp_log e,exp_log b,show (4:ℝ)=↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)]
  field_simp
 have q:(m:ℝ)*K<=a*k:=by
  unfold a
  rcases le_total m K with h|h
  ·rw[min_eq_left h]
   exact L58_s3 (mod_cast (show K<=k by omega)) (by positivity)
  rw[min_eq_right h,mul_comm];exact L58_s3 (mod_cast (show m<=k by omega)) (by positivity)
 have H:(m:ℝ)*(20*(L n)^3*exp (-w))<=2*a:=by
  rw[F,<-mul_div_assoc,<-mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only[L58_s2 q (show 0<=(L n)^3 by positivity),L58_s3 v (show 0<=a*k*(L n)^3 by positivity),show 0<=a*k*(L n)^3 by positivity]
 change _+w*(20*sqrt (L n)*a)<=t*(2/1000*a+1/1000*K*l);unfold w
 linarith only[H,L58_s2 o f,L58_s2 z f,L58_s2 v f,f,L58_s2 C (mul_nonneg f c),L58_s2 p (mul_nonneg s.le c),
  L58_s2 z (mul_nonneg b.le c),mul_nonneg (mul_nonneg s.le b.le) c]
set_option maxHeartbeats 800000 in
lemma L58_s73(I:0<k)(J:0<K)(u:K<=k)(N:0<M)(w:t=(n:ℝ)/k)(W:|t-g n|<=1/1000)(O:(t-10*sqrt (L n))*K<=(M:ℝ))(P:(M:ℝ)<=(t+10*sqrt (L n))*K)(Q:0<=S n k c)
  (E:log n+2<=log (zeta n k c))
  (j:log (zeta n k c)+1-log n<=352/1000*t)
  {D:ℝ}(R:t*K-M<=D)(y:0<=D):
  let z:=zeta n k c
  let r:=M*log M-M-K*log K+K+K*log (Hpoly c z) - M*log z
  r<=S n k c+t*(352/1000*D-999/1000*K*(log k-log K)):=by
 intro z v
 have d:(0:ℝ)<k:=mod_cast I
 have a:(0:ℝ)<K:=mod_cast J
 have e:(0:ℝ)<M:=mod_cast N
 have m:(K:ℝ)<=k:=mod_cast u
 have A:=L58_s51 Z
 have b:0<t:=by rw[w];positivity
 have o:=(L58_s55 Z (show |t-g n|<=5 by linarith)).1
 have T:(M:ℝ)-K≥999/1000*t*K:=by
  linarith only[O,L58_s2 o a.le,L58_s2 (L58_s57 Z).2.2.2.1 a.le,L58_s2 (L58_s52 Z).1 a.le,a]
 have U:(M:ℝ)<=2*t*K:=by
  linarith only[P,L58_s2 o a.le,L58_s2 (L58_s57 Z).2.2.2.1 a.le,L58_s2 (L58_s52 Z).1 a.le,a]
 let l:=log k-log K
 have B:0<=l:=sub_nonneg.mpr (log_le_log a m)
 have p:t*k=(n:ℝ):=by rw[w,div_mul_cancel₀ _ d.ne']
 have V:t*K*(log n-1-log z)+K*(1+log (Hpoly c z)-log k)<=S n k c:=by
  apply le_of_mul_le_mul_left _ d;have f:=L58_s2 m Q;unfold S at f ⊢;unfold z
  dsimp only at f ⊢;linarith only[f,congrArg (fun x=>x*K*(log n-1-log (zeta n k c))) p]
 have F:(M:ℝ)*(log M-log n+l)+(t*K-M)*(log z+1-log n)<=D*(352/1000*t):=by
  have C:log M-log n+l=log M-log (t*K):=by
   rw[log_mul b.ne' a.ne',w,log_div A.ne' d.ne'];unfold l;ring
  rw[C]
  change log n+2<=log z at E
  change log z+1-log n<=352/1000*t at j
  rcases le_total (M:ℝ) (t*K) with i|i
  ·have q:=sub_nonpos.mpr (log_le_log e i)
   linarith only[mul_nonpos_of_nonneg_of_nonpos e.le q,L58_s3 j (sub_nonneg.mpr i),L58_s2 R (show 0<=352/1000*t by positivity)]
  ·have s:=sub_nonneg.mpr (log_le_log (mul_pos b a) i)
   linarith only[L58_s4 (mul_pos b a) e,L58_s2 U s,L58_s2 E (sub_nonneg.mpr i),i,mul_nonneg y b.le]
 have H:=L58_s2 T B;unfold v;unfold l at F H;linarith only[F,H,V]
set_option maxHeartbeats 800000 in
lemma L58_s74(s:0<k)(u:k<=n)(C:0<K)(z:m+K=k)(R:|t-g n|<=1/1000):let l:=log k-log K;let D:=min ((192:ℝ)/100*m) (K*(l+77/100))
  let a:=((min m K:ℕ):ℝ)
  ∃ F:ℝ,(k.choose m:ℝ)<=exp F∧F+t*(2/1000*a+1/1000*K*l)+t*(352/1000*D-999/1000*K*l)<=powN n (1/2):=by
 intro l D a
 have d:(0:ℝ)<k:=mod_cast s
 have E:=(L58_s50 Z).1
 have o:(0:ℝ)<n:=by linarith
 have c:(0:ℝ)<K:=mod_cast C
 have f:(0:ℝ)<=m:=by positivity
 have e:(m:ℝ)+K=k:=mod_cast z
 have H:a<=(K:ℝ):=Nat.cast_le.mpr (min_le_right _ _)
 have p:a<=(m:ℝ):=Nat.cast_le.mpr (min_le_left _ _)
 have A:D<=192/100*m:=min_le_left _ _
 have v:D<=K*(l+77/100):=min_le_right _ _
 obtain ⟨I,_,b,_,w⟩:=L58_s55 Z (show |t-g n|<=5 by linarith)
 have i:10000<=t:=by linarith only[I,(L58_s52 Z).1]
 have x:0<powN n (1/2):=rpow_pos_of_pos o _
 obtain ⟨J,N,O⟩:=L58_s39 d c (by linarith)
 rcases le_total (K:ℝ) (64/100*k) with h|h
 ·refine ⟨K*l+K,?_,?_⟩
  ·rw[Nat.choose_symm_of_eq_add z.symm]
   exact L58_s40 s c
  have B:43/100<=l:=N h
  have P:0<=l:=by linarith only[B]
  have j:=L58_s3 B c.le;linarith only[x,j,L58_s3 j b.le,L58_s3 H b.le,L58_s3 v b.le,L58_s2 i c.le,L58_s2 i (mul_nonneg c.le P),c]
 rcases le_total (K:ℝ) (95/100*k) with y|y
 ·refine ⟨k,?_,?_⟩
  ·have Q:(k.choose m:ℝ)<=(2:ℝ)^k:=mod_cast Nat.choose_le_two_pow k m
   refine Q.trans ?_;rw[<-exp_log (by norm_num:(0:ℝ)<2),<-exp_nat_mul,exp_le_exp];linarith only[L58_s3 log_two_lt_d9.le d.le,d]
  have j:69/100*m<=K*l:=by unfold l;linarith only[J h,e]
  linarith only[x,L58_s3 j b.le,L58_s3 p b.le,L58_s3 A b.le,L58_s2 i f,f,e,y,d]
 refine ⟨m*(log k-log (powN n (1/2)))+powN n (1/2),L58_s40 s x,?_⟩
 have j:95/100*m<=K*l:=by unfold l;linarith only[O y,e]
 have q:log k-log (powN n (1/2))<=t*(174/1000):=by
  unfold powN;rw[log_rpow o];linarith only[w,log_le_log d (Nat.cast_le.mpr u)]
 linarith only[L58_s3 j b.le,L58_s3 p b.le,L58_s3 A b.le,L58_s3 q f,mul_nonneg b.le f]
lemma L58_s75(l:K<=n)(m:0<M)(o:M<=n)(p:(c:ℝ)<=2*L n):log M+K*c*(3*powN n (-55/100))<=powN n (1/2):=by
 have q:=(L58_s50 Z).1
 have a:0<(n:ℝ):=by linarith
 obtain ⟨r,i,_,j⟩:=L58_s60 Z
 have s:=(L58_s52 Z).1
 have t:0<powN n (-55/100):=rpow_pos_of_pos a _
 have u:(n:ℝ)*powN n (-55/100)=powN n (45/100):=by
  unfold powN;rw[show (45:ℝ)/100=1+-55/100 by norm_num,rpow_add a,rpow_one]
 have f:powN n (1/2)=powN n (45/100)*powN n (5/100):=by
  unfold powN;rw[<-rpow_add a];norm_num
 have g:0<(M:ℝ):=mod_cast m
 have h:=mul_le_mul (show (K:ℝ)<=n by exact_mod_cast l) p (by positivity) a.le
 have b:=(log_le_log g (show (M:ℝ)<=n by exact_mod_cast o)).trans r
 have v:K*c*(3*powN n (-55/100))<=6*L n*powN n (45/100):=by
  rw[<-u];linarith only[L58_s2 h t.le]
 have d:1000*L n*powN n (45/100)<=powN n (1/2):=by
  rw[f,mul_comm (powN n (45/100))];exact L58_s2 (by linarith only[i,j (5/100) (by norm_num)]) (rpow_pos_of_pos a _).le
 linarith only[b,v,d,j (1/2) (by norm_num),i,s]
lemma L58_s76(p:(c:ℝ)<=2*L n)(q:B⊆bins R K c)(P:Fam n):(∑ Q∈B,∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=exp ((#R:ℝ)*log n+K*log n):=by
 let f:=fun V:Block n=>exp (log 2*((#(inside P∩pairs V):ℝ)-d #V))
 have g:∀ V,0<=f V:=fun V=>(exp_pos _).le
 have r:∀ V,f V<=1:=by
  intro V;apply exp_le_one_iff.mpr
  refine mul_nonpos_of_nonneg_of_nonpos (L58_s1.le) (sub_nonpos.mpr ?_)
  have h:=card_le_card (inter_subset_right (s₁:=inside P) (s₂:=pairs V));unfold pairs at h;rw[card_powersetCard] at h;exact Nat.cast_le.mpr h
 have l:=L58_s32 c (fun _=>1) (fun _=>zero_le_one) f (fun _=>0) g (fun _=>le_rfl) (fun _=>0) (fun _=>0) (by intros;simp) (by
   intro T i j _ _;simp only[mul_zero,exp_zero,mul_one]
   exact (sum_le_sum (s:=T.powersetCard i) (fun V _=>r V)).trans (by simp[card_powersetCard])) R K
 simp only[mul_zero,exp_zero,mul_one] at l
 refine (sum_le_sum_of_subset_of_nonneg q (fun Q _ _=>prod_nonneg (fun V _=>g V))).trans (l.trans ?_)
 have e:=L58_s51 Z;rw[exp_add,exp_nat_mul,exp_nat_mul,exp_log e]
 have t:(#R:ℝ)<=n:=mod_cast (show #R<=n by simpa using card_le_univ R)
 have m (i:ℕ):(1:ℝ)<=i.factorial:=mod_cast Nat.factorial_pos i
 have a:0<=∑ i∈Icc 1 c,(1:ℝ)/i.factorial:=sum_nonneg (fun i _=>by positivity)
 refine mul_le_mul ?_ (pow_le_pow_left₀ a ?_ _) (pow_nonneg a K) (by positivity)
 ·refine (div_le_self (by positivity) (m K)).trans ?_
  exact (show ((#R).factorial:ℝ)<=(#R:ℝ)^#R by
   exact_mod_cast Nat.factorial_le_pow #R).trans (pow_le_pow_left₀ (by positivity) t _)
 have o:=sum_le_sum (s:=Icc 1 c) (fun i _=>div_le_self zero_le_one (m i))
 simp only[sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at o
 exact o.trans (by linarith only[p,(L58_s60 Z).2.1,(L58_s53 Z).2,(L58_s52 Z).1])
set_option maxHeartbeats 800000 in
lemma L58_s77(f:k<=n)(o:m+K=k)(j:(K:ℝ)<=powN n (74/100)):let w:=26/100*log n
  log (2*L n)<=w∧w<=27/100*log n∧
  (k.choose m:ℝ)*exp (m*(20*(L n)^3*exp (-w))+w*(20*sqrt (L n)*(min m K:ℕ)))*exp (K*(2*L n+1)*log n)<=exp (powN n (4/5)/2):=by
 intro w
 have a:=L58_s51 Z
 obtain ⟨p,c,l,A,_⟩:=L58_s57 Z
 refine ⟨by unfold w;linarith,by unfold w;linarith,?_⟩
 have g:(k.choose m:ℝ)<=exp (K*log n):=by
  rw[Nat.choose_symm_of_eq_add o.symm,exp_nat_mul,exp_log a]
  exact (show (k.choose K:ℝ)<=(k:ℝ)^K by exact_mod_cast Nat.choose_le_pow k K).trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr f) _)
 refine (L58_s2 (L58_s2 g (exp_pos _).le) (exp_pos _).le).trans ?_;rw[<-exp_add,<-exp_add,exp_le_exp]
 let x:=powN n (74/100)
 have b:0<x:=rpow_pos_of_pos a _
 have q:(n:ℝ)*exp (-w)=x:=by
  unfold w x powN;rw[show (74:ℝ)/100=1+-26/100 by norm_num,rpow_add a,rpow_one,rpow_def_of_pos a]
  congr 2
  ring
 have r:m*(20*(L n)^3*exp (-w))<=20*(L n)^3*x:=by
  have h:(m:ℝ)<=n:=mod_cast (show m<=n by omega);rw[<-q]
  linarith only[L58_s2 h (show 0<=(L n)^3*exp (-w) by positivity)]
 obtain ⟨d,s,t,u⟩:=L58_s60 Z
 have v:sqrt (L n)*((min m K:ℕ):ℝ)<=L n*x:=mul_le_mul (by linarith) ((Nat.cast_le.mpr (min_le_right _ _)).trans j) (by positivity) c.le
 have y:w*(20*sqrt (L n)*(min m K:ℕ))<=6*(L n)^2*x:=by
  unfold w;linarith only[mul_le_mul d v (by positivity) c.le,mul_pos (pow_pos c 2) b]
 have i:=mul_le_mul j d p.le b.le
 have z:1000*(L n)^3*x<=powN n (4/5):=by
  refine (L58_s2 (u (6/100) (by norm_num)) b.le).trans ?_;unfold x powN;rw[<-rpow_add a];norm_num
 change (K:ℝ)*log n<=x*L n at i;linarith only[r,y,i,L58_s2 i c.le,L58_s2 s b.le,L58_s2 t b.le,z,mul_pos (pow_pos c 3) b]
lemma L58_s78(p:Rounded n n k c r)(q:t=(n:ℝ)/k)(s:|t-g n|<=1/1000) {P Q T H:Fam n}(u:P∈shapes (univ:Block n) k c r)(v:Q∈shapes (univ:Block n) k c r)
  (w:T⊆P)(d:#T=m)(x:H⊆Q)(y:#H=m)(z:m+K=k):
  (#(unionV T):ℝ)-#(unionV H)<=20*sqrt (L n)*(min m K:ℕ):=by
 have A:=(L58_s42 u)
 have B:=(L58_s42 v)
 have C:=(mem_filter.mp A).2.1
 have e:=(mem_filter.mp B).2.1
 have D:=fun U f=>(L58_s69 Z p q s u U f).2.2
 have E:=fun U f=>(L58_s69 Z p q s v U f).2.2
 rcases le_total m K with h|h
 ·have a:=(L58_s38 C D w).2
  have b:=(L58_s38 e E x).1;rw[d] at a;rw[y] at b;rw[min_eq_left h];linarith only[a,b]
 have a:=(L58_s38 C D (show P\T⊆P from sdiff_subset)).1
 have b:=(L58_s38 e E (show Q\H⊆Q from sdiff_subset)).2
 obtain ⟨F,i⟩:=L58_s41 A w d z
 obtain ⟨I,j⟩:=L58_s41 B x y z;rw[(mem_filter.mp F).2.2.2.1] at a;rw[(mem_filter.mp I).2.2.2.1] at b;rw[min_eq_right h]
 have J:(#(unionV (P\T)):ℝ)+#(unionV T)=n:=mod_cast i
 have l:(#(unionV (Q\H)):ℝ)+#(unionV H)=n:=mod_cast j;linarith only[a,b,J,l]
set_option maxHeartbeats 800000 in
lemma L58_s79(I:Rounded n n k c r)(N:t=(n:ℝ)/k)(O:|t-g n|<=1/1000)(hc:(c:ℝ)<=2*L n)(x:P∈shapes (univ:Block n) k c r)(hm:m+K=k)
  (R:log (2*L n)<=w)(hw2:w<=27/100*log n)
  {E:ℝ}
  (he:∀ Q∈shapes (univ:Block n) k c r,∀ H⊆Q,#H=m->∀ B⊆bins (leftV H) K c,(∀ A∈B,∀ V∈A,∀ U∈P,(#(V∩U):ℝ)<=14/10*L n)->
    (∑ A∈B,∏ V∈A,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=exp E):
  let g:=fun Q:Fam n=>Q.filter fun V=>∃ U∈P,14/10*L n<=(#(V∩U):ℝ);let C:=shapes (univ:Block n) k c r
  (∑ Q∈C with #(g Q)=m,∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=(k.choose m:ℝ)*exp (m*(20*(L n)^3*exp (-w))+w*(20*sqrt (L n)*(min m K:ℕ)))*exp E:=by
 intro g C
 let F:=C.filter fun Q=>#(g Q)=m
 let J:=F.image g
 let W:=fun V:Block n=> exp (log 2*((#(inside P∩pairs V):ℝ)-d #V))
 have o (Q:Fam n):g Q⊆Q:=filter_subset _ _
 have h1 (H:Fam n)(q:H∈J):∃ Q∈C,H⊆Q∧#H=m∧H=g Q:=by
  obtain ⟨Q,e,rfl⟩:=mem_image.mp q;exact ⟨Q,(mem_filter.mp e).1,o Q,(mem_filter.mp e).2,rfl⟩
 have h2:∀ H∈J,disj H∧#H=m∧∀ V∈H,#V<=c∧∃ U∈P,14/10*L n<=(#(V∩U):ℝ):=by
  intro H q;obtain ⟨Q,e,s,a,y⟩:=h1 H q
  obtain ⟨_,hd,_,_,hu⟩:=mem_filter.mp (L58_s42 e)
  refine ⟨fun _ hv _ j=>hd (s hv) (s j),a,fun V u=>⟨(hu _ (s u)).2,?_⟩⟩;rw[y] at u;exact (mem_filter.mp u).2
 have h3:∀ H∈J,∀ T⊆P,#T=m->(#(unionV T):ℝ)-#(unionV H)<=20*sqrt (L n)*(min m K:ℕ):=by
  intro H q T hT hm';obtain ⟨Q,e,s,a,_⟩:=h1 _ q;exact L58_s78 Z I N O x e hT hm' s a hm
 obtain ⟨_,hd,_,hk',_⟩:=mem_filter.mp (L58_s42 x)
 have h4:=L58_s67 Z hd (fun U z=> ⟨(L58_s69 Z I N O x U z).1,(L58_s69 Z I N O x U z).2.1⟩)
  hc R hw2 h2 h3
 rw[hk'] at h4
 refine le_trans ?_ (L58_s2 h4 (exp_pos _).le)
 change (∑ Q∈F,∏ V∈Q,W V)<=(∑ H∈J,∏ V∈H,W V)*exp E
 have h5:∀ Q∈F,g Q∈J:=fun Q e=>mem_image.mpr ⟨Q,e,rfl⟩;rw[<-sum_fiberwise_of_maps_to h5,sum_mul];apply sum_le_sum;intro H q
 obtain ⟨Q,e,s,a,_⟩:=h1 H q
 let D:=F.filter fun X=>g X=H
 let f:=fun X:Fam n=>X\H
 have b (X:Fam n)(i:X∈D):X∈C∧H⊆X∧g X=H:=by
  obtain ⟨hx,y⟩:=mem_filter.mp i;exact ⟨(mem_filter.mp hx).1,y ▸ o X,y⟩
 have hb:D.image f⊆bins (leftV H) K c:=by
  intro A hA;obtain ⟨X,i,rfl⟩:=mem_image.mp hA;exact (L58_s41 (L58_s42 (b X i).1) (b X i).2.1 a hm).1
 have l:∀ A∈D.image f,∀ V∈A,∀ U∈P,(#(V∩U):ℝ)<=14/10*L n:=by
  intro A hA V u U z;obtain ⟨X,i,rfl⟩:=mem_image.mp hA
  obtain ⟨hv,j⟩:=mem_sdiff.mp u;rw[<-(b X i).2.2] at j;exact le_of_not_ge (fun h=>j (mem_filter.mpr ⟨hv,U,z,h⟩))
 have hi:Set.InjOn f ↑D:=by
  intro X i Y hY hf
  exact (sdiff_union_of_subset (b X i).2.1).symm.trans ((congrArg (fun Z':Fam n=>Z'∪H) hf).trans (sdiff_union_of_subset (b Y hY).2.1))
 have p:(∑ A∈D.image f,∏ V∈A,W V)<=exp E:=he Q e H s a _ hb l;rw[sum_image hi] at p;rw[mul_comm]
 refine le_trans ?_ (L58_s2 p (prod_nonneg fun V _=>(exp_pos _).le));rw[sum_mul]
 exact le_of_eq (sum_congr rfl (fun X i=>
  (prod_sdiff (f:=W) (b X i).2.1).symm))
set_option maxHeartbeats 800000 in
lemma L58_s80(y:Rounded n n k c r)(e:t=(n:ℝ)/k)(z:|t-g n|<=1/1000)(I:(c:ℝ)<=t+192/100)(f:0<k)(A:m+K=k)(J:0<K)(N:SubGaussian n k c)(O:0<zeta n k c)
  (h:Q∈shapes (univ:Block n) k c r)
  (B:H⊆Q)(C:#H=m):
  let M:=(#(leftV H):ℝ);let l:=log k-log K
  (t-10*sqrt (L n))*K<=M∧M<=(t+10*sqrt (L n))*K∧
  t*K-M<=min ((192:ℝ)/100*m) (K*(l+77/100)):=by
 intro M l
 have D:=(L58_s42 h)
 obtain ⟨_,E,_,_,a⟩:=mem_filter.mp D
 obtain ⟨P,d⟩:=L58_s41 D B C A
 obtain ⟨_,_,i,b,_⟩:=mem_filter.mp P
 have j:=L58_s38 E (fun U o=>(L58_s69 Z y e z h U o).2.2) (show Q\H⊆Q from sdiff_subset);rw[b,i] at j
 refine ⟨j.1,j.2,le_min ?_ ?_⟩
 ·have p:0<(k:ℝ):=mod_cast f
  have q:t*k=n:=by rw[e,div_mul_cancel₀ _ p.ne']
  have u:(m:ℝ)+K=k:=mod_cast A;rw[i] at d
  have R:M+#(unionV H)=n:=by unfold M;exact_mod_cast d
  have T:#(unionV H)<=m*c:=by
   refine card_biUnion_le.trans ?_
   have V:=sum_le_sum (s:=H) (g:=fun _=>c) (fun U o=>(a U (B o)).2);simpa[C] using V
  have v:(#(unionV H):ℝ)<=m*c:=mod_cast T;linarith only[R,v,q,congrArg (fun x=>t*x) u,L58_s3 I (Nat.cast_nonneg (α:=ℝ) m)]
 have W:=L58_s71 Z f e z y N O h
 have F:=L58_s37 f E W (show Q\H⊆Q from sdiff_subset) (by rw[b];exact J);rw[b,i] at F;exact F
lemma L58_s81(d:k<=n):((k+1:ℕ):ℝ)<=exp (powN n (1/2))∧3*powN n (1/2)+(L n)^8<=powN n (54/100):=by
 have b:=(L58_s50 Z).1
 have a:0<(n:ℝ):=by linarith
 obtain ⟨j,g,_,h⟩:=L58_s60 Z
 have i:=(L58_s52 Z).1
 have e:1<=L n:=by linarith
 constructor
 ·have f:((k+1:ℕ):ℝ)<=2*n:=by
   push_cast;linarith only[b,(show (k:ℝ)<=n by exact_mod_cast d)]
  refine f.trans ((log_le_iff_le_exp (by positivity)).mp ?_);rw[log_mul (by norm_num) a.ne'];linarith only[log_two_lt_d9,j,g,i,h (1/2) (by norm_num)]
 have l:(L n)^8<=powN n (1/2):=by
  have f:powN n (3/100)<=powN n (1/2):=rpow_le_rpow_of_exponent_le b (by norm_num)
  linarith only[pow_le_pow_right₀ e (show 8<=9 by decide),f,L58_s70 Z,show 0<=(L n)^9 by positivity]
 have m:4<=powN n (4/100):=by linarith only[g,i,h (4/100) (by norm_num)]
 have o:4*powN n (1/2)<=powN n (54/100):=by
  refine (L58_s2 m (show 0<=powN n (1/2) from (rpow_pos_of_pos a _).le)).trans ?_;unfold powN;rw[<-rpow_add a];norm_num
 linarith only[l,o]
set_option maxHeartbeats 1000000 in
lemma L58_s82(A:Rounded n n k c r)(u:t=(n:ℝ)/k)(h:|t-g n|<=1/1000)(R:1<=c)(T:t+1<=(c:ℝ))(v:(c:ℝ)<=t+192/100)(i:(c:ℝ)<=2*L n)(w:0<k)(b:k<=n)
  (hg:SubGaussian n k c)(W:Saddle n k c (zeta n k c))
  (hs:powN n (4/5)/2<=S n k c)
  (I:P∈shapes (univ:Block n) k c r):
  (∑ Q∈shapes (univ:Block n) k c r,∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))<=exp (S n k c+3*powN n (1/2)):=by
 let f:=fun Q:Fam n=>#(Q.filter fun V=>∃ U∈P,14/10*L n<=(#(V∩U):ℝ))
 let C:=shapes (univ:Block n) k c r
 have aF:∀ Q∈C,f Q∈range (k+1):=by
  intro Q y;have z:=(mem_filter.mp (L58_s42 y)).2.2.2.1;exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (filter_subset _ Q)).trans z.le))
 rw[<-sum_fiberwise_of_maps_to aF]
 refine (sum_le_sum (g:=fun _=>exp (S n k c+2*powN n (1/2))) ?_).trans ?_
 swap
 ·rw[sum_const,card_range,nsmul_eq_mul]
  refine (L58_s2 (L58_s81 Z b).1 (exp_pos _).le).trans ?_;rw[<-exp_add,exp_le_exp];linarith only
 intro m aM
 let K:=k-m
 have j:m+K=k:=by have:=mem_range.mp aM;unfold K;omega
 have o:=L58_s51 Z
 have hx:0<powN n (1/2):=rpow_pos_of_pos o _
 have p:K<=k:=by omega
 rcases le_total (K:ℝ) (powN n (74/100)) with x|x
 ·obtain ⟨q,s,X⟩:=L58_s77 Z b j x
  refine (L58_s79 Z A u h i I j q s (E:=K*(2*L n+1)*log n) ?_).trans (X.trans (exp_le_exp.mpr (by linarith only[hs,hx])));intro Q J H N O B Y _
  refine (L58_s76 Z i Y P).trans (exp_le_exp.mpr ?_)
  have hR:=(L58_s30 (L58_s41 (L58_s42 J) N O j).1).2.1;have Z':(#(leftV H):ℝ)<=(K:ℝ)*c:=mod_cast hR
  have y:=Z'.trans (L58_s3 i (Nat.cast_nonneg (α:=ℝ) K));linarith only[L58_s2 y (L58_s57 Z).1.le]
 have z:0<(K:ℝ):=(rpow_pos_of_pos o _).trans_le x
 have e:0<K:=Nat.cast_pos.mp z
 obtain ⟨q,s,X⟩:=L58_s72 Z w b x j h
 obtain ⟨F,hF,hF'⟩:=L58_s74 Z w b e j h
 let l:=log k-log K
 let D:=min ((192:ℝ)/100*m) (K*(l+77/100))
 let E:=S n k c+t*(352/1000*D-999/1000*K*l)+powN n (1/2)
 refine (L58_s79 Z A u h i I j q s (E:=E) ?_).trans ?_
 ·intro Q J H N O B Y f
  have hM:0<#(leftV H):=e.trans_le (L58_s30 (L58_s41 (L58_s42 J) N O j).1).1
  obtain ⟨_,hd,hu,_,_⟩:=mem_filter.mp (L58_s42 I)
  have hP:∀ U∈P,(#U:ℝ)<=2*L n:=fun U hU=> (Nat.cast_le.mpr (L58_s69 Z A u h I U hU).2.1).trans i
  refine (L58_s65 Z hd hP hu x hM R i W.1 Y f).trans (exp_le_exp.mpr ?_)
  obtain ⟨h1,h2,h3⟩:=L58_s80 Z A u h v w j e hg W.1 J N O
  have hl:0<=l:=sub_nonneg.mpr (log_le_log z (Nat.cast_le.mpr p))
  have hd':0<=D:=le_min (by positivity) (by positivity)
  have hs':0<=S n k c:=(half_pos (show 0<powN n (4/5) from
   rpow_pos_of_pos o _)).le.trans hs
  obtain ⟨hz1,hz2⟩:=L58_s68 Z u h T (by linarith only[v]) i W
  have he:=L58_s73 Z w e p hM u h h1 h2 hs' hz1 hz2 h3 hd'
  have hr':=L58_s75 Z (p.trans b) hM (by simpa using card_le_univ (leftV H)) i
  dsimp only at he;unfold E D l;linarith only[he,hr']
 refine (L58_s2 (L58_s2 hF (exp_pos _).le) (exp_pos _).le).trans ?_;rw[<-exp_add,<-exp_add,exp_le_exp];unfold E D l;linarith only[X,hF']
lemma L58_s83(h:Dense n b y)(cat:Catalog n)(l:0<k)(m:|(n:ℝ)/k-g n|<=1/1000)(z:powN n (4/5)/2<=S n k (b-1))(r:Profile)(j:ProfileOK n n k (b-1) r):
  let C:=shapes (univ:Block n) k (b-1) r
  ∀ P∈C,(∑ Q∈C,(2:ℝ)^#(inside P∩inside Q))<=(#C:ℝ)*exp (powN n (54/100)):=by
 intro C P w
 obtain ⟨c,o,e,p,A⟩:=L58_s59 Z h l m
 obtain ⟨B,D,_⟩:=cat _ _ _ c
 have q:Saddle n k (b-1) (zeta n k (b-1)):=Classical.epsilon_spec B.exists
 have s:0<(k:ℝ):=mod_cast l
 have f:k<=n:=by
  rw[le_div_iff₀ s,one_mul] at e;exact Nat.cast_le.mp e
 have t:((b-1:ℕ):ℝ)<=(n:ℝ)/k+192/100:=by
  rw[Nat.cast_sub (by omega:1<=b),Nat.cast_one];linarith only[(L58_s58 Z h).2,(abs_le.mp m).1]
 have E:=L58_s82 Z j.1 rfl m o p t A l f D q z w
 let a:=edgesIn (b-1) r*log 2
 have u (Q:Fam n)(x:Q∈C):(2:ℝ)^#(inside P∩inside Q)=(∏ V∈Q,exp (log 2*((#(inside P∩pairs V):ℝ)-d #V)))*exp a:=by
  have F:=(mem_filter.mp (L58_s42 x)).2.1;have u:(∑ V∈Q,d #V)=edgesIn (b-1) r:=L58_s34 x d
  rw[<-exp_sum,<-mul_sum,sum_sub_distrib,L58_s33 P F,u,<-exp_add];unfold a
  rw[show log 2*((#(inside P∩inside Q):ℝ)-edgesIn (b-1) r)+edgesIn (b-1) r*log 2=(#(inside P∩inside Q):ℝ)*log 2 by ring,exp_nat_mul,exp_log (by norm_num)]
 rw[sum_congr rfl u,<-sum_mul]
 refine (L58_s2 E (exp_pos _).le).trans ?_
 have H:0<(#C:ℝ):=Nat.cast_pos.mpr (card_pos.mpr ⟨P,w⟩)
 have v:(#C:ℝ)=multiplicity n (b-1) r:=by
  unfold C;rw[L58_s24 j.1.1 (by simpa using j.1.2.1)];simp
 rw[<-exp_add,<-exp_log H,<-exp_add,exp_le_exp,v];unfold a;linarith only[(abs_le.mp j.2).1,(L58_s81 Z f).2]
lemma L58_s84(f:Graph n->ℝ)(g:∀ (i:Fin n) (G H:Graph n),(∀ u v,u≠i->v≠i->(G.Adj u v↔H.Adj u v))->f G<=f H+1)(t:ℝ)(p:0<t)(h:2*t<=(n:ℝ)):
  pr n (fun G=>4*t<=f G-av (allG n) f)<=exp (-2*t^2/n):=by
 let m:=av (allG n) f
 let a:=t/(n:ℝ)
 have c:=L58_s51 Z
 have d:0<=a:=by unfold a;positivity
 have j:a*m+n*(2*a^2)=-2*t^2/n+a*(m+4*t):=by
  unfold a;field_simp;ring
 have l:=L58_s49 f g d (by unfold a;rw[<-mul_div_assoc,div_le_iff₀ c];linarith only[h])
 let A:Graph n->Prop:=fun G=>4*t<=f G-m
 have o:num (allG n) A*exp (a*(m+4*t))<=∑ G,exp (a*f G):=by
  rw[L7,sum_mul];apply sum_le_sum;intro G _
  by_cases b:A G
  ·rw[if_pos b,one_mul,exp_le_exp]
   exact L58_s3 (by unfold A at b;linarith only[b]) d
  rw[if_neg b,zero_mul];exact (exp_pos _).le
 change num (allG n) A/(Fintype.card (Graph n):ℝ)<=_;rw[div_le_iff₀ (by positivity),mul_comm];apply le_of_mul_le_mul_right _ (exp_pos (a*(m+4*t)))
 refine o.trans (l.trans ?_);rw[mul_assoc,<-exp_add,<-j]
lemma L58_s85(t:ℝ)(g:0<t)(b:2*t<=(n:ℝ)):pr n (fun G=>4*t<=|(chi G:ℝ)-muChi n|)<=2*exp (-2*t^2/n):=by
 let f:Graph n->ℝ:=fun G=>chi G
 have a:=L58_s84 Z f (fun i G H h=>L58_s44 (i:=i) (fun u v a d=>(h u v a d).mp)) t g b
 have b:=L58_s84 Z (fun G=>-f G) (by
   intro i G H h;have j:=L58_s44 (G:=H) (H:=G) (i:=i) (fun u v a d=>(h u v a d).mpr);unfold f;linarith only[j]) t g b
 have l:av (allG n) (fun G=>-f G)=-muChi n:=by
  simp[av,muChi,f,sum_neg_distrib,neg_div]
 rw[l] at b
 change pr n (fun G=>4*t<=f G-muChi n)<=_ at a;rw[two_mul]
 refine (L1 ?_).trans ((L2 _ _).trans (add_le_add a b));intro G c
 change 4*t<=|f G-muChi n| at c
 rcases le_total 0 (f G-muChi n) with h|h
 ·rw[abs_of_nonneg h] at c
  exact Or.inl c
 rw[abs_of_nonpos h] at c;exact Or.inr (by linarith only[c])
lemma L58_s86(h:Dense n b y)(cat:Catalog n)(C:0<j)(B:j<=k)(o:|(n:ℝ)/j-g n|<=1/1000)(D:|(n:ℝ)/k-g n|<=1/1000):
  S n k (b-1)<=S n j (b-1)+((k:ℝ)-j)*(10*(L n)^2):=by
 let c:=b-1
 have E:=C.trans_le B
 obtain ⟨p,q,r,s,t⟩:=L58_s59 Z h C o
 have v:Saddle n j c (zeta n j c):=Classical.epsilon_spec (cat _ _ _ p).1.exists
 have u:Saddle n k c (zeta n k c):=Classical.epsilon_spec (cat _ _ _ (L58_s59 Z h E D).1).1.exists
 have a:=L58_s8 q u rfl v.1
 have b':0<(k:ℝ):=by positivity
 have j':0<(j:ℝ):=by positivity
 have jj:1<=(j:ℝ):=mod_cast C
 have d:(j:ℝ)<=k:=Nat.cast_le.mpr B
 have l:=(L58_s52 Z).1
 have x:=(L58_s68 Z rfl o s (by linarith only[p.2.2.2.2.2,(L58_s58 Z h).2,(abs_le.mp o).1,show ((b-1:ℕ):ℝ)=(b:ℝ)-1 by rw[Nat.cast_sub (by omega:1<=b),Nat.cast_one]]) t v).2
 change log (zeta n j c)+1-log n<=352/1000*((n:ℝ)/j) at x
 have e:log (Hpoly c (zeta n j c))+1<=10*(L n)^2:=by
  have y':=(L58_s55 Z (show |(n:ℝ)/j-g n|<=5 by linarith))
  have m:0<(n:ℝ)/j:=by linarith
  have f:=L58_s9 q v rfl m;have i:0<((b-1:ℕ):ℝ):=mod_cast q
  have z:=L58_s3 (show log (zeta n j c)<=2*L n by linarith[y'.2.1,y'.2.2.2.2]) m.le
  have F:=L58_s2 y'.2.1 (show 0<=L n by linarith)
  linarith only[f,z,F,y'.2.1,l,log_le_sub_one_of_pos i,t,mul_nonneg m.le (log_nonneg r),mul_nonneg (mul_nonneg m.le (sub_nonneg.mpr r)) L58_s1.le,
   show 10*L n<=(L n)^2 by linarith only[l,sq_nonneg (L n-10)]]
 have g:=L58_s3 a b'.le;rw[mul_add,<-mul_assoc,mul_div_cancel₀ _ b'.ne'] at g
 have w:=mul_le_mul d (log_le_log j' d) (log_nonneg jj) b'.le
 change S n k c<=S n j c+((k:ℝ)-j)*(10*(L n)^2);unfold S
 dsimp only;linarith only[g,w,L58_s3 e (sub_nonneg.mpr d)]
lemma L58_s87(l:k<=n)(c:(j:ℝ)+8*powN n (77/100)<=k)(o:1<=pr n (fun G=>chi G<=j)*exp (powN n (54/100))):pr n (fun G=>k<chi G)<=err n/8:=by
 let t:=powN n (77/100)
 let w:=powN n (54/100)
 obtain ⟨p,u⟩:=L58_s50 Z
 have a:0<(n:ℝ):=by linarith
 have i:0<t:=rpow_pos_of_pos a _
 have q:100*log n<=w:=by
  refine le_trans ?_ ((L58_s60 Z).2.2.2 (54/100) (by norm_num));linarith only[(L58_s60 Z).1,(L58_s60 Z).2.1,(L58_s52 Z).1]
 have d:t^2=w*(n:ℝ):=by
  unfold t w powN;rw[pow_two,<-rpow_add a,show (77/100:ℝ)+77/100=54/100+1 by norm_num,rpow_add a,rpow_one]
 have e:=L58_s85 Z t i (by change (j:ℝ)+8*t<=k at c;linarith only[c,i,show (k:ℝ)<=n by exact_mod_cast l,Nat.cast_nonneg (α:=ℝ) j])
 rw[d,<-mul_assoc,mul_div_cancel_right₀ _ a.ne'] at e
 have v:muChi n<j+4*t:=by
  by_contra! h
  have r:pr n (fun G=>chi G<=j)<=2*exp (-2*w):=by
   refine le_trans (L1 ?_) e;intro G f;exact le_trans (by linarith[show (chi G:ℝ)<=j by exact_mod_cast f]:4*t<=-((chi G:ℝ)-muChi n)) (neg_le_abs _)
  have s:=o.trans (L58_s2 r (exp_pos w).le);rw[mul_assoc,<-exp_add,show -2*w+w=-w by ring,exp_neg,<-div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at s
  linarith[add_one_le_exp w]
 have g:2*exp (-2*w)<=err n/8:=by
  have x:0<log n:=by linarith
  have d:err n=1/log n:=by
   unfold err;exact min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rw[d,show -2*w=-(2*w) by ring,exp_neg,<-div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  field_simp;linarith[add_one_le_exp (2*w)]
 refine (le_trans (L1 ?_) e).trans g;intro G f
 change (j:ℝ)+8*t<=k at c;exact le_trans (by linarith[show (k:ℝ)<chi G by exact_mod_cast f]:4*t<=(chi G:ℝ)-muChi n) (le_abs_self _)
set_option maxHeartbeats 800000 in
lemma L58_s88(h:Dense n b y)(cat:Catalog n)(u:kCross n b k):∃ j:ℕ,0<j∧(j:ℝ)+8*powN n (77/100)<=k∧|(n:ℝ)/j-g n|<=1/1000∧powN n (4/5)/2<=S n j (b-1):=by
 obtain ⟨i,K⟩:=L58_s50 Z
 have l:0<(n:ℝ):=by linarith
 have e:=(L58_s52 Z).1
 have N:=(L58_s55 Z (show |g n-g n|<=5 by norm_num)).2.1
 have O:1/sqrt (L n)<=1/2000:=one_div_le_one_div_of_le (by norm_num) (by linarith[(L58_s52 Z).2.1])
 have o:0<L n:=by linarith
 have P:=abs_le.mp u.1.2.2
 have E:0<k:=by have:=u.1.1;omega
 have v:0<(k:ℝ):=mod_cast E
 have F:(n:ℝ)/k<=3*L n:=by linarith
 have p:=L58_s56 Z E F
 let t:=powN n (77/100)
 let m:=⌈8*t⌉₊
 have w:1<=t:=one_le_rpow i (by norm_num)
 have a:0<t:=by linarith
 have x:1000*(L n)^3*t<=powN n (4/5):=by
  refine le_trans (L58_s2 (L58_s53 Z).1 a.le) ?_;unfold t powN;rw[<-rpow_add l];exact rpow_le_rpow_of_exponent_le i (by norm_num)
 have Q:8*t<=m:=Nat.le_ceil _
 have c:(m:ℝ)<=9*t:=by
  have:(m:ℝ)<8*t+1:=Nat.ceil_lt_add_one (by positivity)
  linarith
 have z:=L58_s2 (L58_s3 e o.le) a.le
 have A:=L58_s2 (L58_s3 e (sq_nonneg (L n))) a.le
 have B:=L58_s2 e a.le
 have C:m<k:=Nat.cast_lt.mp (show (m:ℝ)<k by linarith only[x,p,z,A,B,c,w])
 let j:=k-m
 have f:0<j:=by unfold j;omega
 have q:(0:ℝ)<j:=mod_cast f
 have H:(j:ℝ)=(k:ℝ)-m:=Nat.cast_sub C.le
 have D:(n:ℝ)/j<=(n:ℝ)/k+1/2000:=by
  rw[div_le_iff₀ q,H];linarith only[L58_s2 F (Nat.cast_nonneg (α:=ℝ) m),L58_s3 c o.le,div_mul_cancel₀ (n:ℝ) v.ne',x,p,z,A,B,c,w]
 have r:j<=k:=by unfold j;omega
 have I:=div_le_div_of_nonneg_left l.le q (Nat.cast_le.mpr r)
 have s:|(n:ℝ)/j-g n|<=1/1000:=abs_le.mpr ⟨by linarith,by linarith⟩
 have J:=L58_s86 Z h cat f r s (u.1.2.2.trans (by linarith))
 refine ⟨j,f,by change (j:ℝ)+8*t<=k;linarith,s,?_⟩;rw[H] at J;linarith only[J,x,A,z,B,w,u.2.1,L58_s2 c (sq_nonneg (L n))]
end
open Finset in
theorem L58 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y)
    (cat : Catalog n) (hc : kCross n b k) :
    pr n (fun G => k < chi G) ≤ err n/8 := by
 obtain ⟨j,m,d,o,u⟩:=L58_s88 hn h cat hc
 have v:=(L58_s59 hn h m o).1
 obtain ⟨r,e⟩:=(cat _ _ _ v).2.2
 let C:=shapes (univ:Block n) j (b-1) r
 have f:C.Nonempty:=by
  apply card_pos.mp;apply (Nat.cast_pos (α:=ℝ)).mp
  unfold C;rw[L58_s24 e.1.1 (by simpa using e.1.2.1)]
  unfold multiplicity;exact div_pos (by positivity) (prod_pos (by intro i _;positivity))
 exact L58_s87 hn hc.1.2.1 d (L58_s16 f (fun _ p=>L58_s42 p) (L58_s83 hn h cat m o u r e))
theorem L59_aux1 {R U : Block n} {T : Fam n} (hu : U ∈ pairs R) (ht : T ⊆ pairs R)
    (hne : U ∉ T) (W : Graph n → ℝ) (hw : ∀ G, 0 ≤ W G)
    (hm : ∀ G H : Graph n, (∀ u v, G.Adj u v → H.Adj u v) →
      (∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ R ∧ v ∈ R)) → W G ≤ W H) :
    2 * (∑ G ∈ (allG n).filter (fun G => proper G (insert U T)), W G)
      ≤ ∑ G ∈ (allG n).filter (fun G => proper G T), W G := by
  obtain ⟨hur,huc⟩ := Finset.mem_powersetCard.mp hu
  let A := (allG n).filter (fun G => proper G T)
  let B := (allG n).filter (fun G => proper G (insert U T))
  have hs : B ⊆ A := by
    intro G hg
    obtain ⟨hg,hh⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hg, fun V hv => hh V (Finset.mem_insert.mpr (Or.inr hv))⟩
  have ht' (G : Graph n) (hg : G ∈ B) : indep G U :=
    (Finset.mem_filter.mp hg).2 U (Finset.mem_insert.mpr (Or.inl rfl))
  let F : Graph n → Graph n := fun G =>
    { Adj := fun u v => G.Adj u v ∨ (u ∈ U ∧ v ∈ U ∧ u ≠ v)
      symm := by
        constructor
        intro u v h
        exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩)
      loopless := by
        constructor
        intro u h
        exact h.elim (fun h => h.ne rfl) (fun h => h.2.2 rfl) }
  have hf (G : Graph n) (hg : G ∈ B) : F G ∈ A \ B := by
    apply Finset.mem_sdiff.mpr
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro V hV u hu v hv ha
      rcases ha with ha|⟨hu',hv',hne'⟩
      · exact (Finset.mem_filter.mp (hs hg)).2 V hV u hu v hv ha
      have hu2 : ({u,v} : Block n) = U := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu',Finset.singleton_subset_iff.mpr hv'⟩) (by rw [huc,Finset.card_pair hne'])
      have hv2 : ({u,v} : Block n) = V := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩)
        (by rw [(Finset.mem_powersetCard.mp (ht hV)).2,Finset.card_pair hne'])
      exact hne ((hu2.symm.trans hv2).symm ▸ hV)
    · intro hg'
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      obtain ⟨v,hv,hvu⟩ := Finset.exists_mem_ne (show 1 < U.card by omega) u
      exact ht' _ hg' v hv u hu (Or.inr ⟨hv,hu,hvu⟩)
  have hi : Set.InjOn F ↑B := by
    intro G hG H hH he
    apply SimpleGraph.ext
    funext u v
    apply propext
    have ha : (F G).Adj u v ↔ (F H).Adj u v := by rw [he]
    constructor
    · intro huv
      exact (ha.mp (Or.inl huv)).elim id (fun h => False.elim (ht' G hG u h.1 v h.2.1 huv))
    · intro huv
      exact (ha.mpr (Or.inl huv)).elim id (fun h => False.elim (ht' H hH u h.1 v h.2.1 huv))
  have hle : (∑ G ∈ B, W G) ≤ ∑ G ∈ A \ B, W G := by
    have hsub : B.image F ⊆ A \ B := by
      intro H hh
      obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hh
      exact hf G hg
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun G _ _ => hw G))
    rw [Finset.sum_image hi]
    apply Finset.sum_le_sum
    intro G _
    exact hm G (F G) (fun _ _ h => Or.inl h)
      (fun _ _ h => h.imp_right (fun h => ⟨hur h.1,hur h.2.1⟩))
  change 2 * (∑ G ∈ B, W G) ≤ ∑ G ∈ A, W G
  linarith only [hle,Finset.sum_sdiff (f := W) hs]
theorem L59_aux2 {R : Block n} {T : Fam n} (ht : T ⊆ pairs R)
    (W : Graph n → ℝ) (hw : ∀ G, 0 ≤ W G)
    (hm : ∀ G H : Graph n, (∀ u v, G.Adj u v → H.Adj u v) →
      (∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ R ∧ v ∈ R)) → W G ≤ W H) :
    (2:ℝ)^T.card * (∑ G ∈ (allG n).filter (fun G => proper G T), W G)
      ≤ ∑ G ∈ allG n, W G := by
  induction T using Finset.induction_on with
  | empty => simp [proper]
  | @insert U T hU ih =>
    obtain ⟨hu,ht⟩ := Finset.insert_subset_iff.mp ht
    rw [Finset.card_insert_of_notMem hU,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (L59_aux1 hu ht hU W hw hm) (by positivity)).trans (ih ht)
theorem L59_aux3 {P : Fam n} (hd : disj P) :
    (∏ U ∈ P, (2:ℝ)^(-d U.card)) = ((2:ℝ)^(inside P).card)⁻¹ := by
  have hh : (P : Set (Block n)).PairwiseDisjoint pairs := by
    intro U hU V hV hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp he
    have hv := (Finset.mem_powersetCard.mp he').1
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact Finset.disjoint_left.mp (hd hU hV hne) (hu hx) (hv hx)
  unfold inside d
  rw [Finset.card_biUnion hh, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro U _
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
  simp [pairs,Finset.card_powersetCard]
theorem L59_aux4 {R : Block n} {P : Fam n} {K c : ℕ} (hP : P ∈ bins R K c)
    (W : Graph n → ℝ) (hw : ∀ G, 0 ≤ W G)
    (hm : ∀ G H : Graph n, (∀ u v, G.Adj u v → H.Adj u v) →
      (∀ u v, H.Adj u v → G.Adj u v ∨ (u ∈ R ∧ v ∈ R)) → W G ≤ W H) :
    (∑ G ∈ allG n, (if proper G P then (1:ℝ) else 0) * W G) ≤
      (∏ U ∈ P, (2:ℝ)^(-d U.card)) * ∑ G ∈ allG n, W G := by
  obtain ⟨_,hd,hu,_,_⟩ := Finset.mem_filter.mp hP
  have ht : inside P ⊆ pairs R := by
    intro e he
    obtain ⟨V,hv,hv'⟩ := Finset.mem_biUnion.mp he
    have hsub : V ⊆ R := by
      rw [← hu]
      exact fun x hx => Finset.mem_biUnion.mpr ⟨V,hv,hx⟩
    exact Finset.powersetCard_mono hsub hv'
  have hle : (∑ G ∈ allG n, (if proper G P then (1:ℝ) else 0) * W G) ≤
      ∑ G ∈ (allG n).filter (fun G => proper G (inside P)), W G := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro G _
    by_cases h : proper G P
    · have hi : proper G (inside P) := by
        intro e he u hu v hv
        obtain ⟨V,hV,hv'⟩ := Finset.mem_biUnion.mp he
        have hs := (Finset.mem_powersetCard.mp hv').1
        exact h V hV u (hs hu) v (hs hv)
      simp [h,hi]
    simp only [if_neg h, zero_mul]
    split <;> first | exact hw G | exact le_rfl
  rw [L59_aux3 hd,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (L59_aux2 ht W hw hm)
theorem L59_aux7 {R : Block n} {K c : ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (U : Block n) :
    (∑ P ∈ bins R (K+1) c, if U ∈ P then (∏ V ∈ P, f V.card) else 0) ≤
      f U.card * ∑ P ∈ bins (R \ U) K c, ∏ V ∈ P, f V.card := by
  rw [← Finset.sum_filter, Finset.mul_sum]
  let B := (bins R (K+1) c).filter (fun P => U ∈ P)
  let F := fun P : Fam n => P.erase U
  have hs : B.image F ⊆ bins (R \ U) K c := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
    exact L58_aux10 (Finset.mem_filter.mp hQ).1 (Finset.mem_filter.mp hQ).2
  have hi : Set.InjOn F ↑B := by
    intro P hP Q hQ he
    have hp := Finset.insert_erase (Finset.mem_filter.mp hP).2
    have hq := Finset.insert_erase (Finset.mem_filter.mp hQ).2
    exact hp.symm.trans ((congrArg (insert U) he).trans hq)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun P _ _ => mul_nonneg (hf _) (Finset.prod_nonneg (fun V _ => hf _))))
  rw [Finset.sum_image hi]
  apply Finset.sum_le_sum
  intro P hP
  rw [mul_comm]
  exact (Finset.prod_erase_mul P (fun V => f V.card) (Finset.mem_filter.mp hP).2).symm.le
set_option maxHeartbeats 800000 in
theorem L59_aux8 (R : Block n) (K c : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ P ∈ bins R K c, ∏ V ∈ P, f V.card) ≤
      (R.card.factorial:ℝ) / K.factorial *
        (∑ i ∈ Finset.Icc 1 c, f i / (i.factorial:ℝ))^K := by
  let T := ∑ i ∈ Finset.Icc 1 c, f i / (i.factorial:ℝ)
  have ht : 0 ≤ T := Finset.sum_nonneg (fun i _ => div_nonneg (hf i) (by positivity))
  induction K generalizing R with
  | zero =>
    have hs : bins R 0 c ⊆ {∅} := by
      intro P hP
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hP).2.2.2.1)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun P _ _ => Finset.prod_nonneg (fun _ _ => hf _))) ?_
    simpa using (show (1:ℝ) ≤ R.card.factorial by exact_mod_cast Nat.factorial_pos R.card)
  | succ K ih =>
    have he (i : ℕ) :
        (∑ U ∈ R.powersetCard i, ∑ P ∈ bins R (K+1) c,
          if U ∈ P then (∏ V ∈ P, f V.card) else 0) ≤
        (R.card.factorial:ℝ) / K.factorial * T^K * (f i / i.factorial) := by
      calc
        _ ≤ ∑ _U ∈ R.powersetCard i, f i *
            (((R.card-i).factorial:ℝ) / K.factorial * T^K) := by
          apply Finset.sum_le_sum
          intro U hU
          obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hU
          refine (L59_aux7 f hf U).trans ?_
          rw [← hc, ← Finset.card_sdiff_of_subset hs]
          exact mul_le_mul_of_nonneg_left (ih _) (hf _)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]
          by_cases hi : i ≤ R.card
          · rw [Nat.cast_choose ℝ hi]
            apply le_of_eq
            field_simp
          rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
          exact mul_nonneg (by positivity) (div_nonneg (hf _) (by positivity))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (K+1:ℕ) by positivity)
    rw [Finset.mul_sum]
    trans ∑ i ∈ Finset.Icc 1 c, (R.card.factorial:ℝ) / K.factorial * T^K * (f i / i.factorial)
    · refine le_trans ?_ (Finset.sum_le_sum (fun i _ => he i))
      simp_rw [Finset.sum_comm (t := bins R (K+1) c)]
      apply Finset.sum_le_sum
      intro P hP
      rw [L58_aux28 hP]
    · rw [← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      unfold T
      apply le_of_eq
      field_simp
set_option maxHeartbeats 800000 in
theorem L59_aux9 {R : Block n} {K c a : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ R.card) (hc : 1 ≤ c)
    (hz : 0 < zeta R.card K c) {B : Finset (Fam n)} (hB : B ⊆ bins R K a)
    (v : ℕ → ℝ) {m δ : ℝ} (hv : ∀ P ∈ B, m ≤ ∑ U ∈ P, v U.card)
    (hs : (∑ i ∈ Finset.Icc 1 a, wt (zeta R.card K c) i * Real.exp (v i)) ≤
      Hpoly c (zeta R.card K c) * Real.exp δ) :
    (∑ P ∈ B, ∏ U ∈ P, (2:ℝ)^(-d U.card)) ≤
      Real.exp (S R.card K c + Real.log R.card + K * δ - m) := by
  let z := zeta R.card K c
  let f := fun i : ℕ => z^i * (2:ℝ)^(-d i) * Real.exp (v i)
  have hz' : 0 < z := hz
  have hf (i) : 0 ≤ f i := by unfold f; positivity
  have he (P : Fam n) (hP : P ∈ B) :
      z^R.card * Real.exp m * (∏ U ∈ P, (2:ℝ)^(-d U.card)) ≤ ∏ U ∈ P, f U.card := by
    obtain ⟨_,hd,hu,_,_⟩ := Finset.mem_filter.mp (hB hP)
    have hm : (∑ U ∈ P, U.card) = R.card := by
      rw [← hu]
      exact (Finset.card_biUnion (show (P : Set (Block n)).PairwiseDisjoint id from hd)).symm
    unfold f
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      hm, ← Real.exp_sum, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hv P hP))
      (mul_nonneg (by positivity) (Finset.prod_nonneg (by intro U _; positivity)))
  have ht : (∑ i ∈ Finset.Icc 1 a, f i / (i.factorial:ℝ)) ≤ Hpoly c z * Real.exp δ := by
    simpa only [f,z,wt,mul_div_right_comm] using hs
  have hp := (L57_aux4 hc hz').1
  apply le_of_mul_le_mul_left _ (show 0 < z^R.card * Real.exp m by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum he).trans ((Finset.sum_le_sum_of_subset_of_nonneg hB
    (fun P _ _ => Finset.prod_nonneg (fun _ _ => hf _))).trans ((L59_aux8 R K a f hf).trans ?_))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg (fun _ _ => div_nonneg (hf _) (by positivity))) ht K)
    (by positivity : 0 ≤ (R.card.factorial:ℝ)/K.factorial)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_mul hp.ne' (by positivity),Real.log_exp,Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_exp,Real.log_exp]
  unfold S
  dsimp only
  unfold z
  linarith only [(L57_aux2 R.card hM).2,(L57_aux2 K hK).1]
theorem L59_aux10 (z : ℝ) (i : ℕ) :
    wt z (i+1) * ((i:ℝ)+1) * 2^i = wt z i * z := by
  have he : d (i+1) = d i + (i:ℝ) := by
    unfold d
    rw [Nat.cast_choose_two,Nat.cast_choose_two]
    push_cast
    ring
  unfold wt
  rw [he,neg_add,Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (i:ℝ),
    Real.rpow_natCast,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
theorem L59_aux11 {u z : ℝ} (hu : 0 < u) (i : ℕ) (hi : i < b) :
    let f := fun j : ℕ => u^j * (2:ℝ)^(-d j)
    let v := fun j : ℕ => wt z (b-j) / f j
    v (i+1) * (z*u) = v i * (((b:ℝ)-i) * 2^(b-1)) := by
  dsimp only
  have he : d (i+1) = d i + (i:ℝ) := by
    unfold d
    rw [Nat.cast_choose_two,Nat.cast_choose_two]
    push_cast
    ring
  have hv := L59_aux10 z (b-(i+1))
  rw [show b-(i+1)+1 = b-i by omega,
    Nat.cast_sub (by omega : i+1 ≤ b), Nat.cast_add, Nat.cast_one] at hv
  rw [show (b:ℝ) - (i+1) + 1 = b-i by ring] at hv
  rw [he,neg_add,Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (i:ℝ),
    Real.rpow_natCast,pow_succ,show b-1 = (b-(i+1))+i by omega,pow_add]
  field_simp
  linarith only [hv]
theorem L59_aux12 {u D : ℝ} (hu : 0 < u) (hu' : u ≤ 5)
    (_hd : 2 ≤ D) (hd' : D ≤ 3) (m : ℕ) (hm : 11 ≤ m) :
    let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
    (∑ i ∈ Finset.Icc 1 m, ((i:ℝ)-D)*f i) + ((m:ℝ)-D)*f m ≤
      (∑ i ∈ Finset.Icc (1:ℕ) 10, ((i:ℝ)-D)*f i) + 2*(11-D)*f 11 := by
  intro f
  induction m,hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 10+1)]
    push_cast
    linarith
  | succ i hi ih =>
    have he : f (i+1) * 2^i = f i * u := by
      have ha : d (i+1) = d i + (i:ℝ) := by
        unfold d
        rw [Nat.cast_choose_two,Nat.cast_choose_two]
        push_cast
        ring
      unfold f
      rw [ha,neg_add,Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (i:ℝ),
        Real.rpow_natCast,pow_succ]
      field_simp
    have hp : 0 < f i := by unfold f; positivity
    have hp' : 0 < f (i+1) := by unfold f; positivity
    have h2 : (20:ℝ) ≤ 2^i := le_trans (by norm_num : (20:ℝ) ≤ 2^11)
      (pow_le_pow_right₀ (by norm_num) hi)
    have h3 : 4 * f (i+1) ≤ f i := by
      linarith [mul_le_mul_of_nonneg_left h2 hp'.le,mul_le_mul_of_nonneg_left hu' hp.le]
    have hi' : (11:ℝ) ≤ i := by exact_mod_cast hi
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1)]
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left h3 (show 0 ≤ (i:ℝ)-D by linarith),
      mul_nonneg (show 0 ≤ (i:ℝ)-D-1 by linarith) hp'.le]
theorem L59_aux13 {u D : ℝ} (hu : 0 < u) (hu' : u ≤ 5)
    (hd : 2 ≤ D) (hd' : D ≤ 3) (m : ℕ) (hm : 11 ≤ m)
    (hf : let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
          (∑ i ∈ Finset.Icc (1:ℕ) 10, ((i:ℝ)-D)*f i) + 2*(11-D)*f 11 < 0)
    (v : ℕ → ℝ) (hv : ∀ i, 0 < v i)
    (hmono : ∀ i < m, v (i+1) ≤ v i) :
    (∑ i ∈ Finset.Icc 1 m, ((i:ℝ)-D) * (u^i * (2:ℝ)^(-d i)) * v i) < 0 := by
  let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
  have hhi := L59_aux12 hu hu' hd hd' m hm
  have hm' : D ≤ (m:ℝ) := by linarith [show (11:ℝ) ≤ m by exact_mod_cast hm]
  have hlt : (∑ i ∈ Finset.Icc 1 m, ((i:ℝ)-D)*f i) < 0 := by
    change (∑ i ∈ Finset.Icc (1:ℕ) 10, ((i:ℝ)-D)*f i) + 2*(11-D)*f 11 < 0 at hf
    dsimp only at hhi
    unfold f at hf ⊢
    linarith only [hf,hhi,mul_nonneg (sub_nonneg.mpr hm')
      (show 0 ≤ u^m * (2:ℝ)^(-d m) by positivity)]
  have hdec (i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) : v i ≤ v 2 := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (hmono i (by omega)).trans (ih (by omega))
  refine lt_of_le_of_lt ?_ (mul_neg_of_neg_of_pos hlt (hv 2))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  change ((i:ℝ)-D)*f i * v i ≤ ((i:ℝ)-D)*f i * v 2
  rcases lt_or_ge i 2 with h|h
  · have hi : i = 1 := by omega
    subst i
    apply mul_le_mul_of_nonpos_left (hmono 1 (by omega))
    exact mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (by unfold f; positivity)
  by_cases he : i = 2
  · rw [he]
  apply mul_le_mul_of_nonneg_left (hdec i h hi2)
  exact mul_nonneg (by linarith [show (3:ℝ) ≤ i by exact_mod_cast (show 3 ≤ i by omega)])
    (by unfold f; positivity)
theorem L59_aux14 {u D z : ℝ} (hu : 0 < u) (hu' : u ≤ 5)
    (hd : 2 ≤ D) (hd' : D ≤ 3) (hb : 12 ≤ b)
    (hf : let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
          (∑ i ∈ Finset.Icc (1:ℕ) 10, ((i:ℝ)-D)*f i) + 2*(11-D)*f 11 < 0)
    (hz : Saddle n k (b-1) z) (hoff : D ≤ (b:ℝ) - (n:ℝ)/k) :
    z*u ≤ (b:ℝ)*2^(b-1) := by
  let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
  let v := fun i : ℕ => wt z (b-i) / f i
  have hf' (i) : 0 < f i := by unfold f; positivity
  have hv (i) : 0 < v i := div_pos (L57_aux3 hz.1 _).1 (hf' i)
  by_contra! h
  have hdec (i : ℕ) (hi : i < b-1) : v (i+1) ≤ v i := by
    apply le_of_mul_le_mul_right _ (mul_pos hz.1 hu)
    have he : v (i+1) * (z*u) = v i * (((b:ℝ)-i) * 2^(b-1)) :=
      L59_aux11 hu i (by omega)
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (hv _).le
    linarith [show 0 ≤ (i:ℝ)*2^(b-1) by positivity]
  have hlt := L59_aux13 hu hu' hd hd' (b-1) (by omega) hf v hv hdec
  obtain ⟨hp,ht⟩ := L57_aux4 (by omega : 1 ≤ b-1) hz.1
  have hsum : 0 ≤ (∑ i ∈ Finset.Icc 1 (b-1),
      (((b:ℝ) - D) * distSize (b-1) z i - i * distSize (b-1) z i)) * Hpoly (b-1) z := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,ht,hz.2]
    exact mul_nonneg (by linarith) hp.le
  apply hlt.not_ge
  refine hsum.trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_bij' (fun i _ => b-i) (fun i _ => b-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    change _ = (((b-i:ℕ):ℝ)-D) * f (b-i) * v (b-i)
    unfold distSize v
    rw [show b-(b-i) = i by omega, Nat.cast_sub (by omega : i ≤ b)]
    have := hf' (b-i)
    field_simp
    ring
theorem L59_aux15 {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (hb : 10000000 ≤ b)
    (h : z*u ≤ (b:ℝ)*2^(b-1)) :
    let f := fun i : ℕ => u^i * (2:ℝ)^(-d i)
    (9999/10000) * wt z b * (∑ i ∈ Finset.Icc (1:ℕ) 10, f i) ≤ Hpoly (b-1) z := by
  intro f
  let v := fun i : ℕ => wt z (b-i) / f i
  have hf (i) : 0 < f i := by unfold f; positivity
  have hw := (L57_aux3 hz b).1
  have hv (i) : 0 < v i := div_pos (L57_aux3 hz _).1 (hf i)
  have haux (i : ℕ) (hi : i ≤ 10) : (1 - (i:ℝ)/100000) * wt z b ≤ v i := by
    induction i with
    | zero => simp [v,f,d]
    | succ i ih =>
      have hh := ih (by omega)
      have h0 : (99999/100000)*v i ≤ v (i+1) := by
        apply le_of_mul_le_mul_right _ (mul_pos hz hu)
        have he : v (i+1) * (z*u) = v i * (((b:ℝ)-i) * 2^(b-1)) :=
          L59_aux11 hu i (by omega)
        rw [he,mul_comm (99999/100000:ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hv i).le
        have hi' : (i:ℝ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
        have hb' : (10000000:ℝ) ≤ b := by exact_mod_cast hb
        linarith only [h,mul_le_mul_of_nonneg_right
          (show (99999/100000:ℝ)*b ≤ b-i by linarith) (show (0:ℝ) ≤ 2^(b-1) by positivity)]
      push_cast
      linarith only [hh,h0,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hw.le]
  unfold Hpoly
  rw [Finset.mul_sum]
  have hi : Set.InjOn (fun i => b-i) ↑(Finset.Icc (1:ℕ) 10) := by
    intro i hi j hj he
    change i ∈ Finset.Icc (1:ℕ) 10 at hi
    change j ∈ Finset.Icc (1:ℕ) 10 at hj
    change b-i = b-j at he
    rw [Finset.mem_Icc] at hi hj
    omega
  have hsub : (Finset.Icc (1:ℕ) 10).image (fun i => b-i) ⊆ Finset.Icc 1 (b-1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_Icc] at hj ⊢
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (L57_aux3 hz i).1.le))
  rw [Finset.sum_image hi]
  apply Finset.sum_le_sum
  intro i hi
  have h1 := (Finset.mem_Icc.mp hi).2
  apply (le_div_iff₀ (hf i)).mp
  refine le_trans ?_ (haux i h1)
  exact mul_le_mul_of_nonneg_right (by linarith [show (i:ℝ) ≤ 10 by exact_mod_cast h1]) hw.le
theorem L59_aux16 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y) (hk : Win n k) :
    10000000 ≤ b ∧ 0 < rho y - 1/1000 ∧ rho y - 1/1000 < 1 ∧
    1 ≤ ((row y).u:ℝ)/1000 ∧ ((row y).u:ℝ)/1000 ≤ 5 ∧
    2 ≤ ((row y).off:ℝ)/1000 ∧ ((row y).off:ℝ)/1000 ≤ 3 ∧
    ((row y).off:ℝ)/1000 ≤ (b:ℝ) - (n:ℝ)/k := by
  have h0 := (L56_aux3 hn).1
  have hl := (L57_aux9 hn h.1).1
  have hb : (10000000:ℝ) ≤ b := by linarith
  have hr := abs_le.mp (L57_aux12 hn h)
  have hw := (abs_le.mp hk.2.2).2.trans (L56_aux3 hn).2.2.2.2
  have ha : 28853/10000 ≤ 2/Real.log 2 := by
    rw [le_div_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)]
    linarith [Real.log_two_lt_d9]
  have hm : 28851/10000 - y ≤ (b:ℝ) - (n:ℝ)/k := by linarith
  have hmax := h.2.2.2
  refine ⟨by exact_mod_cast hb,?_⟩
  unfold rho row
  rw [if_neg hy.not_ge]
  split_ifs <;> norm_num <;> linarith
theorem L59_aux17 {u z R : ℝ} (hu : 1 ≤ u) (hz : 0 < z) (hb : 1 ≤ b)
    (h : z*u ≤ (b:ℝ)*2^(b-1))
    (hr : 1 ≤ R) (hr' : 9999/10000 * wt z b * R ≤ Hpoly (b-1) z) :
    wt z b * R ≤ 1001/1000 * Hpoly (b-1) z ∧ wt z (b+1) ≤ 2 * Hpoly (b-1) z := by
  have hw := (L57_aux3 hz b).1
  have hw' := (L57_aux3 hz (b+1)).1
  have hwR := mul_le_mul_of_nonneg_left hr hw.le
  have he : z ≤ ((b:ℝ)+1)*2^b := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : b-1 ≤ b)
    linarith only [h,mul_le_mul_of_nonneg_left hu hz.le,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) b),show (0:ℝ) ≤ 2^b by positivity]
  have hbb : wt z (b+1) ≤ wt z b := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((b:ℝ)+1)*2^b by positivity)
    linarith only [L59_aux10 z b,mul_le_mul_of_nonneg_left he hw.le]
  constructor <;> linarith only [hbb,hwR,hr',hw]
theorem L59_aux18 {M K c : ℕ} (hc : 1 ≤ c)
    (hz : 0 < zeta M K c) (hs : SubGaussian M K c) (h : ℝ) :
    (∑ i ∈ Finset.Icc 1 c, wt (zeta M K c) i *
      Real.exp (-h * ((i:ℝ)-M/(K:ℝ)))) ≤ Hpoly c (zeta M K c) * Real.exp (3/4*h^2) := by
  have hp := (L57_aux4 hc hz).1
  have hh := mul_le_mul_of_nonneg_left (hs (-h)) hp.le
  rw [Finset.mul_sum,show (3*(-h)^2/4:ℝ) = 3/4*h^2 by ring] at hh
  refine le_trans ?_ hh
  apply Finset.sum_le_sum
  intro i _
  unfold distSize
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
set_option maxHeartbeats 800000 in
theorem L59_aux19 {p D R h z r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : 2 ≤ D) (hh : 0 < h) (hoff : D ≤ b-r) (hz : 0 < z)
    (hb : 2 ≤ b) (hr : 1 < p*R)
    (h1 : wt z b * R ≤ 1001/1000 * Hpoly (b-1) z)
    (h2 : wt z (b+1) ≤ 2 * Hpoly (b-1) z)
    (hs : (∑ i ∈ Finset.Icc 1 (b-1), wt z i * Real.exp (-h * ((i:ℝ)-r))) ≤
      Hpoly (b-1) z * Real.exp (3/4*h^2)) :
    let t := 3/4*h^2 - Real.log (1-p)
    let a := Real.log (p*R) + h*D + t
    let v := fun i : ℕ => -h*((i:ℝ)-r) + (if i = b then a else 0) -
      (if i = b+1 then 10000 else 0)
    (∑ i ∈ Finset.Icc 1 (b+1), wt z i * Real.exp (v i)) ≤
      Hpoly (b-1) z * Real.exp (t + 1/500) := by
  intro t a v
  have hpp : 0 < 1-p := by linarith
  have ht : 0 ≤ t := by
    unfold t
    linarith [Real.log_nonpos hpp.le (by linarith),sq_nonneg h]
  have hH := (L57_aux4 (by omega : 1 ≤ b-1) hz).1
  have hT := Real.exp_pos t
  have hA : wt z b * Real.exp (v b) ≤ Hpoly (b-1) z * Real.exp t * p * (1001/1000) := by
    have hv : v b ≤ Real.log (p*R) + t := by
      simp only [v,if_true,if_neg (by omega : b ≠ b+1)]
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hoff hh.le]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) (L57_aux3 hz b).1.le) ?_
    rw [Real.exp_add,Real.exp_log (by linarith : 0 < p*R)]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hT hp).le]
  have hB : wt z (b+1) * Real.exp (v (b+1)) ≤ Hpoly (b-1) z * Real.exp t / 5000 := by
    have hv : v (b+1) ≤ -10000 := by
      simp only [v,if_neg (by omega : b+1 ≠ b),if_true,Nat.cast_add,Nat.cast_one]
      linarith only [mul_nonneg hh.le (show 0 ≤ (b:ℝ)+1-r by linarith)]
    have hval : Real.exp (v (b+1)) ≤ Real.exp t / 10000 := by
      have ha := Real.exp_le_exp.mpr hv
      rw [Real.exp_neg] at ha
      have hx : (10000:ℝ) ≤ Real.exp 10000 := by linarith [Real.add_one_le_exp 10000]
      have hx' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10000) hx
      rw [one_div (Real.exp _)] at hx'
      linarith [Real.add_one_le_exp t]
    linarith only [mul_le_mul h2 hval (Real.exp_pos _).le (by positivity)]
  have hc : (∑ i ∈ Finset.Icc 1 (b-1), wt z i * Real.exp (v i)) ≤
      Hpoly (b-1) z * Real.exp t * (1-p) := by
    have he : Real.exp t * (1-p) = Real.exp (3/4*h^2) := by
      unfold t
      rw [Real.exp_sub,Real.exp_log hpp,div_mul_cancel₀ _ hpp.ne']
    rw [mul_assoc,he]
    refine le_trans ?_ hs
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    simp [v,show i ≠ b by omega,show i ≠ b+1 by omega]
  have hspl (f : ℕ → ℝ) : (∑ i ∈ Finset.Icc 1 b, f i) =
      (∑ i ∈ Finset.Icc 1 (b-1), f i) + f b := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
      Finset.sum_Icc_succ_top (by omega : 1 ≤ b-1+1) f
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b+1),hspl,Real.exp_add]
  linarith only [hc,hA,hB,mul_le_mul_of_nonneg_left hp'.le (mul_pos hH hT).le,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/500)) (mul_pos hH hT).le,
    mul_pos hH hT]
theorem L59_aux20 {P : Fam n} (hP : P ∈ bins (Finset.univ : Block n) k (b+1))
    (hk : 0 < k) {p a h : ℝ} (ha : 0 ≤ a)
    (hnp : num P (fun U => U.card = b+1) ≤ powN n (53/100))
    (hpb : p*k ≤ num P (fun U => U.card = b)) :
    let v := fun i : ℕ => -h*((i:ℝ)-(n:ℝ)/k) + (if i = b then a else 0) -
      (if i = b+1 then 10000 else 0)
    p*k*a - 10000*powN n (53/100) ≤ ∑ U ∈ P, v U.card := by
  intro v
  obtain ⟨_,hd,hu,hc,_⟩ := Finset.mem_filter.mp hP
  have hm : (∑ U ∈ P, (U.card:ℝ)) = n := by
    rw [← Nat.cast_sum]
    have he : (unionV P).card = ∑ U ∈ P, U.card :=
      Finset.card_biUnion (show (P : Set (Block n)).PairwiseDisjoint id from hd)
    rw [← he,hu,Finset.card_univ,Fintype.card_fin]
  have he (i : ℕ) (t : ℝ) : (∑ U ∈ P, if U.card = i then t else 0) =
      num P (fun U => U.card = i) * t := by
    rw [L7,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : U.card = i <;> simp [h]
  unfold v
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,hm,Finset.sum_const,nsmul_eq_mul,hc,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne',he,he]
  linarith only [mul_le_mul_of_nonneg_right hpb ha,hnp]
theorem L59_aux21 (hn : cutoff ≤ n) (hw : Win n k) :
    powN n (4/5) + (L n)^3 + Real.log n - (k:ℝ)/1000 + 10000*powN n (53/100) ≤
      -(15 * Real.log n) := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨hl1,_,_,hg,hh⟩ := L56_aux3 hn
  have hlp : 0 < L n := by linarith
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by have := hw.1; omega)
  have hk : (n:ℝ) ≤ 3 * L n * k := (div_le_iff₀ hk0).mp (by linarith [abs_le.mp hw.2.2])
  have ht : (10:ℝ)^10 * L n ≤ powN n (1/5) := by
    have ha : powN n (1/100) ≤ powN n (1/5) := Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num)
    linarith only [(L57_aux10 hn).1,ha,mul_le_mul_of_nonneg_left hl1 hlp.le,
      mul_le_mul_of_nonneg_left hl1 (sq_nonneg (L n)),hl1]
  have hp : (10:ℝ)^9 * powN n (4/5) ≤ k := by
    apply le_of_mul_le_mul_left _ hlp
    have he : powN n (1/5)*powN n (4/5) = n := by
      unfold powN
      rw [← Real.rpow_add hn0,show (1/5:ℝ)+4/5 = 1 by norm_num,Real.rpow_one]
    linarith only [hk,he,mul_le_mul_of_nonneg_right ht
      (show 0 ≤ powN n (4/5) by unfold powN; positivity),mul_pos hlp hk0]
  have hb : powN n (53/100) ≤ powN n (4/5) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hc : powN n (1/100) ≤ powN n (4/5) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  linarith only [hp,hb,hc,(L57_aux10 hn).1,L56_aux2 hn,hl,
    pow_le_pow_right₀ (by linarith : 1 ≤ Real.log n) (by decide : 1 ≤ 3)]
theorem L59_aux22 (hn : cutoff ≤ n) :
    Real.exp (-(15 * Real.log n)) ≤ err n / 8 := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  have hp : 0 < Real.log n := by linarith
  have he : err n = 1/Real.log n := by
    unfold err
    exact min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))
  rw [he,Real.exp_neg,← one_div]
  have h := one_div_le_one_div_of_le (show 0 < 8 * Real.log n by positivity)
    (show 8 * Real.log n ≤ Real.exp (15 * Real.log n) by
      linarith [Real.add_one_le_exp (15 * Real.log n)])
  exact h.trans_eq (by ring)
theorem L59_aux23 (hn : cutoff ≤ n) {B : Finset (Fam n)}
    (hb : B ⊆ bins (Finset.univ : Block n) k (b+1))
    (h : (∑ P ∈ B, ∏ U ∈ P, (2:ℝ)^(-d U.card)) ≤ Real.exp (-(15*Real.log n))) :
    pr n (fun G => ∃ P ∈ B, proper G P) ≤ err n/8 := by
  have ha : 0 < ((allG n).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨⊥,Finset.mem_univ _⟩)
  change mass (allG n) (fun G => ∃ P ∈ B, proper G P) ≤ err n/8
  unfold mass
  rw [div_le_iff₀ ha,L7]
  calc
    _ ≤ ∑ G ∈ allG n, num B (proper G) := by
      apply Finset.sum_le_sum
      intro G _
      split
      next h =>
        unfold num
        obtain ⟨P,hP,hp⟩ := h
        exact_mod_cast Finset.card_pos.mpr (show (B.filter (proper G)).Nonempty from
          ⟨P,Finset.mem_filter.mpr ⟨hP,hp⟩⟩)
      next => unfold num; positivity
    _ ≤ (∑ P ∈ B, ∏ U ∈ P, (2:ℝ)^(-d U.card)) * ((allG n).card:ℝ) := by
      simp_rw [L7]
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro P hP
      simpa using L59_aux4 (hb hP) (fun _ => 1) (fun _ => zero_le_one)
        (fun _ _ _ _ => le_rfl)
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (L59_aux22 hn)) ha.le
set_option maxHeartbeats 800000 in
theorem L59_aux24 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y)
    (cat : Catalog n) (hc : kCross n b k) (hr : entropyRow y) :
    ∃ (a t : ℝ) (v : ℕ → ℝ), 0 ≤ a ∧ t - (rho y - 1/1000)*a ≤ -(1/1000:ℝ) ∧
    (∀ P ∈ bins (Finset.univ : Block n) k (b+1),
      num P (fun U => U.card = b+1) ≤ powN n (53/100) →
      (rho y - 1/1000)*k ≤ num P (fun U => U.card = b) →
      (rho y - 1/1000)*k*a - 10000*powN n (53/100) ≤ ∑ U ∈ P, v U.card) ∧
    (∑ i ∈ Finset.Icc 1 (b+1), wt (zeta n k (b-1)) i * Real.exp (v i)) ≤
      Hpoly (b-1) (zeta n k (b-1)) * Real.exp t := by
  let p := rho y - 1/1000
  let u := ((row y).u:ℝ)/1000
  let D := ((row y).off:ℝ)/1000
  let R := ∑ i ∈ Finset.Icc (1:ℕ) 10, u^i * (2:ℝ)^(-d i)
  let z := zeta n k (b-1)
  let q := p*D/(3/2*(1-p))
  let t := 3/4*q^2 - Real.log (1-p)
  let a := Real.log (p*R) + q*D + t
  obtain ⟨hb,hp,hp',hu,hu',hd,hd',hoff⟩ := L59_aux16 hn h hy hc.1
  have hk : 0 < k := by have := hc.1.1; omega
  have hparam := (L57_aux14 hn h hk rfl
    (by have := abs_le.mp hc.1.2.2; constructor <;> linarith [(L56_aux3 hn).2.2.2.2])
    (by omega) (le_rfl : n ≤ n)).1
  obtain ⟨hze,hsg,_⟩ := cat _ _ _ hparam
  have hz : Saddle n k (b-1) z := Classical.epsilon_spec hze.exists
  have h0 : 0 < u := by unfold u; linarith
  have h1 : 0 < 1-p := by unfold p; linarith
  have h2 : 0 < D := by unfold D; linarith
  have hp0 : 0 < p := hp
  have hq : 0 < q := by unfold q; positivity
  change _ ∧ _ ∧ 1 < p*R ∧ p*Real.log (1/(p*R)) - (1-p)*Real.log (1-p) -
    p*q*D + (1-p)*3/4*q^2 < -3/1000 at hr
  obtain ⟨_,hf,hr,he⟩ := hr
  have ha : 0 ≤ a := by
    unfold a t
    linarith [Real.log_pos hr,mul_pos hq h2,sq_nonneg q,Real.log_nonpos h1.le
      (by linarith : 1-p ≤ 1)]
  have hr1 : 1 ≤ R := by
    apply le_of_mul_le_mul_left _ hp0
    linarith
  have hm := L59_aux14 h0 hu' hd hd' (by omega : 12 ≤ b) hf hz hoff
  have ht := L59_aux15 h0 hz.1 (by omega : 10000000 ≤ b) hm
  obtain ⟨hw,hw'⟩ := L59_aux17 hu hz.1 (by omega : 1 ≤ b) hm hr1 ht
  have hs := L59_aux18 (by omega : 1 ≤ b-1) hz.1 hsg q
  let v := fun i : ℕ => -q*((i:ℝ)-(n:ℝ)/k) + (if i = b then a else 0) -
    (if i = b+1 then 10000 else 0)
  refine ⟨a,t+1/500,v,ha,?_,?_,L59_aux19 hp hp' hd hq hoff hz.1 (by omega) hr hw hw' hs⟩
  · change t+1/500-p*a ≤ -(1/1000:ℝ)
    rw [one_div,Real.log_inv] at he
    unfold a t
    linarith only [he]
  · intro P hP hn' hp'
    exact L59_aux20 hP hk (h := q) ha hn' hp'
theorem L59 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y)
    (cat : Catalog n) (hc : kCross n b k) (hr : entropyRow y) :
    pr n (ManyBig b k y) ≤ err n/8 := by
  let B := (bins (Finset.univ : Block n) k (b+1)).filter fun P =>
    num P (fun U => U.card = b+1) ≤ powN n (53/100) ∧
    (rho y - 1/1000)*k ≤ num P (fun U => U.card = b)
  have hs : B ⊆ bins (Finset.univ : Block n) k (b+1) := Finset.filter_subset _ _
  refine le_trans (L1 ?_) (L59_aux23 hn hs ?_)
  · rintro G ⟨P,hP,hg,hu,hv⟩
    exact ⟨P,Finset.mem_filter.mpr ⟨hP,hu,hv⟩,hg⟩
  obtain ⟨a,t,v,_,ht,hv,hw⟩ := L59_aux24 hn h hy cat hc hr
  have hk : 0 < k := by have := hc.1.1; omega
  have hparam := (L57_aux14 hn h hk rfl
    (by have := abs_le.mp hc.1.2.2; constructor <;> linarith [(L56_aux3 hn).2.2.2.2])
    (by omega) (le_rfl : n ≤ n)).1
  have hb : 1 ≤ b-1 := by have := (L56_aux4 hn h).1; omega
  have hz : Saddle n k (b-1) (zeta n k (b-1)) :=
    Classical.epsilon_spec (cat _ _ _ hparam).1.exists
  have he : (Finset.univ : Block n).card = n := by simp
  have hn' : 1 ≤ (Finset.univ : Block n).card := by rw [he]; exact_mod_cast (L56_aux1 hn).1
  have hm : ∀ P ∈ B, (rho y - 1/1000)*k*a - 10000*powN n (53/100) ≤ ∑ U ∈ P, v U.card := by
    intro P hP
    obtain ⟨hP,h1,h2⟩ := Finset.mem_filter.mp hP
    exact hv P hP h1 h2
  refine (L59_aux9 hk hn' hb (by rw [he]; exact hz.1) hs v hm (δ := t)
    (by rw [he]; exact hw)).trans ?_
  rw [he, Real.exp_le_exp]
  linarith only [hc.2.2,L59_aux21 hn hc.1,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]
theorem L60_aux2 {G : Graph n} {P : Fam n} (hk : k < n)
    (hP : P ∈ bins (Finset.univ : Block n) k (b+1)) (hp : proper G P) :
    ∃ Q ∈ bins (Finset.univ : Block n) (k+1) (b+1), proper G Q ∧
      num P (fun U => U.card = b) ≤ num Q (fun U => U.card = b) + 1 := by
  obtain ⟨_,hd,he,hc,hsize⟩ := Finset.mem_filter.mp hP
  have hex : ∃ U ∈ P, 1 < U.card := by
    by_contra! h
    have hs : (unionV P).card ≤ ∑ _U ∈ P, 1 := by
      apply le_trans Finset.card_biUnion_le
      exact Finset.sum_le_sum h
    simp [he,hc] at hs
    omega
  obtain ⟨U,hU,hu⟩ := hex
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hd1 : Disjoint (U.erase x) (Finset.univ \ U) := by
    apply Finset.disjoint_left.mpr
    exact fun y hy hy' => (Finset.mem_sdiff.mp hy').2 (Finset.mem_erase.mp hy).2
  have hd2 : Disjoint ({x} : Block n) (U.erase x ∪ (Finset.univ \ U)) := by
    rw [Finset.disjoint_singleton_left]
    simp [hx]
  have hk' : 1 ≤ k := hc ▸ Finset.card_pos.mpr ⟨U,hU⟩
  have hr : P.erase U ∈ bins (Finset.univ \ U) (k-1) (b+1) := by
    apply L58_aux10 _ hU
    rwa [Nat.sub_add_cancel hk']
  obtain ⟨hr1,hp1⟩ := L58_aux11 hr (show proper G (P.erase U) from
    fun V hv => hp V (Finset.mem_erase.mp hv).2) hd1
    (by have := (hsize U hU).2; rw [Finset.card_erase_of_mem hx]; constructor <;> omega)
    (fun u hu v hv => hp U hU u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2)
  obtain ⟨hr2,hp2⟩ := L58_aux11 hr1 hp1 hd2 (by simp)
    (fun u hu v hv => hp U hU u (Finset.singleton_subset_iff.mpr hx hu) v
      (Finset.singleton_subset_iff.mpr hx hv))
  rw [← Finset.union_assoc,Finset.singleton_union,Finset.insert_erase hx,
    Finset.union_sdiff_of_subset (Finset.subset_univ U),Nat.sub_add_cancel hk'] at hr2
  refine ⟨_,hr2,hp2,?_⟩
  rw [L56_aux5a,L56_aux5a]
  let Q := insert ({x} : Block n) (insert (U.erase x) (P.erase U))
  have hs : (P.filter (fun V => V.card = b)) ⊆ insert U (Q.filter (fun V => V.card = b)) := by
    intro V hV
    obtain ⟨hV,he⟩ := Finset.mem_filter.mp hV
    apply Finset.mem_insert.mpr
    by_cases h : V = U
    · exact Or.inl h
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h,hV⟩)))),he⟩)
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
theorem L60_aux3 {G : Graph n} {P : Fam n}
    (hP : P ∈ bins (Finset.univ : Block n) (chi G) (b+1)) (hp : proper G P)
    (hk : chi G ≤ k) (hkn : k ≤ n) :
    ∃ Q ∈ bins (Finset.univ : Block n) k (b+1), proper G Q ∧
      num P (fun U => U.card = b) ≤ num Q (fun U => U.card = b) + ((k:ℝ)-chi G) := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨P,hP,hp,by simp⟩
  | succ j hj ih =>
    obtain ⟨Q,hQ,hq,hh⟩ := ih (by omega)
    obtain ⟨R,hR,hr,hh'⟩ := L60_aux2 (by omega : j < n) hQ hq
    exact ⟨R,hR,hr,by push_cast; linarith⟩
theorem L60_aux4 (hn : cutoff ≤ n) (h : Dense n b y)
    {l : ℕ} (hl : Win n l) (hk : Win n k)
    {x : ℝ} (hx : rho y * n < x * b + (n : ℝ)/10000) :
    (rho y - 1/1000)*k + ((k:ℝ)-l) ≤ x := by
  obtain ⟨hl0,_,hg,hg',he⟩ := L56_aux3 hn
  have hd := abs_le.mp h.1
  have hw1 := abs_le.mp hl.2.2
  have hw2 := abs_le.mp hk.2.2
  have hb : 0 < (b:ℝ) := by linarith
  have hlp : (0:ℝ) < l := Nat.cast_pos.mpr (by have := hl.1; omega)
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr (by have := hk.1; omega)
  have h0 : (b:ℝ) * k ≤ (1+1/10000)*(n:ℝ) := by
    have hw : (b:ℝ) ≤ (1+1/10000)*((n:ℝ)/k) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hw hkp.le,div_mul_cancel₀ (n:ℝ) hkp.ne']
  have h1 : (1-1/10000)*(n:ℝ) ≤ (b:ℝ)*l := by
    have hw : (1-1/10000)*((n:ℝ)/l) ≤ b := by linarith
    linarith only [mul_le_mul_of_nonneg_right hw hlp.le,div_mul_cancel₀ (n:ℝ) hlp.ne']
  have h2 : (1-1/10000)*(n:ℝ) ≤ (b:ℝ)*k := by
    have hw : (1-1/10000)*((n:ℝ)/k) ≤ b := by linarith
    linarith only [mul_le_mul_of_nonneg_right hw hkp.le,div_mul_cancel₀ (n:ℝ) hkp.ne']
  have hp : 0 ≤ rho y := by unfold rho; positivity
  have hp' : rho y ≤ 1 := by
    unfold rho row
    split_ifs <;> norm_num
  apply le_of_mul_le_mul_left _ hb
  linarith only [h0,h1,h2,hx,mul_le_mul_of_nonneg_left h0 hp,
    mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]
theorem L60 (hn : cutoff ≤ n) (h : Dense n b y) (hy : 75/1000 < y)
    (hs : pr n (fun G => ¬ scarce b G) ≤ err n/16) (hc : kCross n b k)
    (hk : pr n (fun G => k < chi G) ≤ err n/8)
    (hp : pr n (ManyBig b k y) ≤ err n/8) : FitOpt n b y := by
  have h1 := (L2 _ _).trans (add_le_add hk hp)
  have h2 := (L2 _ _).trans (add_le_add hs h1)
  unfold FitOpt
  refine le_trans (L1 ?_) (h2.trans (by linarith only [L11 n]))
  intro G hg
  by_cases hsc : scarce b G
  · right
    by_cases hchi : k < chi G
    · exact Or.inl hchi
    right
    obtain ⟨P,hP,hat⟩ := L56_aux5 G hsc
    have h0 := L60_aux4 hn h hg.1 hc.1 (L56_aux7 hn h hsc hP hat hg.2)
    obtain ⟨Q,hQ,hq,hh⟩ := L60_aux3 hP hat (le_of_not_gt hchi) hc.1.2.1
    exact ⟨Q,hQ,hq,L56_aux6 hsc hq,by linarith only [h0,hh]⟩
  exact Or.inl hsc
theorem L61 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) : FitOpt n b y := by
  rcases le_or_gt y (75/1000) with hy | hy
  · exact L56 hn h hy (L54 hn h) (L55 hn h hy)
  obtain ⟨k,hk⟩ := L57 hn h hy cat
  exact L60 hn h hy (L54 hn h) hk (L58 hn h hy cat hk) (L59 hn h hy cat hk (L53 h hy))
def ratioCount (b k : ℕ) (p : ℝ) (G : Graph n) : ℝ :=
  (∑ P ∈ packs b (family b G) p, num (bins (leftV P) (k-P.card) (b-1)) (proper G))
    / ZZ b k (family b G) p
theorem L62_aux1 {G : Graph n} {P : Fam n} {p : ℝ}
    (hp : P ∈ packs b (family b G) p) :
    (b:ℝ)*P.card ≤ (unionV P).card ∧ ((unionV P).card:ℝ) ≤ ((b:ℝ)+1)*P.card ∧
    ((unionV P).card:ℝ) ≤ p*n := by
  obtain ⟨hs,hd,hm⟩ := Finset.mem_filter.mp hp
  have ht (U) (hu : U ∈ P) : b ≤ U.card ∧ U.card ≤ b+1 := by
    have hh := Finset.mem_powerset.mp hs hu
    rcases Finset.mem_union.mp hh with h|h
    · have := (Finset.mem_filter.mp h).2.1
      omega
    · have := (Finset.mem_filter.mp h).2.1
      omega
  have he : (unionV P).card = ∑ U ∈ P, U.card :=
    Finset.card_biUnion (show (P : Set (Block n)).PairwiseDisjoint id from hd)
  refine ⟨?_,?_,hm⟩
  · rw [he,mul_comm,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    simpa using (Finset.sum_le_sum (s := P) (f := fun _ => b) (g := fun U => U.card)
      (fun U hu => (ht U hu).1))
  · rw [he,mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_add,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    simpa using (Finset.sum_le_sum (s := P) (f := fun U => U.card) (g := fun _ => b+1)
      (fun U hu => (ht U hu).2))
set_option maxHeartbeats 600000 in
theorem L62_aux2 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (hk : 0 < k) (hw : |(n:ℝ)/k - g n| ≤ 1/1000)
    {G : Graph n} {P : Fam n} (hp : P ∈ packs b (family b G) (rho y)) :
    P.card < k ∧ 85*n ≤ 100*(leftV P).card ∧ (leftV P).card ≤ n ∧
    -1 ≤ ((leftV P).card:ℝ)/(k-P.card:ℕ) - g n ∧
    ((leftV P).card:ℝ)/(k-P.card:ℕ) - g n ≤ 1/100 := by
  obtain ⟨hl,hu,hp'⟩ := L62_aux1 hp
  have hv : ((unionV P).card:ℝ) ≤ (14/100)*(n:ℝ) := by
    refine hp'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := hm.2.1
    unfold pad at this
    linarith
  have hsum : (leftV P).card + (unionV P).card = n := by
    unfold leftV
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have he : ((leftV P).card:ℝ) + (unionV P).card = n := by exact_mod_cast hsum
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb := L57_aux13 hn h
  have hb0 : 0 < (b:ℝ) := by
    linarith [(L56_aux3 hn).1,(L56_aux3 hn).2.2.1]
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp hw).1 hk0.le
  have ha' := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 hk0.le
  have hc := div_mul_cancel₀ (n:ℝ) hk0.ne'
  have hkb : (n:ℝ) ≤ (b:ℝ)*k := by
    linarith only [ha',hc,hk0,mul_le_mul_of_nonneg_right hb.1 hk0.le]
  have hj : 6*(P.card:ℝ) ≤ k := by
    apply le_of_mul_le_mul_left _ hb0
    linarith only [hkb,hl,hv,Nat.cast_nonneg (α := ℝ) n]
  have hjk : P.card < k := Nat.cast_lt.mp (show (P.card:ℝ) < k by linarith)
  have hlv : (85:ℝ)*n ≤ 100*((leftV P).card:ℝ) := by
    linarith only [hv,he,Nat.cast_nonneg (α := ℝ) n]
  have hden : (0:ℝ) < (k-P.card:ℕ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hjk,by exact_mod_cast hlv,by omega,?_,?_⟩
  · have hu' := mul_le_mul_of_nonneg_right hb.2 (Nat.cast_nonneg (α := ℝ) P.card)
    suffices hh : g n - 1 ≤ ((leftV P).card:ℝ)/(k-P.card:ℕ) by linarith
    rw [le_div_iff₀ hden,Nat.cast_sub hjk.le]
    linarith only [hj,he,ha,hc,hu',hu,hk0,Nat.cast_nonneg (α := ℝ) P.card]
  · have hl' := mul_le_mul_of_nonneg_right hb.1 (Nat.cast_nonneg (α := ℝ) P.card)
    suffices hh : ((leftV P).card:ℝ)/(k-P.card:ℕ) ≤ g n + 1/100 by linarith
    rw [div_le_iff₀ hden,Nat.cast_sub hjk.le]
    linarith only [he,ha',hc,hl',hl,hk0,Nat.cast_nonneg (α := ℝ) P.card]
theorem L62_aux3 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (hm : margin y)
    (hk : Win n k) {G : Graph n} {P : Fam n} (hp : P ∈ packs b (family b G) (rho y)) :
    (∑ Q ∈ bins (leftV P) (k-P.card) (b-1), ∏ U ∈ Q, (2:ℝ)^(-d U.card)) ≤
      (n:ℝ) * Real.exp (logWt b k P) := by
  have hk0 : 0 < k := by have := hk.1; omega
  obtain ⟨hj,h1,h2,h3⟩ := L62_aux2 hn h hm hk0
    (hk.2.2.trans (by linarith [(L56_aux3 hn).2.2.2.2])) hp
  have hK : 0 < k-P.card := by omega
  have hM : 1 ≤ (leftV P).card := by
    have : 1 ≤ n := by exact_mod_cast (L56_aux1 hn).1
    omega
  obtain ⟨hpp,hc,_⟩ := L57_aux14 hn h hK rfl h3 h1 h2
  have hz : Saddle (leftV P).card (k-P.card) (b-1) (zeta (leftV P).card (k-P.card) (b-1)) :=
    Classical.epsilon_spec (cat _ _ _ hpp).1.exists
  refine le_trans (L59_aux9 hK hM hc hz.1 (a := b-1) (fun _ h => h) (fun _ => 0)
    (m := 0) (δ := 0) (by simp) (by simp [Hpoly])) ?_
  rw [mul_zero,add_zero,sub_zero,Real.exp_add,
    Real.exp_log (show (0:ℝ) < (leftV P).card by exact_mod_cast hM),mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (Real.exp_pos _).le
theorem L62_aux4 {P : Fam n} {p : ℝ} {G F : Graph n}
    (h : ∀ U ∈ P, ∀ V : Block n, V ⊆ U → indep G V → indep F V)
    (hp : P ∈ packs b (family b G) p) : P ∈ packs b (family b F) p := by
  obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hd⟩
  intro U hu
  have hm (V : Block n) (hv : V ⊆ U) (hh : V ∈ family b G) : V ∈ family b F := by
    obtain ⟨_,hc,hi⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,h U hu V hv hi⟩
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp (Finset.mem_powerset.mp hs hu) with h1|h2
  · exact Or.inl (hm U (fun _ h => h) h1)
  obtain ⟨_,hc,hv⟩ := Finset.mem_filter.mp h2
  exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,
    fun V hV => hm V (Finset.mem_powersetCard.mp hV).1 (hv hV)⟩)
theorem L62_aux5 {p : ℝ} {P : Fam n} {G F : Graph n}
    (hg : ∀ u v, G.Adj u v → F.Adj u v)
    (hf : ∀ u v, F.Adj u v → G.Adj u v ∨ (u ∈ leftV P ∧ v ∈ leftV P)) :
    (if P ∈ packs b (family b G) p then 1 / ZZ b k (family b G) p else 0) ≤
    (if P ∈ packs b (family b F) p then 1 / ZZ b k (family b F) p else 0) := by
  by_cases hp : P ∈ packs b (family b G) p
  · have hp' : P ∈ packs b (family b F) p := by
      refine L62_aux4 ?_ hp
      intro U hu V hv hi u h1 v h2 ha
      rcases hf u v ha with h|h
      · exact hi u h1 v h2 h
      exact (Finset.mem_sdiff.mp h.1).2 (Finset.mem_biUnion.mpr ⟨U,hu,hv h1⟩)
    have hs : packs b (family b F) p ⊆ packs b (family b G) p :=
      fun _ hh => L62_aux4 (fun _ _ _ _ hi u h1 v h2 ha => hi u h1 v h2 (hg u v ha)) hh
    rw [if_pos hp,if_pos hp']
    unfold ZZ
    exact one_div_le_one_div_of_le (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨P,hp'⟩)
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Real.exp_pos _).le))
  rw [if_neg hp]
  split
  · unfold ZZ
    positivity
  exact le_rfl
theorem L62_aux6 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (hm : margin y)
    (hk : Win n k) (P : Fam n) :
    let W := fun G : Graph n =>
      if P ∈ packs b (family b G) (rho y) then 1 / ZZ b k (family b G) (rho y) else 0
    (∑ G ∈ allG n, num (bins (leftV P) (k-P.card) (b-1)) (proper G) * W G) ≤
      ∑ G ∈ allG n, (n:ℝ) * Real.exp (logWt b k P) * W G := by
  intro W
  by_cases he : ∃ G : Graph n, P ∈ packs b (family b G) (rho y)
  · obtain ⟨G,hp⟩ := he
    have hw (G) : 0 ≤ W G := by
      unfold W
      split
      · unfold ZZ; positivity
      exact le_rfl
    have hsum := mul_le_mul_of_nonneg_right (L62_aux3 hn h cat hm hk hp)
      (Finset.sum_nonneg (s := allG n) (fun G _ => hw G))
    simp_rw [L7, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.mul_sum]
    refine le_trans ?_ hsum
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro Q hQ
    exact L59_aux4 hQ W hw (fun _ _ h1 h2 => L62_aux5 h1 h2)
  push Not at he
  simp [W,he]
theorem L62_aux7 (b : ℕ) (G : Graph n) (p : ℝ) (f : Fam n → ℝ) (x : ℝ) :
    (∑ P ∈ packs b (family b G) p, f P) / x =
      ∑ P : Fam n, f P * (if P ∈ packs b (family b G) p then 1/x else 0) := by
  rw [Finset.sum_div]
  trans ∑ P ∈ packs b (family b G) p,
    f P * (if P ∈ packs b (family b G) p then 1/x else 0)
  · apply Finset.sum_congr rfl
    intro P hp
    rw [if_pos hp,one_div,div_eq_mul_inv]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hp
  rw [if_neg hp,mul_zero]
theorem L62 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (hm : margin y)
    (hk : Win n k) : av (allG n) (ratioCount b k (rho y)) ≤ (n : ℝ)^10 := by
  have hn1 := (L56_aux1 hn).1
  have hp (G : Graph n) : (∅ : Fam n) ∈ packs b (family b G) (rho y) := by
    have hh := hm.1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),?_,?_⟩
    · intro U hu
      exact False.elim (Finset.notMem_empty U hu)
    · simpa [unionV] using mul_nonneg hh (Nat.cast_nonneg (α := ℝ) n)
  have hZ (G : Graph n) : 0 < ZZ b k (family b G) (rho y) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅,hp G⟩
  have ha : 0 < ((allG n).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨⊥,Finset.mem_univ _⟩)
  unfold av
  apply (div_le_iff₀ ha).mpr
  calc
    _ ≤ ∑ G ∈ allG n, (∑ P ∈ packs b (family b G) (rho y),
          (n:ℝ) * Real.exp (logWt b k P)) / ZZ b k (family b G) (rho y) := by
      unfold ratioCount
      simp_rw [L62_aux7]
      rw [Finset.sum_comm,Finset.sum_comm (s := allG n)]
      exact Finset.sum_le_sum (fun P _ => L62_aux6 hn h cat hm hk P)
    _ ≤ ∑ _G ∈ allG n, (n:ℝ)^10 := by
      apply Finset.sum_le_sum
      intro G _
      rw [← Finset.mul_sum]
      change (n:ℝ)*ZZ b k (family b G) (rho y)/ZZ b k (family b G) (rho y) ≤ _
      rw [mul_div_cancel_right₀ _ (hZ G).ne']
      simpa using pow_le_pow_right₀ hn1 (by decide : 1 ≤ 10)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
theorem L63a (hn : cutoff ≤ n) :
    ((n : ℝ)+1)*(n : ℝ)^10 ≤ Real.exp (bigT n)*(err n/2) := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl0 : 0 < Real.log n := by linarith
  have he : err n = 1/Real.log n := by
    unfold err
    exact min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hbig : (n:ℝ)^15 ≤ Real.exp (bigT n) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    push_cast
    have ht : powN n (1/100) ≤ bigT n :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith [L56_aux2 hn,pow_le_pow_right₀ (by linarith : 1 ≤ Real.log n)
      (by decide : 1 ≤ 3)]
  have hn4 : 4 ≤ (n:ℝ) := by linarith [Real.log_le_self hp.le]
  rw [he,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2),one_div,
    ← div_eq_mul_inv,le_div_iff₀ hl0]
  have h1 : ((n:ℝ)+1)*(n:ℝ)^10*2*Real.log n ≤ 4*(n:ℝ)^12 := by
    have h2 := mul_le_mul (show (n:ℝ)+1 ≤ 2*n by linarith)
      (Real.log_le_self hp.le) hl0.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (n:ℝ)^10 by positivity)]
  exact h1.trans (le_trans
    (show 4*(n:ℝ)^12 ≤ (n:ℝ)^13 by
      linarith only [mul_le_mul_of_nonneg_right hn4 (show (0:ℝ) ≤ (n:ℝ)^12 by positivity)])
    ((pow_le_pow_right₀ hn1 (by decide : 13 ≤ 15)).trans hbig))
theorem L63b {p : ℝ} (G : Graph n) (hc : Can b k p G)
    (hs : Zscore n b p G k < -bigT n) :
    Real.exp (bigT n) ≤ ratioCount b k p G := by
  obtain ⟨P,hP,Q,hQ,hq⟩ := hc
  have hn : 1 ≤ num (bins (leftV P) (k-P.card) (b-1)) (proper G) := by
    unfold num
    exact_mod_cast Finset.card_pos.mpr
      (show ((bins (leftV P) (k-P.card) (b-1)).filter (proper G)).Nonempty from
        ⟨Q, Finset.mem_filter.mpr ⟨hQ,hq⟩⟩)
  have hz : 0 < ZZ b k (family b G) p :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨P,hP⟩
  unfold Zscore at hs
  unfold ratioCount
  apply (le_div_iff₀ hz).mpr
  refine le_trans ?_ (le_trans hn (Finset.single_le_sum
    (f := fun P => num (bins (leftV P) (k-P.card) (b-1)) (proper G)) ?_ hP))
  · have h := Real.exp_le_exp.mpr (show bigT n + Real.log (ZZ b k (family b G) p) ≤ 0
        by linarith)
    rw [Real.exp_add, Real.exp_log hz, Real.exp_zero] at h
    exact h
  intro P _
  unfold num
  positivity
theorem L63c (b k : ℕ) (p : ℝ) (G : Graph n) : 0 ≤ ratioCount b k p G := by
  unfold ratioCount ZZ num
  positivity
theorem L63 (hn : cutoff ≤ n) (hf : FitOpt n b y)
    (hr : ∀ k, Win n k → av (allG n) (ratioCount b k (rho y)) ≤ (n : ℝ)^10) :
    Necessary (Zscore n b (rho y)) (bigT n) := by
  let D := (Finset.range (n+1)).filter (Win n)
  let P := fun G : Graph n => Win n (chi G) ∧ Can b (chi G) (rho y) G ∧
    Zscore n b (rho y) G (chi G) < -bigT n
  have hb : pr n P ≤ err n/2 := by
    have hh : Real.exp (bigT n)*mass (allG n) P ≤
        ∑ k ∈ D, av (allG n) (ratioCount b k (rho y)) := by
      unfold av mass
      rw [L7, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_comm (s := D)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro G _
      split
      next hG =>
        rw [mul_one]
        have hm : chi G ∈ D :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hG.1.2.1), hG.1⟩
        exact (L63b G hG.2.1 hG.2.2).trans (Finset.single_le_sum
          (f := fun k => ratioCount b k (rho y) G) (fun k _ => L63c _ _ _ _) hm)
      next =>
        rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => L63c _ _ _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (bigT n))
    refine hh.trans ((Finset.sum_le_sum (fun k hk => hr k (Finset.mem_filter.mp hk).2)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hd : D.card ≤ n+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd :
      (D.card : ℝ) ≤ (n : ℝ)+1) (by positivity)).trans (L63a hn)
  unfold FitOpt at hf
  have hu := (L2 _ _).trans (add_le_add hf hb)
  rw [add_halves] at hu
  refine le_trans (L1 ?_) hu
  intro G hG
  by_cases h : Can b (chi G) (rho y) G
  · exact Or.inr ⟨hG.1,h,hG.2⟩
  exact Or.inl ⟨hG.1,h⟩
theorem L64_aux1 (hn : cutoff ≤ n) (hk : Base n k) :
    0 < k ∧ |(n:ℝ)/k - g n| ≤ 1/1000 := by
  obtain ⟨hl,_,_,hg,he⟩ := L56_aux3 hn
  have hw := abs_le.mp hk.2.2
  have hk0 : 0 < k := by have := hk.1; omega
  have ht : (n:ℝ)/(k+1:ℕ) ≤ 3*L n := by linarith
  have hh := (L57_aux18 hn (Nat.succ_pos k) ht).2.2.1
  change (n:ℝ)/k ≤ (n:ℝ)/(k+1:ℕ) + 1 / Real.sqrt (L n)/2 at hh
  have hm : (n:ℝ)/(k+1:ℕ) ≤ (n:ℝ)/k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
  exact ⟨hk0,abs_le.mpr ⟨by linarith,by linarith⟩⟩
theorem L64_aux2 (hn : cutoff ≤ n) :
    (1+powN n (1/100)) * (31*(L n)^2) ≤ bigT n := by
  obtain ⟨hn1,hl⟩ := L56_aux1 hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp := (L56_aux3 hn).1
  have ha := (L57_aux10 hn).1
  have hh : 62*(L n)^2 ≤ powN n (1/100) := by
    linarith only [ha,mul_le_mul_of_nonneg_left hp (sq_nonneg (L n)),sq_nonneg (L n)]
  have hu : 1 ≤ powN n (1/100) := by
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ L n by linarith)]
  refine le_trans (b := powN n (1/100) * powN n (1/100)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ powN n (1/100) by linarith),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (L n))]
  unfold bigT powN
  rw [← Real.rpow_add hn0]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
theorem L64_aux3 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (hm : margin y)
    {l : ℕ} (hk : Base n k) (hl : Short n k l)
    {G : Graph n} {P : Fam n} (hp : P ∈ packs b (family b G) (rho y)) :
    logWt b l P ≤ logWt b k P + bigT n := by
  obtain ⟨hk0,hk1⟩ := L64_aux1 hn hk
  have hl0 : 0 < l := by have := hl.1.1; omega
  obtain ⟨hj,hm1,hm2,hk'⟩ := L62_aux2 hn h hm hk0 hk1 hp
  obtain ⟨hj',_,_,hl'⟩ := L62_aux2 hn h hm hl0
    (hl.1.2.2.trans (by linarith [(L56_aux3 hn).2.2.2.2])) hp
  have hkl := hl.2.1
  have hinc := L57_aux16 hn h cat (by omega : 0 < k-P.card)
    (by omega : k-P.card ≤ l-P.card) hk' hl' hm1 hm2
  rw [Nat.cast_sub hj'.le, Nat.cast_sub hj.le] at hinc
  unfold logWt
  linarith only [hinc,L64_aux2 hn,mul_le_mul_of_nonneg_right hl.2.2 (sq_nonneg (L n))]
theorem L64 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (hm : margin y) :
    Stable (Zscore n b (rho y)) (bigT n) := by
  intro k l hk hl G
  have hp : (∅ : Fam n) ∈ packs b (family b G) (rho y) := by
    have hh := hm.1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),?_,?_⟩
    · intro U hu
      exact False.elim (Finset.notMem_empty U hu)
    · simpa [unionV] using mul_nonneg hh (Nat.cast_nonneg (α := ℝ) n)
  have hz (j : ℕ) : 0 < ZZ b j (family b G) (rho y) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅,hp⟩
  have hu : ZZ b l (family b G) (rho y) ≤ ZZ b k (family b G) (rho y) * Real.exp (bigT n) := by
    unfold ZZ
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro P hP
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (L64_aux3 hn h cat hm hk hl hP)
  have he := Real.log_le_log (hz l) hu
  rw [Real.log_mul (hz k).ne' (Real.exp_pos _).ne',Real.log_exp] at he
  exact he
def steps (n : ℕ) (y : ℝ) := ⌊powN n ((1+y)/2-1/100)⌋₊
def lag (n : ℕ) (y : ℝ) := ⌈(steps n y : ℝ)/(L n)^2⌉₊
def paths (n b : ℕ) (y : ℝ) :=
  (Finset.univ : Finset (Graph n)) ×ˢ
    ((Finset.univ : Finset (Fin (steps n y) → Block n)).filter fun s => ∀ i, (s i).card = b)
def planted {m : ℕ} (w : Graph n × (Fin m → Block n)) (i : ℕ) : Graph n where
  Adj u v := w.1.Adj u v ∧ ∀ j : Fin m, j.val < i → ¬ (u ∈ w.2 j ∧ v ∈ w.2 j)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, fun j hj ha => h.2 j hj ha.symm⟩
  loopless := by
    constructor
    exact fun u h => w.1.loopless.irrefl u h.1
def Marginals (n b : ℕ) (y : ℝ) : Prop :=
  ∀ i ≤ steps n y, ∀ P : Graph n → Prop,
    |pr n P - mass (paths n b y) (fun w => P (planted w i))| ≤ err n/8
def plantRatio (b k : ℕ) (P : Fam n) :=
  Real.exp (S ((leftV P).card-b) (k-P.card-1) (b-1) - logWt b k P)
def GrowthRates (n b : ℕ) (y : ℝ) (k : ℕ) : Prop :=
  ∀ G : Graph n, ∀ P ∈ packs b (family b G) (rho y + 1/1000),
    let D := nu (leftV P).card b / nu n b
    powN n (-lam y) ≤ D ∧ powN n (-y) / (L n)^2 ≤ D*plantRatio b k P ∧
    plantRatio b k P ≤ powN n (lam y-y)
def Growth (n b : ℕ) (y : ℝ) (k : ℕ) : Prop :=
  mass (paths n b y) (fun w => ∃ i, i + lag n y ≤ steps n y ∧
    Zscore n b (pad y) (planted w (i+lag n y)) k <
    Zscore n b (rho y) (planted w i) k + powN n (22/100)) ≤ err n/8
theorem L65_aux1 (U V : Block n) (hu : U.card = V.card) :
    (∑ G : Graph n, if indep G U then (1 : ℝ) else 0) =
      ∑ G : Graph n, if indep G V then (1 : ℝ) else 0 := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq U V hu
  subst V
  let E : Graph n ≃ Graph n :=
    { toFun := SimpleGraph.comap e.symm
      invFun := SimpleGraph.comap e
      left_inv := by
        intro G
        apply SimpleGraph.ext
        funext a b
        simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
      right_inv := by
        intro G
        apply SimpleGraph.ext
        funext a b
        simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] }
  apply Fintype.sum_equiv E
  intro G
  have iff : indep G U ↔ indep (E G) (U.map e.toEmbedding) := by
    constructor
    · intro h a ha b hb
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      change ¬ G.Adj (e.symm (e u)) (e.symm (e v))
      simpa only [Equiv.symm_apply_apply] using h u hu v hv
    · intro h a ha b hb
      have H := h (e a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (e b)
        (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
      change ¬ G.Adj (e.symm (e a)) (e.symm (e b)) at H
      simpa only [Equiv.symm_apply_apply] using H
  simp only [iff]
theorem L65_aux2 (U : Block n) (F : Graph n → Graph n)
    (hf : ∀ (G : Graph n) (u v : Fin n), (F G).Adj u v ↔
      G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U)) (f : Graph n → ℝ) :
    (∑ H : Graph n, if indep H U then (1 : ℝ) else 0) * av (allG n) (fun G => f (F G)) =
      ∑ G : Graph n, if indep G U then f G else 0 := by
  let mixG (G H : Graph n) : Graph n :=
    { Adj := fun u v => (G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U)) ∨ (H.Adj u v ∧ u ∈ U ∧ v ∈ U)
      symm := by
        constructor
        rintro u v (⟨a,d⟩|⟨a,p,q⟩)
        · exact Or.inl ⟨a.symm, fun h => d h.symm⟩
        · exact Or.inr ⟨a.symm,q,p⟩
      loopless := by
        constructor
        rintro u (⟨a,_⟩|⟨a,_⟩)
        · exact a.ne rfl
        · exact a.ne rfl }
  let T : Graph n × Graph n → Graph n × Graph n :=
    fun z => (mixG z.1 z.2, mixG z.2 z.1)
  have eq (G H : Graph n) : mixG (mixG G H) (mixG H G) = G := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    change ((_ ∧ ¬ (u ∈ U ∧ v ∈ U)) ∨ (_ ∧ u ∈ U ∧ v ∈ U)) ↔ _
    simp only [mixG]
    tauto
  have inv : Function.Involutive T := fun z => Prod.ext (eq _ _) (eq _ _)
  have key : (∑ z : Graph n × Graph n, (if indep z.2 U then (1 : ℝ) else 0) * f (F z.1)) =
      ∑ z : Graph n × Graph n, if indep z.1 U then f z.1 else 0 := by
    apply Fintype.sum_equiv (Function.Involutive.toPerm T inv)
    rintro ⟨G,H⟩
    change (if indep H U then (1 : ℝ) else 0) * f (F G) =
      if indep (mixG G H) U then f (mixG G H) else 0
    by_cases hi : indep H U
    · have hm : mixG G H = F G := by
        apply SimpleGraph.ext
        funext u v
        apply propext
        rw [hf]
        exact or_iff_left (fun h => hi u h.2.1 v h.2.2 h.1)
      have hh : indep (F G) U :=
        fun u hu v hv he => ((hf G u v).mp he).2 ⟨hu,hv⟩
      rw [if_pos hi, one_mul, hm, if_pos hh]
    · have hh : ¬ indep (mixG G H) U := fun hc =>
        hi fun u hu v hv he => hc u hu v hv (Or.inr ⟨he,hu,hv⟩)
      rw [if_neg hi, zero_mul, if_neg hh]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum] at key
  unfold av allG
  rw [Finset.card_univ, ← mul_div_assoc]
  apply (div_eq_iff (by positivity : (Fintype.card (Graph n) : ℝ) ≠ 0)).mpr
  rw [Finset.mul_sum, key, mul_comm]
theorem L65_aux3 (B : Fam n) (hb : B = Finset.univ.filter fun U : Block n => U.card = b)
    (hne : B.Nonempty) (hv : av (allG n) (Y b) = nu n b)
    (F : Block n → Graph n → Graph n)
    (hf : ∀ U (G : Graph n) (u v : Fin n), (F U G).Adj u v ↔
      G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U)) (f : Graph n → ℝ) :
    nu n b * av B (fun U => av (allG n) (fun G => f (F U G))) =
      av (allG n) (fun G => Y b G * f G) := by
  obtain ⟨V,hV⟩ := hne
  let c := ∑ G : Graph n, if indep G V then (1 : ℝ) else 0
  have hc (U : Block n) (hu : U ∈ B) :
      (∑ G : Graph n, if indep G U then (1 : ℝ) else 0) = c := by
    apply L65_aux1
    rw [hb] at hu hV
    exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hV).2.symm
  have hsum (G : Graph n) (x : ℝ) :
      (∑ U ∈ B, if indep G U then x else 0) = Y b G * x := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have he : B.filter (indep G) = family b G := by
      rw [hb, Finset.filter_filter]
      rfl
    rw [he]
    rfl
  have hc' : (B.card : ℝ) * c = nu n b * (Fintype.card (Graph n) : ℝ) := by
    unfold av allG at hv
    rw [Finset.card_univ] at hv
    rw [← (div_eq_iff (by positivity : (Fintype.card (Graph n) : ℝ) ≠ 0)).mp hv]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    rw [Finset.sum_congr rfl (fun U hU => (hc U hU).symm), Finset.sum_comm]
    simp only [hsum, mul_one]
  have he := Finset.sum_congr (s₁ := B) (s₂ := B) rfl
    (fun U hU => show c * av (allG n) (fun G => f (F U G)) =
      ∑ G : Graph n, if indep G U then f G else 0 by
        rw [← hc U hU]
        exact L65_aux2 U (F U) (hf U) f)
  rw [← Finset.mul_sum, Finset.sum_comm] at he
  simp only [hsum] at he
  have hbp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨V,hV⟩)
  let z := ∑ U ∈ B, av (allG n) (fun G => f (F U G))
  change nu n b * (z / B.card) = (∑ G : Graph n, Y b G * f G) / (Finset.univ : Finset (Graph n)).card
  rw [← he, Finset.card_univ]
  change nu n b * (z / B.card) = c * z / (Fintype.card (Graph n) : ℝ)
  field_simp
  linarith only [congrArg (fun x : ℝ => x * z) hc']
theorem L65_aux4 {α : Type} (s : Finset α) (hs : s.Nonempty) (Y f : α → ℝ)
    {m δ z : ℝ} (hm : 0 < m) (hd : 0 ≤ δ) (hf : ∀ i, (f i)^2 ≤ 1)
    (hv : av s (fun i => (Y i - m)^2) ≤ (m*δ)^2)
    (hz : m*z = av s (fun i => Y i * f i)) :
    |av s f - z| ≤ δ := by
  have h : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hv' := (div_le_iff₀ h).mp hv
  have hq : (∑ i ∈ s, f i ^ 2) ≤ (s.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := s) (fun i _ => hf i)
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Y i - m) f).trans
    (mul_le_mul hv' hq (by positivity) (by positivity))
  have he : (∑ i ∈ s, (Y i - m) * f i) = m * (av s f - z) * s.card * (-1) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold av at hz ⊢
    rw [← (eq_div_iff h.ne').mp hz]
    field_simp
    ring
  rw [he] at hcs
  apply (sq_le_sq₀ (abs_nonneg _) hd).mp
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < m^2 * (s.card : ℝ)^2)
  linarith only [hcs]
theorem L65_aux5 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 1000000000000 ≤ Real.log n ∧
    Real.log n ≤ L n ∧ L n ≤ 2 * Real.log n ∧ err n = 1 / Real.log n := by
  let f : ℕ → ℕ := fun m => 2^m
  have hf : id ≤ f := fun m => Nat.lt_two_pow_self.le
  have hlo (m : ℕ) (hm : 41 ≤ m) : 2000000000000 ≤ f^[4] m := by
    have hu : (2 : ℕ)^m ≤ f^[4] m :=
      (Function.monotone_iterate_of_id_le hf (show 1 ≤ 4 by decide)) m
    exact (show 2000000000000 ≤ (2 : ℕ)^41 by norm_num).trans
      ((Nat.pow_le_pow_right (by decide : 2 > 0) hm).trans hu)
  have he := hlo 10000 (by decide)
  have hp : 2 ^ (f^[4] 10000) ≤ n := by
    change f^[5] 10000 ≤ n at hn
    rw [Function.iterate_succ_apply'] at hn
    exact hn
  have hl : 1000000000000 ≤ Real.log n := by
    have hw : (2 : ℝ) ^ (f^[4] 10000) ≤ n := by exact_mod_cast hp
    refine le_trans ?_ (Real.log_le_log (by positivity) hw)
    rw [Real.log_pow]
    have hm' : (2000000000000 : ℝ) ≤ f^[4] 10000 := by exact_mod_cast he
    nlinarith only [hm', Real.log_two_gt_d9]
  have hn' : 1 < (n : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (by omega : 1 ≤ f^[4] 10000)
      (Nat.lt_two_pow_self.trans_le hp))
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hn',hl,?_,?_,min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  · apply (le_div_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_lt_d9]
  · apply (div_le_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_gt_d9]
theorem L65_aux6 (hn : cutoff ≤ n) :
    2000 ≤ powN n (1/100) ∧ 8 * Real.log n ≤ powN n (1/200) ∧
    L n ≤ powN n (1/100) := by
  obtain ⟨hn',hl,_,hu,_⟩ := L65_aux5 hn
  have hp : 0 < (n : ℝ) := by linarith
  have ha : 8 * Real.log n ≤ powN n (1/200) := by
    unfold powN
    rw [Real.rpow_def_of_pos hp]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity))
    nlinarith only [hl]
  have hb : powN n (1/200) ≤ powN n (1/100) :=
    Real.rpow_le_rpow_of_exponent_le hn'.le (by norm_num)
  exact ⟨by linarith, ha, by linarith⟩
theorem L65_aux7 (hn : cutoff ≤ n) (h : Dense n b y) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (steps n y : ℝ) * δ ≤ err n/8 ∧
      1000 * ((L n)^4 / (n : ℝ)^2 * (nu n b)^2 + nu n b) ≤ (nu n b * δ)^2 := by
  obtain ⟨hn',hl,hl',_,he⟩ := L65_aux5 hn
  have hp : 0 < (n : ℝ) := by linarith
  obtain ⟨ht,hu,hL⟩ := L65_aux6 hn
  let t := (1+y)/2-1/100
  let δ := powN n (-(1+y)/2+1/200)
  have hd : 0 < δ := Real.rpow_pos_of_pos hp _
  have hnub : 0 < nu n b := by rw [h.2.1]; exact Real.rpow_pos_of_pos hp _
  refine ⟨δ, hd.le, ?_, ?_⟩
  · have hs : (steps n y : ℝ) ≤ powN n t := Nat.floor_le (Real.rpow_nonneg hp.le _)
    refine le_trans (mul_le_mul_of_nonneg_right hs hd.le) ?_
    unfold δ t powN
    rw [← Real.rpow_add hp, show (1+y)/2-1/100 + (-(1+y)/2+1/200) = -(1/200) by ring,
      Real.rpow_neg hp.le, he, div_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm]
    exact hu
  · have hh : (L n)^4 * nu n b ≤ (n : ℝ)^2 := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith : 0 ≤ L n) hL 4) hnub.le) ?_
      rw [h.2.1]
      unfold powN
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
        ← Real.rpow_natCast (n : ℝ) 2]
      apply Real.rpow_le_rpow_of_exponent_le hn'.le
      push_cast
      linarith only [h.2.2.2]
    have hj : (L n)^4 / (n : ℝ)^2 * (nu n b)^2 ≤ nu n b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hh hnub.le]
    have hid : nu n b * δ^2 = powN n (1/100) := by
      rw [h.2.1]
      unfold δ powN
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      congr 1
      push_cast
      ring
    rw [← hid] at ht
    linarith only [hj, mul_le_mul_of_nonneg_left ht hnub.le]
theorem L65_aux8 {α : Type} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    (d : ℝ) (h : ∀ x ∈ s, |f x - g x| ≤ d) : |av s f - av s g| ≤ d := by
  have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  unfold av
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
theorem L65_aux9 (B : Fam n) (hb : B = Finset.univ.filter fun U : Block n => U.card = b)
    (hne : B.Nonempty) (F : Block n → Graph n → Graph n)
    (hf : ∀ U (G : Graph n) (u v : Fin n), (F U G).Adj u v ↔
      G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U))
    (i : ℕ) (hi : i < steps n y) (f : Graph n → ℝ) :
    av B (fun U => av (paths n b y) (fun w => f (F U (planted w i)))) =
      av (paths n b y) (fun w => f (planted w (i+1))) := by
  let W := Graph n × (Fin (steps n y) → Block n)
  let j : Fin (steps n y) := ⟨i,hi⟩
  let T : Block n × W → Block n × W :=
    fun z => (z.2.2 j,z.2.1,Function.update z.2.2 j z.1)
  have inv : Function.Involutive T := by
    rintro ⟨U,G,a⟩
    simp [T,Function.update_idem]
  have hm : ∀ z ∈ B ×ˢ paths n b y, T z ∈ B ×ˢ paths n b y := by
    rintro ⟨U,G,a⟩ hz
    simp only [hb, T, paths, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
      true_and] at hz ⊢
    refine ⟨hz.2 j, fun l => ?_⟩
    by_cases hj : l = j
    · subst l
      rw [Function.update_self]
      exact hz.1
    rw [Function.update_of_ne hj]
    exact hz.2 l
  have key : (∑ z ∈ B ×ˢ paths n b y, f (F z.1 (planted z.2 i))) =
      ∑ z ∈ B ×ˢ paths n b y, f (planted z.2 (i+1)) := by
    refine Finset.sum_nbij' T T hm hm (fun z _ => inv z) (fun z _ => inv z) ?_
    rintro ⟨U,G,a⟩ _
    apply congrArg f
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [hf]
    change (G.Adj u v ∧ ∀ l : Fin (steps n y), l.val < i →
        ¬ (u ∈ a l ∧ v ∈ a l)) ∧ ¬ (u ∈ U ∧ v ∈ U) ↔
      G.Adj u v ∧ ∀ l : Fin (steps n y), l.val < i+1 →
        ¬ (u ∈ Function.update a j U l ∧ v ∈ Function.update a j U l)
    constructor
    · rintro ⟨⟨hg,ha⟩,hu⟩
      refine ⟨hg, fun l hl => ?_⟩
      by_cases hj : l = j
      · subst l
        rw [Function.update_self]
        exact hu
      rw [Function.update_of_ne hj]
      exact ha l (lt_of_le_of_ne (Nat.le_of_lt_succ hl) (fun e => hj (Fin.ext e)))
    · rintro ⟨hg,ha⟩
      refine ⟨⟨hg, fun l hl => ?_⟩, ?_⟩
      · have hh := ha l (by omega)
        rw [Function.update_of_ne (show l ≠ j from fun e => (ne_of_lt hl) (congrArg Fin.val e))] at hh
        exact hh
      have hh := ha j (Nat.lt_succ_self i)
      rwa [Function.update_self] at hh
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at key
  have hbp := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr hne)
  unfold av
  rw [← Finset.sum_div, key, mul_div_assoc, mul_div_cancel_left₀ _ hbp.ne']
theorem L65_aux10 (B : Fam n) (hb : B = Finset.univ.filter fun U : Block n => U.card = b)
    (hne : B.Nonempty) (y : ℝ) (f : Graph n → ℝ) :
    av (allG n) f = av (paths n b y) (fun w => f (planted w 0)) := by
  obtain ⟨U,hU⟩ := hne
  rw [hb] at hU
  let D := (Finset.univ : Finset (Fin (steps n y) → Block n)).filter fun s =>
    ∀ i, (s i).card = b
  have hd : D.Nonempty := ⟨fun _ => U,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun _ => (Finset.mem_filter.mp hU).2⟩⟩
  have hd' : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hd)
  have eq (w : Graph n × (Fin (steps n y) → Block n)) : planted w 0 = w.1 := by
    apply SimpleGraph.ext
    funext u v
    simp [planted]
  change av (allG n) f = av (allG n ×ˢ D) _
  unfold av
  rw [Finset.sum_product, Finset.card_product, Nat.cast_mul]
  simp only [eq, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
theorem L65 (hn : cutoff ≤ n) (h : Dense n b y) (hv : VarianceBound n b) :
    Marginals n b y := by
  have hn' := (L65_aux5 hn).1
  have hm : 0 < nu n b := by
    rw [h.2.1]
    exact Real.rpow_pos_of_pos (by linarith) _
  let B := (Finset.univ : Finset (Block n)).filter fun U => U.card = b
  have hne : B.Nonempty := by
    by_contra he
    have hz : av (allG n) (Y b) = 0 := by
      have hG (G : Graph n) : family b G = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨U,hU⟩
        exact he ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hU).2.1⟩⟩
      simp [av,Y,hG]
    exact hm.ne (hz.symm.trans hv.1)
  obtain ⟨δ,hd,hδ,hv'⟩ := L65_aux7 hn h
  let F (U : Block n) (G : Graph n) : Graph n :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U)
      symm := by
        constructor
        exact fun _ _ h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩
      loopless := by
        constructor
        exact fun _ h => h.1.ne rfl }
  have hf : ∀ U (G : Graph n) (u v : Fin n), (F U G).Adj u v ↔
      G.Adj u v ∧ ¬ (u ∈ U ∧ v ∈ U) := fun _ _ _ _ => Iff.rfl
  have hstep (i : ℕ) (hi : i ≤ steps n y) (f : Graph n → ℝ) (hb : ∀ G, (f G)^2 ≤ 1) :
      |av (allG n) f - av (paths n b y) (fun w => f (planted w i))| ≤ (i : ℝ)*δ := by
    induction i generalizing f with
    | zero =>
      rw [L65_aux10 B rfl hne y f]
      simp
    | succ i ih =>
      have h1 := L65_aux4 (allG n) Finset.univ_nonempty (Y b) f hm hd hb
        (hv.2.trans hv') (L65_aux3 B rfl hne hv.1 F hf f)
      have h2 := L65_aux8 B hne (fun U => av (allG n) (fun G => f (F U G)))
        (fun U => av (paths n b y) (fun w => f (F U (planted w i)))) (i*δ)
        (fun U _ => ih (by omega) (fun G => f (F U G)) (fun G => hb _))
      rw [L65_aux9 B rfl hne F hf i hi f] at h2
      refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)
  intro i hi P
  have hx := (hstep i hi (fun G => if P G then 1 else 0)
    (fun G => by split <;> norm_num)).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd).trans hδ)
  change |mass (allG n) P - mass (paths n b y) _| ≤ _
  unfold mass
  rw [L7,L7]
  exact hx
theorem L66_aux1 (hn : cutoff ≤ n) :
    1000000000000 ≤ L n ∧ 3 ≤ Real.log (L n) ∧ Real.log (L n) ≤ L n / 100000 ∧
      100000000 * (L n)^2 ≤ (n : ℝ) ∧ L n * Real.log 2 = Real.log n := by
  obtain ⟨hn',hl,hL,hu,_⟩ := L65_aux5 hn
  have hh := hl.trans hL
  have hp : 0 < L n := by linarith
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hh,?_,?_,?_,div_mul_cancel₀ _ h2.ne'⟩
  · refine le_trans ?_ (Real.log_le_log (by positivity : (0 : ℝ) < 2^5)
      (by linarith only [hh] : (2 : ℝ)^5 ≤ L n))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · have ha := Real.log_le_sub_one_of_pos (show 0 < L n / 1000000 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at ha
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000)
    linarith only [ha,hb,hh]
  · have ha : 10000 * L n ≤ Real.exp (Real.log n / 2) := by
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity))
      nlinarith only [hu,hl]
    have hb := pow_le_pow_left₀ (by positivity) ha 2
    rw [pow_two (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by linarith)] at hb
    linarith only [hb]
theorem L66_aux2 (hn : cutoff ≤ n) (h : Dense n b y) :
    1999/1000 * L n ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * L n ∧ 0 < b ∧ b ≤ n ∧
    346/1000 * b ≤ Real.log n ∧ Real.log n ≤ 347/1000 * b := by
  obtain ⟨hl,hlo,hhi,hs,he⟩ := L66_aux1 hn
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h1 : 6 ≤ 2 * Real.log (L n) / Real.log 2 := by
    rw [le_div_iff₀ h2]
    linarith only [hlo,Real.log_two_lt_d9]
  have ht : 2 * Real.log (L n) / Real.log 2 ≤ L n / 10000 := by
    rw [div_le_iff₀ h2]
    nlinarith only [hl,hhi,Real.log_two_gt_d9]
  have hg := abs_le.mp h.1
  unfold g at hg
  have ha : 1999/1000 * L n ≤ (b : ℝ) := by linarith only [hg,ht,hl]
  have hb : (b : ℝ) ≤ 2 * L n := by linarith only [hg,h1]
  refine ⟨ha,hb,Nat.cast_pos (α := ℝ) |>.mp (by linarith only [ha,hl]),?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith only [hl,hb,hs]
  · nlinarith only [hb,hl,he,Real.log_two_gt_d9]
  · nlinarith only [ha,hl,he,Real.log_two_lt_d9]
section
open Real Finset
open Nat (cast_sub cast_pos cast_one cast_succ cast_le)
lemma L66_s1 {x y:ℝ} (h:0<x) (k:0<y):(log x-log y)*y≤x-y:=by
 rw [←log_div h.ne' k.ne',←le_div_iff₀ k,sub_div,div_self k.ne']
 exact log_le_sub_one_of_pos (div_pos h k)
lemma L66_s2 {x a:ℝ} (h:0<a) (k:a^2+a≤x):
  let t:=log x-log (x-a)
  t*(x-a)≤a∧a≤t*(x-a)+1∧t*a≤1:=by
 have p:0<x-a:=by nlinarith
 have r:0<x:=by linarith
 have u:=L66_s1 r p
 have v:(log x-log (x-a))*a≤1:=by
  apply le_of_mul_le_mul_right _ p
  nlinarith
 exact ⟨by linarith,by linarith [L66_s1 p r],v⟩
lemma L66_s3 (a:cutoff≤n):
  0<(n:ℝ)∧10^12≤L n∧100≤log (L n):=by
 let f:ℕ→ℕ:=fun i=>2^i
 have t:id≤f:=fun _=>Nat.lt_two_pow_self.le
 have e:(2:ℕ)^10000≤f^[4] 10000:=(Function.monotone_iterate_of_id_le t (by decide:1≤4)) 10000
 change f^[5] 10000≤n at a
 rw [Function.iterate_succ_apply'] at a
 change 2^(f^[4] 10000)≤n at a
 have h:(2:ℝ)^(f^[4] 10000)≤n:=by exact_mod_cast a
 have r:=log_le_log (by positivity) h
 rw [log_pow] at r
 have u:(2:ℝ)^10000≤L n:=le_trans (by exact_mod_cast e) ((le_div_iff₀ (log_pos one_lt_two)).mpr r)
 have i:=log_le_log (by positivity) u
 rw [log_pow] at i
 push_cast at i
 exact ⟨lt_of_lt_of_le (by positivity) h,le_trans (by norm_num) ((pow_le_pow_right₀ (by norm_num) (by decide:40≤10000)).trans u),by linarith only [i,log_two_gt_d9]⟩
lemma L66_s4 (m:ℕ) (e:0< m):
  (m:ℝ)*log m-m≤log m.factorial∧
  log m.factorial≤ m*log m-m+log m+1:=by
 change 1≤ m at e
 induction m,e using Nat.le_induction with
 | base=>norm_num
 | succ m e ih=>
  have c:(0:ℝ)< m:=by positivity
  have a:0<(m:ℝ)+1:=by positivity
  rw [Nat.factorial_succ,Nat.cast_mul,cast_succ,log_mul a.ne'
   (by exact_mod_cast Nat.factorial_ne_zero m)]
  constructor<;>linarith [L66_s1 c a,L66_s1 a c]
lemma L66_s5 {m:ℕ} (h:(b:ℝ)< m):
  let x:=log (nu m b)+d b*log 2+log b.factorial
  0<nu m b∧b*log ((m:ℝ)-b)≤x∧x≤b*log m:=by
 dsimp only
 have e:b< m:=Nat.cast_lt.mp h
 have p:=cast_pos (α:=ℝ)|>.mpr (Nat.choose_pos e.le)
 have f:=cast_pos (α:=ℝ)|>.mpr b.factorial_pos
 have r:=sub_pos.mpr h
 have a:=Nat.pow_sub_le_descFactorial m b
 have c:=Nat.descFactorial_le_pow m b
 rw [Nat.descFactorial_eq_factorial_mul_choose] at a c
 have u:((m:ℝ)-b)^b≤b.factorial*(m.choose b:ℝ):=by
  rw [←cast_sub e.le]
  exact_mod_cast (Nat.pow_le_pow_left (by omega:m-b≤ m+1-b) b).trans a
 have v:(b.factorial:ℝ)*(m.choose b:ℝ)≤(m:ℝ)^b:=by exact_mod_cast c
 have i:=log_le_log (by positivity) u
 have j:=log_le_log (by positivity) v
 rw [log_pow,log_mul f.ne' p.ne'] at i j
 unfold nu
 refine ⟨by positivity,?_⟩
 rw [log_mul p.ne' (by positivity),log_rpow (by norm_num)]
 constructor<;>linarith
lemma L66_s6 (m:ℕ) (c:0< m):
  d m*2=(m:ℝ)*(m-1:ℝ):=by
 have a:=Nat.choose_succ_right_eq m 1
 rw [Nat.choose_one_right] at a
 unfold d
 rw [←cast_one (R:=ℝ),←cast_sub c]
 exact_mod_cast a
set_option maxHeartbeats 2000000 in
lemma L66_s7 (O:cutoff≤n) (h:Dense n b y):
  0<(n:ℝ)∧10^12≤L n∧100≤log (L n)∧10^8*(L n)^2≤n∧
  1999/1000*L n≤(b:ℝ)∧(b:ℝ)≤2*L n∧12≤b∧(b:ℝ)≤(n:ℝ)/1000∧
  234/100≤(b:ℝ)-g n∧(b:ℝ)-g n≤292/100:=by
 obtain ⟨B,c,F⟩:=L66_s3 O
 clear O
 have o:0<L n:=by linarith
 have p:=log_pos one_lt_two
 have d:L n*log 2=log n:=div_mul_cancel₀ _ p.ne'
 have l:=log_two_gt_d9
 have u:=log_two_lt_d9
 have A:log (L n)≤L n/10^5:=by
  have r:(0:ℝ)<10^6:=by norm_num
  linarith [L66_s1 o r,log_le_sub_one_of_pos r]
 have C:10^8*(L n)^2≤(n:ℝ):=by
  apply (log_le_log_iff (by positivity) B).mp
  rw [log_mul (by norm_num) (by positivity),log_pow (L n)]
  push_cast
  nlinarith only [d,c,A,l,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10^8)]
 have z:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne',mul_assoc,d]
 obtain ⟨s,t⟩:=abs_le.mp h.1
 have W:1999/1000*L n≤(b:ℝ)∧(b:ℝ)≤2*L n:=by
  constructor<;>apply le_of_mul_le_mul_right _ p<;>nlinarith
 obtain ⟨f,e⟩:=W
 have a:(0:ℝ)<b:=by linarith
 have E:0<b:=cast_pos.mp a
 refine ⟨B,c,F,C,f,e,?_,?_,?_⟩
 ·exact_mod_cast (show (12:ℝ)≤b by linarith)
 ·nlinarith only [c,C,e]
 have q:0<log n:=by rw [←d];positivity
 have N:342/1000*b≤(1+y)*log n:=by nlinarith only [d,c,e,l,q,h.2.2.1]
 have M:(1+y)*log n≤524/1000*b:=by nlinarith only [d,c,f,u,q,h.2.2.2]
 have v:(b:ℝ)^2+b≤n:=by nlinarith only [C,e,a,o,c]
 obtain ⟨_,G,H⟩:=L66_s5 (show (b:ℝ)<n by nlinarith only [v,a])
 obtain ⟨I,K⟩:=L66_s4 b E
 have T:=(L66_s2 a v).2.2
 have D:=L66_s1 (show 0<2*L n by positivity) a
 have w:=log_le_log a e
 rw [log_mul (by norm_num) o.ne'] at D w
 have m:log (nu n b)=(1+y)*log n:=by rw [h.2.1];exact log_rpow B _
 have i:=congrArg (fun x:ℝ=>x*log 2) (L66_s6 b E)
 have j:=congrArg (fun x:ℝ=>x*b) z
 constructor<;>apply le_of_mul_le_mul_right _ (mul_pos p a)
 ·nlinarith only [i,j,m,G,K,T,M,w,c,f,A,u,a]
 ·nlinarith only [i,j,m,H,I,N,D,f,c,l,a]
set_option maxHeartbeats 2000000 in
lemma L66_s8 (K:cutoff≤n) (h:Dense n b y) (I:Base n k)
  {m t:ℕ} (C:m≤n) (s:(n:ℝ)-m≤143/1000*n)
  (B:(t:ℝ)*b≤(n:ℝ)-m) (N:(n:ℝ)-m≤(t:ℝ)*(b+1)):
  Params n m (k-t) (b-1)∧100*(b:ℝ)^2≤ m∧
  (n:ℝ)≤4*L n*(k-t:ℕ)∧L n*(k-t:ℕ)≤(n:ℝ):=by
 obtain ⟨Y,c,_,F,x,o,P,_,p,q⟩:=L66_s7 K h
 have i:0<L n:=by linarith
 have z:(0:ℝ)<b:=by linarith
 have a:(0:ℝ)<(k:ℝ)+1:=by positivity
 have H:1/sqrt (L n)≤1/1000:=by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_sqrt (by norm_num) i.le).mpr (by linarith)
 have v:=abs_le.mp (I.2.2.trans H)
 rw [cast_succ] at v
 have O:=(le_div_iff₀ a).mp (le_sub_iff_add_le.mp v.1)
 have G:=(div_le_iff₀ a).mp (sub_le_iff_le_add.mp v.2)
 have D:(n:ℝ)≤b*((k:ℝ)+1):=by nlinarith only [G,p,a]
 have E:(n:ℝ)≤2*L n*(k+1):=by nlinarith only [D,o,a]
 have l:10^6*L n≤(k:ℝ)+1:=by
  apply le_of_mul_le_mul_left _ i
  linarith
 have u:(t:ℝ)≤143/1000*(k+1):=by
  apply le_of_mul_le_mul_right _ z
  linarith
 have r:t<k:=Nat.cast_lt.mp (show (t:ℝ)<k by linarith)
 have A:85/100*((k:ℝ)+1)≤((k-t:ℕ):ℝ):=by
  rw [cast_sub r.le]
  linarith
 have d:(0:ℝ)<((k-t:ℕ):ℝ):=by linarith
 have e:(0:ℝ)≤t:=by positivity
 have j:g n-8/10≤(m:ℝ)/(k-t:ℕ):=by
  rw [le_div_iff₀ d,cast_sub r.le]
  nlinarith only [O,N,u,q,x,c,l,e]
 have w:(m:ℝ)/(k-t:ℕ)≤g n+1/100:=by
  rw [div_le_iff₀ d,cast_sub r.le]
  nlinarith only [G,B,p,o,l,c,e]
 refine ⟨⟨?_,C,cast_pos.mp d,?_⟩,?_,?_⟩
 ·apply cast_le (α:=ℝ)|>.mp
  push_cast
  linarith
 ·rw [abs_le,cast_sub (by omega:1≤b),cast_one]
  refine ⟨⟨?_,?_⟩,?_,?_⟩<;>linarith only [j,w,p,q]
 ·nlinarith only [o,z,i,s,F]
 ·constructor
  ·nlinarith only [E,A,i,a]
  ·exact le_trans ((le_div_iff₀ d).mp (by linarith)) (cast_le.mpr C)
lemma L66_s9 {z:ℝ} (c:0<z) (i:ℕ):
  0<wt z i∧log (wt z i)=
   i*log z-d i*log 2-log i.factorial:=by
 have a:=cast_pos (α:=ℝ)|>.mpr i.factorial_pos
 unfold wt
 refine ⟨by positivity,?_⟩
 simp (disch:=positivity) only [log_div,log_mul,log_pow,log_rpow]
 ring
lemma L66_s10 {z:ℝ} (e:0<z) {c:ℕ} (d:0<c):
  0<Hpoly c z∧(∑i∈Icc 1 c,distSize c z i)=1:=by
 have a:0<Hpoly c z:=sum_pos (fun i _=>(L66_s9 e i).1)
  ⟨1,mem_Icc.mpr ⟨le_rfl,d⟩⟩
 refine ⟨a,?_⟩
 unfold distSize
 rw [←sum_div]
 exact div_self a.ne'
lemma L66_s11 {z w:ℝ} {c m k:ℕ} (j:0<c)
  (a:Saddle m k c z) (p:0<w):
  ((m:ℝ)/k)*(log w-log z)≤log (Hpoly c w)-log (Hpoly c z):=by
 obtain ⟨a,v⟩:=a
 obtain ⟨f,t⟩:=L66_s10 a j
 obtain ⟨g,u⟩:=L66_s10 p j
 have h (i:ℕ):(i*distSize c z i)*(log w-log z) -
   distSize c z i*(log (Hpoly c w)-log (Hpoly c z))≤
   distSize c w i-distSize c z i:=by
  obtain ⟨d,q⟩:=L66_s9 a i
  obtain ⟨e,r⟩:=L66_s9 p i
  have l:=L66_s1 (div_pos e g) (div_pos d f)
  unfold distSize
  rw [log_div e.ne' g.ne',log_div d.ne' f.ne',q,r] at l
  linarith
 have o:=sum_le_sum (s:=Icc 1 c) (fun i _=>h i)
 rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,
  v,t,u] at o
 linarith
lemma L66_s12 {z:ℝ} (a:0<z) (i:ℕ):
  log (wt z (i+1))-log (wt z i)=
   log z-i*log 2-log (i+1:ℝ):=by
 have c:d (i+1)=d i+i:=by simp [d,Nat.choose_succ_succ,add_comm]
 rw [(L66_s9 a (i+1)).2,(L66_s9 a i).2,c,
  Nat.factorial_succ,Nat.cast_mul,cast_succ,log_mul (by positivity)
   (by exact_mod_cast Nat.factorial_ne_zero i)]
 ring
lemma L66_s13 {w:ℝ} (a:0<w) (e:2≤b)
  (c:log w=log b+b*log 2):log (Hpoly (b-1) w)≤log (wt w b):=by
 apply log_le_log (L66_s10 a (show 0<b-1 by omega)).1
 unfold Hpoly
 calc
  _≤∑i∈range b,wt w i:=sum_le_sum_of_subset_of_nonneg
   (by intro i; simp;omega) (fun i _ _=>(L66_s9 a i).1.le)
  _≤∑i∈range b,(wt w (i+1)-wt w i):=by
   apply sum_le_sum
   intro i d
   have l:(i:ℝ)+1≤b:=by exact_mod_cast mem_range.mp d
   rw [le_sub_iff_add_le,←two_mul,←log_le_log_iff
    (mul_pos (by norm_num) (L66_s9 a i).1) (L66_s9 a (i+1)).1,
    log_mul (by norm_num) (L66_s9 a i).1.ne']
   nlinarith [L66_s12 a i,log_le_log (by positivity) l,log_pos one_lt_two]
  _≤_:=by rw [sum_range_sub]; exact sub_le_self _ (L66_s9 a 0).1.le
set_option maxHeartbeats 2000000 in
lemma L66_s14 {m k:ℕ} (E:12≤b) (cat:Catalog n) (h:Params n m k (b-1)):
  let z:=zeta m k (b-1)
  let A:=log (wt z b)-log (Hpoly (b-1) z)
  Saddle m k (b-1) z∧-65≤A∧A≤11:=by
 intro z A
 have a:Saddle m k (b-1) z:=epsilon_spec (cat m k _ h).1.exists
 refine ⟨a,?_⟩
 have e:=h.2.2.2.2
 rw [cast_sub (by omega:1≤b),cast_one] at e
 let w:=exp (log b+b*log 2)
 have c:0<w:=exp_pos _
 have d:log w=log b+b*log 2:=log_exp _
 have v:0<b-1:=by omega
 let x:=log z-log w
 have u:((b:ℝ)-m/(k:ℝ))*x≤A:=by
  unfold A x
  linarith only [L66_s11 v a c,L66_s13 c (by omega:2≤b) d,(L66_s9 a.1 b).2,(L66_s9 c b).2]
 have g (p:ℕ) (F:p≤6):log (wt z b)≤log (wt z (b-p))+5*p+p*x:=by
  induction p with
  | zero=>simp
  | succ p ih=>
   have h:=ih (by omega)
   have t:=L66_s12 a.1 (b-(p+1))
   rw [show b-(p+1)+1=b-p by omega] at t
   have i:(b:ℝ)≤((b-(p+1):ℕ):ℝ)+6:=by norm_cast;omega
   have j:(b:ℝ)≤2*((b-(p+1):ℕ)+1:ℝ):=by norm_cast;omega
   have r:=log_le_log (cast_pos.mpr (by omega:0<b)) j
   rw [log_mul (by norm_num) (by positivity)] at r
   rw [cast_succ]
   unfold x at h ⊢
   nlinarith only [t,h,d,r,i,log_pos one_lt_two,log_two_lt_d9]
 have l (p:ℕ) (D:1≤p) (s:p≤6):A≤5*p+p*x:=by
  have C:wt z (b-p)≤Hpoly (b-1) z:=
   single_le_sum (f:=wt z) (fun i _=>(L66_s9 a.1 i).1.le)
    (mem_Icc.mpr ⟨by omega,by omega⟩)
  have B:=log_le_log (L66_s9 a.1 _).1 C
  unfold A
  linarith [g p s]
 have o:=l 1 le_rfl (by decide)
 have q:=l 6 (by decide) le_rfl
 norm_num at o q
 rcases le_total 0 x with r|r<;>constructor<;>nlinarith only [e,u,o,q,r]
lemma L66_s15 {m k c:ℕ} (e:0<c) (f:0<k)
  (h:Saddle m k c (zeta m k c)) {w:ℝ} (g:0<w):
  S m k c≤(m:ℝ)*log m-m-k*log k+k+
   k*log (Hpoly c w)-m*log w:=by
 have d:=cast_pos (α:=ℝ)|>.mpr f
 have a:=mul_le_mul_of_nonneg_right (L66_s11 e h g) d.le
 rw [mul_right_comm,div_mul_cancel₀ _ d.ne'] at a
 unfold S
 linarith
set_option maxHeartbeats 2000000 in
lemma L66_s16 {m k:ℕ} (a:12≤b) (r:100*(b:ℝ)^2≤ m)
  (cat:Catalog n) (h:Params n m k (b-1)) (f:Params n (m-b) (k-1) (b-1)):
  let A:=S (m-b) (k-1) (b-1)-S m k (b-1)+log (nu m b)
  0<nu m b∧log k-67≤A∧A≤log k+13:=by
 dsimp only
 have g:(12:ℝ)≤b:=by exact_mod_cast a
 have z:0<k-1:=f.2.2.1
 have x:(2:ℝ)≤k:=by norm_cast;omega
 have q:(b:ℝ)< m:=by nlinarith
 obtain ⟨u,v,w⟩:=L66_s5 q
 refine ⟨u,?_⟩
 have p:=L66_s2 (show (0:ℝ)<b by linarith)
  (by nlinarith:(b:ℝ)^2+b≤ m)
 have o:=L66_s2 (by norm_num:(0:ℝ)<1)
  (by linarith:(1:ℝ)^2+1≤k)
 dsimp only at p o
 have l:0<b-1:=by omega
 obtain ⟨e,_,s⟩:=L66_s14 a cat h
 obtain ⟨d,c,_⟩:=L66_s14 a cat f
 rw [(L66_s9 d.1 b).2] at c
 rw [(L66_s9 e.1 b).2] at s
 have i:=L66_s15 l h.2.2.1 e d.1
 have j:=L66_s15 l z d e.1
 unfold S at i j ⊢
 simp only [cast_sub (Nat.cast_lt.mp q).le,cast_sub (by omega:1≤k),cast_one] at i j c ⊢
 constructor<;>linarith
set_option maxHeartbeats 2000000 in
theorem L66 (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n)
    (hm : margin y) (hk : Base n k) : GrowthRates n b y k := by
 intro G R l
 dsimp only [plantRatio,logWt]
 obtain ⟨g,Q,G',_,_,z,x,B,_⟩:=L66_s7 hn h
 obtain ⟨r,e,J⟩:=mem_filter.mp l
 have d:∀U∈R,b≤U.card∧U.card≤b+1:=by
  intro U a
  rcases mem_union.mp (mem_powerset.mp r a) with c|c<;>have :=(mem_filter.mp c).2.1<;>omega
 have X:(n:ℝ)-(leftV R).card=((unionV R).card:ℝ):=by
  unfold leftV
  rw [card_sdiff_of_subset (subset_univ _),cast_sub (card_le_card (subset_univ _)),card_univ,Fintype.card_fin]
  ring
 have Y:(leftV R).card≤n:=by simpa using card_le_univ (leftV R)
 generalize (leftV R).card=m at *
 rw [←X] at J
 have U:(R.card:ℝ)*b≤(n:ℝ)-m∧(n:ℝ)-m≤(R.card:ℝ)*(b+1):=by
  rw [X,show (unionV R).card=∑u∈R,u.card from card_biUnion (t:=id) e]
  clear hn
  norm_cast
  exact ⟨by simpa using sum_le_sum (s:=R) (fun u a=>(d u a).1),
   by simpa using sum_le_sum (s:=R) (fun u a=>(d u a).2)⟩
 have i:=hm.2.1
 unfold pad at i
 have T:(n:ℝ)-m≤141/1000*n:=by nlinarith only [J,i,g]
 obtain ⟨t,sm,s⟩:=L66_s8 hn h hk Y (by linarith) U.1 U.2
 have V:b≤ m:=by apply cast_le (α:=ℝ)|>.mp;linarith
 have E:Params n (m-b) (k-R.card-1) (b-1):=by
  rw [Nat.sub_sub]
  refine (L66_s8 hn h hk (t:=R.card+1) ((Nat.sub_le _ _).trans Y) ?_ ?_ ?_).1
  all_goals rw [cast_sub V];push_cast;linarith only [T,B,U,g]
 generalize k-R.card=K' at *
 obtain ⟨p,O,P⟩:=L66_s16 x sm cat t E
 have H:0<L n:=by linarith
 have K:(0:ℝ)<K':=cast_pos.mpr t.2.2.1
 have v:=log_le_log g s.1
 have w:=log_le_log (mul_pos H K) s.2
 simp (disch:=positivity) only [log_mul] at v w
 have M:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)
 obtain ⟨q,_,c⟩:=L66_s5 (show (b:ℝ)<n by linarith)
 have D:-lam y*log n≤log (nu m b)-log (nu n b):=by
  have e:=log_pos one_lt_two
  have A:L n*log 2=log n:=div_mul_cancel₀ _ e.ne'
  have l:0<1-pad y:=by linarith [hm.2.1]
  have I:1-pad y≤1:=by unfold pad;linarith only [hm.1]
  have f:(1-pad y)*n≤(m:ℝ)-b:=by unfold pad;linarith only [J,B]
  have u:=mul_pos l g
  have a:=(L66_s5 (sub_pos.mp (u.trans_le f))).2.1
  have i:=log_le_log u f
  rw [log_mul l.ne' g.ne'] at i
  rw [←A] at c i ⊢
  have j:=(div_lt_iff₀ e).mp hm.2.2.1
  nlinarith only [a,c,i,Nat.cast_nonneg (α:=ℝ) b,j,H,z,log_nonpos l.le I]
 have N:log (nu n b)=(1+y)*log n:=by rw [h.2.1];exact log_rpow g _
 unfold powN
 refine ⟨?_,?_,?_⟩<;>apply (log_le_log_iff (by positivity) (by positivity)).mp <;>
  simp (disch:=positivity) only [log_mul,log_div,log_rpow,log_pow,log_exp,Nat.cast_ofNat] <;>
  linarith only [D,N,O,P,v,w,M,G']
end
theorem L67_aux13 (hn : cutoff ≤ n) :
    10000 * (L n)^6 ≤ powN n (1/100) := by
  obtain ⟨hn',hl,_,hu,_⟩ := L65_aux5 hn
  obtain ⟨hL,_,hlog,_,_⟩ := L66_aux1 hn
  have hp : 0 < (n : ℝ) := by linarith
  have hh : 0 < L n := by linarith
  unfold powN
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_rpow hp]
  push_cast
  linarith only [hl,hu,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000)]
theorem L67_aux14 (hn : cutoff ≤ n) (h : Dense n b y) :
    4 * L n ≤ (steps n y : ℝ) ∧ (steps n y : ℝ) ≤ (n : ℝ) ∧
    (steps n y : ℝ)*b ≤ (n : ℝ)/1000 ∧
    powN n ((1+y)/2-1/100) ≤ 2 * (steps n y : ℝ) := by
  obtain ⟨hn',hl,hL,_,_⟩ := L65_aux5 hn
  have ha : 1 ≤ L n := by linarith
  have hp : 0 < (n : ℝ) := by linarith
  have hs := L67_aux13 hn
  have hh := pow_le_pow_right₀ ha (by decide : 1 ≤ 6)
  rw [pow_one] at hh
  have ht : powN n (1/100) ≤ powN n ((1+y)/2-1/100) :=
    Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [h.2.2.1])
  have he : powN n ((1+y)/2-1/100) < (steps n y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf : (steps n y : ℝ) ≤ powN n ((1+y)/2-1/100) :=
    Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hb : 1000 * (b : ℝ) ≤ powN n (1/100) := by
    linarith only [hs,hh,ha,(L66_aux2 hn h).2.1]
  have h4 : 4 * L n ≤ (steps n y : ℝ) := by linarith only [ha,hs,hh,ht,he]
  refine ⟨h4, hf.trans ?_, ?_, by linarith only [h4,he,ha]⟩
  · unfold powN
    exact (Real.rpow_le_rpow_of_exponent_le hn'.le
      (by linarith only [h.2.2.2] : (1+y)/2-1/100 ≤ 1)).trans (Real.rpow_one _).le
  · have hv := mul_le_mul hf hb (by positivity) (by unfold powN;positivity)
    unfold powN at hv
    rw [← Real.rpow_add hp] at hv
    have hw := Real.rpow_le_rpow_of_exponent_le hn'.le
      (by linarith only [h.2.2.2] : (1+y)/2-1/100+1/100 ≤ 1)
    rw [Real.rpow_one] at hw
    linarith only [hw,hv]
section
open Real Finset Function
set_option maxHeartbeats 3000000 in
theorem L67_s1(hn:cutoff≤n)(h:Dense n b y)(hm:margin y):
  1<(n:ℝ)∧0<L n∧0<b∧0<n.choose b∧2*(n:ℝ)≤n.choose b*(powN n (-y)/(L n)^2)∧
  (steps n y:ℝ)*b≤(n:ℝ)/1000∧
  2*powN n (22/100)≤(lag n y:ℝ)*(1/(4*powN n (max y (lam y))*(L n)^2))∧
  ((steps n y:ℝ)+1)*exp (-powN n (22/100))≤err n/8:=by
 unfold cutoff at hn;have hi:2≤5:=by decide
 generalize 5=i at hn hi;rcases i with _|(_|i)
 ·omega
 ·omega
 rw[iterate_succ_apply']at hn
 have a:10^8≤(fun m:ℕ=>2^m)^[i.succ] 10000:=by
  clear hn hi;induction i with
  | zero=>refine le_trans (by decide:10^8≤2^30) ?_;change 2^30≤2^10000;gcongr<;>decide
  | succ i ih=>rw[iterate_succ_apply'];exact ih.trans Nat.lt_two_pow_self.le
 generalize (fun m:ℕ=>2^m)^[i.succ] 10000=m at a hn;have z:=log_le_log (by positivity) (show(2:ℝ)^m≤n by exact_mod_cast hn)
 rw[log_pow]at z;have x:=log_two_lt_d9;have y':=log_two_gt_d9;have c:0<log 2:=by linarith
 have u:10^8≤L n:=(le_div_iff₀ c).mpr ((mul_le_mul_of_nonneg_right (by exact_mod_cast a) c.le).trans z)
 have v:log n=L n*log 2:=(div_mul_cancel₀ _ c.ne').symm;have w:log n≤L n∧L n≤2*log n:=by constructor<;>nlinarith only[u,v,x,y']
 have t:0<log n:=by linarith
 have a:=(log_pos_iff (Nat.cast_nonneg n)).mp t
 have e:log (L n)≤L n/1000:=by
  have h:=log_le_sub_one_of_pos (show 0<L n/2000 by linarith)
  rw[log_div (by linarith) (by norm_num)]at h;linarith[log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2000)]
 obtain⟨f,ng,l,r⟩:=h;have c':0<(n:ℝ):=by linarith
 have d':1≤L n:=by linarith
 have o:0<L n:=by linarith
 have mon{v w:ℝ}(u:v≤w):=rpow_le_rpow_of_exponent_le a.le u;unfold g at f;rw[abs_le]at f;have j:=log_nonneg d'
 have m:L n≤b∧(b:ℝ)≤3*L n:=by
  have q:2*log (L n)/log 2≤L n/2:=(div_le_iff₀ c).mpr (by nlinarith only[o,e,y']);have:0≤2*log (L n)/log 2:=by positivity
  constructor<;>linarith
 have i:10000*(L n)^4≤(n:ℝ)^(1/100:ℝ):=by
  rw[←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_rpow c']
  push_cast;linarith[log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10000)]
 have j':=le_self_pow₀ d' (by decide:4≠0);let p:=(1+y)/2-1/100;have q:(1/100:ℝ)≤p:=by unfold p;linarith
 have s:(steps n y:ℝ)≤(n:ℝ)^p:=Nat.floor_le (rpow_nonneg c'.le p)
 have sl:(n:ℝ)^p≤2*(steps n y:ℝ):=by
  linarith[mon q,show(n:ℝ)^p<(steps n y:ℝ)+1 from Nat.lt_floor_add_one _]
 have su:(n:ℝ)^(p+1/100)≤n:=(mon (by unfold p;linarith)).trans (rpow_one _).le;unfold nu powN at ng
 rw[rpow_neg (by norm_num:(0:ℝ)≤2),←div_eq_mul_inv,div_eq_iff (by positivity),
   rpow_add c',rpow_one]at ng
 unfold powN;refine⟨a,o,Nat.cast_pos.mp (o.trans_le m.1),Nat.cast_pos (α:=ℝ) |>.mp (by rw[ng];positivity),?_,?_,?_,?_⟩
 ·have dd:(b:ℝ)≤d b+1:=by
   rw[d,Nat.cast_choose_two];nlinarith only[u.trans m.1]
  have D:2*(L n)^2≤(2:ℝ)^d b:=by
   rw[←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_rpow (by norm_num)]
   push_cast;have:0≤d b:=by unfold d;positivity
   nlinarith only[this,y',x,dd,u,m.1,e]
  rw[ng,rpow_neg c'.le];field_simp;exact D
 ·have V:=mul_le_mul s (show 1000*(b:ℝ)≤(n:ℝ)^(1/100:ℝ) by linarith)
   (by positivity) (by positivity)
  rw[←rpow_add c']at V;linarith
 ·have V:=mul_le_mul_of_nonneg_right (show 16*(L n)^4≤(n:ℝ)^(1/100:ℝ) by linarith)
   (show 0≤(n:ℝ)^max y (lam y)*(n:ℝ)^(22/100:ℝ) by positivity)
  rw[←rpow_add c',←rpow_add c']at V
  have W:=V.trans ((mon (by unfold p;linarith[hm.2.2.2.2])).trans sl)
  have E:(steps n y:ℝ)/(L n)^2≤lag n y:=Nat.le_ceil _;rw[div_le_iff₀ (by positivity)]at E;rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos o);rw[rpow_add c' (max y (lam y))]at W;linarith only[W,E]
 ·have H:(steps n y:ℝ)+1≤2*n:=by linarith[mon (show p≤p+1/100 by linarith)]
  rw[err,min_eq_right (by rw[div_le_div_iff₀ t (by norm_num)];linarith),div_div]
  rw[←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,log_div (by norm_num) (by positivity),log_one]
  have T:=log_le_log (by positivity) H;rw[log_mul (by norm_num) c'.ne']at T
  linarith[mon (by norm_num:(1/100:ℝ)≤22/100),
   log_le_sub_one_of_pos (show 0<log n*8 by positivity)]
theorem L67_s2{p:ℝ}(e:0≤p):0<ZZ b k H p:=by
 refine sum_pos (fun _ _=>exp_pos _) ⟨∅,?_⟩;rw[packs,mem_filter];simp[disj,unionV];positivity
theorem L67_s3{p q:ℝ}{F:Fam n}(u:H⊆F)(e:p*n≤q*n):
  packs b H p⊆packs b F q:=by
 simp[packs,available,Finset.subset_iff]at*;grind
theorem L67_s4{α:Type}(B:Finset α)(v Z:α→ℝ){R z r:ℝ}
  (c:0<B.card)(p:0<z)(a:1≤R)
  (h:∀U∈B,z≤Z U∧z+v U≤Z U)(u:∀U∈B,v U≤z*R)
  (l:B.card*(2*R*r)*z≤∑ U∈B,v U):
  av B (fun U=>z/Z U)≤exp (-r):=by
 have g(U) (i:U∈B):v U≤(1-z/Z U)*(2*R*z):=by
  obtain⟨m,n⟩:=h U i;have:0<Z U:=p.trans_le m;field_simp;nlinarith[u U i,show z≤z*R by nlinarith]
 have t:=sum_le_sum g;rw[←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]at t;refine le_trans ?_ (add_one_le_exp (-r));have:0<R:=by linarith
 apply(div_le_iff₀ (by positivity)).mpr;apply le_of_mul_le_mul_right _ (by positivity:0<2*R*z);linarith only[t,l]
theorem L67_s5{α:Type}(s:Finset α)(m l:ℕ)(P:ℕ→α→Prop)
  (r:ℝ)(hr:0≤r)(h:∀i,i+l≤ m→mass s (P i)≤r):
  mass s (fun w=>∃i,i+l≤ m∧P i w)≤((m:ℝ)+1)*r:=by
 let D:=(range (m+1)).filter fun i=>i+l≤ m;refine le_trans ?_ ((sum_le_sum (s:=D) (fun i hi=>h i (mem_filter.mp hi).2)).trans ?_)
 ·unfold mass num
  rw[←sum_div,←Nat.cast_sum];gcongr (↑(?_:ℕ):ℝ)/_;refine le_trans (card_le_card ?_) card_biUnion_le;simp[D,Finset.subset_iff];grind
 rw[sum_const,nsmul_eq_mul];gcongr;exact_mod_cast (show D.card≤ m+1 from(card_filter_le _ _).trans_eq (card_range _))
set_option maxHeartbeats 5000000 in
theorem L67 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (hk : Base n k)
    (hr : GrowthRates n b y k) : Growth n b y k := by
 obtain⟨m,o',a,c,d,s,v,D⟩:=L67_s1 hn h hm;have o:0<(n:ℝ):=by linarith
 let B:=(univ:Block n).powersetCard b;let r:=1/(4*powN n (max y (lam y))*(L n)^2)
 have step(G:Graph n)(F:Block n→Fam n)
  (hf:∀U:Block n,U.card=b→family b G⊆F U∧U∈F U)
  {p q:ℝ}(hp:0≤p)(e:p≤rho y+1/1000)(t:p*n+b≤q*n):
  av B (fun U=>ZZ b k (family b G) p/ZZ b k (F U) q)≤exp (-r):=by
  let s:=packs b (family b G) p;let f:=fun P:Fam n=>exp (logWt b k P);let R:=powN n (max y (lam y)-y);have i:B.card=n.choose b:=by simp[B]
  have g(P)(w:P∈s):=hr G P (L67_s3 (le_refl _) (by gcongr) w)
  refine L67_s4 B (fun U=>(∑P∈s with U⊆leftV P,f P*plantRatio b k P) -
   ∑ P∈s with U∈P,f P) _ (R:=R) (i.symm ▸ c) (L67_s2 hp)
   (one_le_rpow m.le (by simp)) ?_ ?_ ?_
  ·intro U I
   have c:=(mem_powersetCard.mp I).2;obtain⟨u,A⟩:=hf U c
   have h:=L67_s3 (b:=b) u (show p*n≤q*n by linarith);let D:=s.filter fun P=>U⊆leftV P;let E:=s.filter fun P=>U∉P
   have g(P)(i:P∈D):U∉P∧insert U P∈packs b (F U) q∧
     f (insert U P)=f P*plantRatio b k P:=by
    obtain⟨j,r⟩:=mem_filter.mp i;have v:=subset_compl_iff_disjoint_right.mp r
    have w:=(disjoint_biUnion_right U P id).mp v;have x:U∉P:=fun t=>(card_pos.mp (a.trans_eq c.symm)).ne_empty (disjoint_self.mp (w U t))
    have y:(unionV (insert U P)).card=b+(unionV P).card:=by simpa[unionV,c]using card_union_of_disjoint v
    have z:=h j;simp[s,packs]at j z;refine⟨x,?_,?_⟩
    ·rw[packs,mem_filter,mem_powerset,insert_subset_iff,disj,coe_insert,Set.pairwise_insert_of_symm,y,Nat.cast_add]
     exact⟨⟨mem_union.mpr (.inl A),z.1⟩,⟨j.2.1,fun V hv _=>w V hv⟩,by linarith only[j.2.2,t]⟩
    have l:(leftV (insert U P)).card=(leftV P).card-b:=by simp only[leftV,card_sdiff_of_subset (subset_univ _),y];omega
    simp only[f,plantRatio,←exp_add,add_sub_cancel,logWt,l,card_insert_of_notMem x,Nat.sub_sub]
   have i:Set.InjOn (insert U) (D:Set (Fam n)):=by intro P m Q n e;simpa[erase_insert (g P m).1,erase_insert (g Q n).1]using congrArg (fun R:Fam _=>R.erase U) e
   have l:E∪D.image (insert U)⊆packs b (F U) q:=union_subset (le_trans (filter_subset _ _) h) (image_subset_iff.mpr fun P t=>(g P t).2.1)
   have w:Disjoint E (D.image (insert U)):=by simp[E,disjoint_left];grind
   have t:=sum_le_sum_of_subset_of_nonneg (f:=f) l (fun _ _ _=>(exp_pos _).le)
   rw[sum_union w,sum_image i,sum_congr (s₁:=D) rfl (fun P m=>(g P m).2.2)]at t
   refine⟨sum_le_sum_of_subset_of_nonneg h (by intros;positivity),?_⟩
   change (∑ P∈s,f P)+_≤∑ P∈packs b (F U) q,f P;unfold D E at t;linarith only[t,sum_filter_add_sum_filter_not s (fun P=>U∈P) f]
  ·intro U _
   simp only[sum_filter,ZZ,sum_mul,←sum_sub_distrib];apply sum_le_sum;intro P w
   have H:plantRatio b k P≤R:=(g P w).2.2.trans (rpow_le_rpow_of_exponent_le m.le (by simp))
   have N:0≤f P:=(exp_pos _).le;split_ifs<;>nlinarith only[H,N,show 0≤R from rpow_nonneg o.le _]
  ·have id':2*R*r=powN n (-y)/(L n)^2/2:=by
    unfold r R powN;rw[sub_eq_add_neg,rpow_add o];field_simp;ring
   simp only[id',i,sum_filter,←sum_sub_distrib];unfold ZZ;rw[sum_comm (s:=B),mul_sum];apply sum_le_sum;intro P w
   have j:B.filter (fun U=>U⊆leftV P)=(leftV P).powersetCard b:=by ext U;simp[B,and_comm]
   rw[sum_sub_distrib,←sum_filter,←sum_filter,j];simp only[sum_const,nsmul_eq_mul,card_powersetCard];let X:=B.filter fun U=>U∈P
   have t':X.card≤n:=by
    have h:disj X:=(mem_filter.mp w).2.1.mono (fun _ u=>(mem_filter.mp u).2)
    refine(card_le_card_biUnion (f:=id) h ?_).trans (by simpa using card_le_univ (X.biUnion id))
    exact fun _ i=>card_pos.mp (a.trans_eq (mem_powersetCard.mp (mem_filter.mp i).1).2.symm)
   unfold X at t';have v:=(g P w).2.1;have z:0<(n.choose b:ℝ):=by positivity
   unfold nu at v;rw[mul_div_mul_right _ _ (by positivity),div_mul_eq_mul_div,le_div_iff₀ z]at v
   have N:0≤f P:=(exp_pos _).le;linear_combination f P*v+f P/2*d+f P*(Nat.cast_le (α:=ℝ) |>.mpr t')
 unfold Growth;refine le_trans (L67_s5 _ _ _ _ _ (exp_pos _).le ?_) D;intro j hj;have a:=hm.1;let W:=Graph n×(Fin (steps n y)→Block n)
 have A(i:Fin (steps n y))(f:W→ℝ):
   av (paths n b y) f=av (paths n b y) (fun w=>av B fun U=>f (w.1,update w.2 i U)):=by
  let T:=fun z:Block n×W=>(z.2.2 i,z.2.1,update z.2.2 i z.1)
  have inv:Involutive T:=by rintro⟨U,G,a⟩;simp[T,update_idem]
  have hm:∀z∈B×ˢpaths n b y,T z∈B×ˢpaths n b y:=by rintro⟨U,G,a⟩ hz;simp[B,T,paths,update_apply]at hz ⊢;grind
  have key:(∑z∈B×ˢpaths n b y,f (T z).2)=∑z∈B×ˢpaths n b y,f z.2:=sum_nbij' T T hm hm (fun z _=>inv z) (fun z _=>inv z) (by intros;rfl)
  simp[sum_product,T]at key;have hp:(0:ℝ)<B.card:=by simp[B,c]
  unfold av;rw[←sum_div,sum_comm,key,mul_div_cancel_left₀ _ hp.ne']
 let p:=fun l:ℕ=>rho y+(l:ℝ)*b/n
 let Z:=fun (w:W)(l:ℕ)=>ZZ b k (family b (planted w (j+l))) (p l)
 have u(l):0≤p l:=by unfold p;positivity
 have z(w l):0<Z w l:=L67_s2 (u l)
 have e(l:ℕ)(i:j+l≤ steps n y):p l≤rho y+1/1000:=by
  have q:=(Nat.cast_le (α:=ℝ)).mpr (show l≤ steps n y by omega)
  unfold p;rw[add_le_add_iff_left,div_le_iff₀ o];nlinarith only[q,s,Nat.cast_nonneg (α:=ℝ) b]
 have I(l:ℕ)(i:j+l≤ steps n y):
   av (paths n b y) (fun w=>Z w 0/Z w l)≤exp (-(l*r)):=by
  induction l with
  | zero=>simp[av,div_self (z _ _).ne'];exact div_self_le_one _
  | succ l ih=>
   have ii:j+l≤ steps n y:=by omega
   refine le_trans ?_ ((mul_le_mul_of_nonneg_right (ih ii) (exp_pos (-r)).le).trans_eq ?_)
   ·let t:Fin (steps n y):=⟨j+l,by omega⟩;rw[A t];unfold av
    rw[div_mul_eq_mul_div,sum_mul];gcongr (∑_∈_,?_)/_ with w;let w':=fun U=>(w.1,update w.2 t U);let F:=fun U=>family b (planted (w' U) (j+l+1))
    have E(U)(m:ℕ)(i:m≤j+l):planted (w' U) m=planted w m:=by ext x y;simp[planted,w',update_apply,t];grind
    have f(U:Block n)(C:U.card=b):family b (planted w (j+l))⊆F U∧U∈F U:=by
     rw[←E U _ le_rfl];constructor
     ·simp[F,Finset.subset_iff,family,indep,planted];grind
     simp[F,family];refine⟨C,fun x hx y hy e=>e.2 t (Nat.lt_succ_self _) ?_⟩;simp[w',hx,hy]
    have q:p l*n+b≤p (l+1)*n:=by unfold p;push_cast;field_simp;linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (step _ F f (u l) (e l ii) q) (div_nonneg (z w 0).le (z w l).le))
    unfold av;rw[←mul_div_assoc,mul_sum];refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
    intro U _;change Z (w' U) 0/_≤_*(Z w l/Z (w' U) (l+1));rw[div_mul_div_cancel₀ (z w l).ne'];unfold Z;rw[E U (j+0) (by omega)]
   rw[←exp_add,Nat.cast_succ];ring_nf
 let T:=powN n (22/100);have g:=mul_le_mul_of_nonneg_left (I _ hj) (exp_pos T).le
 rw[←exp_add]at g;refine le_trans ?_ (g.trans (exp_le_exp.mpr (by unfold T r;linarith)))
 unfold mass av;rw[L7,←mul_div_assoc,mul_sum];gcongr (∑_∈_,?_)/_ with w;have f:=z w 0;have d:=z w (lag n y);split
 next x=>
  have hp:p (lag n y)≤pad y:=by unfold pad;linarith[e _ hj]
  have M:Z w (lag n y)≤ZZ b k (family b (planted w (j+lag n y))) (pad y):=
   sum_le_sum_of_subset_of_nonneg (L67_s3 (le_refl _) (by gcongr)) (by intros;positivity)
  rw[←mul_div_assoc,le_div_iff₀ d,one_mul,mul_comm];refine M.trans ?_;rw[←exp_log f,←exp_add];apply(log_le_iff_le_exp (d.trans_le M)).mp;simpa[Zscore,Z,p,T]using x.le
 next=>positivity
end
theorem L68a (m l : ℕ) (Q : ℕ → Prop)
    (h : ∀ i ≤ m, Q i → ∀ j ≤ m, i + l ≤ j → ¬ Q j) :
    num (Finset.range (m+1)) Q ≤ (l : ℝ) := by
  let I := (Finset.range (m+1)).filter Q
  by_cases he : I.Nonempty
  · let i := I.min' he
    have hi : i ∈ I := Finset.min'_mem _ he
    have hi' := Finset.mem_filter.mp hi
    have him := Finset.mem_range.mp hi'.1
    have sub : I ⊆ Finset.Ico i (i+l) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hj'.1
      apply Finset.mem_Ico.mpr
      refine ⟨Finset.min'_le _ j hj, lt_of_not_ge ?_⟩
      intro hh
      exact h i (by omega) hi'.2 j (by omega) hh hj'.2
    have hb := Finset.card_le_card sub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hb
    exact Nat.cast_le.mpr hb
  change (I.card : ℝ) ≤ _
  simp [Finset.not_nonempty_iff_eq_empty.mp he]
theorem L68b {m i j : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (w : Graph n × (Fin m → Block n)) (hij : i ≤ j) :
    Zscore n b p (planted w i) k ≤ Zscore n b p (planted w j) k := by
  have hH : family b (planted w i) ⊆ family b (planted w j) := by
    intro U hU
    simp only [family, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    refine ⟨hU.1, ?_⟩
    intro a ha c hc h
    exact hU.2 a ha c hc ⟨h.1, fun t ht => h.2 t (lt_of_lt_of_le ht hij)⟩
  have hA : available b (family b (planted w i)) ⊆ available b (family b (planted w j)) := by
    intro U hU
    simp only [available, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hU ⊢
    rcases hU with h | ⟨h,h'⟩
    · exact Or.inl (hH h)
    · exact Or.inr ⟨h, Finset.Subset.trans h' hH⟩
  have hP : packs b (family b (planted w i)) p ⊆ packs b (family b (planted w j)) p := by
    intro P hP
    simp only [packs, Finset.mem_filter, Finset.mem_powerset] at hP ⊢
    exact ⟨Finset.Subset.trans hP.1 hA, hP.2⟩
  unfold Zscore ZZ
  apply Real.log_le_log
  · apply Finset.sum_pos (fun _ _ => Real.exp_pos _)
    refine ⟨∅, ?_⟩
    simp only [packs, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_, ?_⟩
    · simp [disj]
    · simpa [unionV] using (mul_nonneg hp (Nat.cast_nonneg n))
  exact Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => (Real.exp_pos _).le)
theorem L68c {α : Type} (s : Finset α) (m l : ℕ) (Q : ℕ → α → Prop) (B : α → Prop)
    (a z : ℝ) (hb : mass s B ≤ z)
    (hp : ∀ i ≤ m, a-z ≤ mass s (Q i))
    (hq : ∀ w ∈ s, ¬ B w → num (Finset.range (m+1)) (fun i => Q i w) ≤ (l : ℝ)) :
    ((m : ℝ)+1)*(a-z) ≤ (l : ℝ) + ((m : ℝ)+1)*z := by
  let R := Finset.range (m+1)
  have h₁ : ((m : ℝ)+1)*(a-z) ≤ ∑ i ∈ R, mass s (Q i) := by
    have hi := Finset.sum_le_sum (s := R) (fun i hi =>
      hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa only [Finset.sum_const, nsmul_eq_mul, R, Finset.card_range, Nat.cast_add, Nat.cast_one] using hi
  have hs : (∑ i ∈ R, mass s (Q i)) = av s (fun w => num R (fun i => Q i w)) := by
    simp only [mass, av, L7, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hs] at h₁
  have h₂ : av s (fun w => num R (fun i => Q i w)) ≤
      av s (fun w => (l : ℝ) + ((m : ℝ)+1)*(if B w then 1 else 0)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro w hw
    by_cases h : B w
    · rw [if_pos h, mul_one]
      have hcard : num R (fun i => Q i w) ≤ (R.card : ℝ) := by
        exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
      simp [R] at hcard
      linarith [Nat.cast_nonneg (α := ℝ) l]
    rw [if_neg h, mul_zero, add_zero]
    exact hq w hw h
  refine (h₁.trans h₂).trans ?_
  unfold av
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    add_div, mul_div_assoc ((m : ℝ)+1), ← L7]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hb (by positivity))
  by_cases hc : s.card = 0
  · simp [hc]
  rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hc : (s.card : ℝ) ≠ 0)]
theorem L68d (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) :
    0 ≤ pad y ∧ 3*bigT n < powN n (22/100) ∧
    (lag n y : ℝ) ≤ ((steps n y : ℝ)+1)*(err n/2) := by
  obtain ⟨hn',hl,hL,_,he⟩ := L65_aux5 hn
  have hp : 0 < (n : ℝ) := by linarith
  have hh : 0 < L n := by linarith
  have hx : 0 < Real.log n := by linarith
  refine ⟨by unfold pad; linarith only [hm.1],?_,?_⟩
  · have ha : 3 < powN n (1/100) := by linarith only [(L65_aux6 hn).1]
    have hb := mul_lt_mul_of_pos_right ha (Real.rpow_pos_of_pos hp (21/100))
    unfold bigT powN
    unfold powN at hb
    rw [← Real.rpow_add hp,show (1 : ℝ)/100+21/100 = 22/100 by norm_num] at hb
    exact hb
  · have hs := (L67_aux14 hn h).1
    have ht : (0 : ℝ) ≤ steps n y := by positivity
    have ht1 : (steps n y : ℝ) / (L n)^2 ≤ (steps n y : ℝ) / (4*Real.log n) := by
      apply div_le_div_of_nonneg_left ht (by positivity)
      nlinarith only [hL,hl]
    have ht2 : 1 ≤ (steps n y : ℝ) / (4*Real.log n) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hs,hL]
    have ht3 : (lag n y : ℝ) < (steps n y : ℝ) / (L n)^2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [he]
    refine le_trans (by linarith only [ht1,ht2,ht3] :
      (lag n y : ℝ) ≤ 2 * ((steps n y : ℝ) / (4*Real.log n))) ?_
    field_simp
    linarith
theorem L68 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (hl : Marginals n b y)
    (hg : ∀ k, Base n k → Growth n b y k) :
    Rare (Zscore n b (rho y)) (Zscore n b (pad y)) (bigT n) := by
  intro k hk
  obtain ⟨hp,ht,hr⟩ := L68d hn h hm
  let A : Graph n → Prop := fun G =>
    -2*bigT n ≤ Zscore n b (rho y) G k ∧ Zscore n b (pad y) G k < bigT n
  let W := Graph n × (Fin (steps n y) → Block n)
  let Q : ℕ → W → Prop := fun i w => A (planted w i)
  let B : W → Prop := fun w => ∃ i, i + lag n y ≤ steps n y ∧
    Zscore n b (pad y) (planted w (i+lag n y)) k <
    Zscore n b (rho y) (planted w i) k + powN n (22/100)
  have h₁ : ∀ i ≤ steps n y, pr n A - err n/8 ≤ mass (paths n b y) (Q i) := by
    intro i hi
    exact sub_le_comm.mp (abs_le.mp (hl i hi A)).2
  have h₂ : ∀ w ∈ paths n b y, ¬ B w →
      num (Finset.range (steps n y+1)) (fun i => Q i w) ≤ (lag n y : ℝ) := by
    intro w _ hw
    apply L68a
    intro i _ hi j hj hij hj'
    have hno := L68b (b := b) (k := k) hp w hij
    apply hw
    refine ⟨i, hij.trans hj, ?_⟩
    unfold Q A at hi hj'
    linarith only [hi.1,hj'.2,ht,hno]
  have h₃ := L68c (paths n b y) (steps n y) (lag n y) Q B (pr n A) (err n/8)
    (hg k hk) h₁ h₂
  change pr n A ≤ err n
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (steps n y : ℝ)+1)
  have hn' : 0 ≤ (steps n y : ℝ) * err n := mul_nonneg (Nat.cast_nonneg _) (L11 n)
  linarith only [h₃,hr,hn',L11 n]
variable {M K : ℕ}

open OMA.R_erdos_1156_R3 (packingScore eligibleProfiles trialData)

set_option maxHeartbeats 7000000 in
lemma packing_eq {p : ℝ} (hp : p = pad y) :
    (packingScore n b p).exists.choose = Zscore n b (pad y) := by
  subst p
  exact (packingScore n b (pad y)).exists.choose_spec
theorem scoreAlternative (loc : pr n (fun G => ¬ Win n (chi G)) ≤ err n)
    (U V : Score n) (t : ℝ) (nec : Necessary U t) (stab : Stable U t)
    (rare : Rare U V t) (a : ℝ) :
    probNear n a (width n) ≤ err n ∨
      ∃ k, Base n k ∧ probNear n a (width n) ≤
        3 * err n + pr n (fun G => t ≤ V G k ∧ k < chi G) := by
  rw [L3]
  by_cases hi : ∃ l : ℕ, Win n l ∧ |(l : ℝ) - a| < width n
  · obtain ⟨k,hk,cover⟩ := L4 hi
    let A : Graph n → Prop := fun G => ¬ Win n (chi G)
    let B : Graph n → Prop := fun G => Win n (chi G) ∧ U G (chi G) < -t
    let C : Graph n → Prop := fun G => t ≤ V G k ∧ k < chi G
    let D : Graph n → Prop := fun G => -2*t ≤ U G k ∧ V G k < t
    have sub : ∀ G : Graph n, |(chi G : ℝ) - a| < width n →
        (A G ∨ B G) ∨ (C G ∨ D G) := by
      intro G hg
      by_cases hw : Win n (chi G)
      · have hs := cover _ hw hg
        by_cases hu : U G (chi G) < -t
        · exact Or.inl (Or.inr ⟨hw,hu⟩)
        by_cases hv : t ≤ V G k
        · exact Or.inr (Or.inl ⟨hv,hs.2.1⟩)
        exact Or.inr (Or.inr ⟨by linarith [stab _ _ hk hs G], lt_of_not_ge hv⟩)
      exact Or.inl (Or.inl hw)
    have hB : pr n B ≤ err n := nec
    have hD : pr n D ≤ err n := rare _ hk
    have hA : pr n A ≤ err n := loc
    refine Or.inr ⟨k,hk,?_⟩
    refine (L1 sub).trans ((L2 _ _).trans ?_)
    change _ ≤ 3 * err n + pr n C
    linarith [L2 A B, L2 C D]
  · left
    refine le_trans (L1 ?_) loc
    exact fun G hG hw => hi ⟨chi G, hw, hG⟩
theorem denseAlternative (hn : cutoff ≤ n) (h : Dense n b y) (cat : Catalog n) (a : ℝ) :
    probNear n a (width n) ≤ err n ∨
      ∃ k, Base n k ∧ probNear n a (width n) ≤ 3 * err n +
        pr n (fun G => bigT n ≤ Zscore n b (pad y) G k ∧ k < chi G) := by
  have hm := L52 h
  have hv := L20 hn (h.1.trans (by norm_num : (5 : ℝ) ≤ 6))
  have hl := L65 hn h hv
  have hr := L68 hn h hm hl
    (fun _ hk => L67 hn h hm hk (L66 hn h cat hm hk))
  have nec := L63 hn (L61 hn h cat) (fun _ hk => L62 hn h cat hm hk)
  exact scoreAlternative (L17 hn) _ _ _ nec (L64 hn h cat hm) hr a

end
end OMA.S_erdos_1156

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
variable {n : ℕ}
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
def eps (n : ℕ) := err n / 100
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Sparse (n A : ℕ) (x : ℝ) : Prop :=
  |(A : ℝ) - g n| ≤ 5 ∧ nu n A = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 996/1000
def ratioWin (n k : ℕ) : Prop := Win n k ∨ Base n k
def alpha (n : ℕ) : ℝ :=
  g n + (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n +
    1 + 2 / Real.log 2
def expAt (n a : ℕ) := Real.log (nu n a) / Real.log n
def Scale (n a : ℕ) : Prop :=
  1 < n ∧ 1 ≤ a ∧ (a : ℝ) ≤ alpha n ∧ alpha n < (a : ℝ) + 1 ∧ |(a : ℝ) - g n| ≤ 4 ∧
  |expAt n a - (alpha n - a)| ≤ 1/1000 ∧
  |expAt n (a-1) - expAt n a - 1| ≤ 1/1000 ∧
  0 < nu n a ∧ 0 < nu n (a-1)
set_option maxHeartbeats 600000 in
theorem L18_aux1 (n m : ℕ) (hm : 1 ≤ m) (h : (m:ℝ)^2 + m ≤ n) :
    0 < nu n m ∧
    let x := (m:ℝ)*(Real.log n - Real.log m + 1 - Real.log 2 * (m-1:ℝ)/2)
    x - (2 + Real.log m) ≤ Real.log (nu n m) ∧ Real.log (nu n m) ≤ x := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by nlinarith
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  have hm' : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hc : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have h1 : ((m.factorial:ℝ) * (n.choose m:ℝ)) ≤ (n:ℝ)^m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m ▸
      Nat.descFactorial_le_pow n m : m.factorial * n.choose m ≤ n^m)
  have h2 : ((n:ℝ)+1-m)^m ≤ (m.factorial:ℝ) * (n.choose m:ℝ) := by
    have h2 := Nat.pow_sub_le_descFactorial n m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
    have h2' := Nat.cast_le (α := ℝ) |>.mpr h2
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h2'
    exact h2'
  have h3 : 0 < (n:ℝ)+1-m := by nlinarith
  have h4 := Real.log_le_log (mul_pos hm' hc) h1
  have h5 := Real.log_le_log (pow_pos h3 _) h2
  rw [Real.log_mul hm'.ne' hc.ne', Real.log_pow] at h4 h5
  have h6 : (m:ℝ)*Real.log n - 1 ≤ m * Real.log ((n:ℝ)+1-m) := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hn0 h3)
    rw [Real.log_div hn0.ne' h3.ne', div_sub_one h3.ne'] at hx
    have hy : (m:ℝ)*(((n:ℝ) - (n+1-m))/(n+1-m)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ h3]
      nlinarith
    linarith only [hy,mul_le_mul_of_nonneg_left hx hm0.le]
  have hu : 0 < nu n m := by unfold nu; positivity
  refine ⟨hu, ?_⟩
  intro x
  rw [nu, Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num), d, L14_aux5]
  obtain ⟨hf,hf'⟩ := L14_aux8 m hm
  unfold x
  constructor <;> linarith only [h4,h5,h6,hf,hf']
set_option maxHeartbeats 1000000 in
theorem L18_aux3 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    0 < nu n m ∧ |expAt n m - (g n + 1 + 2/Real.log 2 - m)| ≤ 1/10000 := by
  obtain ⟨hm1,hm2,hm3,hm4⟩ := L18_aux2 hn hm
  obtain ⟨hu,hx,hx'⟩ := L18_aux1 n m hm1 hm2
  obtain ⟨hr,hl,hy,_,hy',he,_,_,_⟩ := L13_aux1 hn
  have hn0 := (L14_aux10 hn).2.1
  clear hn
  let a := Real.log 2
  let y := Real.log (L n)
  let R := g n + 1 + 2/a - m
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ a := by unfold a; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.70 := by unfold a; linarith [Real.log_two_lt_d9]
  have ha0 : 0 < a := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have hN : L n * 0.69 ≤ Real.log n := by rw [he]; exact mul_le_mul_of_nonneg_left ha hp.le
  have hN0 : 0 < Real.log n := by linarith
  have hm' := Real.log_le_log hm0 hm3
  rw [Real.log_mul (by norm_num) hp.ne'] at hm'
  have hd := Real.log_le_sub_one_of_pos (show 0 < 2*L n/(m:ℝ) by positivity)
  rw [Real.log_div (by positivity) hm0.ne', Real.log_mul (by norm_num) hp.ne'] at hd
  have hd' := mul_le_mul_of_nonneg_left hd hm0.le
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hm0.ne'] at hd'
  have hR : a*R = 2*Real.log n - 2*(a+y) + 2 - a*((m:ℝ)-1) := by
    change Real.log n = L n * a at he
    rw [he]
    change a*(2*L n-2*y/a-2+1+2/a-m) = _
    field_simp
    ring
  have hR' : -10 ≤ a*R ∧ a*R ≤ 10 := by
    rw [abs_le] at hm
    have h0 : a*R = a*(g n + 1 - m)+2 := by
      unfold R
      field_simp
      ring
    rw [h0]
    constructor <;> nlinarith only [ha,ha',hm.1,hm.2]
  have hbal : Real.log n * R - (m:ℝ)/2*(a*R) = (2*L n-m)/2*(a*R) := by
    rw [he]
    unfold a
    ring
  have hb : 0 ≤ 2*L n-(m:ℝ) := by linarith only [hm3]
  have hB1 := mul_le_mul_of_nonneg_left hR'.1 hb
  have hB2 := mul_le_mul_of_nonneg_left hR'.2 hb
  have herr : 30*(y+10) ≤ (1/10000)*Real.log n := by
    unfold y
    linarith only [hy',hs,hN,hl]
  refine ⟨hu, ?_⟩
  change |Real.log (nu n m)/Real.log n - R| ≤ _
  rw [abs_le]
  have ht := congrArg (fun z : ℝ => (m:ℝ)*z) hR
  have ht' := mul_le_mul_of_nonneg_left hm' hm0.le
  simp only [a,y] at ht hB1 hB2 hbal herr ha'
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
    linarith only [hx,ht,ht',hB2,hbal,herr,hm4,hy,hm',ha']
  · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
    linarith only [hx',ht,hd',hB1,hbal,herr,hm4,hy]
theorem L18_aux4 (hn : cutoff ≤ n) :
    let r := g n + 1 + 2/Real.log 2
    r ≤ alpha n ∧ alpha n ≤ r + 1/10000 ∧
    g n + 1 ≤ alpha n ∧ alpha n ≤ g n + 4 := by
  intro r
  obtain ⟨hr,hl,hy,_,hy',_,_,_,_⟩ := L13_aux1 hn
  clear hn
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha' : Real.log 2 ≤ 0.70 := by linarith [Real.log_two_lt_d9]
  have ha0 : 0 < Real.log 2 := by linarith
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have h1 : 1 ≤ 2/Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h2 : 2/Real.log 2 ≤ 2.9 := (div_le_iff₀ ha0).mpr (by linarith)
  have h3 : Real.log (L n)/Real.log 2 ≤ 2*Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith only [ha,hy])
  have h4 : 0 ≤ Real.log (L n)/Real.log 2 := by positivity
  let e := (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n
  have he : alpha n = r + e := by unfold alpha r e; ring
  have hlo : 0 ≤ e := div_nonneg (mul_nonneg (by linarith) h4) hp.le
  have hhi : e ≤ 1/10000 := by
    unfold e
    apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_right (show 2 / Real.log 2 - 1/2 ≤ 3 by linarith) h4
    linarith only [h, h3, hy', hs, hl]
  unfold r at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem L18 (hn : cutoff ≤ n) : Scale n ⌊alpha n⌋₊ := by
  let m := ⌊alpha n⌋₊
  have hn' := (L12_aux7 hn).2
  have hl := (L13_aux1 hn).2.1
  have hg := (L13_aux1 hn).2.2.2.2.2.2.2.1
  obtain ⟨hlow,hhigh,hl',hh'⟩ := L18_aux4 hn
  have ha : 1 ≤ alpha n := by linarith only [hl,hg,hl']
  have hm : 1 ≤ m := Nat.le_floor (by simpa using ha)
  have hlo : (m:ℝ) ≤ alpha n := Nat.floor_le (by linarith only [ha])
  have hhi : alpha n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hmg : |(m:ℝ) - g n| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [hl',hh',hlo,hhi]
  obtain ⟨hu,hx⟩ := L18_aux3 hn (hmg.trans (by norm_num : (4:ℝ) ≤ 6))
  have hmg' : |((m-1 : ℕ):ℝ) - g n| ≤ 6 := by
    rw [Nat.cast_sub hm, Nat.cast_one, abs_le]
    rw [abs_le] at hmg
    constructor <;> linarith only [hmg.1, hmg.2]
  obtain ⟨hv,hy⟩ := L18_aux3 hn hmg'
  refine ⟨hn',hm,hlo,hhi,hmg,?_,?_,hu,hv⟩
  · rw [abs_le] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2,hlow,hhigh]
  · rw [abs_le] at hx hy ⊢
    rw [Nat.cast_sub hm, Nat.cast_one] at hy
    change -(1/1000:ℝ) ≤ expAt n (m-1) - expAt n m - 1 ∧
      expAt n (m-1) - expAt n m - 1 ≤ 1/1000
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
theorem L19 {a : ℕ} (ha : Scale n a) :
    Sparse n a (expAt n a) ∨ Dense n a (expAt n a - 1) ∨
      Dense n (a-1) (expAt n (a-1) - 1) := by
  obtain ⟨hn,ha,hlo,hhi,hg,hx,hy,hu,hv⟩ := ha
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have e (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (expAt n i) := by
    unfold powN expAt
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), mul_div_cancel₀ _ (Real.log_pos hn').ne',
      Real.exp_log h]
  have he (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (1+(expAt n i - 1)) := by
    rw [show 1+(expAt n i - 1) = expAt n i by ring]
    exact e i h
  rw [abs_le] at hg hx hy
  by_cases hc : expAt n a < 504/1000
  · right; right
    refine ⟨?_, he _ hv, by linarith, by linarith⟩
    rw [Nat.cast_sub ha, Nat.cast_one, abs_le]
    constructor <;> linarith
  by_cases hd : expAt n a ≤ 996/1000
  · exact Or.inl ⟨by rw [abs_le]; constructor <;> linarith, e _ hu, le_of_not_gt hc, hd⟩
  right; left
  exact ⟨by rw [abs_le]; constructor <;> linarith, he _ hu, by linarith, by linarith⟩
def topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
def Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
def Trial.Valid (T : Trial n) (s : Finset (Graph n)) (k : ℕ) : Prop :=
  ∀ G ∈ s, k < chi G → T.Z G = 0
def Trial.ScaleOK (T : Trial n) : Prop :=
  0 < T.norm ∧ 0 ≤ T.loss ∧ 0 ≤ T.cap ∧ T.loss * T.cap ≤ eps n * T.norm ∧
  (∀ i ∈ T.C, 0 ≤ T.raw i) ∧ (1-eps n)*T.norm ≤ ∑ i ∈ T.C, T.raw i ∧
  (∑ i ∈ T.C, T.raw i) ≤ T.norm
def Trial.First (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, (1-eps n)*T.raw i ≤ av s (T.term i)
def Trial.Far (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, ¬ T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤
      (1+eps n) * (T.raw i * T.raw j * T.farCost i j)
def Trial.Close (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤ T.raw i * T.loss * T.nearCost i j
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
def BitLoss : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (U : Finset α)
    (D : Finset (Fin m)), (∀ i ∈ D, ¬ Disjoint (E i) U) →
    let C := probBits p (avoids E)
    let change := allOn p U - probBits p (fun R => U ⊆ R ∧ avoids E R) / C
    let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let loss := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
        allOn p (E j \ (U ∪ E i)))
    let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
    0 ≤ change ∧ change ≤ allOn p U * (r+s) ∧
    |change-cov| ≤ 10*allOn p U*(s + r^2 + loss)
def NoHits : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (t : ℝ),
    0 ≤ t → t ≤ 1/4 →
    (∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t) →
    let J := (Finset.univ : Finset (Fin m × Fin m)).filter
      fun ij => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2)
    let cov := fun ij : Fin m × Fin m =>
      allOn p (E ij.1 ∪ E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
    let a := ∑ i, allOn p (E i)
    let sqs := ∑ i, (allOn p (E i))^2
    let L0 := Real.log (probBits p (avoids E))
    L0 ≤ -a + (∑ ij ∈ J, cov ij)/(1-2*t) ∧
    ∀ D ⊆ J,
      let corr := ∑ ij ∈ D,
        let U := E ij.1 ∪ E ij.2
        allOn p U * (∑ k ∈ Finset.univ with k ≠ ij.1 ∧ k ≠ ij.2 ∧ ¬ Disjoint (E k) U,
          allOn p (E k \ U))
      (-a) - 2*sqs + (∑ ij ∈ D, cov ij) - corr ≤ L0
end Avoidance
def absent (G : Graph n) (R : Block n) := (pairs R).filter (indep G)
def edgeCount (G : Graph n) : ℝ := (absent G Finset.univ).card
def component (H : Fam n) (U : Block n) : Fam n :=
  H.filter fun V => Relation.ReflTransGen
    (fun X Y => X ∈ H ∧ Y ∈ H ∧ ¬ Disjoint X Y) U V
def regular (n A : ℕ) (H : Fam n) : Prop :=
  (H.card : ℝ) ≤ 2*nu n A ∧
  (∀ U ∈ H, U.card = A ∧ (component H U).card ≤ 1100) ∧
  ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1
def typical (n A : ℕ) (H : Fam n) : Prop :=
  regular n A H ∧ num H (fun U => 1 < (component H U).card) ≤
    nu n A * powN n (-2/1000)
def maxSet (H : Fam n) : Finset ℕ :=
  (Finset.range (H.card + 1)).filter fun j => (matchings H j).Nonempty
def value (A k : ℕ) (H : Fam n) (j : ℕ) : ℝ :=
  Dscore n (n-A*j) (k-j) (A-1) + Real.log (matchings H j).card
def sparseD (A k : ℕ) (H : Fam n) : ℝ :=
  if h : (maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def Uthin (n A : ℕ) : Score n := fun G k => sparseD A k (family A G)
def thinT (n : ℕ) := powN n (1/4)
def PoissonLaw (n A : ℕ) : Prop :=
  ∀ H : Fam n, regular n A H →
    let m := Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)
    |pr n (fun G => family A G = H) - m| ≤ eps n * m
def samples (n A : ℕ) := ⌊2*nu n A⌋₊
def seqSpace (n A : ℕ) :=
  (Finset.univ : Finset (Fin (samples n A) → Block n)).filter
    fun s => ∀ i, (s i).card = A
def pref {m : ℕ} (s : Fin m → Block n) (j : ℕ) :=
  (Finset.univ.filter fun i : Fin m => i.val < j).image s
def mix (n A : ℕ) (P : Fam n → Prop) : ℝ :=
  ∑ j ∈ Finset.range (samples n A + 1),
    (Real.exp (-nu n A) * (nu n A)^j / j.factorial) *
      mass (seqSpace n A) (fun s => P (pref s j))
def Approx (n A : ℕ) : Prop :=
  ∀ P : Fam n → Prop, pr n (fun G => P (family A G)) ≤ mix n A P + err n / 8
def SparseDiff (n A : ℕ) : Prop :=
  (∀ k l, Base n k → Short n k l → ∀ j ≤ samples n A,
    Dscore n (n-A*j) (l-j) (A-1) ≤ Dscore n (n-A*j) (k-j) (A-1) + thinT n) ∧
  (∀ k, ratioWin n k → ∀ j < samples n A,
    Dscore n (n-A*j) (k-j) (A-1) + Real.log n / 500 ≤
      Dscore n (n-A*(j+1)) (k-(j+1)) (A-1))
variable {A b k : ℕ} {x y : ℝ}
def thin (n A : ℕ) : Score n := fun G k =>
  if typical n A (family A G) then Uthin n A G k else 0
def Visits (n A k : ℕ) : Prop :=
  mass (seqSpace n A) (fun s =>
    powN n (251/1000) < num (Finset.range (samples n A + 1))
       (fun j => |sparseD A k (pref s j)| ≤ 2*thinT n)) ≤ err n/8
def PoisWeights (n A : ℕ) : Prop :=
  let π := fun j : ℕ => Real.exp (-nu n A) * (nu n A)^j / j.factorial
  let R := Finset.range (samples n A + 1)
  (seqSpace n A).Nonempty ∧ (∑ j ∈ R, π j) ≤ 1 ∧
    ∀ j ∈ R, 0 ≤ π j ∧ π j ≤ err n/4 / powN n (251/1000)
def admissS (H P : Fam n) : Prop :=
  ∀ U ∈ P, (U ∩ unionV H).card ≤ 1100 ∧
    ∀ V ∈ H, (U ∩ unionV (component H V)).card ≤ 1
def smallY (c : ℕ) (R : Block n) (G : Graph n) : ℝ :=
  num (family c G) (fun U => U ⊆ R)
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
def bigJ (c : ℕ) (P Q : Fam n) : ℝ :=
  num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
def cores (P Q : Fam n) : ℝ :=
  ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
    then ((uv.1 ∩ uv.2).card : ℝ) else 0
def agreeCost (H P Q : Fam n) : ℝ :=
  1 / pwr (inside Q \ (inside P ∪ inside H)).card
def tokens (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) : Finset (Item n) :=
  Finset.univ.filter fun i =>
    i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
def sparseTrial (A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Trial n :=
  let B := A-1
  let M := n-A*j
  let D := matchings H j
  let R := leftV H
  let N := d n
  let V := nu R.card B
  let f := edgesIn B r
  let q := (r B : ℝ)/V
  let h := 2*(q*V*d B-f)/N
  let extn := (r B : ℝ)*n/pwr B
  let lam := (r B : ℝ)^2/nu M B
  let W := fun G : Graph n => Real.exp
    (-q*(smallY B R G + A*nu n A - V) + h*(edgeCount G - N/2))
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - lam/2 - extn)
  { C := tokens D (k-j) B r (admissS H)
    term := fun i G => if proper G i.2 ∧ W G ≤ Real.exp (powN n (249/1000)) then W G else 0
    raw := fun _ => a
    norm := D.card * multiplicity M B r * a
    near := fun i u => (1-Real.exp (-1000000))*M < cores i.2 u.2
    farCost := fun i u =>
      let I := Ipair i.2 u.2
      let J := bigJ B i.2 u.2
      Real.exp (I*Real.log 2 - f^2/N - lam + 2*f*I/N + 2*q*J + 2*J*n/pwr B)
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (249/1000))
    cap := Real.exp (powN n (1/10)) }
structure ThinSetup (n A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Prop where
  hk : Base n k
  ht : typical n A H
  he : (fibers A H).Nonempty
  hj : j ∈ maxSet H
  high : thinT n ≤ value A k H j
  best : value A k H j = sparseD A k H
  unused : ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750)
  profile : ProfileOK n (n-A*j) (k-j) (A-1) r
variable {H : Fam n} {j : ℕ} {r : Profile}
def forcePhi (A : ℕ) (H P : Fam n) (R : Block n) (q h : ℝ) : ℝ :=
  av ((allG n).filter (fun G => proper G (H ∪ P))) fun G =>
    if family A G = H then Real.exp (-q*smallY (A-1) R G + h*(edgeCount G - d n/2)) else 0
def PlantedPhi (A : ℕ) (x : ℝ) (H : Fam n) (k j : ℕ) (r : Profile) : Prop :=
  ∀ q h : ℝ, 0 ≤ q → q ≤ (L n)^10 * powN n (-x) → |h| ≤ (L n)^10/n →
    let C := (sparseTrial A k H j r).C
    ∀ i ∈ C, ∀ Q : Fam n, (Q = ∅ ∨ ∃ u ∈ C, u.2 = Q) →
    let P := i.2
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let xi := h/2-q*V*d B/d n
    let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
    let safe := num P (fun U => U.card = B) + num Q (fun U => U.card = B) - 2*bigJ B P Q
    let f := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    let a := -nu n A + q*(A*nu n A-V) + xi*f + d n*xi^2/2 + q^2*V/2 -
      q*cnt - safe*n/pwr B
    let v := forcePhi A H (P ∪ Q) R q h
    v ≤ Real.exp (a + eps n/100) ∧ (Q = ∅ → Real.exp (a - eps n/100) ≤ v)
def UnrestrictedPhi (A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ D ∈ matchings H j, ∀ k, Win n k →
    ∀ P ∈ bins (leftV D) (k-j) (A-1),
    let B := A-1
    let V := nu n B
    let q := topCount (n-A*j) (k-j) B / V
    forcePhi A H P Finset.univ q 0 ≤ Real.exp
      (-nu n A - q*V + q^2*V/2 - q * num P (fun U => U.card = B) + powN n (1/10))
def fewB (n A : ℕ) (x : ℝ) (G : Graph n) :=
  Y (A-1) G ≤ nu n (A-1) + powN n ((1+x)/2 + 1/1000)
def FirstCost (n A : ℕ) (x : ℝ) (H : Fam n) : Prop :=
  ∀ k, Win n k → ∀ j ∈ maxSet H,
    av (fibers A H) (fun G => if fewB n A x G then
      ∑ P ∈ matchings H j, num (bins (leftV P) (k-j) (A-1)) (proper G)
      else 0) ≤ Real.exp (value A k H j + thinT n / 2)
def NoBoost (n A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ P ∈ matchings H j, ∀ k, Win n k → ∀ r : Profile,
    av (shapes (leftV P) (k-j) (A-1) r) (fun Q => (2 : ℝ)^Ipair H Q)
      ≤ Real.exp (powN n (1/10))
def tests (b : ℕ) (H : Fam n) := (Finset.univ : Block n).powersetCard b \ H
def free (H : Fam n) (U : Block n) := pairs U \ inside H
def exceptional (b : ℕ) (H : Fam n) :=
  (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
def ordinary (b : ℕ) (H : Fam n) := tests b H \ exceptional b H
def fair (F : Fam n) := 1 / pwr F.card
def RegularB (b : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
  (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
  (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
def bias (b : ℕ) (H : Fam n) (e : Block n) :=
  2*mass (fibers b H) (fun G => indep G e) - 1
def theta (n b : ℕ) := nu n b * d b / d n
def localTheta (b : ℕ) (H : Fam n) (e : Block n) :=
  ∑ U ∈ ordinary b H with e ∈ free H U, fair (free H U)
def penalty (b : ℕ) (H : Fam n) (e : Block n) :=
  localTheta b H e * (1-(d b-1)*theta n b) + (theta n b)^2/2
def bitTilt (b : ℕ) (H : Fam n) : Prop :=
  let D := free H Finset.univ
  (∑ e ∈ D, |bias b H e + theta n b|) ≤ powN n (105/100) ∧
  ∀ h : Block n → ℝ, (∀ e ∈ D, |h e| ≤ (L n)^6/n) →
    |Real.log (av (fibers b H) (fun G =>
        Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
      (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100
def capOK (H P : Fam n) : Prop := ∀ U ∈ P, (pairs U ∩ inside H).card ≤ 4
def partWeight (b : ℕ) (H P : Fam n) : ℝ :=
  if capOK H P then
    ∏ e ∈ inside P, if e ∈ inside H then (2 : ℝ) else Real.exp (-penalty b H e)
  else 0
def normalizer (b : ℕ) (H : Fam n) (K : ℕ) (r : Profile) (R : Block n) :=
  av (shapes R K (b-1) r) (partWeight b H)
def star (U : Block n) (v : Fin n) := pairs (insert v U) \ pairs U
def stars (c : ℕ) (H P : Fam n) :=
  (P ×ˢ (Finset.univ : Block n)).filter fun uv =>
    uv.1.card = c ∧ uv.2 ∉ uv.1 ∧ Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b : ℕ) (H P : Fam n) : Prop :=
  let W := inside P \ inside H
  let E := exceptional b H
  capOK H P ∧ Ipair H P ≤ powN n (55/100) ∧
  (∑ U ∈ E with ¬ Disjoint (free H U) W, fair (free H U \ W)) ≤ powN n (-1/10) ∧
  (∑ uv ∈ stars (b-1) H P,
     ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
       fair (free H U ∪ star uv.1 uv.2)) ≤ powN n (-1/10)
def goodPack (b : ℕ) (H P : Fam n) : Prop :=
  (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
  num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
def chosen (b _k : ℕ) (y : ℝ) (H : Fam n) :=
  (packs b H (pad y)).filter (goodPack b H)
def HalfGood (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  ZZ b k H (pad y)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
def Good (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
def retained (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) :=
  (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
structure Batch (n b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop where
  hk : Base n k
  he : (fibers b H).Nonempty
  hg : Good b k y H
  ne : (retained b k y H M K).Nonempty
  params : Params n M K (b-1)
  score : bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1)
  prof : ProfileOK n M K (b-1) r
variable {M K : ℕ}
def Normal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    let a := normalizer b H K r R
    0 < a ∧ edgesIn (b-1) r / d M * (∑ e ∈ pairs R, bias b H e) - powN n (7/100)
      ≤ Real.log a
def Admitted (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    av (shapes R K (b-1) r) (fun P => if admB b H P then partWeight b H P else 0)
      ≥ (1-eps n)*normalizer b H K r R
def PointBound (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M → ∀ U : Block n, U.card = b →
    av (shapes R K (b-1) r) (fun P =>
      partWeight b H P * (pwr (pairs U ∩ inside P).card - 1)) ≤
        powN n (-82/100) * normalizer b H K r R
def clean (c : ℕ) (H : Fam n) (R : Block n) :=
  (R.powersetCard c).filter fun U => Disjoint (pairs U) (inside H)
def centerB (b : ℕ) (H : Fam n) (R : Block n) :=
  ∑ V ∈ clean (b-1) H R, ∑ U ∈ ordinary b H,
    (fair (pairs V ∪ free H U) - fair (pairs V) * fair (free H U))
def domainTilt (b : ℕ) (H : Fam n) (R : Block n) (q h : ℝ) (G : Graph n) :=
  let a := (clean (b-1) H R).card / pwr (Nat.choose (b-1) 2)
  let l := h * (∑ e ∈ free H R, (1+bias b H e)/2) - q*a + q*centerB b H R
  Real.exp (h * num (free H R) (indep G) - q * num (clean (b-1) H R) (indep G) - l)
def countIn (c : ℕ) (P : Fam n) (R : Block n) :=
  num P (fun U => U.card = c ∧ U ⊆ R)
def denseTrial (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Trial n :=
  let c := b-1
  let D := retained b k y H M K
  let N := d M
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/N
  let xi := -f/N
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - (r c : ℝ)^2/(2*V) - r c*n/pwr c)
  let normal := fun i : Item n => normalizer b H K r (leftV i.1)
  { C := tokens D K c r (admB b H)
    term := fun i G => if proper G i.2 then
      min (domainTilt b H (leftV i.1) q h G) (Real.exp (powN n (1/5))) / normal i else 0
    raw := fun i => a * partWeight b H i.2 / normal i
    norm := D.card * multiplicity M c r * a
    near := fun i u => 98/100*(M : ℝ) < cores i.2 u.2
    farCost := fun i u =>
      let R := leftV i.1
      let T := leftV u.1
      let l := (R ∩ T).card
      let I := Ipair i.2 u.2
      Real.exp (I*(Real.log 2 + powN n (-45/100)) +
        xi^2*d l + q^2*nu l c +
        xi*(((inside i.2 ∩ pairs T).card : ℝ) + (inside u.2 ∩ pairs R).card) -
        q*(countIn c i.2 T + countIn c u.2 R))
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (1/5))
    cap := Real.exp (powN n (1/10)) }
def likelihood (p : Block n → ℝ) (G : Graph n) :=
  ∏ e ∈ pairs (Finset.univ : Block n), if indep G e then p e else 1-p e
def avoidMass (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  ∑ G ∈ allG n with (∀ U ∈ tests b H, ¬ free H U ⊆ (absent G Finset.univ ∪ W)),
    likelihood p G
def ratioAvoid (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  avoidMass b H W p / avoidMass b H ∅ p
def Legal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) (P : Fam n) : Prop :=
  admB b H P ∧ ∃ R : Block n, R.card = M ∧ P ∈ shapes R K (b-1) r
def Forcing (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ p : Block n → ℝ, (∀ e, |p e - 1/2| ≤ (L n)^6/n) →
  ∀ P, Legal b H M K r P →
    let W := inside P \ inside H
    let e := (r (b-1) : ℝ)*n / pwr (b-1)
    let z := -(∑ a ∈ W, penalty b H a) - e
    Real.exp (z - eps n/100) ≤ ratioAvoid b H W p ∧
    ratioAvoid b H W p ≤ Real.exp (z + eps n/100) ∧
    ∀ Q, Legal b H M K r Q →
      let U := W ∪ (inside Q \ inside H)
      ratioAvoid b H U p ≤ Real.exp (-(∑ a ∈ U, penalty b H a) - 2*e +
        bigJ (b-1) P Q * powN n (-9/10) + eps n/100)
def plainTerm (b : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile)
    (i : Item n) (G : Graph n) (l : ℕ) :=
  let c := b-1
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/d M
  if proper G i.2 then
    (domainTilt b H (leftV i.1) q h G)^l / normalizer b H K r (leftV i.1) else 0
def Singles (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  let T := denseTrial b k y H M K r
  ∀ i ∈ T.C,
    |av (fibers b H) (fun G => plainTerm b y H M K r i G 1) - T.raw i| ≤
      eps n/2 * T.raw i ∧
    av (fibers b H) (fun G => plainTerm b y H M K r i G 2) ≤
      Real.exp (powN n (19/100))*T.raw i
end
end OMA.S_erdos_1156

open OMA.S_erdos_1156

open OMA.R_erdos_1156_R3 (packingScore eligibleProfiles trialData)

set_option maxHeartbeats 7000000 in
theorem OMA.solution : OMA.R_erdos_1156_R3.H1 := by
  unfold OMA.R_erdos_1156_R3.H1
  refine ⟨?_, ?_⟩
  · intro n hn
    rcases OMA.S_erdos_1156.L19 (OMA.S_erdos_1156.L18 hn) with h | h | h
    · exact Or.inl ⟨_, _, h⟩
    · exact Or.inr ⟨_, _, h⟩
    · exact Or.inr ⟨_, _, h⟩
  · intro n b y hn h1 h2 h3 h4 p
    have h : Dense n b y := ⟨h1,h2,h3,h4⟩
    have hp : p = pad y := by
      unfold p pad rho row
      split_ifs <;> rfl
    rewrite [packing_eq hp]
    exact denseAlternative hn h (L25 hn)
