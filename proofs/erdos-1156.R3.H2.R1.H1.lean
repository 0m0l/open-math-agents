import OMAReductions.R_erdos_1156_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1156.R2.H2.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step erdos-1156.R2.H2.R1.H1,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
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
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L8 {β : Type} [Fintype β] (Y : Graph n → β)
    (P : Graph n → Prop) (δ : ℝ)
    (h : ∀ b, (fiber Y b).Nonempty → mass (fiber Y b) P ≤ δ) :
    pr n P ≤ δ := by
  have hs : ∀ b, num (fiber Y b) P ≤ δ * (fiber Y b).card := by
    intro b
    by_cases he : (fiber Y b).Nonempty
    · exact (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr he :
        (0 : ℝ) < (fiber Y b).card)).mp (h b he)
    simp [Finset.not_nonempty_iff_eq_empty.mp he, num]
  have key (Z : Graph n → ℝ) :
      (∑ b, ∑ G ∈ fiber Y b, Z G) = ∑ G, Z G := by
    unfold fiber
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hs b)
  simp only [L7, key, ← Finset.mul_sum] at hb
  have ht : (∑ b, ((fiber Y b).card : ℝ)) = (Fintype.card (Graph n) : ℝ) := by
    simpa using key (fun _ => 1)
  rw [ht, ← L7] at hb
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Graph n))).mpr hb
theorem L10 {β : Type} [Fintype β] (Y : Graph n → β)
    (A : Graph n → Prop) (good : β → Prop) (d : ℝ) (hd : 0 ≤ d)
    (hg : pr n (fun G => ¬ good (Y G)) ≤ d)
    (h : ∀ b, (fiber Y b).Nonempty → good b →
      mass (fiber Y b) A ≤ d) : pr n A ≤ d+d := by
  have hf : pr n (fun G => good (Y G) ∧ A G) ≤ d := by
    apply L8 Y
    intro b hb
    unfold mass
    rw [L7]
    by_cases h' : good b
    · have ha := h b hb h'
      unfold mass at ha
      rw [L7] at ha
      refine le_trans ?_ ha
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro G _
      split_ifs <;> norm_num
      all_goals grind
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) hd
      apply Finset.sum_nonpos
      intro G hG
      have hY := (Finset.mem_filter.mp hG).2
      exact le_of_eq (if_neg fun ha => h' (hY ▸ ha.1))
  refine le_trans (L1 ?_) ((L2 _ _).trans (add_le_add hg hf))
  exact fun G hG => or_iff_not_imp_left.mpr fun h' => ⟨not_not.mp h', hG⟩
theorem L11 (n : ℕ) : 0 ≤ err n := by
  have hh : 0 ≤ Real.log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold err
  exact le_min (by norm_num) (by positivity)
def eps (n : ℕ) := err n / 100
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
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Sparse (n A : ℕ) (x : ℝ) : Prop :=
  |(A : ℝ) - g n| ≤ 5 ∧ nu n A = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 996/1000
def ratioWin (n k : ℕ) : Prop := Win n k ∨ Base n k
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
def topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
def Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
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
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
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
theorem L30b_aux1 (p : ι → ℝ) (Q : Finset ι → Prop) :
    probBits p Q = ∑ R : Finset ι,
      if Q R then allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0 :=
  Finset.sum_filter Q _
theorem L30b_aux2 (p : ι → ℝ) : probBits p (fun _ => True) = 1 := by
  have h := Finset.prod_add p (fun e => 1-p e) Finset.univ
  simpa [probBits,allOn,Finset.powerset_univ] using h.symm
theorem L30b_aux3 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (R : Finset ι) :
    0 ≤ allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2.le)
theorem L30b_aux4 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (Q : Finset ι → Prop) : 0 ≤ probBits p Q :=
  Finset.sum_nonneg (fun R _ => L30b_aux3 p hp R)
theorem L30b_aux5 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} (h : Q ∅) : 0 < probBits p Q := by
  unfold probBits
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun R _ => L30b_aux3 p hp R)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅,h⟩))
  simp only [allOn,Finset.prod_empty,one_mul]
  exact Finset.prod_pos (fun i _ => sub_pos.mpr (hp i).2)
theorem L30b_aux6 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q P : Finset ι → Prop} (h : ∀ R, Q R → P R) : probBits p Q ≤ probBits p P :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun R hR => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h R (Finset.mem_filter.mp hR).2⟩)
    (fun R _ _ => L30b_aux3 p hp R)
theorem L30b_aux7 (p : ι → ℝ) {Q P : Finset ι → Prop} (h : ∀ R, P R → Q R) :
    probBits p (fun R => Q R ∧ ¬ P R) = probBits p Q - probBits p P := by
  rw [L30b_aux1,L30b_aux1,L30b_aux1,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro R _
  by_cases hP : P R
  · simp [hP,h R hP]
  simp [hP]
theorem L30b_aux8 {β : Type} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} {s : Finset β} {P : β → Finset ι → Prop}
    (h : ∀ R, Q R → ∃ i ∈ s, P i R) :
    probBits p Q ≤ ∑ i ∈ s, probBits p (P i) := by
  simp_rw [L30b_aux1]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro R _
  have hw := L30b_aux3 p hp R
  have hn (i : β) (_ : i ∈ s) :
      0 ≤ if P i R then allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0 := by
    split <;> first | assumption | exact le_rfl
  split
  next hQ =>
    obtain ⟨i, hi, hi'⟩ := h R hQ
    simpa only [if_pos hi'] using Finset.single_le_sum hn hi
  exact Finset.sum_nonneg hn
theorem L30b_aux9 {β : Type} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} {s : Finset β} {P : β → Finset ι → Prop}
    (h : ∀ i ∈ s, ∀ R, P i R → Q R)
    (h' : ∀ i ∈ s, ∀ j ∈ s, ∀ R, P i R → P j R → i = j) :
    (∑ i ∈ s, probBits p (P i)) ≤ probBits p Q := by
  simp_rw [L30b_aux1]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro R _
  by_cases ha : ∃ i ∈ s, P i R
  · obtain ⟨i, hi, hi'⟩ := ha
    rw [Finset.sum_eq_single_of_mem i hi, if_pos (h i hi R hi'), if_pos hi']
    intro j hj hji
    exact if_neg (fun hj' => hji (h' j hj i hi R hj' hi'))
  push Not at ha
  rw [Finset.sum_eq_zero (fun j hj => if_neg (ha j hj))]
  split
  · exact L30b_aux3 p hp R
  exact le_rfl
theorem L30b_aux10 (p : ι → ℝ) (e : ι) (Q : Finset ι → Prop) :
    probBits p (fun R => e ∈ R ∧ Q R) =
      p e * probBits p (fun R => Q (insert e R)) := by
  let s := (Finset.univ : Finset ι).erase e
  have he : e ∉ s := by simp [s]
  have hs : (Finset.univ : Finset (Finset ι)) = (insert e s).powerset := by
    rw [show insert e s = Finset.univ from Finset.insert_erase (Finset.mem_univ _),
      Finset.powerset_univ]
  rw [L30b_aux1,L30b_aux1,hs,Finset.sum_powerset_insert he,
    Finset.sum_powerset_insert he,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  have h : e ∉ R := fun h => he (Finset.mem_powerset.mp hR h)
  have h' : e ∉ Finset.univ \ insert e R := by simp
  have hsd : Finset.univ \ R = insert e (Finset.univ \ insert e R) := by
    ext a
    by_cases h1 : a = e <;> simp [h1,h]
  by_cases hQ : Q (insert e R)
  · simp only [Finset.mem_insert_self, h, hQ, and_true, false_and,
      if_true,if_false,Finset.insert_idem,zero_add, allOn, Finset.prod_insert h]
    rw [hsd, Finset.prod_insert h']
    ring
  · simp [h,hQ]
theorem L30b_aux11 (p : ι → ℝ) (U : Finset ι) (Q : Finset ι → Prop) :
    probBits p (fun R => U ⊆ R ∧ Q R) =
      allOn p U * probBits p (fun R => Q (R ∪ U)) := by
  induction U using Finset.induction_on generalizing Q with
  | empty => simp [allOn]
  | @insert e U he ih =>
    have h : (fun R => insert e U ⊆ R ∧ Q R) = (fun R => e ∈ R ∧ (U ⊆ R ∧ Q R)) := by
      funext R
      simp [Finset.insert_subset_iff, and_assoc]
    rw [h, L30b_aux10]
    have h' : (fun R => U ⊆ insert e R ∧ Q (insert e R)) =
        (fun R => U ⊆ R ∧ Q (insert e R)) := by
      funext R
      have hu : U ⊆ insert e R ↔ U ⊆ R := by
        constructor
        · intro h a ha
          exact (Finset.mem_insert.mp (h ha)).resolve_left (by rintro rfl; contradiction)
        · intro h a ha
          exact Finset.mem_insert_of_mem (h ha)
      rw [hu]
    rw [h',ih]
    simp [allOn, Finset.prod_insert he, mul_assoc]
omit [Fintype ι] in
theorem L30b_aux12 (p : ι → ℝ) (U V : Finset ι) :
    allOn p U * allOn p (V \ U) = allOn p (U ∪ V) := by
  have h : Disjoint U (V \ U) :=
    Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  unfold allOn
  rw [← Finset.prod_union h,Finset.union_sdiff_self_eq_union]
omit [Fintype ι] in
theorem L30b_aux13 (U V R : Finset ι) : V ⊆ R ∪ U ↔ V \ U ⊆ R := by
  constructor
  · intro h i hi
    exact (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hi).1)).resolve_right
      (Finset.mem_sdiff.mp hi).2
  · intro h i hi
    by_cases hi' : i ∈ U
    · exact Finset.mem_union_right _ hi'
    exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hi,hi'⟩))
theorem L30b_aux14 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (G : Finset ι → Prop) (hd : ∀ R T, R ⊆ T → G T → G R) (U : Finset ι) :
    probBits p (fun R => U ⊆ R ∧ G R) ≤ allOn p U * probBits p G := by
  rw [L30b_aux11]
  exact mul_le_mul_of_nonneg_left (L30b_aux6 p hp
    (fun R h => hd R _ Finset.subset_union_left h)) (Finset.prod_nonneg fun i _ => (hp i).1)
theorem L30b_aux15 (p : ι → ℝ) (U V : Finset ι) (G : Finset ι → Prop)
    (h : ∀ W ⊆ U ∪ V, ∀ R, G (R ∪ W) = G R) :
    let P := fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R
    allOn p U * probBits p P =
      (allOn p (U ∪ V) - allOn p U * allOn p V) * probBits p G := by
  intro P
  have he : P = (fun R => (V \ U ⊆ R ∧ G R) ∧ ¬ (V ⊆ R ∧ G R)) := by
    funext R
    unfold P
    rw [L30b_aux13]
    apply propext; tauto
  have h₁ : (fun R => G (R ∪ (V \ U))) = G :=
    funext (h _ (fun _ ha => Finset.mem_union_right _ (Finset.mem_sdiff.mp ha).1))
  have h₂ : (fun R => G (R ∪ V)) = G := funext (h _ Finset.subset_union_right)
  rw [he,L30b_aux7 p (by
      intro R hR
      exact ⟨fun i hi => hR.1 (Finset.mem_sdiff.mp hi).1,hR.2⟩),
    L30b_aux11,L30b_aux11,h₁,h₂,← L30b_aux12]
  ring
theorem L30b_aux16 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (U V W : Finset ι) (G : Finset ι → Prop) (hd : ∀ R T, R ⊆ T → G T → G R) :
    allOn p U * probBits p (fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R ∧ W ⊆ R ∪ U) ≤
      allOn p (U ∪ V) * allOn p (W \ (U ∪ V)) * probBits p G := by
  have he := L30b_aux14 p hp G hd ((V ∪ W) \ U)
  have hf := L30b_aux6 p hp (Q := fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R ∧ W ⊆ R ∪ U)
    (P := fun R => (V ∪ W) \ U ⊆ R ∧ G R)
    (fun R h => ⟨(L30b_aux13 _ _ _).mp (Finset.union_subset_iff.mpr ⟨h.1,h.2.2.2⟩),h.2.1⟩)
  refine (mul_le_mul_of_nonneg_left (hf.trans he)
    (show 0 ≤ allOn p U from Finset.prod_nonneg fun i _ => (hp i).1)).trans_eq ?_
  rw [← mul_assoc,L30b_aux12,L30b_aux12,Finset.union_assoc]
theorem L30b_aux17 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i j : Fin m) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let G (R : Finset ι) := ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
    (1 - 2*t) * probBits p G ≤ probBits p C ∧ probBits p C ≤ probBits p G := by
  intro C G
  let N (l : Fin m) := Finset.univ.filter fun k => ¬ Disjoint (E l) (E k)
  have hCG (R : Finset ι) (hR : C R) : G R := fun k hk _ => hR k hk
  have hd (R T : Finset ι) (h : R ⊆ T) (hT : G T) : G R :=
    fun k hk hd hu => hT k hk hd (hu.trans h)
  have hn : (∑ k ∈ N i ∪ N j, allOn p (E k)) ≤ 2*t := by
    have hn' := Finset.sum_union_inter (s₁ := N i) (s₂ := N j) (f := fun k => allOn p (E k))
    have hx : 0 ≤ ∑ k ∈ N i ∩ N j, allOn p (E k) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun e _ => (hp e).1
    have hi : (∑ k ∈ N i, allOn p (E k)) ≤ t := ht i
    have hj : (∑ k ∈ N j, allOn p (E k)) ≤ t := ht j
    linarith only [hn',hx,hi,hj]
  have h : probBits p (fun R => G R ∧ ¬ C R) ≤ 2*t * probBits p G := by
    refine le_trans (L30b_aux8 p hp (s := N i ∪ N j)
      (P := fun k R => E k ⊆ R ∧ G R) ?_) ?_
    · rintro R ⟨hr,hc⟩
      unfold C at hc
      push Not at hc
      obtain ⟨k,hk,hk'⟩ := hc
      refine ⟨k,?_,hk',hr⟩
      have hu : ¬ Disjoint (E k) (E i ∪ E j) := fun h => hr k hk h hk'
      simp only [Finset.disjoint_union_right] at hu
      simp only [N,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : Disjoint (E i) (E k)
      · exact Or.inr fun h' => hu ⟨h.symm,h'.symm⟩
      exact Or.inl h
    refine (Finset.sum_le_sum (fun k _ => L30b_aux14 p hp G hd (E k))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hn (L30b_aux4 p hp _)
  rw [L30b_aux7 p hCG] at h
  exact ⟨by linarith only [h],L30b_aux6 p hp hCG⟩
theorem L30b_aux18 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i j : Fin m) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let G (R : Finset ι) := ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
    let P (R : Finset ι) := E j ⊆ R ∪ E i ∧ G R ∧ ¬ E j ⊆ R
    let A (R : Finset ι) := P R ∧ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i
    let cov := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    allOn p (E i) * probBits p P ≤ cov / (1-2*t) * probBits p C ∧
      (cov-corr) * probBits p C ≤ allOn p (E i) * probBits p A := by
  intro C G P A cov corr
  have hd (R T : Finset ι) (h : R ⊆ T) (hT : G T) : G R :=
    fun k hk hdis hu => hT k hk hdis (hu.trans h)
  have hg (W : Finset ι) (hw : W ⊆ E i ∪ E j) (R : Finset ι) : G (R ∪ W) = G R := by
    apply propext
    refine ⟨hd _ _ Finset.subset_union_left,?_⟩
    intro h k hk hdis hu
    apply h k hk hdis
    intro e he
    exact (Finset.mem_union.mp (hu he)).resolve_right
      (fun he' => Finset.disjoint_left.mp hdis he (hw he'))
  have he : allOn p (E i) * probBits p P = cov * probBits p G :=
    L30b_aux15 p (E i) (E j) G hg
  have hCg : (1 - 2*t) * probBits p G ≤ probBits p C ∧ probBits p C ≤ probBits p G :=
    L30b_aux17 p hp E t ht i j
  have hpi : 0 ≤ allOn p (E i) := Finset.prod_nonneg (fun e _ => (hp e).1)
  constructor
  · rw [he]
    have hden : 0 < 1-2*t := by linarith only [ht']
    by_cases hc : 0 ≤ cov
    · rw [div_mul_eq_mul_div,le_div_iff₀ hden]
      linarith only [mul_le_mul_of_nonneg_left hCg.1 hc]
    have hzero : probBits p G = 0 := by
      apply le_antisymm _ (L30b_aux4 p hp G)
      by_contra! h
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge hc) h).not_ge
        (he ▸ mul_nonneg hpi (L30b_aux4 p hp P))
    have hzero' := le_antisymm (hCg.2.trans hzero.le) (L30b_aux4 p hp C)
    simp [hzero,hzero']
  let T := Finset.univ.filter fun k => k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j)
  have hA (R : Finset ι) (h : A R) : P R := h.1
  have hsum : probBits p (fun R => P R ∧ ¬ A R) ≤
      ∑ k ∈ T, probBits p (fun R => E j ⊆ R ∪ E i ∧ G R ∧ ¬ E j ⊆ R ∧ E k ⊆ R ∪ E i) := by
    apply L30b_aux8 p hp
    rintro R ⟨hr,ha⟩
    have hk : ¬ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i := fun h => ha ⟨hr,h⟩
    push Not at hk
    obtain ⟨k,hik,hkj,hkr⟩ := hk
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik.ne',hkj,?_⟩,hr.1,hr.2.1,hr.2.2,hkr⟩
    intro hdis
    exact (show G (R ∪ E i) by rw [hg _ Finset.subset_union_left]; exact hr.2.1) k hik hdis hkr
  rw [L30b_aux7 p hA] at hsum
  have loss : allOn p (E i) * (probBits p P - probBits p A) ≤ corr * probBits p G := by
    refine (mul_le_mul_of_nonneg_left hsum hpi).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun k _ => L30b_aux16 p hp (E i) (E j) (E k) G hd)).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
  rcases le_total 0 (cov-corr) with h|h
  · exact (mul_le_mul_of_nonneg_left hCg.2 h).trans (by linarith only [loss,he])
  exact (mul_nonpos_of_nonpos_of_nonneg h (L30b_aux4 p hp C)).trans
    (mul_nonneg hpi (L30b_aux4 p hp A))
set_option maxHeartbeats 1200000 in
theorem L30b_aux19 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i : Fin m) (D : Finset (Fin m))
    (hD : ∀ j ∈ D, i < j) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let N := Finset.univ.filter fun j => i < j ∧ ¬ Disjoint (E i) (E j)
    let cov (j : Fin m) := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr (j : Fin m) := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    let change := allOn p (E i) * probBits p C - probBits p (fun R => E i ⊆ R ∧ C R)
    change ≤ (∑ j ∈ N, cov j) / (1-2*t) * probBits p C ∧
      ((∑ j ∈ D, cov j) - ∑ j ∈ D, corr j) * probBits p C ≤ change := by
  intro C N cov corr change
  let G (j : Fin m) (R : Finset ι) :=
    ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
  let P (j : Fin m) (R : Finset ι) := E j ⊆ R ∪ E i ∧ G j R ∧ ¬ E j ⊆ R
  let A (j : Fin m) (R : Finset ι) := P j R ∧ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i
  let Q (R : Finset ι) := C R ∧ ¬ C (R ∪ E i)
  have hj (j : Fin m) :
      allOn p (E i) * probBits p (P j) ≤ cov j / (1-2*t) * probBits p C ∧
      (cov j-corr j) * probBits p C ≤ allOn p (E i) * probBits p (A j) :=
    L30b_aux18 p hp E t ht' ht i j
  have hpi : 0 ≤ allOn p (E i) := Finset.prod_nonneg fun e _ => (hp e).1
  have hQ : probBits p Q = probBits p C - probBits p (fun R => C (R ∪ E i)) :=
    L30b_aux7 p (fun R hr k hk hu => hr k hk (hu.trans Finset.subset_union_left))
  have he : change = allOn p (E i) * probBits p Q := by
    unfold change
    rw [hQ,L30b_aux11,mul_sub]
  rw [he]
  constructor
  · have hm : probBits p Q ≤ ∑ j ∈ N, probBits p (P j) := by
      apply L30b_aux8 p hp
      rintro R ⟨hc,hn⟩
      unfold C at hn
      push Not at hn
      obtain ⟨j,hij,hj⟩ := hn
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,?_⟩,
        hj,(fun k hk _ => hc k hk),hc j hij⟩
      intro hd
      apply hc j hij
      intro e he
      exact (Finset.mem_union.mp (hj he)).resolve_right
        (fun h => Finset.disjoint_left.mp hd h he)
    refine (mul_le_mul_of_nonneg_left hm hpi).trans ?_
    rw [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (hj j).1
  have hm : (∑ j ∈ D, probBits p (A j)) ≤ probBits p Q := by
    apply L30b_aux9 p hp
    · intro j hj R hr
      refine ⟨?_,fun h => h j (hD j hj) hr.1.1⟩
      intro k hk hu
      by_cases he : k = j
      · subst k; exact hr.1.2.2 hu
      exact hr.2 k hk he (hu.trans Finset.subset_union_left)
    intro j hj k hk R hr hr'
    by_contra hne
    exact hr.2 k (hD k hk) (Ne.symm hne) hr'.1.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hpi)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hj j).2
theorem L30b_aux20 (x a : ℝ) (hx : 0 ≤ x) (h : x ≤ a) (ha : a ≤ 1/4) :
    Real.log (1-x) ≤ -x ∧ -x - 2*a^2 ≤ Real.log (1-x) := by
  have hx' : 0 < 1-x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [Real.log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ hx'] at he
  constructor
  · linarith only [Real.log_le_sub_one_of_pos hx']
  have h1 : -x - 2*x^2 ≤ Real.log (1-x) := by
    apply le_of_mul_le_mul_right _ hx'
    linarith only [he,mul_le_mul_of_nonneg_right (show x ≤ 1/2 by linarith) (sq_nonneg x)]
  nlinarith only [h1,h,hx]
set_option maxHeartbeats 900000 in
theorem L30b_aux21 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (hne : ∀ i, (E i).Nonempty)
    (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i : Fin m) (D : Finset (Fin m)) (hD : ∀ j ∈ D, i < j) :
    let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
    let N := Finset.univ.filter fun j => i < j ∧ ¬ Disjoint (E i) (E j)
    let cov (j : Fin m) := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr (j : Fin m) := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    F i.val - F (i.val+1) ≤ -allOn p (E i) + (∑ j ∈ N, cov j) / (1-2*t) ∧
      -allOn p (E i) - 2*(allOn p (E i))^2 + (∑ j ∈ D, cov j) - (∑ j ∈ D, corr j) ≤
      F i.val - F (i.val+1) := by
  intro F N cov corr
  let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
  let Q (R : Finset ι) := E i ⊆ R ∧ C R
  let x := probBits p Q / probBits p C
  let a := allOn p (E i)
  have hc : 0 < probBits p C := by
    apply L30b_aux5 p hp
    intro k _ h
    obtain ⟨u,hu⟩ := hne k
    exact Finset.notMem_empty u (h hu)
  have ha : a ≤ t := by
    refine le_trans (Finset.single_le_sum (fun j _ => Finset.prod_nonneg
      (fun e _ => (hp e).1)) ?_) (ht i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
      (hne i).ne_empty ((Finset.disjoint_self_iff_empty _).mp h)⟩
  have hx : 0 ≤ x := div_nonneg (L30b_aux4 p hp _) hc.le
  have hxa : x ≤ a := (div_le_iff₀ hc).mpr (L30b_aux14 p hp C
    (fun _ _ h h' j hj hu => h' j hj (hu.trans h)) _)
  have hl := L30b_aux20 x a hx hxa (ha.trans ht')
  have he : F i.val - F (i.val+1) = Real.log (1-x) := by
    have he1 : (fun R => ∀ k : Fin m, i.val ≤ k.val → ¬ E k ⊆ R) =
        (fun R => C R ∧ ¬ Q R) := by
      funext R
      apply propext
      constructor
      · intro h
        exact ⟨fun k hk => h k (Fin.lt_def.mp hk).le,fun h' => h i le_rfl h'.1⟩
      · intro h k hk
        by_cases h' : i = k
        · subst k; exact fun hu => h.2 ⟨hu,h.1⟩
        exact h.1 k (by omega)
    have he2 : (fun R => ∀ k : Fin m, i.val + 1 ≤ k.val → ¬ E k ⊆ R) = C := rfl
    have hx' : probBits p Q < probBits p C :=
      (div_lt_one hc).mp (show x < 1 by linarith only [hxa,ha,ht'])
    unfold F
    rw [he1,he2,L30b_aux7 p (Q := C) (P := Q) (fun _ h => h.2),
      ← Real.log_div (sub_pos.mpr hx').ne' hc.ne',sub_div,div_self hc.ne']
  have he' : x * probBits p C = probBits p Q := div_mul_cancel₀ _ hc.ne'
  have hu : a * probBits p C - probBits p Q ≤
      (∑ j ∈ N, cov j) / (1-2*t) * probBits p C :=
    (L30b_aux19 p hp E t ht' ht i D hD).1
  have hd : ((∑ j ∈ D, cov j) - ∑ j ∈ D, corr j) * probBits p C ≤
      a * probBits p C - probBits p Q :=
    (L30b_aux19 p hp E t ht' ht i D hD).2
  rw [he]
  change Real.log (1-x) ≤ -a + _ ∧ -a - 2*a^2 + _ - _ ≤ Real.log (1-x)
  constructor
  · refine hl.1.trans (le_of_mul_le_mul_right ?_ hc)
    linarith only [he',hu]
  · refine le_trans (le_of_mul_le_mul_right ?_ hc) hl.2
    linarith only [he',hd]
theorem L30b_aux22 {m : ℕ} (D : Finset (Fin m × Fin m)) (f : Fin m × Fin m → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with (i,j) ∈ D, f (i,j)) = ∑ ij ∈ D, f ij := by
  have h : D = (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij ∈ D) := by
    ext ij; simp
  conv_rhs => rw [h]
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_filter]
theorem L30b_aux23 {m : ℕ} (p : ι → ℝ) (E : Fin m → Finset ι) :
    let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
    (∑ i : Fin m, (F i.val - F (i.val+1))) = Real.log (probBits p (avoids E)) := by
  intro F
  rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)) m,Finset.sum_range_sub']
  have he : (fun R => ∀ k : Fin m, m ≤ k.val → ¬ E k ⊆ R) = (fun _ => True) := by
    funext R
    exact eq_true (fun k hk => (Nat.not_le.mpr k.isLt hk).elim)
  unfold F
  rw [he,L30b_aux2,Real.log_one,sub_zero]
  simp; rfl
set_option maxHeartbeats 1200000 in
theorem L30b_aux24 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (hne : ∀ i, (E i).Nonempty)
    (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (D : Finset (Fin m × Fin m))
    (hD : D ⊆ Finset.univ.filter (fun ij => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2))) :
    let J := Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2))
    let cov (ij : Fin m × Fin m) := allOn p (E ij.1 ∪ E ij.2) - allOn p (E ij.1) * allOn p (E ij.2)
    let corr (ij : Fin m × Fin m) := allOn p (E ij.1 ∪ E ij.2) * (∑ k ∈ Finset.univ with
      k ≠ ij.1 ∧ k ≠ ij.2 ∧ ¬ Disjoint (E k) (E ij.1 ∪ E ij.2),
        allOn p (E k \ (E ij.1 ∪ E ij.2)))
    let a := ∑ i, allOn p (E i)
    let sqs := ∑ i, (allOn p (E i))^2
    let L0 := Real.log (probBits p (avoids E))
    L0 ≤ -a + (∑ ij ∈ J, cov ij)/(1-2*t) ∧
      (-a) - 2*sqs + (∑ ij ∈ D, cov ij) - (∑ ij ∈ D, corr ij) ≤ L0 := by
  intro J cov corr a sqs L0
  let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
  let S (d : Finset (Fin m × Fin m)) (i : Fin m) :=
    Finset.univ.filter fun j => (i,j) ∈ d
  have h (i : Fin m) :
      F i.val - F (i.val+1) ≤ -allOn p (E i) + (∑ j ∈ S J i, cov (i,j))/(1-2*t) ∧
      -allOn p (E i) - 2*(allOn p (E i))^2 + (∑ j ∈ S D i, cov (i,j)) -
        (∑ j ∈ S D i, corr (i,j)) ≤ F i.val - F (i.val+1) := by
    have he : S J i = Finset.univ.filter (fun j => i < j ∧ ¬ Disjoint (E i) (E j)) := by
      ext j; simp [S,J]
    rw [he]
    exact L30b_aux21 p hp E hne t ht' ht i (S D i)
      (fun j hj => (Finset.mem_filter.mp (hD (Finset.mem_filter.mp hj).2)).2.1)
  have he : (∑ i : Fin m, (F i.val - F (i.val+1))) = L0 := L30b_aux23 p E
  constructor
  · have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    rw [he,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_div] at hu
    exact hu.trans_eq (by rw [← L30b_aux22 J cov])
  · have hd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
    rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,← Finset.mul_sum] at hd
    rw [← L30b_aux22 D cov,← L30b_aux22 D corr]
    exact hd
theorem L30b : NoHits := by
  intro α _ p hp m E hne t _ ht' ht
  exact ⟨(L30b_aux24 p hp E hne t ht' ht ∅ (by simp)).1,
    fun D hD => (L30b_aux24 p hp E hne t ht' ht D hD).2⟩
end Avoidance
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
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
def matchings (H : Fam n) (j : ℕ) := H.powerset.filter fun P => P.card = j ∧ disj P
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
theorem L31_aux11 (hn : cutoff ≤ n) (h : Sparse n A x) :
    0 < nu n A ∧ nu n A ≤ (n:ℝ) ∧ 0 < err n ∧ err n ≤ 1/100 ∧
    Real.exp (-nu n A/4) ≤ err n/32 ∧ 1000 ≤ (n:ℝ) := by
  obtain ⟨hn',hl,_,_⟩ := L21_aux1 hn
  have he : L n * Real.log 2 = Real.log n :=
    div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
  have hlo : 6000 ≤ Real.log n := by nlinarith only [he,hl,Real.log_two_gt_d9]
  have hlog : 0 < Real.log n := by linarith only [hlo]
  have hnum := Real.log_le_sub_one_of_pos hn'
  have hn1 : (1:ℝ) ≤ n := by linarith only [hnum,hlo]
  have he' : err n = 1 / Real.log n := by
    unfold err
    exact min_eq_right ((div_le_iff₀ hlog).mpr (by linarith only [hlo]))
  have hh : 0 < nu n A := by rw [h.2.1,powN]; exact Real.rpow_pos_of_pos hn' _
  have hle : nu n A ≤ (n:ℝ) := by
    rw [h.2.1,powN]
    exact (Real.rpow_le_rpow_of_exponent_le hn1
      (show x ≤ 1 by linarith only [h.2.2.2])).trans_eq (Real.rpow_one _)
  refine ⟨hh,hle,by rw [he']; positivity,min_le_left _ _,?_,by linarith only [hnum,hlo]⟩
  have hexp : Real.exp (Real.log n / 4) * Real.exp (Real.log n / 4) ≤ nu n A := by
    rw [← Real.exp_add,h.2.1,powN,Real.rpow_def_of_pos hn',Real.exp_le_exp]
    nlinarith only [hlog,h.2.2.1]
  have hx : 32 * Real.log n ≤ Real.exp (nu n A/4) := by
    have hb : (Real.log n/4)^2 ≤ nu n A := by
      rw [sq]
      exact (mul_self_le_mul_self (by positivity)
        (show Real.log n/4 ≤ Real.exp (Real.log n/4) by
          linarith only [Real.add_one_le_exp (Real.log n/4)])).trans hexp
    nlinarith only [hb,hlo,Real.add_one_le_exp (nu n A/4)]
  rw [he',neg_div,Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  linarith only [hx]
section
open Finset Real
variable {H:Fam n} {U W:Block n}
set_option maxHeartbeats 800000 in
theorem L31_s1 (x:regular n A H) (w:W∈H)
    (hu:U.card<=A) (o:∀V∈H,(U∩V).card<=(U∩W).card):
    let i:=(U∩W).card
    (pairs U∩inside H).card<=i.choose 2+1100*min i (A-i)+
      (pairs (U \ W)∩inside H).card:=by
 intro i;let C:=(component H W).erase W;let B:=U\W;let f (V:Block n):=pairs (U∩V)\pairs (B∩V)
 have m:pairs U∩inside H⊆pairs (U∩W)∪C.biUnion f∪(pairs B∩inside H):=by
   intro e y;obtain⟨a,b⟩:=mem_inter.mp y;obtain⟨V,u,c⟩:=mem_biUnion.mp b;obtain⟨d,k⟩:=mem_powersetCard.mp a
   have g:=(mem_powersetCard.mp c).1;have t:e∈pairs (U∩V):=mem_powersetCard.mpr ⟨subset_inter d g,k⟩;by_cases l:e⊆B
   · simp[pairs,mem_powersetCard,l,k,b]
   apply mem_union_left;by_cases z:V=W
   · exact mem_union_left _ (z▸t)
   obtain⟨v,p,q⟩:=Finset.not_subset.mp l;have r:v∈W:=by simpa [B,d p] using q
   have j:V∈C:=mem_erase.mpr ⟨z,mem_filter.mpr ⟨u,Relation.ReflTransGen.single ⟨w,u,not_disjoint_iff.mpr ⟨v,r,g p⟩⟩⟩⟩
   exact mem_union_right _ (mem_biUnion.mpr ⟨V,j,mem_sdiff.mpr ⟨t,fun h=>
     q (mem_inter.mp ((mem_powersetCard.mp h).1 p)).1⟩⟩)
 have hf (V) (u:V∈C):#(f V)<=min i (A-i):=by
   obtain⟨z,u⟩:=mem_erase.mp u;have u:=(mem_filter.mp u).1;have h:=x.2.2 V u W w z;have s:B∩V⊆U∩V:=inter_subset_inter sdiff_subset (Subset.refl _)
   have e:U∩V⊆(B∩V)∪(V∩W):=by
     intro a;simp[B]
     tauto
   have e':=(card_le_card e).trans (card_union_le _ _);have a:=Nat.choose_le_choose 2 (show #(U∩V)<=#(B∩V)+1 by omega)
   have a1:=a.trans_eq (show (#(B∩V)+1).choose 2=#(B∩V)+(#(B∩V)).choose 2
     from (Nat.choose_succ_succ _ 1).trans (by rw[Nat.choose_one_right]))
   have t:=card_le_card (show B∩V⊆B from inter_subset_left);have k:=card_sdiff_add_card_inter U W;have r:=o V u
   have l:=card_le_card s;unfold f pairs;rw[card_sdiff_of_subset (powersetCard_mono s),card_powersetCard,card_powersetCard]
   unfold B i at *
   omega
 have h:=(card_le_card m).trans (card_union_le _ _)
 have h':#(C.biUnion f)<=1100*min i (A-i):=by
   exact (card_biUnion_le_card_mul _ _ _ hf).trans
     (Nat.mul_le_mul_right _ (card_erase_le.trans (x.2.1 W w).2))
 refine h.trans (Nat.add_le_add_right ?_ _);refine (card_union_le _ _).trans (Nat.add_le_add ?_ h');simp[pairs,i]
set_option maxHeartbeats 600000 in
theorem L31_s2 (w:cutoff<=n) (h:Sparse n A x):
   10^20<=log n∧1<=(n:ℝ)∧2<=A∧2*A<=n∧log A<=log n/1000000∧2885/1000*log n<=A∧(A:ℝ)<=3*log n:=by
 have big (a:ℕ) (u:100<=a) (w':(fun b:ℕ=>2^b)^[5] a<=n):
     10^20<=log n:=by
   have o:Monotone (fun m=>(fun a:ℕ=>2^a)^[m]):=
     Function.monotone_iterate_of_id_le (fun _=>Nat.lt_two_pow_self.le)
   have f:2^(2^a:ℕ)<=n:=(o (show 2<=5 by decide) a).trans w';have j:=log_le_log (by positivity) (show (2:ℝ)^(2^a:ℕ)<=n by exact_mod_cast f)
   rw[log_pow] at j;push_cast at j;have r:=pow_le_pow_right₀ (show (1:ℝ)<=2 by norm_num) u
   nlinarith only[j,r,log_two_gt_d9]
 have b:=big 10000 (by decide) w
 have p:(1:ℝ)<=n:=le_of_not_gt fun t=>by
   have e:n=0:=Nat.lt_one_iff.mp (by exact_mod_cast t);norm_num [e] at b
 have T:=log_two_gt_d9
 have l:0< log 2:=by linarith
 have hl:14426/10000*log n<=L n∧L n<=1443/1000*log n:=by
   unfold L;rw[le_div_iff₀ l,div_le_iff₀ l]
   constructor <;> nlinarith only[b,T,log_two_lt_d9]
 have v (y:ℝ) (c:0< y) (k:y<=3*log n):log y<=log n/1000000:=by
   rw[log_le_iff_le_exp c,show log n/1000000=log n/2000000+log n/2000000 by ring,exp_add]
   nlinarith only[k,b,add_one_le_exp (log n/2000000)]
 have t:=v (L n) (by linarith) (by linarith)
 have q:2*log (L n)/log 2<=log n/10000:=by
   rw[div_le_iff₀ l]
   nlinarith only[t,T,b]
 have a:=abs_le.mp h.1;unfold g at a
 have a1:2885/1000*log n<=A:=by linarith
 have a2:(A:ℝ)<=3*log n:=by
   linarith [div_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=2)
     (log_nonneg (show 1<=L n by linarith))) l.le]
 have e:=add_one_le_exp (log n/2)
 have z:exp (log n/2)*exp (log n/2)=n:=by
   rw[<-exp_add,add_halves,exp_log (by linarith)]
 exact⟨b,p,by exact_mod_cast (show (2:ℝ)<=A by linarith),by exact_mod_cast (show 2*(A:ℝ)<=n by nlinarith only[b,a2,e,z]),v _ (by linarith) a2,a1,a2⟩
set_option maxHeartbeats 600000 in
theorem L31_s3 (f:cutoff<=n) (h:Sparse n A x):
   let T:=2*((A:ℝ)+1)*powN n (-998/1000)
   1<=nu n A∧0< eps n∧eps n<=1∧0<T∧(2:ℝ)^(-d A)<=T∧nu n A*T<=eps n/100:=by
 intro T;obtain⟨b,p,_,_,i,a,c⟩:=L31_s2 f h
 have j:0<(n:ℝ):=by linarith
 have w:0< log n:=by linarith
 have y:err n=1/log n:=min_eq_right ((div_le_iff₀ w).mpr (by linarith));unfold T eps powN;rw[y,h.2.1,powN]
 refine⟨one_le_rpow p (by linarith [h.2.2.1]),by positivity,?_,by positivity,?_,?_⟩
 · rw[div_le_iff₀ (by norm_num:(0:ℝ)<100),div_le_iff₀ w]
   linarith
 · refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
     (show (1:ℝ)<=2*(A+1:ℝ) by linarith))
   rw[<-log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num),log_rpow j,d,Nat.cast_choose_two]
   nlinarith only[b,a,log_two_gt_d9,mul_le_mul_of_nonneg_right log_two_gt_d9.le (show 0<=(A:ℝ)*(A-1) by nlinarith)]
 have u:=log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)
 have v:=log_le_log w (show log n<=A by linarith);have z:=log_le_log (by positivity) (show (A:ℝ)+1<=2*A by linarith)
 rw[log_mul (by norm_num) (by linarith)] at z;rw[<-log_le_log_iff (by positivity) (by positivity)];simp (disch:=positivity) only[log_div,log_mul,log_one,log_rpow]
 nlinarith only[u,v,z,b,w,i,log_two_lt_d9,h.2.2.2]
theorem L31_s4 {r i:ℕ} (hi:i<=r) (hr:2*r<=n):
   (n.choose (r-i):ℝ)<=(n.choose r:ℝ)*(2*r/(n:ℝ))^i∧(n.choose r:ℝ)<=(n.choose (r-i):ℝ)*(n:ℝ)^i:=by
 induction i with
 | zero=>simp
 | succ i ih=>
   have z:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
   let k:=r-i
   have w:1<=k:=by unfold k;omega
   have x:k<=r:=Nat.sub_le _ _;have g:=Nat.choose_succ_right_eq n (k-1);rw[Nat.sub_add_cancel w] at g;have y:=g.symm
   have a:(n.choose (k-1):ℝ)<=(n.choose k:ℝ)*(2*r/(n:ℝ)):=by
     rw[<-mul_div_assoc,le_div_iff₀ z];have u:=Nat.mul_le_mul_left (n.choose (k-1)) (show n<=2*(n-(k-1)) by omega)
     have v:=Nat.mul_le_mul_left (n.choose k) x;exact_mod_cast (show n.choose (k-1)*n<=n.choose k*(2*r) by linarith only[y,u,v])
   have b:(n.choose k:ℝ)<=(n.choose (k-1):ℝ)*n:=by
     exact_mod_cast (show n.choose k<=n.choose (k-1)*n from
       (Nat.le_mul_of_pos_right _ w).trans (y.symm.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
   obtain⟨u,v⟩:=ih (by omega);rw[<-Nat.sub_sub,pow_succ,pow_succ,<-mul_assoc,<-mul_assoc]
   exact⟨a.trans (mul_le_mul_of_nonneg_right u (by positivity)),v.trans ((mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by unfold k;ring))⟩
set_option maxHeartbeats 1400000 in
theorem L31_s5 (hn:cutoff<=n) (h:Sparse n A x) {r i:ℕ}
   (hr:r<=A) (o:2<=i) (hir:i<=r) (hia:i< A):
   let b:=i.choose 2+1100*min i (A-i)
   (A.choose i:ℝ)*(2:ℝ)^b*(n.choose (r-i):ℝ)*nu n A<=
     (n.choose r:ℝ)*powN n (-998/1000):=by
 intro b;obtain⟨B,P,_,N,Y,C,D⟩:=L31_s2 hn h
 have p:0<(n:ℝ):=by linarith
 have a:0<(A:ℝ):=by linarith
 have v (m k:ℕ):(m.choose k:ℝ)<=(m:ℝ)^k:=by exact_mod_cast Nat.choose_le_pow m k
 have lp:0< log n:=by linarith
 have t:=log_two_gt_d9;have u:=log_two_lt_d9
 have s (k j:ℝ) (e:k<=2) (f:k<=j) (g:j<=A/2) (w:0<=k):
     j*(-(9993/10000)*log n+35/100*j)<=-(k-2/1000)*log n:=by
   nlinarith only[B,e,f,lp,w.trans f,show j<=3/2*log n by linarith]
 have o':(2:ℝ)<=i:=by exact_mod_cast o
 let l:=A-i
 have hl:(1:ℝ)<=l:=by exact_mod_cast (show 1<=l by unfold l;omega)
 have il:(i:ℝ)+l=A:=by exact_mod_cast Nat.add_sub_of_le hia.le
 have be:(b:ℝ)=(i:ℝ)*(i-1)/2+1100*min (i:ℝ) l:=by
   unfold b l;simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_min,Nat.cast_choose_two,Nat.cast_ofNat]
 by_cases w:i<=l
 · have e:(i:ℝ)<=A/2:=by linarith [show (i:ℝ)<=l by exact_mod_cast w]
   have q:((A:ℝ)^i*(2:ℝ)^b*(2*A/(n:ℝ))^i*(n:ℝ))<=powN n (-998/1000):=by
     rw[powN,<-log_le_log_iff (by positivity) (by positivity)];simp (disch:=positivity) only[log_mul,log_pow,log_div,log_rpow]
     rw[min_eq_left (by exact_mod_cast w:(i:ℝ)<=l)] at be
     nlinarith only[s 2 i le_rfl o' e (by norm_num),be,Y,u,B,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) b]
   have y:nu n A<=n:=by
     rw[h.2.1,powN];exact (rpow_le_rpow_of_exponent_le P (show x<=1 by linarith [h.2.2.2])).trans_eq (rpow_one _)
   have c:(n.choose (r-i):ℝ)<=(n.choose r:ℝ)*(2*A/(n:ℝ))^i:=
     (L31_s4 hir (by omega:2*r<=n)).1.trans (by gcongr)
   have z:=v A i
   calc
     _<=(A:ℝ)^i*(2:ℝ)^b*((n.choose r:ℝ)*(2*A/(n:ℝ))^i)*n:=by
       have:=(L31_s3 hn h).1
       gcongr
     _<=_:=by linarith only[mul_le_mul_of_nonneg_left q (show (0:ℝ)<=n.choose r by positivity)]
 have e:(l:ℝ)<=A/2:=by linarith [show (l:ℝ)<=i by exact_mod_cast le_of_not_ge w]
 have q:(A:ℝ)^l*(2:ℝ)^b*(n:ℝ)^l*(2:ℝ)^(-d A)<=powN n (-998/1000):=by
   rw[powN,<-log_le_log_iff (by positivity) (by positivity)];simp (disch:=positivity) only[log_mul,log_pow,log_rpow,d,Nat.cast_choose_two]
   rw[min_eq_right (show (l:ℝ)<=i by linarith)] at be
   have r:(b:ℝ)-(A:ℝ)*(A-1)/2=(l:ℝ)*(-(A:ℝ)+l/2+1101-1/2):=by
     rw[be,<-il];ring
   have y:log A+log n+(-(A:ℝ)+l/2+1101-1/2)*log 2<=-(9993/10000)*log n+35/100*l:=by
     nlinarith only[Y,B,C,t,u,a,hl,Nat.cast_nonneg (α:=ℝ) l]
   linarith only[s 1 l (by norm_num) hl e (by norm_num),congrArg (·*log 2) r,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) l)]
 have z:=v A l;rw[Nat.choose_symm hia.le] at z;have j:=(L31_s4 (Nat.sub_le A r) N).2;rw[Nat.sub_sub_self hr] at j
 have c:=v n (r-i);unfold nu
 calc
   _<=(A:ℝ)^l*(2:ℝ)^b*(n:ℝ)^(r-i)*((n.choose r:ℝ)*(n:ℝ)^(A-r)*(2:ℝ)^(-d A)):=by gcongr
   _<=_:=by
     rw[<-show (n:ℝ)^(r-i)*(n:ℝ)^(A-r)=(n:ℝ)^l by
       rw[<-pow_add,show r-i+(A-r)=l by unfold l;omega]] at q
     linarith only[mul_le_mul_of_nonneg_left q (show (0:ℝ)<=n.choose r by positivity)]
theorem L31_s6 {α β:Type} {s:Finset α} {t:Finset β} (f:α->β)
   {w:α->ℝ} {v:β->ℝ} (u:∀b,0<=v b)
   (y:∀a∈s,f a∈t) (x:Set.InjOn f ↑s)
   (h:∀a∈s,w a<=v (f a)):
   ∑ a∈s,w a<=∑ b∈t,v b:=by
 refine (sum_le_sum h).trans ?_;rw[<-sum_image x]
 exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr y) (fun b _ _=>u b)
set_option maxHeartbeats 1800000 in
theorem L31_s7 (hn:cutoff<=n) (h:Sparse n A x) (hr:regular n A H)
   (r:ℕ) (hra:r<=A):
   let S (k:ℕ):=((univ:Block n).powersetCard k).filter fun U=>U∉H
   let w (U:Block n):=(2:ℝ)^#(pairs U∩inside H);let t:=powN n (-998/1000)
   (∑ U∈S r,w U)<=2*(n.choose r:ℝ)∧(∑ U∈S r with ¬Disjoint (pairs U) (inside H),w U)*nu n A<=#H*(2*((A:ℝ)+1)*t)*n.choose r:=by
 intro S w t;obtain⟨m,_,e,p,_,c⟩:=L31_s3 hn h;let M:=nu n A
 have mp:0<M:=by unfold M;linarith
 have tp:0< t:=pos_of_mul_pos_right p (by positivity)
 have wp U:0<=w U:=by unfold w;positivity
 induction r using Nat.strong_induction_on with
 | h r ih=>
   let I:=(range (r+1)).filter fun i=>2<=i∧i< A
   let D (U:Block n):=¬Disjoint (pairs U) (inside H);have y (U) (hu:U∈S r):#U=r:=by simp[S,mem_powersetCard] at hu;exact hu.1
   have d:(∑ U∈S r with D U,w U)*M<=#H*(2*((A:ℝ)+1)*t)*n.choose r:=by
     rw[sum_mul];let K:=(S r).filter D
     have key U (hu:U∈K):∃W∈H,#(U∩W)∈I∧∀V∈H,#(U∩V)<=#(U∩W):=by
       obtain⟨hu,hd⟩:=mem_filter.mp hu;obtain⟨a,q,hb⟩:=not_disjoint_iff.mp hd;obtain⟨V,hv,h'⟩:=mem_biUnion.mp hb
       obtain⟨W,hw,hm⟩:=exists_max_image H (fun W=>#(U∩W)) ⟨V,hv⟩
       obtain⟨d,k⟩:=mem_powersetCard.mp q;have g:=(card_le_card (subset_inter d (mem_powersetCard.mp h').1)).trans (hm V hv)
       have x:=(hr.2.1 W hw).1;have a:=y U hu;have j:=card_le_card (show U∩W⊆U from inter_subset_left)
       refine⟨W,hw,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩,hm⟩
       by_contra! hh
       have b:U∩W=U:=eq_of_subset_of_card_le inter_subset_left (by omega);have z:U∩W=W:=eq_of_subset_of_card_le inter_subset_right (by omega)
       exact (mem_filter.mp hu).2 ((b.symm.trans z).symm▸hw)
     choose! m hm using key
     let Z:=Σ _:Block n×ℕ,Block n×Block n
     let f (U:Block n):Z:=
       ⟨(m U,#(U∩m U)),U∩m U,U\m U⟩
     let J:=(H×ˢI).sigma fun v=>v.1.powersetCard v.2×ˢS (r-v.2)
     let b (i:ℕ):=(2:ℝ)^(i.choose 2+1100*min i (A-i))
     have sub U (hu:U∈K):f U∈J:=by
       obtain⟨hw,k,_⟩:=hm U hu;have o:=card_sdiff_add_card_inter U (m U);have a:=y U (mem_filter.mp hu).1;have x:=(mem_filter.mp k).2.1
       simp only[J,f,Z,mem_sigma,mem_product,hw,k,mem_powersetCard,inter_subset_right,S,mem_filter,subset_univ,true_and]
       exact⟨by omega,fun h=>by have:=(hr.2.1 _ h).1;omega⟩
     have inj:Set.InjOn f ↑K:=by
       have g (U):(f U).2.2∪(f U).2.1=U:=sdiff_union_inter _ _;intro U _ V _ h;rw[<-g U,h,g]
     let v (z:Z):=b z.1.2*w z.2.2*M
     have step U (hu:U∈K):w U*M<=v (f U):=by
       obtain⟨hw,_,u⟩:=hm U hu;have z:=L31_s1 hr hw ((y U (mem_filter.mp hu).1).le.trans hra) u;dsimp only[v,f,b,w]
       rw[<-pow_add]
       gcongr;norm_num
     have z:=L31_s6 (v:=v) f (fun z=>by unfold v b w;positivity) sub inj step
     refine z.trans ?_;rw[sum_sigma]
     refine (sum_le_sum (g:=fun _=>2*(n.choose r:ℝ)*t) ?_).trans ?_
     · rintro⟨W,i⟩ hi
       obtain⟨hw,hi⟩:=mem_product.mp hi;obtain⟨j,k,l⟩:=mem_filter.mp hi;have ir:=Nat.le_of_lt_succ (mem_range.mp j)
       rw[sum_product];dsimp only[v];rw[sum_const,nsmul_eq_mul,card_powersetCard,(hr.2.1 W hw).1,<-sum_mul,<-mul_sum]
       have g:=(ih (r-i) (by omega) (by omega)).1;have j:(A.choose i:ℝ)*b i*n.choose (r-i)*M<=(n.choose r:ℝ)*t:=L31_s5 hn h hra k ir l
       linarith only[j,mul_le_mul_of_nonneg_left g (show 0<=(A.choose i:ℝ)*b i*M by unfold b;positivity)]
     have u:(#I:ℝ)<=(A:ℝ)+1:=by
       exact_mod_cast (card_filter_le _ _).trans ((card_range _).le.trans (by omega))
     rw[sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
     linarith only[mul_le_mul_of_nonneg_left u (show 0<=(#H:ℝ)*n.choose r*t by positivity)]
   refine⟨?_,d⟩
   have z:(∑ U∈S r with D U,w U)<=(n.choose r:ℝ):=by
     apply le_of_mul_le_mul_right _ mp
     have z:(#H:ℝ)*(2*((A:ℝ)+1)*t)<=M:=by
       change M*(2*((A:ℝ)+1)*t)<=eps n/100 at c;change 1<=M at m;have hh:(#H:ℝ)<=2*M:=hr.1;change 0<2*((A:ℝ)+1)*t at p
       nlinarith only[c,e,m,hh,p]
     linarith only[d,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) (n.choose r))]
   have g:#(S r)<=n.choose r:=by
     refine (card_filter_le _ _).trans_eq ?_;simp[card_powersetCard]
   have j:(∑ U∈S r,w U)<=∑ U∈S r,(1+if D U then w U else 0):=by
     apply sum_le_sum;intro U _;split
     · simp
     next h=>simp[w,disjoint_iff_inter_eq_empty.mp (not_not.mp h:Disjoint (pairs U) (inside H))]
   rw[sum_add_distrib,<-sum_filter,sum_const,nsmul_eq_mul] at j
   linarith only[j,z,(Nat.cast_le.mpr g:(#(S r):ℝ)<=n.choose r)]
theorem L31_s8 (G:Graph n) (u v:Fin n) (w:u≠v):
   {u,v}∈absent G univ↔¬G.Adj u v:=by
 simp[absent,pairs,mem_powersetCard,card_pair w,indep,G.adj_comm]
theorem L31_s9 (G:Graph n) (U:Block n):
   indep G U↔pairs U⊆absent G univ:=by
 constructor
 · intro t V hV
   obtain⟨h,x⟩:=mem_powersetCard.mp hV
   exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,x⟩,fun a z b l=>t a (h z) b (h l)⟩
 intro h u j v y w;have x:u≠v:=w.ne
 have f:({u,v}:Block n)∈pairs U:=
   mem_powersetCard.mpr ⟨by simp[insert_subset_iff,j,y],card_pair x⟩
 exact (L31_s8 G u v x).mp (h f) w
theorem L31_s10 (Q:Fam n->Prop):
   (univ.filter (fun G:Graph n=>Q (absent G univ))).card=(((pairs (univ:Block n)).powerset).filter Q).card:=by
 refine card_bij (fun G _=>absent G univ) ?_ ?_ ?_
 · exact fun G h=>mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),(mem_filter.mp h).2⟩
 · intro G _ H _ h
   apply SimpleGraph.ext;funext u v;apply propext;by_cases w:u=v
   · subst v;simp
   apply not_iff_not.mp
   simpa only[L31_s8 G u v w,L31_s8 H u v w] using
     (show ({u,v}:Block n)∈absent G univ↔{u,v}∈absent H univ by rw[h])
 intro R hR;obtain⟨y,hQ⟩:=mem_filter.mp hR;have y':=mem_powerset.mp y
 let G:Graph n:={
   Adj:=fun u v=>u≠v∧({u,v}:Block n)∉R
   symm:=⟨fun u v h=>⟨h.1.symm,by rw[pair_comm];exact h.2⟩⟩
   loopless:=⟨fun _ h=>h.1 rfl⟩ }
 have w:absent G univ=R:=by
   ext U;by_cases z:#U=2
   · obtain⟨a,b,x,rfl⟩:=card_eq_two.mp z
     rw[L31_s8 G a b x];change (¬(a≠b∧({a,b}:Block n)∉R))↔_;simp[x]
   have q:U∈R->#U=2:=fun h=>(mem_powersetCard.mp (y' h)).2
   simp[absent,pairs,mem_powersetCard,z,mt q z]
 exact⟨G,mem_filter.mpr ⟨mem_univ _,w.symm▸hQ⟩,w⟩
theorem L31_s11 {α:Type} [Fintype α] [x:DecidableEq α] (B:Finset α) (Q:Finset α->Prop):
   probBits (fun e=>if e∈B then 1/2 else 0) Q=(#(B.powerset.filter Q):ℝ)/(2:ℝ)^#B:=by
 have hd:x=Classical.typeDecidableEq α:=Subsingleton.elim _ _;subst x;let p (e:α):ℝ:=if e∈B then 1/2 else 0;let w (R:Finset α):=allOn p R*(∏ e∈univ\R,(1-p e))
 have u:B.powerset.filter Q⊆univ.filter Q:=filter_subset_filter _ (subset_univ _);change ∑ R∈univ.filter Q,w R=_
 rw[<-sum_subset u (f:=w) (by
   intro R hR h
   have y:¬R⊆B:=by simp_all
   obtain⟨e,v,v'⟩:=Finset.not_subset.mp y;have t:allOn p R=0:=prod_eq_zero v (by simp[p,v']);simp[w,t])]
 have v (R:Finset α) (z:R∈B.powerset.filter Q):
     w R=1/(2:ℝ)^#B:=by
   have h:=mem_powerset.mp (mem_filter.mp z).1
   have g:allOn p R=∏ e∈R,(1-p e):=by
     apply prod_congr rfl;intro e a;norm_num [p,h a]
   unfold w
   rw[g,mul_comm,prod_sdiff (subset_univ R),<-prod_subset (subset_univ B)
     (fun e _ v=>by simp[p,v]),prod_congr rfl
     (show ∀e∈B,1-p e=(1:ℝ)/2 from fun e v=>by norm_num [p,v]),prod_const,div_pow,one_pow]
 rw[sum_congr rfl v,sum_const,nsmul_eq_mul]
 ring
theorem L31_s12 (H:Fam n) (y:regular n A H): #(inside H)=#H*A.choose 2:=by
 have t:(H:Set (Block n)).PairwiseDisjoint pairs:=by
   intro U j V hV x;apply disjoint_left.mpr;intro e u u';obtain⟨v,hc⟩:=mem_powersetCard.mp u;have v':=(mem_powersetCard.mp u').1
   have f:=subset_inter v v';have h:=(card_le_card f).trans (y.2.2 U j V hV x)
   omega
 unfold inside;rw[card_biUnion t]
 rw[sum_congr rfl (g:=fun _=>A.choose 2)
   (fun U z=>by rw[pairs,card_powersetCard,(y.2.1 U z).1])]
 simp
theorem L31_s13 (n A:ℕ) (B:ℝ) (h1:eps n<=1)
   (hB:0< B) (hb2:-nu n A-eps n/2<=log B)
   (hb1:log B<=-nu n A+eps n/2):
   |B-exp (-nu n A)|<=eps n*exp (-nu n A):=by
 have t:|log B- -nu n A|<=eps n/2:=abs_le.mpr ⟨by linarith,by linarith⟩
 have y:=(abs_exp_sub_one_le (t.trans (by linarith))).trans
   (show 2*|log B- -nu n A|<=eps n by linarith)
 have z:=mul_le_mul_of_nonneg_right y (exp_pos (-nu n A)).le
 rw[<-abs_of_pos (exp_pos (-nu n A)),<-abs_mul,sub_mul,<-exp_add,sub_add_cancel,exp_log hB,one_mul,abs_of_pos (exp_pos (-nu n A))] at z
 exact z
theorem L31_s14 (H:Fam n) (y:regular n A H):
   let F:=pairs (univ:Block n)\inside H;let p (e:Block n):ℝ:=if e∈F then 1/2 else 0
   let S:=((univ:Block n).powersetCard A).filter (fun U=>U∉H)
   let Q (R:Fam n):=∀U∈S,¬pairs U\inside H⊆R
   pr n (fun G=>family A G=H)=(2:ℝ)^(-(#H:ℝ)*d A)*probBits p Q:=by
 intro F p S Q;let B:=pairs (univ:Block n);let D:=inside H;let P (R:Fam n):=D⊆R∧∀U∈S,¬pairs U⊆R
 have x:D⊆B:=biUnion_subset.mpr fun _ _=>powersetCard_mono (subset_univ _)
 have g:(fun G:Graph n=>family A G=H)=(fun G=>P (absent G univ)):=by
   funext G;apply propext
   have a:∀U∈H,#U=A:=fun U h=>(y.2.1 U h).1
   simp only[P,D,inside,biUnion_subset,S,family,Finset.ext_iff,mem_filter,L31_s9,mem_powersetCard,subset_univ,mem_univ,true_and]
   grind
 let :DecidablePred P:=fun a=>Classical.propDecidable (P a)
 let :DecidablePred Q:=fun a=>Classical.propDecidable (Q a)
 have e:#(B.powerset.filter P)=#(F.powerset.filter Q):=by
   refine card_bij (fun R _=>R\D) ?_ ?_ ?_
   · simp only[P,Q,F,mem_filter,mem_powerset,Finset.subset_iff,Finset.mem_sdiff]
     grind
   · intro R v T j w
     rw[<-sdiff_union_of_subset (mem_filter.mp v).2.1,w,sdiff_union_of_subset (mem_filter.mp j).2.1]
   intro R v;refine⟨R∪D,?_,?_⟩
   all_goals
     simp only[P,Q,S,F,D,B,mem_filter,mem_powerset,Finset.ext_iff,Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union] at x v ⊢
     grind
 have u:=L31_s10 (n:=n) (fun _=>True)
 simp only[filter_true,card_univ,card_powerset] at u
 have b:#B=#F+#H*A.choose 2:=by
   change #B=#(B\D)+_;rw[card_sdiff_of_subset x,<-L31_s12 H y];exact (Nat.sub_add_cancel (card_le_card x)).symm
 rw[g,pr,L31_s10 P,u];change (#(B.powerset.filter P):ℝ)/↑(2^#B:ℕ)=_;unfold p d
 rw[e,b,L31_s11,neg_mul,<-Nat.cast_mul,rpow_neg (by norm_num:(0:ℝ)<=2),rpow_natCast]
 push_cast;rw[pow_add]
 ring
theorem L31_s15 (u:cutoff<=n) (h:Sparse n A x) (w:regular n A H):
   let S:=((univ:Block n).powersetCard A).filter (fun U=>U∉H)
   (∑ U∈S with ¬Disjoint (pairs U) (inside H),(2:ℝ)^(-(#(pairs U\inside H):ℝ)))<=#H*(2*((A:ℝ)+1)*powN n (-998/1000)):=by
 intro S
 let K:=S.filter fun U=>¬Disjoint (pairs U) (inside H)
 have e (U) (v:U∈K):(2:ℝ)^(-(#(pairs U\inside H):ℝ))=(2:ℝ)^(-d A)*(2:ℝ)^#(pairs U∩inside H):=by
   have z:=(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp v).1).1).2;have a:=card_sdiff_add_card_inter (pairs U) (inside H)
   rw[show #(pairs U)=A.choose 2 by rw[pairs,card_powersetCard,z]] at a
   rw[<-rpow_natCast,<-rpow_add (by norm_num:(0:ℝ)<2)]
   congr 1;unfold d;rw[<-a,Nat.cast_add]
   ring
 rw[sum_congr rfl e,<-mul_sum];have j:=(L31_s7 u h w A le_rfl).2;dsimp only[nu] at j
 have p:0<(n.choose A:ℝ):=by
   have:=(L31_s2 u h).2.2.2.1;exact_mod_cast Nat.choose_pos (by omega:A<=n)
 apply le_of_mul_le_mul_right _ p;rw[mul_comm ((2:ℝ)^(-d A)),mul_assoc,mul_comm ((2:ℝ)^(-d A))];exact j
theorem L31_s16 {α:Type} [Fintype α] (p:α->ℝ) (u:∀e,0<=p e∧p e<1)
   (Q:Finset α->Prop):
   (Q ∅->0< probBits p Q)∧∀P:Finset α->Prop,(∀R,Q R->P R)->probBits p Q<=probBits p P:=by
 have v (R:Finset α):0<=allOn p R*(∏ e∈univ\R,(1-p e)):=
   mul_nonneg (prod_nonneg fun e _=>(u e).1) (prod_nonneg fun e _=>sub_nonneg.mpr (u e).2.le)
 constructor
 · intro h
   exact sum_pos' (fun R _=>v R) ⟨∅,mem_filter.mpr ⟨mem_univ _,h⟩,mul_pos (by simp[allOn]) (prod_pos fun e _=>sub_pos.mpr (u e).2)⟩
 intro P h
 exact sum_le_sum_of_subset_of_nonneg
   (fun R w=>mem_filter.mpr ⟨mem_univ _,h R (mem_filter.mp w).2⟩) (fun R _ _=>v R)
theorem L31_s17 {α:Type} (p:α->ℝ) (u:∀e,0<=p e∧p e<1)
   {U V:Finset α} (v:U⊆V):allOn p V<=allOn p U:=by
 unfold allOn;rw[<-prod_sdiff v]
 exact mul_le_of_le_one_left (prod_nonneg fun i _=>(u i).1)
   (prod_le_one (fun i _=>(u i).1) (fun i _=>(u i).2.le))
set_option maxHeartbeats 1500000 in
theorem L31_s18 {α β:Type} [Fintype α] [l:DecidableEq α] [DecidableEq β] (p:α->ℝ) (c:∀e,0<=p e∧p e<1)
   (s:Finset β) (E:β->Finset α) (k:NoHits)
   (h:∀U∈s,allOn p (E U)<1)
   (hc:∀U∈s,(∑ V∈s with ¬Disjoint (E U) (E V),allOn p (E V))<=1/4):
   let B:=probBits p (fun R=>∀U∈s,¬E U⊆R)
   let a:=∑ U∈s,allOn p (E U)
   0< B∧-a-2*(∑ U∈s,(allOn p (E U))^2)<=log B∧∀T:ℝ,(∀U∈s,(∑ V∈s with U≠V∧¬Disjoint (E U) (E V),allOn p (E V\E U))<=T)->log B<=-a+2*a*T:=by
 have hdi:l=Classical.typeDecidableEq α:=Subsingleton.elim _ _;subst l;intro B a
 have q U (m:U∈s):(E U).Nonempty:=by
   by_contra! a
   simpa [allOn,a] using h U m
 let f (i:Fin #s):=(s.equivFin.symm i).val;have d i:f i∈s:=(s.equivFin.symm i).property
 have z (w:β->ℝ):(∑ i,w (f i))=∑ U∈s,w U:=
   (s.equivFin.symm.sum_comp (fun U:↥s=>w U.val)).trans (s.sum_attach w)
 let G i:=E (f i)
 have b i:0<=allOn p (G i):=prod_nonneg fun e _=>(c e).1
 have he:probBits p (avoids G)=B:=by
   unfold B;congr 1;funext R;apply propext;constructor
   · intro t U m
     simpa [G,f] using t (s.equivFin ⟨U,m⟩)
   exact fun t i=>t _ (d i)
 have hb i:(∑ j∈univ with ¬Disjoint (G i) (G j),allOn p (G j))<=1/4:=by
   have t:=hc _ (d i);rw[sum_filter,<-z] at t;rw[sum_filter];exact t
 have r:=k α p c _ G (fun i=>q _ (d i)) (1/4) (by norm_num) le_rfl hb
 have v:(∑ i,allOn p (G i))=a:=z (fun U=>allOn p (E U))
 have v':(∑ i,(allOn p (G i))^2)=∑ U∈s,(allOn p (E U))^2:=
   z (fun U=>(allOn p (E U))^2)
 refine⟨(L31_s16 p c _).1 ?_,?_,?_⟩
 · intro U m t
   exact (q U m).ne_empty (subset_empty.mp t)
 · simpa only[sum_empty,add_zero,sub_zero,v,v',he] using r.2 ∅ (by simp)
 intro T ht
 let J:=univ.filter (fun x:Fin #s×Fin #s=>
   x.1< x.2∧¬Disjoint (G x.1) (G x.2))
 let g (x:Fin #s×Fin #s):=
   allOn p (G x.1∪G x.2)-allOn p (G x.1)*allOn p (G x.2)
 have j:(∑ x∈J,g x)<=a*T:=by
   unfold J;rw[sum_filter,<-univ_product_univ,sum_product,<-v,sum_mul];apply sum_le_sum;intro i _;have y:=ht _ (d i)
   rw[sum_filter,<-z] at y;refine le_trans ?_ (mul_le_mul_of_nonneg_left y (b i));rw[mul_sum];apply sum_le_sum
   intro j _;dsimp only;split
   next h=>
     have n:f i≠f j:=fun t=>h.1.ne (s.equivFin.symm.injective (Subtype.ext t))
     rw[if_pos (And.intro n h.2)];refine (sub_le_self _ (mul_nonneg (b i) (b j))).trans_eq ?_;change allOn p (G i∪G j)=allOn p (G i)*allOn p (G j\G i)
     simp only[allOn,<-prod_union Finset.disjoint_sdiff,union_sdiff_self_eq_union]
   apply mul_nonneg (b i);split
   · exact prod_nonneg fun e _=>(c e).1
   exact le_rfl
 have u:log B<=-a+(∑ x∈J,g x)/(1-2*(1/4)):=by
   rw[<-he,<-v];exact r.1
 rw[show (1:ℝ)-2*(1/4)=1/2 by norm_num] at u
 linarith only[u,j]
set_option maxHeartbeats 1600000 in
theorem L31_s19 (hn:cutoff<=n) (h:Sparse n A x) (avd:NoHits) (hr:regular n A H):
   let F:=pairs (univ:Block n)\inside H;let p (e:Block n):ℝ:=if e∈F then 1/2 else 0
   let S:=((univ:Block n).powersetCard A).filter (fun U=>U∉H)
   let B:=probBits p fun R=>∀U∈S,¬pairs U\inside H⊆R
   |B-exp (-nu n A)|<=eps n*exp (-nu n A):=by
 intro F p S B;let T:=(univ:Block n).powersetCard A;let E (U:Block n):=pairs U\inside H;let w U:=allOn p (E U)
 let M:=nu n A;let q:=(2:ℝ)^(-d A);let t:=2*((A:ℝ)+1)*powN n (-998/1000);let C (U:Block n):=Disjoint (pairs U) (inside H)
 let c:=S.filter C
 let b:=S.filter fun U=>¬C U
 have hp e:0<=p e∧p e<1:=by unfold p;split <;> norm_num
 have wp U:0<=w U:=prod_nonneg fun e _=>(hp e).1
 have qp:0<=q:=by unfold q;positivity
 have cs:c⊆S:=filter_subset _ _;have st:S⊆T:=filter_subset _ _;have u (U) (hu:U∈S):#U=A:=(mem_powersetCard.mp (st hu)).2
 have hs (g:Block n->ℝ):(∑ U∈c,g U)+(∑ U∈b,g U)=∑ U∈S,g U:=
   sum_filter_add_sum_filter_not S C g
 obtain⟨m,e,f,a,j,k⟩:=L31_s3 hn h;change 1<=M at m;change 0< t at a;change q<=t at j;change M*t<=eps n/100 at k
 have r:t<=M*t:=by nlinarith only[m,a]
 have z (U) (D:Fam n) (hd:D⊆E U):allOn p D=(2:ℝ)^(-(#D:ℝ)):=by
   have g (e) (he:e∈D):p e=1/2:=if_pos
     (sdiff_subset_sdiff (powersetCard_mono (subset_univ U)) (Subset.refl _) (hd he))
   rw[allOn,prod_congr rfl g,prod_const,rpow_neg (by norm_num:(0:ℝ)<=2),rpow_natCast,one_div,inv_pow]
 have z' U:w U=(2:ℝ)^(-(#(E U):ℝ)):=z U _ (Subset.refl _)
 have zc U (hu:U∈c):E U=pairs U:=
   sdiff_eq_self_of_disjoint (mem_filter.mp hu).2
 have wc U (hu:U∈c):w U=q:=by
   simp only[z',zc U hu,pairs,card_powersetCard,u U (cs hu),q,d]
 have wb:(∑ U∈b,w U)<=2*M*t:=by
   rw[sum_congr rfl (fun U (_:U∈b)=>z' U)]
   exact (L31_s15 hn h hr).trans (mul_le_mul_of_nonneg_right hr.1 a.le)
 have v:(∑ _U∈T,q)=M:=by simp[T,card_powersetCard,M,nu,q]
 have wa:(∑ U∈c,w U)<=M:=by
   rw[sum_congr rfl wc]
   exact (sum_le_sum_of_subset_of_nonneg (Subset.trans cs st) (fun _ _ _=>qp)).trans_eq v
 have wd:M-4*M*t<=∑ U∈c,w U:=by
   have x:(∑ _U∈b,q)<=2*M*t:=by
     refine le_trans (sum_le_sum ?_) wb;intro U hu;rw[z'];have d:=card_le_card (show E U⊆pairs U from sdiff_subset)
     rw[pairs,card_powersetCard,u _ (mem_filter.mp hu).1] at d;exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.cast_le.mpr d))
   have y:(∑ _U∈T with _U∈H,q)<=2*M*t:=by
     rw[sum_const,nsmul_eq_mul]
     have l:T.filter (fun U=>U∈H)⊆H:=fun _ hu=>(mem_filter.mp hu).2
     exact mul_le_mul ((Nat.cast_le.mpr (card_le_card l)).trans hr.1) j qp (by linarith only[m])
   have l:(∑ _U∈T with _U∈H,q)+(∑ _U∈S,q)=M:=
     (sum_filter_add_sum_filter_not T (fun U=>U∈H) (fun _=>q)).trans v
   rw[sum_congr rfl wc]
   linarith only[x,y,l,hs (fun _=>q)]
 have small U (hu:U∈S):w U<1:=by
   by_cases y:C U
   · rw[wc _ (mem_filter.mpr ⟨hu,y⟩)]
     linarith only[j,k,r,f]
   have x:U∈b:=mem_filter.mpr ⟨hu,y⟩
   linarith only[k,f,wb,single_le_sum (f:=w) (fun V _=>wp V) x]
 have loc U (hu:U∈S):
     (∑ V∈c with U≠V∧¬Disjoint (E U) (E V),allOn p (E V\E U))<=t:=by
   have y:regular n A {U}:=by
     simp[regular,u U hu];change 1<=2*M∧_;exact⟨by linarith only[m],(card_filter_le _ _).trans (by simp)⟩
   have l:=L31_s15 hn h y;dsimp only at l;rw[card_singleton,Nat.cast_one,one_mul,show inside {U}=pairs U by simp[inside]] at l
   let K:=c.filter (fun V=>U≠V∧¬Disjoint (E U) (E V))
   have o:K⊆(T.filter (fun V=>V∉({U}:Fam n))).filter
       (fun V=>¬Disjoint (pairs V) (pairs U)):=by
     simp only[K,Finset.subset_iff,mem_filter,mem_singleton]
     exact fun V ⟨hv,z,d⟩=>⟨⟨st (cs hv),Ne.symm z⟩,fun g=>
       d (g.symm.mono sdiff_subset sdiff_subset)⟩
   refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fun V=>(2:ℝ)^(-(#(pairs V\pairs U):ℝ))) o (fun V _ _=>by positivity)).trans l)
   apply sum_le_sum;intro V hv;rw[z V _ sdiff_subset,zc V (mem_filter.mp hv).1]
   exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.cast_le.mpr
     (card_le_card (sdiff_subset_sdiff (Subset.refl _) sdiff_subset))))
 have near U (hu:U∈S):(∑ V∈S with ¬Disjoint (E U) (E V),w V)<=1/4:=by
   rw[sum_filter,<-hs]
   have y:(∑ V∈b,if ¬Disjoint (E U) (E V) then w V else 0)<=2*M*t:=by
     refine le_trans (sum_le_sum ?_) wb;intro V _
     split <;> first | exact le_rfl | exact wp V
   have j':(∑ V∈c,if ¬Disjoint (E U) (E V) then w V else 0)<=t+t:=by
     have z:=loc U hu;rw[sum_filter] at z
     have x:(∑ V∈c,if U=V then t else 0)<=t:=by
       rw[sum_ite_eq]
       split <;> linarith only[a]
     refine le_trans ?_ (add_le_add x z);rw[<-sum_add_distrib];apply sum_le_sum;intro V hv;have g:w V<=allOn p (E V\E U):=L31_s17 p hp sdiff_subset
     split_ifs <;> first | linarith only[a,g,j,wc V hv,wp V] | tauto
   linarith only[y,j',r,k,f]
 have full:=L31_s18 p hp S E avd small near
 have clean:=L31_s18 p hp c E avd (fun U hu=>small U (cs hu)) (by
   intro U hu;simp only[sum_filter];have j:=near U (cs hu);rw[sum_filter] at j;refine le_trans (sum_le_sum_of_subset_of_nonneg cs ?_) j
   intro V _ _
   split <;> first | exact le_rfl | exact wp V)
 apply L31_s13 n A _ f full.1
 · have g:(∑ V∈c,(w V)^2)<=t*M:=by
     refine le_trans ?_ (mul_le_mul_of_nonneg_left wa a.le);rw[mul_sum]
     exact sum_le_sum fun V hv=>by nlinarith only[wp V,wc V hv,j]
   have l:(∑ V∈b,(w V)^2)<=2*M*t:=by
     refine le_trans (sum_le_sum ?_) wb;intro V hv;rw[sq];exact mul_le_of_le_one_right (wp V) (small V (mem_filter.mp hv).1).le
   refine le_trans ?_ full.2.1;change-M-eps n/2<=-(∑ U∈S,w U)-2*∑ U∈S,(w U)^2
   rw[<-hs w,<-hs (fun U=>(w U)^2)]
   linarith only[wa,wb,g,l,k,e]
 have y:=clean.2.2 t (fun U hu=>loc U (cs hu))
 have z:=(L31_s16 p hp (fun R=>∀U∈S,¬E U⊆R)).2
   (fun R=>∀U∈c,¬E U⊆R) (fun R h U hu=>h U (cs hu))
 refine ((log_le_log full.1 z).trans y).trans ?_;change-(∑ V∈c,w V)+2*(∑ V∈c,w V)*t<=-M+eps n/2
 linarith only[wd,mul_le_mul_of_nonneg_right wa a.le,k,e]
end
theorem L31 (hn : cutoff ≤ n) (h : Sparse n A x) (avd : NoHits) : PoissonLaw n A := by
 intro H hr;dsimp only
 rw[L31_s14 H hr,mul_comm ((2:ℝ)^_),←sub_mul,abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^(-(H.card:ℝ)*d A)),←mul_assoc]
 exact mul_le_mul_of_nonneg_right (L31_s19 hn h avd hr) (by positivity)
theorem L32_aux2 (u : ℝ) (hu : 0 ≤ u) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.exp (-u) * u^j / j.factorial) ≤ 1 := by
  simp only [mul_div_assoc,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hu m) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
section
open Finset Real Function
lemma L32_s1(u:ℝ)(a:0<=u):
  1-exp (-u/4)<=∑j∈range (⌊2*u⌋₊+1),exp (-u)*u^j/j.factorial:=by
 let f v (j:ℕ):=exp (-v)*v^j/j.factorial
 have e v:HasSum (f v) 1:=by
  have h:=(NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) v).mul_left (exp (-v));rw[←exp_eq_exp_ℝ,←exp_add,neg_add_cancel,exp_zero]at h
  apply h.congr_fun;intro j;rw[NormedSpace.expSeries_apply_eq,smul_eq_mul];unfold f;ring
 let s:=range (⌊2*u⌋₊+1);have h:=(e u).sub ((e (2*u)).mul_left (exp (-u/4)));rw[mul_one]at h
 let g j:=if j∈s then f u j else 0;have b:HasSum g (∑j∈s,g j):=hasSum_sum_of_ne_finset_zero fun j hj=>if_neg hj
 simp[g]at b;refine hasSum_le ?_ h b;intro j;split
 · apply sub_le_self;unfold f;positivity
 next hj=>
  have b:2*u<j:=by simp[s]at hj;exact Nat.lt_of_floor_lt hj
  have c:exp (-u)<=exp (-u/4)*exp (-(2*u))*2^j:=by
   rw[←exp_add,←exp_log (by positivity:0<(2:ℝ)^j),log_pow,←exp_add,exp_le_exp]
   nlinarith[log_two_gt_d9]
  simp only[f,sub_nonpos,mul_pow,←mul_div_assoc,←mul_assoc];gcongr
set_option maxHeartbeats 1000000 in
lemma L32_s2(hn:cutoff<=n)(h:Sparse n A x):
 let u:=nu n A;let m:ℝ:=samples n A;let q:=(A:ℝ)^2/n;let z:=powN n (-1/1000)
 2<=(n:ℝ)∧0<u∧exp (-u/4)<=z∧z*1000<=err n∧
 m*(1100*m*q)^1100<=2*z∧m*(m*q^2)<=z∧
 m*(m*q)<=2*z*(u*powN n (-2/1000)):=by
 intro u m q z;let w:=log n
 have H (i:ℕ) (e:80<=i) (j:(fun m:ℕ=>2^m)^[5] i<=n):∃v:ℕ,10^20<=v∧2^v<=n:=by
  refine⟨2^i,le_trans (b:=2^80) (by norm_num) (Nat.pow_le_pow_right (by decide) e),?_⟩
  iterate 3 refine le_trans Nat.lt_two_pow_self.le ?_
  exact j
 obtain⟨v,hv,hj⟩:=H 10000 (by decide) hn;clear hn H
 have a:(2:ℝ)<=n:=by have:=Nat.lt_two_pow_self.le.trans hj;norm_cast;omega
 have p:0<(n:ℝ):=by linarith
 have o:1<=(n:ℝ):=by linarith
 have l:10^19<=w:=by
  have c:=log_le_log (by positivity) (by exact_mod_cast hj:(2:ℝ)^v<=n);rw[log_pow]at c;unfold w
  nlinarith[log_two_gt_d9,show (10:ℝ)^20<=v by exact_mod_cast hv]
 let t:=powN n (1/1000)
 have d:2200*(A:ℝ)^2<=t∧1000*w<=t:=by
  have b:1<=L n∧L n<=2*w:=by
   unfold L w;have j:0<log 2:=by positivity
   rw[le_div_iff₀ j,div_le_iff₀ j];unfold w at l;constructor<;>nlinarith[log_two_gt_d9,log_two_lt_d9]
  have e:=(abs_le.mp h.1).2;unfold g at e;have:=log_nonneg b.1
  have f:(A:ℝ)<=5*w:=by linarith[show 0<=2*log (L n)/log 2 by positivity]
  have c:55000*w^2<=t:=by
   unfold t powN;rw[rpow_def_of_pos p];have:=log_nonneg o;refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity) 3)
   norm_num[Nat.factorial];unfold w at l;nlinarith only[l,sq_nonneg (log n)]
  constructor<;>nlinarith only[l,c,f,Nat.cast_nonneg (α:=ℝ) A]
 have D:u=powN n x:=h.2.1;have tu:t<=u:=by rw[D];unfold t powN;gcongr;linarith[h.2.2.1]
 have hu:0<u:=by linarith
 have hm:m<=2*u:=Nat.floor_le (by positivity);have hz:z*t=1:=by unfold z t powN;rw[←rpow_add p];norm_num
 have z0:0<z:=by unfold z powN;positivity
 refine⟨a,hu,?_,?_,?_⟩
 · unfold z powN;rw[rpow_def_of_pos p,exp_le_exp];change -u/4<=w*_;linarith
 · unfold err;rw[le_min_iff,le_div_iff₀ (by norm_num:(0:ℝ)<100),le_div_iff₀ (show 0<w by linarith)]
   constructor<;>nlinarith[d.2]
 let b:=powN n (-3/1000)
 have B:1100*m*q<=b:=by
  unfold q;rw[←mul_div_assoc,div_le_iff₀ p]
  have c:u*t<=b*n:=by
   rw[D];unfold t b powN;rw[←rpow_add p,←rpow_add_one p.ne'];gcongr 1;linarith[h.2.2.2]
  nlinarith only[hm,d.1,hu,c,sq_nonneg (A:ℝ)]
 have M:m<=2*n:=by refine hm.trans ?_;rw[D];gcongr;exact rpow_le_self_of_one_le o (by linarith[h.2.2.2])
 have mq:m*q<=b:=by nlinarith[show 0<=m*q by positivity]
 refine⟨?_,?_,?_⟩
 · trans 2*(n:ℝ)*b^1100;· gcongr
   rw[mul_assoc,mul_comm (n:ℝ)];gcongr 1;unfold b z powN
   rw[←rpow_mul_natCast p.le,←rpow_add_one p.ne'];gcongr;norm_num
 · rw[←mul_assoc,←sq,←mul_pow];trans b^2;· gcongr
   unfold b z powN;rw[←rpow_mul_natCast p.le];gcongr;norm_num
 · trans 2*u*b;· gcongr
   rw[show b=z*powN n (-2/1000) by unfold b z powN;rw[←rpow_add p];norm_num]
   linarith
lemma L32_s3{s:Finset X}{Q:X->Prop}
 (t:Finset Z) (P:Z->X->Prop) {b:ℝ}
 (h:∀x∈s,Q x->∃i∈t,P i x)
 (u:∀i∈t,num s (P i)<=b):num s Q<=#t*b:=by
 have e:s.filter Q⊆t.biUnion (fun i=>s.filter (P i)):=by grind
 trans ∑i∈t,num s (P i)
 · unfold num;exact_mod_cast (card_le_card e).trans card_biUnion_le
 · simpa using sum_le_sum u
open Nat
variable(a:2<=(n:ℝ))(c:0<(n.choose A:ℝ))(d:k=1∨k=2)
include a c d
lemma L32_s4(U:Block n)(h:#U=A):
 num (powersetCard A (univ:Block n)) (fun V=>k<=#(U∩V))<=
 (n.choose A:ℝ)*((A:ℝ)^2/n)^k:=by
 refine (L32_s3 (U.powersetCard k) (fun T V=>T⊆V)
   (b:=((n-k).choose (A-k):ℝ)) ?_ ?_).trans ?_
 · intro V _ hv;obtain⟨T,t,r⟩:=le_card_iff_exists_subset_card.mp hv
   exact⟨T,by grind⟩
 · intro T ht;obtain⟨t,r⟩:=mem_powersetCard.mp ht;have E:=card_filter_powersetCard_subset _ _ _ (subset_univ T) ((card_le_card t).trans_eq h)
   simp[r]at E;unfold num;rw[cast_le,←E];apply card_le_card;grind
 rw[card_powersetCard,h,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
 have cn:0<(n.choose k:ℝ):=by norm_cast at a ⊢;exact choose_pos (by omega)
 by_cases ka:k<=A
 · apply le_of_mul_le_mul_left _ cn;rw[←mul_assoc,mul_left_comm,←cast_mul,←choose_mul ka,cast_mul]
   suffices (A.choose k:ℝ)^2*n^k<=((A:ℝ)^2)^k*n.choose k by
    linarith only[mul_le_mul_of_nonneg_left this c.le]
   rcases d with rfl|rfl
   · simp
   simp only[cast_choose_two];have y:2<=(A:ℝ):=by exact_mod_cast ka
   nlinarith only[a,y,sq_nonneg ((A:ℝ)*n),show 0<=(A:ℝ)^4*n by positivity,show ((A:ℝ)-1)^2<=(A:ℝ)^2 by nlinarith]
 simp[choose_eq_zero_of_lt (not_le.mp ka)];positivity
abbrev L32_s5(n A:ℕ):=Fin (samples n A)->Block n
variable{m:ℕ}
lemma L32_s6(i j:Fin (samples n A))(ij:i≠j)
 (P:L32_s5 n A->Prop)
 (hp:∀f U,P (update f j U)->P f):
 num (seqSpace n A) (fun f=>P f∧k<=#(f i∩f j))<=
 ((A:ℝ)^2/n)^k*num (seqSpace n A) P:=by
 let W:=powersetCard A (univ:Block n);let s:=seqSpace n A;let t:=s×ˢW;let g (p:L32_s5 n A×Block n):=(update p.1 j p.2,p.1 j)
 have hg (p) (h:p∈t):g p∈t:=by
  simp[t,s,W,g,seqSpace]at h ⊢;grind[update_of_ne,update_self]
 have e (p) (_:p∈t):g (g p)=p:=by simp[g,update_idem]
 let Q f:=P f∧k<=#(f i∩f j);let F f:=@ite ℝ (Q f) (propDecidable _) 1 0
 have H:∑p∈t,F p.1=∑p∈t,F (g p).1:=
  sum_nbij' g g hg hg e e fun p h=>by rw[e _ h]
 simp[t,sum_product,←mul_sum]at H
 have X:(n.choose A:ℝ)*num s Q=∑f∈s,num W (fun V=>Q (update f j V)):=by
  simpa[W,L7,F,g]using H
 apply le_of_mul_le_mul_left _ c;rw[X,←mul_assoc,L7,mul_sum];apply sum_le_sum;intro f hf
 by_cases b:P f
 · rw[if_pos b,mul_one];refine le_trans ?_ (L32_s4 a c d (f i) ((mem_filter.mp hf).2 i))
   simp[num,Q];apply card_le_card;grind[update_of_ne,update_self]
 rw[if_neg b,mul_zero,L7];apply le_of_eq;apply sum_eq_zero;grind
def L32_s7(k r:ℕ)(f:Fin m->Block n)(a:Fin m):=
 ∀t:Finset (Fin m),a∈t->#t<=r->
   ∃i∈t,∃j∉t,k<=#(f i∩f j)
lemma L32_s8(r:ℕ)(Q:L32_s5 n A->Prop)(z:ℝ)
 (b:∀f,Q f->z<=num univ (L32_s7 k r f)):
 mass (seqSpace n A) Q*z<=(samples n A:ℝ)*(r*(samples n A:ℝ)*((A:ℝ)^2/n)^k)^r:=by
 let s:=seqSpace n A;let M:ℝ:=samples n A;let q:=((A:ℝ)^2/n)^k
 let B u (f:L32_s5 n A):=L32_s7 k r f u
 have E:num s Q*z<=∑u,num s (B u):=by
  simp_rw[L7]at b ⊢;rw[sum_mul,sum_comm (s:=univ)];apply sum_le_sum;intro f hf;split
  next h=>simpa using b f h
  rw[zero_mul];apply sum_nonneg;grind
 unfold mass;rw[div_mul_eq_mul_div];apply div_le_of_le_mul₀ (by positivity) (by positivity)
 refine E.trans ((sum_le_sum (g:=fun _=>(r*M*q)^r*#s) ?_).trans_eq ?_)
 · intro u _
   have aux (l:ℕ) (t:Finset _) (ut:u∈t) (ht:#t+l<=r+1)
     (P:L32_s5 n A->Prop)
     (hp:∀j∉t,∀f U,P (update f j U)->P f):
     num s (fun f=>P f∧B u f)<=(r*M*q)^l*num s P:=by
    induction l generalizing t P with
    | zero=>simp[num];apply card_le_card;grind
    | succ l ih=>
     refine (L32_s3 (t×ˢ(univ\t)) (fun v f=>(P f∧k<=#(f v.1∩f v.2))∧B u f)
       (b:=(r*M*q)^l*(q*num s P)) ?_ ?_).trans ?_
     · rintro f _ ⟨p,e⟩;obtain⟨i,_,j,_⟩:=e t ut (by omega);exact⟨(i,j),by grind⟩
     · intro v hv;simp at hv;refine (ih (insert v.2 t) (by grind) (by grind) _ ?_).trans ?_
       · grind[update_of_ne]
       gcongr 1;exact L32_s6 a c d _ _ (by grind) P (hp _ hv.2)
     rw[card_product,cast_mul]
     have v:=card_le_univ (univ\t);rw[Fintype.card_fin]at v
     have:#t<=r:=by omega
     trans r*M*((r*M*q)^l*(q*num s P));· unfold M num;gcongr
     apply le_of_eq;ring
   simpa[num]using aux r {u} (by simp) (by grind) (fun _=>True) (by simp)
 · simp[M,q,s,mul_assoc]
omit a c d
lemma L32_s9(f:Fin m->Block n)(j r:ℕ):
 num (pref f j) (fun U=>r<#(component (pref f j) U))<=
 num univ (L32_s7 1 r f):=by
 apply cast_le.mpr;refine le_trans (card_le_card (t:=(univ.filter (L32_s7 1 r f)).image f) ?_) card_image_le;intro U hu
 simp only[mem_filter]at hu;obtain⟨h,c⟩:=hu;obtain⟨a,_,rfl⟩:=mem_image.mp h
 refine mem_image_of_mem _ ?_;simp;intro t a0 tr
 by_contra! e
 apply c.not_ge;refine (card_le_card ?_).trans ((Finset.card_image_le (f:=f)).trans tr);intro V hv;have p:=(mem_filter.mp hv).2;clear hv
 simp only[lt_one_iff,Finset.card_eq_zero,←disjoint_iff_inter_eq_empty]at e
 induction p<;>grind[pref]
lemma L32_s10(s:Finset X)(hs:s.Nonempty)(P B C D:X->Prop)
 (h:∀f∈s,¬B f->¬C f->¬D f->P f):
 1-(mass s B+ mass s C+ mass s D)<=mass s P:=by
 have e:s⊆s.filter P∪(s.filter B∪s.filter C∪s.filter D):=by grind
 unfold mass num;have:=card_pos.mpr hs
 rw[sub_le_iff_le_add,←add_div,←add_div,←add_div,le_div_iff₀ (by positivity),one_mul];norm_cast
 have:=card_le_card e;grind[card_union_le]
theorem L32 (hn : cutoff ≤ n) (h : Sparse n A x) :
    mix n A (typical n A) ≥ 1-err n/16 := by
 let s:=seqSpace n A;let t:=nu n A*powN n (-2/1000);obtain⟨a,u,e,g,p,v,w⟩:=L32_s2 hn h;clear hn
 have tz:0<t:=by unfold t powN;positivity
 have c:0<(n.choose A:ℝ):=pos_of_mul_pos_left u (by positivity)
 have b:0<#(powersetCard A (univ:Block n)):=by norm_cast at c;simpa
 obtain⟨U,hU⟩:=card_pos.mp b;have hs:s.Nonempty:=⟨fun _=>U,by simp[s,seqSpace,(mem_powersetCard.mp hU).2]⟩
 let y:=1-err n/32;have yy:0<=y:=by unfold y;linarith[show err n<=1/100 from min_le_left _ _]
 have E:1-err n/16<=y*y:=by unfold y;linarith only[sq_nonneg (err n)]
 unfold mix;refine (E.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (L32_s1 _ u.le)) yy)).trans ?_
 · unfold y;linarith[L11 n]
 rw[sum_mul];apply sum_le_sum;intro j _;gcongr 1
 let B r (f:L32_s5 n A):=num (pref f j) (fun U=>r<#(component (pref f j) U))
 let C (f:L32_s5 n A):=∃i l,i≠l∧2<=#(f i∩f l)
 have m:=L32_s8 a c (.inl rfl) 1100 (fun f=>1<=B 1100 f) 1 (fun f h=>h.trans (L32_s9 f j _))
 have l:=L32_s8 a c (.inr rfl) 1 C 1 (by
   rintro f ⟨i,l,ne,b⟩;simp[num];refine⟨i,?_⟩;simp;intro t hi ht
   exact⟨i,hi,l,fun h=>ne (card_le_one.mp ht _ hi _ h),b⟩)
 have k:=L32_s8 a c (.inl rfl) 1 (fun f=>t<=B 1 f) t (fun f h=>h.trans (L32_s9 f j _))
 simp at m l k
 refine le_trans ?_ (L32_s10 s hs _ (fun f=>1<=B 1100 f) C (fun f=>t<=B 1 f) ?_)
 · unfold y s;linarith only[m.trans p,l.trans v,le_of_mul_le_mul_right (k.trans w) tz,g,L11 n]
 intro f hf hb hc hd;refine⟨⟨?_,?_,?_⟩,(not_le.mp hd).le⟩
 · refine le_trans ?_ (floor_le (by positivity));norm_cast;exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
 · intro U hU;obtain⟨i,hi,rfl⟩:=mem_image.mp hU;refine⟨(mem_filter.mp hf).2 i,le_of_not_gt fun e=>hb ?_⟩
   clear * - hi e;simp[B,num];exact⟨f i,by grind[pref]⟩
 unfold C at hc;clear * - hc;grind[pref]
end
theorem L33_aux0 {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    num s P = ((s.filter P).card : ℝ) := by
  unfold num
  congr 2
  ext; simp
theorem L33_aux0a (P : Graph n → Prop) :
    pr n P = mass Finset.univ P := by
  simp [pr,mass,num]
theorem L33_aux1 (m j : ℕ) (hj : j ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < j)).card = j := by
  refine (Finset.card_bij (fun i _ => i.val)
    (t := Finset.range j) ?_ ?_ ?_).trans (Finset.card_range j)
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ i' _ he
    exact Fin.ext he
  intro i hi
  have h := Finset.mem_range.mp hi
  exact ⟨⟨i,h.trans_le hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
theorem L33_aux2 (n A : ℕ) :
    (seqSpace n A).card = (n.choose A)^(samples n A) := by
  let W := (Finset.univ : Block n).powersetCard A
  let e : ↥(seqSpace n A) ≃ (Fin (samples n A) → ↥W) := {
    toFun := fun f i => ⟨f.val i,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_filter.mp f.property).2 i⟩⟩
    invFun := fun f => ⟨fun i => (f i).val,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun i => (Finset.mem_powersetCard.mp (f i).property).2⟩⟩
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl }
  simpa [W,Fintype.card_fun,Finset.card_powersetCard] using Fintype.card_congr e
theorem L33_aux3 (n A : ℕ) (j : ℕ) (hj : j ≤ samples n A) (H : Fam n)
    (he : j = H.card) :
    ((seqSpace n A).filter (fun f => Function.Injective f ∧ pref f j = H)).card ≤
      j.factorial * (n.choose A)^(samples n A-j) := by
  let W := (Finset.univ : Block n).powersetCard A
  let I := Finset.univ.filter (fun i : Fin (samples n A) => i.val < j)
  let D := (seqSpace n A).filter (fun f => Function.Injective f ∧ pref f j = H)
  have hi : I.card = j := L33_aux1 _ j hj
  have h (f : ↥D) : Function.Injective f.val ∧ pref f.val j = H :=
    (Finset.mem_filter.mp f.property).2
  let a (f : ↥D) (i : ↥I) : ↥H := ⟨f.val i,by
    rw [← (h f).2]
    exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  have ha (f : ↥D) : Function.Bijective (a f) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simpa only [Fintype.card_coe,hi] using he⟩
    intro i k hik
    exact Subtype.ext ((h f).1 (congrArg Subtype.val hik))
  let b (f : ↥D) (i : ↥(Iᶜ : Finset (Fin (samples n A)))) : ↥W := ⟨f.val i, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2 i⟩⟩
  let g (f : ↥D) : (↥I ≃ ↥H) × (↥(Iᶜ : Finset (Fin (samples n A))) → ↥W) := (Equiv.ofBijective _ (ha f), b f)
  have hinj : Function.Injective g := by
    intro f f' hf
    apply Subtype.ext
    funext i
    by_cases h' : i ∈ I
    · exact congrArg (fun v : (↥I ≃ ↥H) × (↥(Iᶜ : Finset (Fin (samples n A))) → ↥W) => (v.1 ⟨i,h'⟩).val) hf
    exact congrArg (fun v : (↥I ≃ ↥H) × (↥(Iᶜ : Finset (Fin (samples n A))) → ↥W) =>
      (v.2 ⟨i,Finset.mem_compl.mpr h'⟩).val) hf
  have e : ↥I ≃ ↥H := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe,hi] using he)
  have hh := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_equiv e,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Finset.card_compl,hi,Fintype.card_fin] at hh
  simpa only [W, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hh
theorem L33_aux4 (n A : ℕ) :
    ((seqSpace n A).filter (fun f => ¬ Function.Injective f)).card ≤
      (samples n A)^2 * (n.choose A)^(samples n A-1) := by
  let m := samples n A
  let W := (Finset.univ : Block n).powersetCard A
  let D (v : Fin m × Fin m) := (seqSpace n A).filter
    (fun f => v.1 ≠ v.2 ∧ f v.1 = f v.2)
  have bound (v : Fin m × Fin m) : (D v).card ≤ (n.choose A)^(m-1) := by
    let I := (Finset.univ : Finset (Fin m)).erase v.1
    let b (f : ↥(D v)) (i : ↥I) : ↥W := ⟨f.val i,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).2 i⟩⟩
    have hinj : Function.Injective b := by
      intro f g hfg
      have he (i : Fin m) (hi : i ≠ v.1) : f.val i = g.val i :=
        congrArg (fun z : ↥I → ↥W => (z ⟨i,Finset.mem_erase.mpr
          ⟨hi,Finset.mem_univ _⟩⟩).val) hfg
      apply Subtype.ext
      funext i
      by_cases hi : i = v.1
      · subst i
        obtain ⟨hv,hf⟩ := (Finset.mem_filter.mp f.property).2
        exact hf.trans ((he v.2 hv.symm).trans (Finset.mem_filter.mp g.property).2.2.symm)
      exact he i hi
    have hh := Fintype.card_le_of_injective b hinj
    rw [Fintype.card_coe, Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at hh
    simpa [I,W, Finset.card_powersetCard,Finset.card_erase_of_mem] using hh
  have hs : (seqSpace n A).filter (fun f => ¬ Function.Injective f) ⊆ Finset.univ.biUnion D := by
    intro f hf
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hf
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_filter.mpr ⟨hf,hne,hij⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun v _ => bound v).trans_eq ?_))
  simp [m,sq]
theorem L33_aux5 (hn : cutoff ≤ n) (h : Sparse n A x) :
    0 < (n.choose A:ℝ) ∧ ((samples n A:ℝ)^2 / (n.choose A:ℝ)) ≤ eps n := by
  obtain ⟨hn',hl,_,_⟩ := L21_aux1 hn
  obtain ⟨hu,hnu,he,he',_,hn1⟩ := L31_aux11 hn h
  have hb : Real.log (L n) ≤ L n/4 + 4 := by
    have e := Real.log_le_sub_one_of_pos (by linarith only [hl] : 0 < L n / 4)
    rw [Real.log_div (by linarith only [hl]) (by norm_num)] at e
    linarith only [e, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have ht : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hA : L n ≤ (A:ℝ) := by
    have h₁ : 2 * Real.log (L n) / Real.log 2 ≤ L n - 7 := by
      apply (div_le_iff₀ ht).mpr
      nlinarith only [hl,hb,Real.log_two_gt_d9]
    have h₂ := abs_le.mp h.1
    unfold g at h₂
    linarith only [h₁,h₂]
  have hd : 4 * L n ≤ d A := by
    rw [d,Nat.cast_choose_two]
    nlinarith only [hA,hl]
  have hpow : (n:ℝ)^4 ≤ (2:ℝ)^(d A) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow, Real.log_rpow (by norm_num)]
    have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ht.ne'
    push_cast
    linarith only [he, mul_le_mul_of_nonneg_right hd ht.le]
  have hu1 : 1 ≤ nu n A := by
    rw [h.2.1,powN,Real.rpow_def_of_pos hn']
    exact Real.one_le_exp_iff.mpr (mul_nonneg (Real.log_nonneg (by linarith only [hn1]))
      (by linarith only [h.2.2.1]))
  rw [nu, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity),one_mul] at hu1
  have hB := hpow.trans hu1
  have hB' : 0 < (n.choose A:ℝ) := lt_of_lt_of_le (by positivity) hB
  have hmin : 1/(n:ℝ) ≤ err n := by
    have hlo : 0 < Real.log n := Real.log_pos (by linarith only [hn1])
    refine le_min ((div_le_iff₀ hn').mpr (by linarith only [hn1])) ?_
    rw [div_le_div_iff₀ hn' hlo]
    linarith only [Real.log_le_sub_one_of_pos hn']
  have hs : (samples n A:ℝ) ≤ 2*(n:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ 2*nu n A)).trans (by linarith only [hnu])
  refine ⟨hB',?_⟩
  unfold eps
  refine le_trans ?_ (div_le_div_of_nonneg_right hmin (by norm_num : (0:ℝ) ≤ 100))
  rw [div_le_div_iff₀ hB' (by norm_num),div_mul_eq_mul_div, le_div_iff₀ hn']
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hs 2
  linarith only [hB,mul_le_mul_of_nonneg_right hsq hn'.le,
    mul_le_mul_of_nonneg_right hn1 (show 0 ≤ (n:ℝ)^3 by positivity),
    show 0 ≤ (n:ℝ)^3 by positivity]
theorem L33_aux6 (hn : cutoff ≤ n) (h : Sparse n A x) :
    mass (seqSpace n A) (fun f => ¬ Function.Injective f) ≤ eps n := by
  obtain ⟨hp,hb⟩ := L33_aux5 hn h
  have hs : (num (seqSpace n A) (fun f => ¬ Function.Injective f)) ≤
      (samples n A:ℝ)^2 * (n.choose A:ℝ)^(samples n A-1) := by
    rw [L33_aux0 _ (fun f => ¬ Function.Injective f)]
    exact_mod_cast L33_aux4 n A
  unfold mass
  rw [L33_aux2,Nat.cast_pow]
  refine le_trans (div_le_div_of_nonneg_right hs (by positivity)) (le_trans ?_ hb)
  rw [div_le_div_iff₀ (by positivity) hp]
  by_cases hm : samples n A = 0
  · simp [hm]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
theorem L33_aux7 (hn : cutoff ≤ n) (h : Sparse n A x) (j : ℕ)
    (hj : j ≤ samples n A) (H : Fam n) :
    (Real.exp (-nu n A) * (nu n A)^j / j.factorial) *
      mass (seqSpace n A) (fun f => Function.Injective f ∧ pref f j = H) ≤
      if j = H.card then Real.exp (-nu n A) * (2:ℝ)^(-(H.card:ℝ)*d A) else 0 := by
  obtain ⟨hp,_⟩ := L33_aux5 hn h
  have hu := (L31_aux11 hn h).1
  split
  next he =>
    have hc : num (seqSpace n A) (fun f => Function.Injective f ∧ pref f j = H) ≤
        (j.factorial:ℝ) * (n.choose A:ℝ)^(samples n A-j) := by
      rw [L33_aux0 _ (fun f => Function.Injective f ∧ pref f j = H)]
      exact_mod_cast L33_aux3 n A j hj H he
    unfold mass
    rw [L33_aux2,Nat.cast_pow,← he]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity))
      (by positivity)).trans_eq ?_
    have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hpow : (n.choose A:ℝ)^(samples n A) =
        (n.choose A:ℝ)^j * (n.choose A:ℝ)^(samples n A-j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [hpow, neg_mul, ← mul_neg, mul_comm (j:ℝ) (-d A), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    unfold nu
    rw [mul_pow]
    field_simp
  next he =>
    have hz : (seqSpace n A).filter (fun f => Function.Injective f ∧ pref f j = H) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨_,hi,he'⟩ := Finset.mem_filter.mp hf
      apply he
      rw [← he',pref,Finset.card_image_of_injective _ hi,L33_aux1 _ _ hj]
    unfold mass
    rw [L33_aux0 _ (fun f => Function.Injective f ∧ pref f j = H), hz]
    simp
theorem L33_aux8 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (H : Fam n) (hr : regular n A H) :
    (1-eps n) * (∑ j ∈ Finset.range (samples n A + 1),
      (Real.exp (-nu n A) * (nu n A)^j / j.factorial) *
      mass (seqSpace n A) (fun f => Function.Injective f ∧ pref f j = H)) ≤
      pr n (fun G => family A G = H) := by
  obtain ⟨_,_,he,he',_,_⟩ := L31_aux11 hn h
  have hp : 0 ≤ 1-eps n := by unfold eps; linarith only [he']
  have hle := Finset.sum_le_sum (s := Finset.range (samples n A + 1))
    (fun j hj => L33_aux7 hn h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) H)
  have hh : H.card ≤ samples n A := Nat.le_floor hr.1
  have hh' : H.card ∈ Finset.range (samples n A + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  rw [Finset.sum_ite_eq',if_pos hh'] at hle
  refine (mul_le_mul_of_nonneg_left hle hp).trans ?_
  linarith only [(abs_le.mp (law H hr)).1]
theorem L33_aux9 {α β : Type} [Fintype β] (s : Finset α) (F : α → β)
    (P : α → Prop) (Q : β → Prop) :
    mass s (fun a => P a ∧ Q (F a)) =
    ∑ b ∈ Finset.univ with Q b, mass s (fun a => P a ∧ F a = b) := by
  unfold mass
  rw [← Finset.sum_div]
  simp_rw [L7]
  rw [Finset.sum_comm (s := Finset.univ.filter Q)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a
  · simp only [hp,true_and,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ]
  simp [hp]
theorem L33_aux10 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (P : Fam n → Prop) (hr : ∀ H, P H → regular n A H) :
    (1-eps n) * (∑ j ∈ Finset.range (samples n A+1),
      (Real.exp (-nu n A) * (nu n A)^j / j.factorial) *
      mass (seqSpace n A) (fun f => Function.Injective f ∧ P (pref f j))) ≤
      pr n (fun G => P (family A G)) := by
  have he : pr n (fun G => P (family A G)) =
      ∑ H ∈ Finset.univ with P H, pr n (fun G => family A G = H) := by
    have hh := L33_aux9 (Finset.univ : Finset (Graph n)) (family A) (fun _ => True) P
    simp only [L33_aux0a]
    simpa only [true_and] using hh
  rw [he]
  have hh (j : ℕ) : mass (seqSpace n A) (fun f => Function.Injective f ∧ P (pref f j)) =
      ∑ H ∈ Finset.univ with P H,
        mass (seqSpace n A) (fun f => Function.Injective f ∧ pref f j = H) :=
    L33_aux9 _ (fun f => pref f j) _ P
  simp_rw [hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro H hH
  rw [← Finset.mul_sum]
  exact L33_aux8 hn h law H (hr H (Finset.mem_filter.mp hH).2)
theorem L33_aux11 {α : Type} (s : Finset α) (Q P B C : α → Prop)
    (h : ∀ a, Q a → P a ∨ B a ∨ C a) :
    mass s Q ≤ mass s P + mass s B + mass s C := by
  unfold mass
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [L7]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hQ : Q a
  · rw [if_pos hQ]
    rcases h a hQ with hp|hb|hc
    · rw [if_pos hp]; split_ifs <;> norm_num
    · rw [if_pos hb]; split_ifs <;> norm_num
    · rw [if_pos hc]; split_ifs <;> norm_num
  rw [if_neg hQ]
  split_ifs <;> norm_num
theorem L33_aux12 (hn : cutoff ≤ n) (h : Sparse n A x)
    (law : PoissonLaw n A) (ok : mix n A (typical n A) ≥ 1-err n/16)
    (P : Fam n → Prop) :
    pr n (fun G => ¬ (typical n A (family A G) ∧ ¬ P (family A G))) ≤
      mix n A P + err n/8 := by
  let B (H : Fam n) := typical n A H ∧ ¬ P H
  let s := seqSpace n A
  let T := Finset.range (samples n A+1)
  let w (j : ℕ) := Real.exp (-nu n A) * (nu n A)^j / j.factorial
  let good (j : ℕ) := mass s (fun f => Function.Injective f ∧ B (pref f j))
  let b := ∑ j ∈ T, w j * good j
  let q := pr n (fun G => B (family A G))
  obtain ⟨hu,_,he,_,_,_⟩ := L31_aux11 hn h
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have hw' : ∑ j ∈ T, w j ≤ 1 := L32_aux2 _ hu.le _
  have hb : b ≤ 1 := by
    refine le_trans (Finset.sum_le_sum ?_) hw'
    intro j _
    apply mul_le_of_le_one_right (hw j)
    unfold good mass
    rw [L33_aux0 _ (fun f => Function.Injective f ∧ B (pref f j))]
    by_cases hs : s.card = 0
    · simp [hs]
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hs : 0 < (s.card:ℝ)),one_mul]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hq : (1-eps n) * b ≤ q := L33_aux10 hn h law B (fun H h => h.1.1)
  have heps : 0 ≤ eps n := by unfold eps; positivity
  have H : mix n A (typical n A) ≤ mix n A P + b + eps n := by
    have hx (j : ℕ) : mass s (fun f => typical n A (pref f j)) ≤
        mass s (fun f => P (pref f j)) + good j + eps n := by
      refine (L33_aux11 s _ _ (fun f => Function.Injective f ∧ B (pref f j))
        (fun f => ¬ Function.Injective f) ?_).trans (add_le_add le_rfl (L33_aux6 hn h))
      intro f hf
      by_cases hP : P (pref f j)
      · exact Or.inl hP
      by_cases hi : Function.Injective f
      · exact Or.inr (Or.inl ⟨hi,hf,hP⟩)
      exact Or.inr (Or.inr hi)
    refine (Finset.sum_le_sum (s := T) (fun j _ =>
      mul_le_mul_of_nonneg_left (hx j) (hw j))).trans ?_
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left heps hw')
  have hc : pr n (fun G => ¬ (typical n A (family A G) ∧ ¬ P (family A G))) + q = 1 := by
    unfold q B pr
    rw [← add_div,add_comm, ← Nat.cast_add,Finset.card_filter_add_card_filter_not,
      Finset.card_univ,div_self (by positivity)]
  have heq : eps n = err n / 100 := rfl
  linarith only [hc,ok,H,hq,heq,he,mul_le_mul_of_nonneg_left hb heps]
theorem L33 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (ok : mix n A (typical n A) ≥ 1-err n/16) :
    Approx n A ∧ pr n (fun G => ¬ typical n A (family A G)) ≤ err n/4 := by
  obtain ⟨_,_,he,_,_,_⟩ := L31_aux11 hn h
  constructor
  · intro P
    refine le_trans (L1 ?_) (L33_aux12 hn h law ok P)
    exact fun G hG hh => hh.2 hG
  have ht := L33_aux12 hn h law ok (fun _ => False)
  have hz : mix n A (fun _ => False) = 0 := by simp [mix,mass,num]
  rw [hz] at ht
  simp only [not_false_eq_true,and_true,zero_add] at ht
  exact ht.trans (by linarith only [he])
section
open Real Finset
theorem L34_s1 (h:0<x) (g:0<y):(log x-log y+1)*y≤x:=by
 have t:=log_le_sub_one_of_pos (div_pos h g)
 rwa[log_div h.ne' g.ne',le_sub_iff_add_le,le_div_iff₀ g] at t
theorem L34_s2 (j:1≤A):
 let a:ℝ:=A
 a*log a-a+1≤log A.factorial∧log A.factorial≤a*log a-a+1+log a:=by
 induction A,j using Nat.le_induction with
 | base=>norm_num
 | succ m h ih=>
  rw[Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (mod_cast Nat.factorial_ne_zero _)]
  dsimp at *
  push_cast
  have x:0<(m:ℝ):=mod_cast h
  have y:0<(m:ℝ)+1:=by positivity
  constructor<;>linarith[L34_s1 x y,L34_s1 y x]
theorem L34_s3 (h:cutoff≤n):10^12≤log n:=by
 suffices ∀ m:ℕ,42≤ m→(fun a:ℕ=>2^a)^[5] m≤n→10^12≤log n from this 10000 (by decide) h
 intro m d r
 let f (a:ℕ):=2^a
 have e:=Function.monotone_iterate_of_id_le (f:=f) (fun _=>Nat.lt_two_pow_self.le)
 have b:2^42≤f^[4] m:=Nat.pow_le_pow_right (by decide) (d.trans (e (show 0≤3 by decide) m))
 have t:=log_le_log (by positivity) (show (2:ℝ)^(f^[4] m)≤n by norm_cast)
 rw[log_pow] at t
 have q:(2:ℝ)^42≤f^[4] m:=mod_cast b
 nlinarith only[t,q,log_two_gt_d9]
set_option maxHeartbeats 3000000 in
theorem L34_s4 (hn:cutoff≤n) (h:Sparse n A x):
  let a:ℝ:=A
  let t:=log n
  10^12≤t∧1≤(n:ℝ)∧t≤L n∧100≤a∧log a≤t/100000∧
  2.7≤a-g n∧a-g n≤3.6∧
  a*t-log A.factorial-d A*log 2≤0.997*t∧(n:ℝ)≤nu n (A-1)∧
  2000*a^2≤powN n (1/1000):=by
 dsimp
 have l:=L34_s3 hn
 have u:=log_two_gt_d9
 have v:=log_two_lt_d9
 have w:0<log 2:=by linarith
 have r:1<(n:ℝ):=by nlinarith[log_le_self (Nat.cast_nonneg n)]
 have p:0<(n:ℝ):=by linarith
 have e:L n*log 2=log n:=div_mul_cancel₀ _ w.ne'
 have q:0<L n:=div_pos (by linarith) w
 have f:1.44*log n≤L n∧L n≤1.45*log n:=by constructor<;>nlinarith only[u,v,q,e]
 have small (y:ℝ) (hy:0<y) (b:y≤3*log n):log y≤log n/100000:=by
  have m:=L34_s1 hy (show (0:ℝ)<2^20 by norm_num)
  rw[log_pow] at m
  push_cast at m
  linarith only[m,b,l,v]
 have z:=small _ q (by linarith)
 have z':=log_nonneg (show 1≤L n by linarith)
 have E:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g
  rw[sub_mul,sub_mul,div_mul_cancel₀ _ w.ne',mul_assoc,e]
 have B:=abs_le.mp h.1
 have i:=mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg (α:=ℝ) A)
 have k:=mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg (α:=ℝ) A)
 obtain ⟨a,b⟩:2.87*log n≤(A:ℝ)∧(A:ℝ)≤2.9*log n:=by
  constructor<;>nlinarith only[B,E,k,i,z,z',v,l,w]
 have c:100≤(A:ℝ):=by linarith only[l,a]
 have d':0<(A:ℝ):=by linarith only[c]
 have o:=small _ d' (by linarith only[b,l])
 have H:2000*(A:ℝ)^2≤powN n (1/1000):=by
  rw[← log_le_log_iff (by positivity) (by unfold powN;positivity),powN,log_rpow p,
    log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only[o,l,log_le_self (by norm_num:(0:ℝ)≤2000)]
 have D:2000*(A:ℝ)^2≤n:=
  H.trans ((rpow_le_rpow_of_exponent_le r.le (by norm_num:(1:ℝ)/1000≤1)).trans_eq (rpow_one _))
 have N:0<(n:ℝ)-A:=by nlinarith only[D,c]
 have I:A≤n:=mod_cast (sub_pos.mp N).le
 have J:1≤A:=by have:100≤A:=mod_cast c;omega
 have U (k:ℕ) (a:k≤A):
     0<nu n k∧0≤k*log n-log k.factorial-d k*log 2-log (nu n k)∧
      k*log n-log k.factorial-d k*log 2-log (nu n k)≤1:=by
  have i:=a.trans I
  have V:0<(n.choose k:ℝ):=mod_cast Nat.choose_pos i
  have F:0<(n.descFactorial k:ℝ):=mod_cast Nat.descFactorial_pos.mpr i
  have m:=log_le_log F (show (n.descFactorial k:ℝ)≤(n:ℝ)^k by exact_mod_cast Nat.descFactorial_le_pow n k)
  have R:((n+1-k:ℕ):ℝ)^k≤(n.descFactorial k:ℝ):=mod_cast Nat.pow_sub_le_descFactorial n k
  rw[Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at R
  rify at a
  have M:=log_le_log (pow_pos N k) ((pow_le_pow_left₀ N.le (by linarith only[a]) k).trans R)
  rw[log_pow,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
   log_mul (mod_cast Nat.factorial_ne_zero _) V.ne'] at m M
  have T:(k:ℝ)*(log n-log ((n:ℝ)-A))≤1:=by
   apply le_of_mul_le_mul_right _ N
   nlinarith only[D,c,L34_s1 p N,a,Nat.cast_nonneg (α:=ℝ) k]
  unfold nu
  rw[log_mul V.ne' (by positivity),log_rpow (by norm_num)]
  refine ⟨by positivity,?_,?_⟩<;>linarith only[T,M,m]
 obtain ⟨_,m,M⟩:=U A le_rfl
 rw[h.2.1,powN,log_rpow p] at m M
 have P:=mul_le_mul_of_nonneg_right h.2.2.1 (log_natCast_nonneg n)
 have X:(A:ℝ)*log n-log A.factorial-d A*log 2≤0.997*log n:=by
  nlinarith only[M,h.2.2.2,l]
 have W:=L34_s2 J
 dsimp at W
 have t:0<2*L n:=by positivity
 have T':=L34_s1 t d'
 have S':=L34_s1 d' t
 rw[log_mul (by norm_num) q.ne'] at T' S'
 have G:-0.02≤log 2+log (L n)-log A:=by
  apply le_of_mul_le_mul_right _ q
  linarith only[S',b,f,l]
 have gg:2.7≤(A:ℝ)-g n∧(A:ℝ)-g n≤3.6:=by
  unfold d at X m
  rw[Nat.cast_choose_two] at X m
  constructor<;>apply le_of_mul_le_mul_right _ (mul_pos d' w)<;>
   linarith only[X,m,P,congrArg (fun t:ℝ=>A*t) E,W,b,a,o,l,i,k,T',e,f,mul_le_mul_of_nonneg_left G d'.le]
 refine ⟨l,r.le,by linarith only[f,l],c,o,gg.1,gg.2,X,?_,H⟩
 have Y:=Nat.sub_le A 1
 obtain ⟨s,_,K⟩:=U _ Y
 rw[← log_le_log_iff p s]
 have V:=Nat.factorial_succ (A-1)
 rw[Nat.sub_add_cancel J] at V
 rw[V,Nat.cast_mul,log_mul d'.ne' (mod_cast Nat.factorial_ne_zero _)] at m
 unfold d at K m
 rw[Nat.cast_choose_two,Nat.cast_sub J,Nat.cast_one] at K
 rw[Nat.cast_choose_two] at m
 linarith only[K,m,P,i,a,l,v,log_natCast_nonneg A]
variable {M K N D c:ℕ}
theorem L34_s5 (hc:1≤c) (hz:0<y):
 (∀ i,0<distSize c y i)∧(∑ i∈Icc 1 c,distSize c y i)=1∧
 ∀ i,log (distSize c y i)=i*log y-d i*log 2-log i.factorial-log (Hpoly c y):=by
 have p (i:ℕ):0<wt y i:=by
  have:0<(i.factorial:ℝ):=mod_cast Nat.factorial_pos _
  unfold wt
  positivity
 have q:0<Hpoly c y:=sum_pos (fun i _=>p i) ⟨c,mem_Icc.mpr ⟨hc,le_rfl⟩⟩
 refine ⟨fun i=>div_pos (p i) q,?_,fun i=>?_⟩
 · unfold distSize
   rw[← sum_div]
   exact div_self q.ne'
 rw[distSize,log_div (p i).ne' q.ne',wt,log_div (by positivity)
   (mod_cast Nat.factorial_ne_zero _),log_mul (by positivity) (by positivity),
   log_pow,log_rpow (by norm_num)]
 ring
set_option maxHeartbeats 1500000 in
theorem L34_s6 (hc:1≤c) (h:Saddle M K c x) (g:Saddle N D c y) (l:x≤y):
 distSize c x c≤distSize c y c∧
 distSize c y c-distSize c x c≤(N:ℝ)/D-M/(K:ℝ):=by
 obtain ⟨p,u,a⟩:=L34_s5 hc h.1
 obtain ⟨q,v,b⟩:=L34_s5 hc g.1
 let P:=distSize c x
 let Q:=distSize c y
 let s:=Icc 1 c
 change ∑ i∈s,P i=1 at u
 change ∑ i∈s,Q i=1 at v
 have H (f:ℕ→ℝ) (e:∀ i∈s,∀ j∈s,i≤j→f i≤f j):
     ∑ i∈s,f i*P i≤∑ i∈s,f i*Q i:=by
  have t (i) (hi:i∈s) (j) (hj:j∈s):
      f j*P j*Q i+P i*f i*Q j≤f j*Q j*P i+Q i*f i*P j:=by
   wlog d:i≤j generalizing i j
   · linarith only[this j hj i hi (le_of_not_ge d)]
   have r:P j*Q i≤P i*Q j:=by
    unfold P Q
    rw[← log_le_log_iff (mul_pos (p _) (q _)) (mul_pos (p _) (q _)),
     log_mul (p _).ne' (q _).ne',log_mul (p _).ne' (q _).ne',a,a,b,b]
    rify at d
    nlinarith only[d,log_le_log h.1 l]
   nlinarith only[r,e i hi j hj d]
  have z:=sum_le_sum (s:=s) fun i hi=>sum_le_sum (s:=s) (t i hi)
  simp only[sum_add_distrib,← sum_mul,← mul_sum,u,v,mul_one,mul_comm (P _) (f _),mul_comm (Q _) (f _)] at z
  linarith only[z]
 let F (i:ℕ):ℝ:=if i=c then 1 else 0
 have E (z:ℝ):(∑ i∈s,F i*distSize c z i)=distSize c z c:=by
  simp[F,s,ite_mul,hc]
 have i:=H F (by simp only[F,s,mem_Icc];grind)
 have j:=H (fun i=>(i:ℝ)-F i) (by
  intro i _ j _ d
  rcases d.eq_or_lt with r|r
  · rw[r]
  have:(i:ℝ)+1≤j:=mod_cast r
  unfold F
  split_ifs<;>linarith)
 unfold P Q at i j
 simp only[sub_mul,sum_sub_distrib,E] at i j
 unfold s at j
 rw[h.2,g.2] at j
 exact ⟨i,by linarith only[j]⟩
set_option maxHeartbeats 2200000 in
theorem L34_s7 (cat:Catalog n) (hp:Params n M K c) (hq:Params n N D c)
 (hc:1≤c) (hn:0<(n:ℝ)) (hv:(n:ℝ)≤nu n c) (m:N≤M) (l:D≤K)
 (ha:(M:ℝ)-N≤(K-D:ℝ)*(c+1)):
 let y:=zeta N D c
 Dscore n M K c-Dscore n N D c≤((M:ℝ)-N)*(log n-log y-1)+
  ((K:ℝ)-D)*(log (Hpoly c y)-log D+(c+1)):=by
 intro y
 let z:=zeta M K c
 have h:Saddle M K c z:=epsilon_spec (cat _ _ _ hp).1.exists
 have g:Saddle N D c y:=epsilon_spec (cat _ _ _ hq).1.exists
 obtain ⟨p,u,a⟩:=L34_s5 hc h.1
 obtain ⟨q,v,b⟩:=L34_s5 hc g.1
 have k:=hp.2.2.1
 have d:=hq.2.2.1
 have r:=hp.2.1
 have i:=hq.1
 rify at m l k d r i
 have t:0<(N:ℝ):=by linarith
 have s:=t.trans_le m
 have E (i:ℕ):i*distSize c z i*(log y-log z)+distSize c z i*(log (Hpoly c z)-log (Hpoly c y))
     ≤ distSize c y i-distSize c z i:=by
  have w:=L34_s1 (q i) (p i)
  rw[a,b] at w
  linarith only[w]
 have R:=sum_le_sum (s:=Icc 1 c) fun i _=>E i
 rw[sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,u,v,h.2,sub_self,one_mul] at R
 have T:=mul_le_mul_of_nonneg_left R k.le
 rw[mul_add,← mul_assoc,mul_div_cancel₀ _ k.ne'] at T
 have B (M K:ℕ) (x:ℝ) (w:Saddle M K c x) (e:M≤n) (o:0<(K:ℝ)):K*distSize c x c≤n:=by
  have g:=(L34_s5 hc w.1).1
  have j:=single_le_sum (f:=fun i:ℕ=>(i:ℝ)*distSize c x i)
    (fun i _=>mul_nonneg (Nat.cast_nonneg _) (g i).le) (mem_Icc.mpr ⟨hc,le_rfl⟩)
  rw[w.2] at j
  rw[mul_comm]
  exact ((le_div_iff₀ o).mp ((le_mul_of_one_le_left (g c).le (mod_cast hc)).trans j)).trans
    (mod_cast e)
 have P:=B M K z h hp.2.1 k
 have Q:=B N D y g hq.2.1 d
 have H:D*distSize c y c-K*distSize c z c≤(K-D:ℝ)*(c+1)-((M:ℝ)-N):=by
  rcases le_total y z with e|e
  · exact (sub_nonpos.mpr (mul_le_mul l (L34_s6 hc g h e).1 (q _).le k.le)).trans (sub_nonneg.mpr ha)
  nlinarith only[(L34_s6 hc h g e).2,d,mul_div_cancel₀ (N:ℝ) d.ne',
   mul_div_cancel₀ (M:ℝ) k.ne',hp.2.2.2.2.1,l,p c]
 have G:(D*distSize c y c)^2/(2*nu n c)-(K*distSize c z c)^2/(2*nu n c)
     ≤ (K-D:ℝ)*(c+1)-((M:ℝ)-N):=by
  have:=hn.trans_le hv
  rw[← sub_div,div_le_iff₀ (by positivity),sq_sub_sq,mul_comm (_+_) (_-_)]
  exact mul_le_mul H (by linarith only[P,Q,hv])
    (add_nonneg (mul_nonneg d.le (q _).le) (mul_nonneg k.le (p _).le)) (sub_nonneg.mpr ha)
 unfold Dscore topCount S
 dsimp only
 unfold z y at *
 nlinarith only[G,T,L34_s1 s t,L34_s1 d k,log_le_log s r,m]
set_option maxHeartbeats 2000000 in
theorem L34_s8 (hp:Params n M K c) (g:Saddle M K c y)
 (a:c+1=A) (b:100≤(A:ℝ)):
 log (Hpoly c y)≤20*(A:ℝ)^2∧
 log A.factorial+d A*log 2-40*log A≤A*log y-log (Hpoly c y):=by
 have h:100≤A:=mod_cast b
 have m:(c:ℝ)+1=A:=mod_cast a
 have t:0<(A:ℝ):=by linarith
 have u:=log_two_gt_d9
 have v:=log_two_lt_d9
 have w:=log_le_log (by norm_num:(0:ℝ)<2) (show (2:ℝ)≤A by linarith)
 obtain ⟨p,q,z⟩:=L34_s5 (show 1≤c by omega) g.1
 let s:=Icc 1 c
 let P:=distSize c y
 have B (i:ℕ) (hi:i∈s):log (P i)≤0:=
  log_nonpos (p i).le ((single_le_sum (f:=P) (fun j _=>(p j).le) hi).trans_eq q)
 have E (i:ℕ):log (P (i+1))=log (P i)+log y-i*log 2-log ((i:ℝ)+1):=by
  unfold P
  rw[z,z,Nat.factorial_succ,d,d,Nat.choose_succ_succ i 1,Nat.choose_one_right,Nat.cast_mul,
   log_mul (by positivity) (mod_cast Nat.factorial_ne_zero _)]
  push_cast
  ring
 have F (f:ℕ→ℝ) (hf:∀ i∈s,f i≤A) (e:1≤∑ i∈s,f i*P i):
     ∃ i∈s,0<f i∧-2*log A≤log (P i):=by
  have L':(∑ _i∈s,1/(A:ℝ))<∑ i∈s,f i*P i:=by
   apply lt_of_lt_of_le _ e
   simp only[s,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one_div]
   rw[div_lt_iff₀ t]
   linarith
  obtain ⟨i,hi,d⟩:=exists_lt_of_sum_lt L'
  have j:=p i
  change 0<P i at j
  refine ⟨i,hi,pos_of_mul_pos_left (lt_trans (by positivity) d) j.le,?_⟩
  have D:=log_le_log (by positivity:(0:ℝ)<1/A)
    (d.le.trans (mul_le_mul_of_nonneg_right (hf i hi) j.le))
  rw[log_div one_ne_zero t.ne',log_one,log_mul t.ne' j.ne'] at D
  linarith
 obtain ⟨i,hi,d0,I⟩:=F (fun i=>(c:ℝ)-i) (by
   intro i _
   linarith[Nat.cast_nonneg (α:=ℝ) i]) (by
  unfold s P
  simp only[sub_mul,sum_sub_distrib,← mul_sum,q,g.2,mul_one]
  linarith only[hp.2.2.2.2.1])
 have C:=Nat.cast_lt.mp (sub_pos.mp d0)
 have D:(i:ℝ)+1≤A:=mod_cast (show i+1≤A by omega)
 have R:log y≤4*A:=by
  have Z:=B (i+1) (mem_Icc.mpr ⟨by omega,C⟩)
  rw[E] at Z
  nlinarith only[Z,I,D,v,Nat.cast_nonneg (α:=ℝ) i,log_le_log (by positivity) D,log_le_self t.le]
 constructor
 · unfold P at I
   rw[z] at I
   nlinarith only[I,R,D,b,Nat.cast_nonneg (α:=ℝ) i,log_le_self t.le,
    show 0≤d i from Nat.cast_nonneg _,u,log_natCast_nonneg i.factorial]
 obtain ⟨j,hj,e,J⟩:=F (fun j=>j+4-(c:ℝ)) (by
  intro j hj
  linarith[show (j:ℝ)≤c by exact_mod_cast (mem_Icc.mp hj).2]) (by
  unfold s P
  simp only[sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,q,g.2,mul_one]
  linarith only[hp.2.2.2.2.2])
 have H:A≤j+4:=by
  have:c<j+4:=by exact_mod_cast sub_pos.mp e
  omega
 have U:(A:ℝ)≤j+4:=mod_cast H
 have Y:A*log 2-7*log A≤log y:=by
  cases j with
  | zero=>omega
  | succ j=>
   have X:=B j (mem_Icc.mpr ⟨by omega,by have:=(mem_Icc.mp hj).2;omega⟩)
   rw[Nat.cast_succ] at U
   rw[E] at J
   nlinarith only[J,X,w,log_nonneg (show 1≤(j:ℝ)+1 by simp),U,u]
 have T (k:ℕ) (b:j≤k) (f:k≤A):-2*log A-((k:ℝ)-j)*8*log A≤log (P k):=by
  induction k,b using Nat.le_induction with
  | base=>simpa using J
  | succ k _ ih=>
   rw[E,Nat.cast_add,Nat.cast_one]
   have l:=ih (by omega)
   rify at f
   nlinarith only[l,Y,log_le_log (by positivity) f,u,f]
 have G:=T A ((mem_Icc.mp hj).2.trans (by omega)) le_rfl
 unfold P at G
 rw[z] at G
 nlinarith only[G,U,log_natCast_nonneg A]
set_option maxHeartbeats 4000000 in
theorem L34 (hn : cutoff ≤ n) (h : Sparse n A x) (cat : Catalog n) :
    SparseDiff n A := by
 obtain ⟨t,r,l,c,o,g₁,g₂,u,v,H⟩:=L34_s4 hn h
 have p:0<(n:ℝ):=by linarith
 have C:100≤A:=mod_cast c
 have B:0<(A:ℝ):=by linarith
 have R:((A-1:ℕ):ℝ)+1=A:=by rw[Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
 have Y:A-1+1=A:=by omega
 have T:100≤ sqrt (L n):=by
  nlinarith only[sq_sqrt (show 0≤L n by linarith),sqrt_nonneg (L n),l,t]
 have W (k j:ℕ) (hk:ratioWin n k) (hj:j≤ samples n A):
     A*j≤n∧j<k∧(n:ℝ)≤2*A*((k-j:ℕ):ℝ)∧Params n (n-A*j) (k-j) (A-1):=by
  have s:500*(A:ℝ)^2*(j+1)≤n:=by
   have d:(j:ℝ)≤2*nu n A:=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by unfold nu;positivity))
   rw[h.2.1] at d
   have q:1≤powN n x:=one_le_rpow r (by linarith only[h.2.2.1])
   have E:powN n (1/1000)*powN n x≤n:=by
    unfold powN
    rw[← rpow_add p]
    exact (rpow_le_rpow_of_exponent_le r (show 1/1000+x≤1 by linarith only[h.2.2.2])).trans_eq
      (rpow_one _)
   nlinarith only[E,p,H,q,d,sq_nonneg (A:ℝ)]
  have M:0≤(j:ℝ):=by positivity
  have m:500*(A:ℝ)*(j+1)≤n:=by nlinarith only[s,show (A:ℝ)≤(A:ℝ)^2 by nlinarith only[c],M]
  have I:A*j≤n:=by exact_mod_cast (show (A:ℝ)*j≤n by linarith only[m,c,p])
  obtain ⟨i,w,d,e⟩:∃ i,Win n i∧k≤ i∧i≤k+1:=by
   rcases hk with y|y<;>exact ⟨_,y,by omega,by omega⟩
  have F:=w.1
  rify at d e F
  have P:0<(i:ℝ):=by linarith only[F]
  let z:=(n:ℝ)/i
  have Q:0≤z:=(div_pos p P).le
  have Z:z*i=(n:ℝ):=div_mul_cancel₀ _ P.ne'
  have U:=abs_le.mp (show |z-g n|≤1/100 from w.2.2.trans
    ((div_le_iff₀ (by linarith only[T]:0< sqrt (L n))).mpr (by linarith only[T])))
  have F:z≤A:=by linarith only[U,g₁]
  have N:(n:ℝ)≤2*A*((k:ℝ)-j):=by
   nlinarith only[m,p,Z,F,P,e,B]
  have K:0<(k:ℝ)-j:=pos_of_mul_pos_right (p.trans_le N) (by positivity)
  have J:=Nat.cast_lt.mp (sub_pos.mp K)
  have X:200*(A:ℝ)*(j+1)≤(k:ℝ)-j:=by nlinarith only[s,N,p,B]
  have G:|((n:ℝ)-A*j)/((k:ℝ)-j)-z|≤1/100:=by
   rw[abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ K,div_le_iff₀ K]
   constructor<;>nlinarith only[Z,F,X,B,M,Q,d,e]
  refine ⟨I,J,?_,?_,Nat.sub_le _ _,by omega,?_⟩
  · rwa[Nat.cast_sub J.le]
  · have H':85*(n:ℝ)≤100*((n-A*j:ℕ):ℝ):=by
     rw[Nat.cast_sub I,Nat.cast_mul]
     linarith only[m,p,c]
    exact_mod_cast H'
  rw[Nat.cast_sub I,Nat.cast_mul,Nat.cast_sub J.le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩<;>linarith only[abs_le.mp G,U,R,g₁,g₂]
 have L' {M D:ℕ} (hp:Params n M D (A-1)):=
   L34_s8 hp (show Saddle M D (A-1) (zeta M D (A-1)) from epsilon_spec (cat _ _ _ hp).1.exists)
    Y c
 constructor
 · intro k l hk hl j hj
   obtain ⟨_,i,_,h₁⟩:=W k j (.inr hk) hj
   obtain ⟨_,j',_,h₂⟩:=W l j (.inl hl.1) hj
   have d:=Nat.sub_le_sub_right hl.2.1.le j
   have e:((k-j:ℕ):ℝ)≤((l-j:ℕ):ℝ):=mod_cast d
   have s:=L34_s7 cat h₂ h₁ (by omega) p v le_rfl d
     (by rw[sub_self,R];exact mul_nonneg (sub_nonneg.mpr e) B.le)
   dsimp only at s
   rw[sub_self,zero_mul,zero_add,R] at s
   have z:((l-j:ℕ):ℝ)-((k-j:ℕ):ℝ)≤2*powN n (1/100):=by
    rw[Nat.cast_sub j'.le,Nat.cast_sub i.le]
    linarith only[hl.2.2,show 1≤powN n (1/100) from one_le_rpow r (by norm_num)]
   have q:20*(A:ℝ)^2+A≤powN n (1/1000)/2:=by nlinarith only[H,c]
   have G:powN n (1/100)*powN n (1/1000)≤thinT n:=by
    unfold thinT powN
    rw[← rpow_add p]
    exact rpow_le_rpow_of_exponent_le r (by norm_num)
   nlinarith only[s,G,(L' h₁).1,e,log_natCast_nonneg (k-j),
    mul_le_mul z q (by positivity) (by unfold powN;positivity)]
 intro k hk j hj
 obtain ⟨_,_,_,h₁⟩:=W k j hk hj.le
 obtain ⟨i,j',z,h₂⟩:=W k (j+1) hk hj
 rw[Nat.mul_succ] at i
 have E:((n-A*j:ℕ):ℝ)-((n-A*(j+1):ℕ):ℝ)=A:=by
  rw[Nat.mul_succ,sub_eq_iff_eq_add]
  exact_mod_cast (show n-A*j=A+(n-(A*j+A)) by omega)
 have D:((k-j:ℕ):ℝ)-((k-(j+1):ℕ):ℝ)=1:=by
  rw[sub_eq_iff_eq_add]
  exact_mod_cast (show k-j=1+(k-(j+1)) by omega)
 have s:=L34_s7 cat h₁ h₂ (by omega) p v (by rw[Nat.mul_succ];omega) (by omega)
   (by rw[E,D,R,one_mul])
 dsimp only at s
 rw[E,D,R,one_mul] at s
 have d:0<((k-(j+1):ℕ):ℝ):=mod_cast h₂.2.2.1
 have e:=log_le_log p z
 rw[log_mul (by positivity) d.ne',log_mul (by norm_num) B.ne'] at e
 linarith only[s,e,(L' h₂).2,u,o,t,log_two_lt_d9]
end
def thin (n A : ℕ) : Score n := fun G k =>
  if typical n A (family A G) then Uthin n A G k else 0
theorem L35 (hd : SparseDiff n A) :
    Stable (thin n A) (thinT n) := by
  intro k l hk hl G
  unfold thin Uthin
  by_cases ht : typical n A (family A G)
  · rw [if_pos ht, if_pos ht]
    let H := family A G
    change sparseD A l H ≤ sparseD A k H + thinT n
    by_cases he : (maxSet H).Nonempty
    · unfold sparseD
      rw [dif_pos he, dif_pos he]
      apply Finset.sup'_le
      intro j hj
      have hm : j ≤ H.card := by
        have hi := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
      have hb : j ≤ samples n A := hm.trans (Nat.le_floor ht.1.1)
      have hs := hd.1 k l hk hl j hb
      have hu := Finset.le_sup' (value A k H) hj
      unfold value at hu ⊢
      linarith only [hu,hs]
    unfold sparseD
    rw [dif_neg he, dif_neg he]
    unfold thinT powN
    positivity
  rw [if_neg ht, if_neg ht]
  unfold thinT powN
  positivity
def Visits (n A k : ℕ) : Prop :=
  mass (seqSpace n A) (fun s =>
    powN n (251/1000) < num (Finset.range (samples n A + 1))
       (fun j => |sparseD A k (pref s j)| ≤ 2*thinT n)) ≤ err n/8
theorem L36_aux0 {m : ℕ} (hm : 2^100 ≤ m) (hn : 2^m ≤ n) :
    1 < (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  have hl : (2 : ℝ)^m ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) < n := by
    have he := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      ((by norm_num : 1 ≤ (2^100 : ℕ)).trans hm)).trans hl
    rw [pow_one] at he
    linarith only [he]
  refine ⟨hp, ?_⟩
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at he
  have hu : (2 : ℝ)^100 ≤ m := by exact_mod_cast hm
  nlinarith only [he,hu, Real.log_two_gt_d9]
theorem L36_aux1 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  let f := fun a : ℕ => 2^a
  have inc (i : ℕ) : 10000 ≤ f^[i] 10000 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self.le)
  have hb : 2^100 ≤ f^[4] 10000 := by
    rw [show (4 : ℕ) = Nat.succ 3 by rfl, Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide) ((by decide : 100 ≤ 10000).trans (inc 3))
  have hf : f^[5] 10000 = f (f^[4] 10000) := Function.iterate_succ_apply' f 4 10000
  rw [show cutoff = f (f^[4] 10000) from hf] at hn
  exact L36_aux0 hb hn
theorem L36_aux2 (hn : cutoff ≤ n) :
    10^25 ≤ L n ∧ L n ≤ 2 * Real.log n ∧
    Real.log (L n) ≤ L n / 10000 ∧
    1999/1000 * L n ≤ g n ∧ g n ≤ 2 * L n := by
  have hl := (L36_aux1 hn).2
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have e : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [h2])
  have ha : 10^25 ≤ L n := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log 2 by linarith only [h2])
    linarith only [hl,e,h3]
  have hb : L n ≤ 2 * Real.log n := by
    nlinarith only [ha,e,h2]
  have hp : 0 < L n := by linarith only [ha]
  have hd := Real.log_le_self (show 0 ≤ L n / 100000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at hd
  have he : Real.log (L n) ≤ L n / 10000 := by
    linarith only [hd,ha,Real.log_le_self (by norm_num : (0 : ℝ) ≤ 100000)]
  have hf : 2 * Real.log (L n) / Real.log 2 ≤ L n / 2000 := by
    apply (div_le_iff₀ (by linarith only [h2] : 0 < Real.log 2)).mpr
    nlinarith only [he,h2,ha]
  have hg : 0 ≤ 2 * Real.log (L n) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [ha])))
      (by linarith only [h2])
  refine ⟨ha,hb,he,?_⟩
  unfold g
  constructor <;> linarith only [ha,hf,hg]
theorem L36_aux3 (hn : cutoff ≤ n) :
    1000000 * Real.log n ≤ powN n (1/10000) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  unfold powN
  rw [Real.rpow_def_of_pos (by linarith only [hp] : (0 : ℝ) < n),
    show Real.log n * (1/10000) = Real.log n / 20000 + Real.log n / 20000 by ring,
    Real.exp_add]
  have he := Real.add_one_le_exp (Real.log n / 20000)
  nlinarith only [hl,he,sq_nonneg (Real.exp (Real.log n / 20000) - 10^11)]
theorem L36_aux4 (hn : cutoff ≤ n) (h : Sparse n A x) :
    0 < A ∧ A ≤ n ∧ (A : ℝ) ≤ 5 * Real.log n ∧
    2 * samples n A * (A : ℝ) * A ≤ n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  obtain ⟨ha,hb,_,hg,hu⟩ := L36_aux2 hn
  have hn1 := hp.le
  have hn0 : (0 : ℝ) < n := by linarith only [hp]
  have hlo := (abs_le.mp h.1).1
  have hhi := (abs_le.mp h.1).2
  have ha1 : 0 < (A : ℝ) := by linarith only [ha,hg,hlo]
  have ha2 : (A : ℝ) ≤ 5 * Real.log n := by linarith only [hb,hu,hhi,hl]
  have ht := L36_aux3 hn
  have hA : (A : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at ht
    linarith only [ht,hl,ha2]
  have hm : 4 ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at ht
    linarith only [ht,hl]
  have hAn : (A : ℝ) ≤ n := by
    refine hA.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num : (1/10000 : ℝ) ≤ 1)
  refine ⟨Nat.cast_pos.mp ha1, Nat.cast_le.mp hAn, ha2, ?_⟩
  have hs : (samples n A : ℝ) ≤ 2 * (n : ℝ) ^ x := by
    unfold samples
    rw [h.2.1]
    exact Nat.floor_le (by unfold powN; positivity)
  calc
    _ ≤ (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ x *
          (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ (1/10000 : ℝ) := by
      have hi := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hn0.le x)
      have hj : 2 * (samples n A : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ x := by
        linarith only [hs,hi]
      exact mul_le_mul (mul_le_mul hj hA ha1.le (by positivity)) hA ha1.le (by positivity)
    _ ≤ n := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
        (show (1/10000 : ℝ)+x+1/10000+1/10000 ≤ 1 by linarith only [h.2.2.2])
theorem L36_aux5 (H : Fam n) : (maxSet H).Nonempty := by
  refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ∅, ?_⟩⟩
  simp [matchings, disj]
theorem L36_aux6 (H : Fam n) (A k : ℕ) :
    ∃ j ∈ maxSet H, value A k H j = sparseD A k H := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (L36_aux5 H) (value A k H)
  exact ⟨j,hj,by rw [sparseD, dif_pos (L36_aux5 H), he]⟩
theorem L36_aux7 {H : Fam n} {j : ℕ} (hj : j ∈ maxSet H) :
    value A k H j ≤ sparseD A k H := by
  rw [sparseD, dif_pos (L36_aux5 H)]
  exact Finset.le_sup' (value A k H) hj
theorem L36_aux8 {P H : Fam n} {j : ℕ} (hP : P ∈ matchings H j)
    {U : Block n} (hU : U ∉ P) (hd : ∀ V ∈ P, U ≠ V → Disjoint U V) :
    insert U P ∈ matchings (insert U H) (j+1) := by
  obtain ⟨hp,hc,hq⟩ := Finset.mem_filter.mp hP
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.insert_subset (Finset.mem_insert_self _ _)
      ((Finset.mem_powerset.mp hp).trans (Finset.subset_insert _ _))),
    by rw [Finset.card_insert_of_notMem hU,hc], ?_⟩
  rw [disj, Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hq, fun V hv hne => ⟨hd V hv hne, (hd V hv hne).symm⟩⟩
theorem L36_aux9 {H D : Fam n} (h : H ⊆ D) :
    sparseD A k H ≤ sparseD A k D := by
  obtain ⟨j,hj,he⟩ := L36_aux6 H A k
  have hm : matchings H j ⊆ matchings D j := by
    intro P hp
    obtain ⟨hP,ha⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.powerset_mono.mpr h) hP, ha⟩
  have hi : j ∈ maxSet D := by
    obtain ⟨hr,P,hP⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := Finset.mem_range.mp hr; have := Finset.card_le_card h; omega), P, hm hP⟩
  rw [← he]
  apply le_trans _ (L36_aux7 hi)
  unfold value
  exact add_le_add le_rfl (Real.log_le_log
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hj).2))
    (Nat.cast_le.mpr (Finset.card_le_card hm)))
theorem L36_aux10 (hn : cutoff ≤ n) (hd : SparseDiff n A) (hk : Base n k)
    (H : Fam n) (hs : H.card < samples n A) {U : Block n} (hu : U.Nonempty)
    (hg : Disjoint U (unionV H)) :
    sparseD A k H + 1 ≤ sparseD A k (insert U H) := by
  have hU : U ∉ H := by
    obtain ⟨a,ha⟩ := hu
    exact fun h => Finset.disjoint_left.mp hg ha (Finset.mem_biUnion.mpr ⟨U,h,ha⟩)
  obtain ⟨j,hj,he⟩ := L36_aux6 H A k
  have hj' : j ≤ H.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hsub (P) (hp : P ∈ matchings H j) : P ⊆ H :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1
  have hm : (matchings H j).card ≤ (matchings (insert U H) (j+1)).card := by
    apply Finset.card_le_card_of_injOn (fun P => insert U P)
    · intro P hp
      apply L36_aux8 hp (fun h => hU (hsub P hp h))
      intro V hv _
      exact Finset.disjoint_left.mpr fun a ha hb =>
        Finset.disjoint_left.mp hg ha (Finset.mem_biUnion.mpr ⟨V,hsub P hp hv,hb⟩)
    intro P hP Q hQ heq
    have he' := congrArg (fun R : Fam n => R.erase U) heq
    simpa only [Finset.erase_insert (show U ∉ P from fun h => hU (hsub P hP h)),
      Finset.erase_insert (show U ∉ Q from fun h => hU (hsub Q hQ h))] using he'
  have hm' := Finset.card_pos.mpr (Finset.mem_filter.mp hj).2
  have hi : j+1 ∈ maxSet (insert U H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.card_insert_of_notMem hU]; omega),
      Finset.card_pos.mp (lt_of_lt_of_le hm' hm)⟩
  rw [← he]
  apply le_trans _ (L36_aux7 hi)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hm') (Nat.cast_le.mpr hm :
    ((matchings H j).card : ℝ) ≤ (matchings (insert U H) (j+1)).card)
  have he' := hd.2 k (Or.inr hk) j (lt_of_le_of_lt hj' hs)
  unfold value
  linarith only [hl,he',(L36_aux1 hn).2]
theorem L36_aux11 {m : ℕ} (s : Fin m → Block n) (i : Fin m) :
    pref s (i.val+1) = insert (s i) (pref s i.val) := by
  have he : (Finset.univ.filter fun l : Fin m => l.val < i.val + 1) =
      insert i (Finset.univ.filter fun l : Fin m => l.val < i.val) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold pref
  rw [he,Finset.image_insert]
theorem L36_aux12 {m : ℕ} (s : Fin m → Block n) (i : Fin m) :
    (pref s i.val).card < m := by
  have hs : (Finset.univ.filter fun l : Fin m => l.val < i.val) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have hi := (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
    omega
  have hu := Finset.card_lt_card hs
  rw [Finset.card_fin] at hu
  exact lt_of_le_of_lt Finset.card_image_le hu
theorem L36_aux13 (i : Fin (samples n A)) (v w : Fin n) (F : Fam n → ℝ) :
    (∑ s ∈ seqSpace n A, if v ∈ s i then F (pref s i.val) else 0) =
    ∑ s ∈ seqSpace n A, if w ∈ s i then F (pref s i.val) else 0 := by
  let e := Equiv.swap v w
  let T := fun (s : Fin (samples n A) → Block n) (l : Fin (samples n A)) =>
    if l = i then (s i).image e else s l
  have ht (s) (hs : s ∈ seqSpace n A) : T s ∈ seqSpace n A := by
    have hu := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_⟩
    unfold T
    split
    · rw [Finset.card_image_of_injective _ e.injective,hu]
    exact hu l
  have hi (s) : T (T s) = s := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [T,e,Finset.image_image,Function.comp_def,Equiv.swap_apply_self]
    simp [T,hl]
  apply Finset.sum_bij' (fun s _ => T s) (fun s _ => T s) ht ht
    (fun s _ => hi s) (fun s _ => hi s)
  intro s _
  have hP : pref (T s) i.val = pref s i.val := by
    apply Finset.image_congr
    intro l hl
    have hh : l.val < i.val := (Finset.mem_filter.mp hl).2
    exact if_neg (show l ≠ i by omega)
  have he : w ∈ T s i ↔ v ∈ s i := by
    simp only [T,if_true,Finset.mem_image]
    have hw : e v = w := Equiv.swap_apply_left _ _
    constructor
    · rintro ⟨a,ha,h⟩
      rwa [← e.injective (h.trans hw.symm)]
    exact fun h => ⟨v,h,hw⟩
  simp only [he,hP]
theorem L36_aux14 (i : Fin (samples n A)) (v : Fin n) (F : Fam n → ℝ) :
    (n : ℝ) * (∑ s ∈ seqSpace n A, if v ∈ s i then F (pref s i.val) else 0) =
    (A : ℝ) * ∑ s ∈ seqSpace n A, F (pref s i.val) := by
  calc
    _ = ∑ _w : Fin n, ∑ s ∈ seqSpace n A, if v ∈ s i then F (pref s i.val) else 0 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = ∑ w : Fin n, ∑ s ∈ seqSpace n A, if w ∈ s i then F (pref s i.val) else 0 :=
      Finset.sum_congr rfl fun w _ => L36_aux13 i v w F
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hU : (Finset.univ.filter fun w => w ∈ s i) = s i := by ext; simp
      rw [← Finset.sum_filter,hU,Finset.sum_const,nsmul_eq_mul,(Finset.mem_filter.mp hs).2 i]
theorem L36_aux15 (hn : cutoff ≤ n) (h : Sparse n A x) (i : Fin (samples n A))
    (V : Fam n → Prop) :
    (∑ s ∈ seqSpace n A, if V (pref s i.val) then (1 : ℝ) else 0) ≤
    2 * ∑ s ∈ seqSpace n A, if V (pref s i.val) ∧ Disjoint (s i) (unionV (pref s i.val))
      then (1 : ℝ) else 0 := by
  let X := seqSpace n A
  let P := fun s : Fin (samples n A) → Block n => pref s i.val
  let F := fun (v : Fin n) (H : Fam n) => if V H ∧ v ∈ unionV H then (1 : ℝ) else 0
  let C := fun s => ∑ v : Fin n, if v ∈ s i then F v (P s) else 0
  let B := fun s => if V (P s) then (1 : ℝ) else 0
  let D := fun s => if V (P s) ∧ Disjoint (s i) (unionV (P s)) then (1 : ℝ) else 0
  have hc : (n : ℝ) * ∑ s ∈ X, C s =
      A * ∑ s ∈ X, ∑ v : Fin n, F v (P s) := by
    unfold C
    rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_comm (s := X),Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => L36_aux14 i v (F v)
  have hu (s) (hs : s ∈ X) : (∑ v : Fin n, F v (P s)) ≤
      (samples n A : ℝ) * A * B s := by
    have hb : (unionV (P s)).card ≤ samples n A * A := by
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ = ∑ _U ∈ P s, A := by
          apply Finset.sum_congr rfl
          intro U hU
          obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hU
          exact (Finset.mem_filter.mp hs).2 l
        _ ≤ _ := by
          simpa using Nat.mul_le_mul_right A (L36_aux12 s i).le
    by_cases hv : V (P s)
    · have he : (Finset.univ.filter fun v => v ∈ unionV (P s)) = unionV (P s) := by ext; simp
      simp only [F,B,hv,true_and,if_true,mul_one,Finset.sum_boole,he]
      exact_mod_cast hb
    simp [F,B,hv]
  have hv (s) (_hs : s ∈ X) : B s ≤ D s + C s := by
    have hn' (v : Fin n) (_ : v ∈ Finset.univ) :
        0 ≤ if v ∈ s i then F v (P s) else 0 := by unfold F; split_ifs <;> norm_num
    have hn'' : 0 ≤ C s := Finset.sum_nonneg hn'
    by_cases hV : V (P s)
    · by_cases hd : Disjoint (s i) (unionV (P s))
      · simp [B,D,hV,hd,hn'']
      obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hd
      have hs := Finset.single_le_sum hn' (Finset.mem_univ a)
      change B s ≤ D s + (∑ v : Fin n, if v ∈ s i then F v (P s) else 0)
      simpa [B,D,hV,hd,ha,show F a (P s) = 1 from if_pos ⟨hV,hb⟩] using hs
    simp [B,D,hV,hn'']
  have hp := (L36_aux1 hn).1
  have hsu := Finset.sum_le_sum hu
  rw [← Finset.mul_sum] at hsu
  have hsb : 0 ≤ ∑ s ∈ X, B s := by
    apply Finset.sum_nonneg
    intro s _
    unfold B
    split <;> norm_num
  have hsc : 2 * (∑ s ∈ X, C s) ≤ ∑ s ∈ X, B s := by
    apply le_of_mul_le_mul_left _ (by linarith only [hp] : (0 : ℝ) < n)
    linarith only [hc,mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_right (L36_aux4 hn h).2.2.2 hsb]
  have hsd := Finset.sum_le_sum hv
  rw [Finset.sum_add_distrib] at hsd
  change (∑ s ∈ X, B s) ≤ 2 * ∑ s ∈ X, D s
  linarith only [hsc,hsd]
theorem L36_aux16 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (seqSpace n A).Nonempty := by
  obtain ⟨U,hU⟩ := Finset.powersetCard_nonempty.mpr
    (show A ≤ (Finset.univ : Block n).card by rw [Finset.card_fin]; exact (L36_aux4 hn h).2.1)
  exact ⟨fun _ => U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ =>
    (Finset.mem_powersetCard.mp hU).2⟩⟩
theorem L36_aux17 {t a b : ℝ} (hab : a ≤ b) :
    (if |a| ≤ 2*t ∧ a+1 ≤ b then (1 : ℝ) else 0) ≤
      min (2*t+1) (max (-2*t) b) - min (2*t+1) (max (-2*t) a) := by
  split
  · rename_i he
    obtain ⟨⟨hl,hh⟩,ht⟩ := And.intro (abs_le.mp he.1) he.2
    have hk : a+1 ≤ min (2*t+1) (max (-2*t) b) :=
      le_min (by linarith) (ht.trans (le_max_right _ _))
    linarith [min_le_right (2*t+1) (max (-2*t) a), max_le (show -2*t ≤ a by linarith) le_rfl]
  exact sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ hab))
theorem L36_aux18 (hn : cutoff ≤ n) :
    (2 * (4 * thinT n + 1) + 1) ≤ err n / 8 * powN n (251/1000) ∧
    4 * Real.log n * powN n (251/1000) ≤ powN n (252/1000) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have h0 : (0 : ℝ) < n := by linarith
  have ht := Real.one_le_rpow hp.le (by norm_num : (0 : ℝ) ≤ 1/4)
  have he : 100 * Real.log n ≤ powN n (1/1000) :=
    (show 100 * Real.log n ≤ powN n (1/10000) by
      linarith only [hl,L36_aux3 hn]).trans
        (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num))
  have hc (a : ℝ) : 100 * Real.log n * powN n a ≤ powN n (a + 1/1000) := by
    unfold powN
    rw [Real.rpow_add h0,mul_comm]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hl' : 0 < Real.log n := by linarith
  have herr : err n = 1 / Real.log n := by
    unfold err
    exact min_eq_right ((div_le_iff₀ hl').mpr (by linarith))
  constructor
  · have hu := hc (1/4)
    rw [show (1/4 : ℝ)+1/1000 = 251/1000 by norm_num] at hu
    rw [herr]
    unfold thinT powN at *
    field_simp
    nlinarith only [ht,hu,hl']
  have hu := hc (251/1000)
  rw [show (251/1000 : ℝ)+1/1000 = 252/1000 by norm_num] at hu
  refine le_trans ?_ hu
  exact mul_le_mul_of_nonneg_right (by linarith only [hl']) (by unfold powN; positivity)
theorem L36 (hn : cutoff ≤ n) (h : Sparse n A x) (hd : SparseDiff n A)
    (hk : Base n k) : Visits n A k := by
  let X := seqSpace n A
  let m := samples n A
  let t := thinT n
  let v := powN n (251/1000)
  let V := fun H : Fam n => |sparseD A k H| ≤ 2*t
  let I := fun (s : Fin m → Block n) (l : ℕ) => if V (pref s l) then (1 : ℝ) else 0
  let P := fun (s : Fin m → Block n) (l : ℕ) =>
    min (2*t+1) (max (-2*t) (sparseD A k (pref s l)))
  let Z := fun s : Fin m → Block n => num (Finset.range (m+1)) fun l => V (pref s l)
  have hf (l : ℕ) (hl : l ∈ Finset.range m) :
      (∑ s ∈ X, I s l) ≤ 2 * ∑ s ∈ X, (P s (l+1) - P s l) := by
    let i : Fin (samples n A) := ⟨l, Finset.mem_range.mp hl⟩
    apply (L36_aux15 hn h i V).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro s hs
    have hp : pref s (l+1) = insert (s i) (pref s l) := L36_aux11 s i
    have hm := L36_aux9 (A := A) (k := k)
      (show pref s l ⊆ pref s (l+1) by rw [hp]; exact Finset.subset_insert _ _)
    apply le_trans _ (L36_aux17 (t := t) hm)
    split
    · rename_i hc
      have hu : (s i).Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_filter.mp hs).2 i]
        exact (L36_aux4 hn h).1)
      have hg : sparseD A k (pref s l) + 1 ≤ sparseD A k (pref s (l+1)) := by
        rw [hp]
        exact L36_aux10 hn hd hk _ (L36_aux12 s i) hu hc.2
      rw [if_pos ⟨hc.1,hg⟩]
    split <;> norm_num
  have hb : (∑ s ∈ X, Z s) ≤ (X.card : ℝ) * (err n / 8 * v) := by
    have hc := Finset.sum_le_sum hf
    rw [← Finset.mul_sum,Finset.sum_comm,Finset.sum_comm (s := Finset.range m)] at hc
    calc
      _ = (∑ s ∈ X, ∑ l ∈ Finset.range m, I s l) + ∑ s ∈ X, I s m := by
        simp only [Z,L7,Finset.sum_range_succ,Finset.sum_add_distrib,I]
      _ ≤ 2 * (∑ s ∈ X, ∑ l ∈ Finset.range m, (P s (l+1) - P s l)) +
            ∑ s ∈ X, I s m := add_le_add hc le_rfl
      _ ≤ _ := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← nsmul_eq_mul,← Finset.sum_const]
        apply Finset.sum_le_sum
        intro s _
        rw [Finset.sum_range_sub]
        apply le_trans _ (L36_aux18 hn).1
        have ht : 0 ≤ t := by unfold t thinT powN; positivity
        have ht' : -2*t ≤ P s 0 := le_min (by linarith) (le_max_left _ _)
        have ht'' : P s m ≤ 2*t+1 := min_le_left _ _
        change 2 * (P s m - P s 0) + I s m ≤ 2 * (4*t+1) + 1
        unfold I
        split <;> linarith
  have hv : 0 < v := by
    have hp := (L36_aux1 hn).1
    exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < n) _
  have hx : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (L36_aux16 hn h))
  change num X (fun s => v < Z s) / X.card ≤ err n/8
  apply (div_le_iff₀ hx).mpr
  apply le_of_mul_le_mul_right _ hv
  rw [L7,Finset.sum_mul]
  refine le_trans ?_ (hb.trans (by apply le_of_eq; ring))
  apply Finset.sum_le_sum
  intro s _
  split
  · rename_i hZ
    rw [one_mul]
    exact hZ.le
  rw [zero_mul]
  unfold Z num
  positivity
def PoisWeights (n A : ℕ) : Prop :=
  let π := fun j : ℕ => Real.exp (-nu n A) * (nu n A)^j / j.factorial
  let R := Finset.range (samples n A + 1)
  (seqSpace n A).Nonempty ∧ (∑ j ∈ R, π j) ≤ 1 ∧
    ∀ j ∈ R, 0 ≤ π j ∧ π j ≤ err n/4 / powN n (251/1000)
theorem L36a_aux1 (μ : ℝ) (hp : 0 < μ) (j : ℕ) :
    Real.exp (-μ) * μ^j / j.factorial ≤
      Real.exp (-μ) * μ^⌊μ⌋₊ / (⌊μ⌋₊).factorial := by
  let p := fun l : ℕ => Real.exp (-μ) * μ^l / l.factorial
  have pos (l) : 0 < p l := by
    have : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold p
    positivity
  have recu (l : ℕ) : p (l+1) * (l+1 : ℝ) = p l * μ := by
    have : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    unfold p
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  change p j ≤ p ⌊μ⌋₊
  rcases le_total ⌊μ⌋₊ j with hj|hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (l : ℝ)+1)
      rw [recu]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Nat.lt_floor_add_one μ,(Nat.cast_le.mpr hl : (⌊μ⌋₊ : ℝ) ≤ l)])
        (pos _).le
  have inc (l : ℕ) (hl : j ≤ l) (hu : (l : ℝ) ≤ μ) : p j ≤ p l := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih =>
      rw [Nat.cast_succ] at hu
      refine (ih (by linarith)).trans ?_
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (l : ℝ)+1)
      rw [recu]
      exact mul_le_mul_of_nonneg_left hu (pos _).le
  exact inc _ hj (Nat.floor_le hp.le)
theorem L36a_aux2 (μ : ℝ) (hp : 2 ≤ μ) (m : ℕ) (hm : μ ≤ 2 * (m : ℝ)) :
    Real.exp (-μ) * μ^m / m.factorial ≤ 1 / Real.sqrt μ := by
  have hm' : 0 < (m : ℝ) := by linarith
  have hp' : 0 < μ := by linarith
  have ht : μ ≤ (m : ℝ) / Real.exp 1 * Real.exp (μ/m) := by
    have ha := Real.add_one_le_exp (μ/m - 1)
    rw [sub_add_cancel,Real.exp_sub] at ha
    have he := (div_le_iff₀ hm').mp ha
    exact he.trans (le_of_eq (by ring))
  have ht' := pow_le_pow_left₀ hp'.le ht m
  rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hm'.ne'] at ht'
  have hu : Real.exp (-μ) * μ^m ≤ ((m : ℝ) / Real.exp 1)^m := by
    refine (mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le).trans ?_
    rw [Real.exp_neg,mul_comm (((m : ℝ) / Real.exp 1)^m),← mul_assoc,
      inv_mul_cancel₀ (Real.exp_pos _).ne',one_mul]
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (div_le_div_iff₀ hfac (Real.sqrt_pos_of_pos hp')).mpr
  rw [one_mul,mul_comm]
  apply le_trans _ (Stirling.le_factorial_stirling m)
  exact mul_le_mul (Real.sqrt_le_sqrt
    (by nlinarith only [hm,hm',Real.pi_gt_three] : μ ≤ 2*Real.pi*m))
    hu (by positivity) (by positivity)
theorem L36a (hn : cutoff ≤ n) (h : Sparse n A x) : PoisWeights n A := by
  obtain ⟨hn1,hl⟩ := L36_aux1 hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl' : 0 < Real.log n := by linarith
  let μ := nu n A
  have hm : 2 ≤ μ := by
    have hu := L36_aux3 hn
    unfold μ
    rw [h.2.1]
    exact le_trans (by linarith only [hl,hu] : 2 ≤ powN n (1/10000))
      (Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith only [h.2.2.1]))
  have hp : 0 < μ := by linarith
  have hbound : powN n (252/1000) ≤ Real.sqrt μ := by
    apply Real.le_sqrt_of_sq_le
    unfold μ powN
    rw [h.2.1,sq,← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith only [h.2.2.1])
  refine ⟨L36_aux16 hn h, ?_, ?_⟩
  · have hu := Real.sum_le_exp_of_nonneg hp.le (samples n A + 1)
    have hv := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-μ)).le
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos μ).ne',Finset.mul_sum] at hv
    simpa only [mul_div_assoc,Real.exp_neg,μ] using hv
  intro l _
  have hfac : 0 < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  change 0 ≤ Real.exp (-μ) * μ^l / l.factorial ∧
    Real.exp (-μ) * μ^l / l.factorial ≤ err n/4 / powN n (251/1000)
  refine ⟨by positivity,(L36a_aux1 μ hp l).trans
    ((L36a_aux2 μ hm ⌊μ⌋₊ (by linarith only [Nat.lt_floor_add_one μ, hm])).trans ?_)⟩
  have herr : err n = 1 / Real.log n :=
    min_eq_right ((div_le_iff₀ hl').mpr (by linarith))
  have hv : 0 < powN n (251/1000) := Real.rpow_pos_of_pos hn0 _
  have hb := (L36_aux18 hn).2.trans hbound
  rw [herr]
  have hs := Real.sqrt_pos_of_pos hp
  field_simp
  linarith only [hb]
theorem L36b {α : Type} (s : Finset α) (hs : s.Nonempty)
    (R : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ → α → Prop) (v d : ℝ)
    (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hsum : (∑ j ∈ R, w j) ≤ 1) (hw : ∀ j ∈ R, 0 ≤ w j ∧ w j ≤ d/v)
    (hbad : mass s (fun z => v < num R (fun j => Q j z)) ≤ d/2) :
    (∑ j ∈ R, w j * mass s (Q j)) ≤ d+d/2 := by
  let B := fun z => v < num R (fun j => Q j z)
  let I := fun j z => if Q j z then (1 : ℝ) else 0
  have h₁ : ∀ z, (∑ j ∈ R, w j * I j z) ≤ d + (if B z then 1 else 0) := by
    intro z
    by_cases hb : B z
    · rw [if_pos hb]
      refine le_trans ?_ (hsum.trans (by linarith))
      apply Finset.sum_le_sum
      intro j hj
      unfold I
      split
      · rw [mul_one]
      rw [mul_zero]
      exact (hw j hj).1
    rw [if_neg hb, add_zero]
    have hc := le_of_not_gt hb
    unfold B at hb
    have hu : (∑ j ∈ R, I j z) ≤ v := by
      unfold I
      rw [← L7]
      exact hc
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hu
      (show 0 ≤ d/v from div_nonneg hd hv)) ?_)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hw j hj).2 (by unfold I; split <;> norm_num)
    rcases hv.eq_or_lt with hz | ht
    · rw [← hz, mul_zero]; exact hd
    rw [div_mul_cancel₀ _ ht.ne']
  have hm : (∑ j ∈ R, w j * mass s (Q j)) = av s (fun z => ∑ j ∈ R, w j * I j z) := by
    simp only [mass, av, L7, I, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hm]
  have hd' := Finset.sum_le_sum (s := s) (fun z _ => h₁ z)
  unfold av
  refine le_trans (div_le_div_of_nonneg_right hd' (by positivity)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div, mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast Finset.card_pos.mpr hs : (0 : ℝ) < s.card).ne',
    ← L7]
  exact add_le_add le_rfl hbad
theorem L37 (law : Approx n A) (hw : PoisWeights n A)
    (hg : pr n (fun G => ¬ typical n A (family A G)) ≤ err n/4)
    (hv : ∀ k, Base n k → Visits n A k) : Rare (thin n A) (thin n A) (thinT n) := by
  intro k hk
  let P := fun H : Fam n => |sparseD A k H| ≤ 2*thinT n
  have he := L11 n
  have hm : mix n A P ≤ err n/4 + err n/4/2 := by
    have hbad := hv k hk
    unfold Visits at hbad
    apply L36b _ hw.1 _ _ (fun j s => P (pref s j)) (powN n (251/1000))
      (err n/4) (by unfold powN; positivity) (by linarith) hw.2.1 hw.2.2
    rw [show err n/4/2 = err n/8 by ring]
    exact hbad
  have hu := (L2 _ _).trans (add_le_add hg (law P))
  refine le_trans (L1 ?_) (hu.trans (by linarith))
  intro G hG
  by_cases h : typical n A (family A G)
  · right
    unfold thin Uthin at hG
    rw [if_pos h] at hG
    unfold P
    rw [abs_le]
    have ht : 0 ≤ thinT n := by unfold thinT powN; positivity
    constructor <;> linarith [hG.1, hG.2]
  exact Or.inl h
def smallY (c : ℕ) (R : Block n) (G : Graph n) : ℝ :=
  num (family c G) (fun U => U ⊆ R)
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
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
theorem L38_aux1 {a : ℕ} (ha : 0 < a) :
    (a : ℝ) * Real.log a - a ≤ Real.log (a.factorial : ℝ) ∧
    Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + 1 + Real.log a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hz : a = 0
    · subst a
      norm_num
    have hp : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hp' : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hs : 0 < (a : ℝ)+1 := by positivity
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < ((a : ℝ)+1)/a by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (a : ℝ)/(a+1 : ℝ) by positivity)
    rw [Real.log_div hs.ne' hp.ne'] at h₁
    rw [Real.log_div hp.ne' hs.ne'] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ hp.le
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h₃
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hs.ne'] at h₄
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hs.ne' hp'.ne']
    obtain ⟨ih₁,ih₂⟩ := ih (by omega)
    constructor <;> linarith only [ih₁,ih₂,h₃,h₄]
theorem L38_aux2 (hn : cutoff ≤ n) (h : Sparse n A x) :
    199/100 * L n ≤ (A : ℝ) ∧ (A : ℝ) ≤ 201/100 * L n ∧
    Real.log n = L n * Real.log 2 ∧
    (A : ℝ) / 1000 ≥ Real.log A + 1 ∧
    |Real.log A - Real.log (L n) - Real.log 2| ≤ 1/100 := by
  obtain ⟨hl,_,hll,hg,hg'⟩ := L36_aux2 hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.1
  have hm : 199/100 * L n ≤ (A : ℝ) := by linarith only [hl,hg,h₁]
  have hu : (A : ℝ) ≤ 201/100 * L n := by linarith only [hl,hg',h₂]
  have hp : 0 < (A : ℝ) := by linarith only [hm,hl]
  have hq : 0 < L n := by linarith only [hl]
  have ha := Real.log_le_sub_one_of_pos (show 0 < (A : ℝ)/(L n * 2) by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < L n * 2/A by positivity)
  rw [Real.log_div hp.ne' (by positivity),Real.log_mul hq.ne' (by norm_num)] at ha
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul hq.ne' (by norm_num)] at hb
  have hc : (A : ℝ)/(L n * 2) ≤ 101/100 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hu,hl])
  have hd : L n * 2/A ≤ 101/100 :=
    (div_le_iff₀ hp).mpr (by linarith only [hm,hl])
  refine ⟨hm,hu,(div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9] :
    Real.log 2 ≠ 0)).symm,?_,?_⟩
  · linarith only [ha,hc,hll,hl,hm,Real.log_two_lt_d9]
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]
theorem L38_aux3 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (A : ℝ) * (Real.log n - 1/100) ≤ Real.log (n.descFactorial A : ℝ) ∧
    Real.log (n.descFactorial A : ℝ) ≤ (A : ℝ) * Real.log n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  obtain ⟨ha,han,hb,_⟩ := L36_aux4 hn h
  have hp' : (0 : ℝ) < n := by linarith only [hp]
  have hs : 1000000 * Real.log n ≤ (n : ℝ) :=
    (L36_aux3 hn).trans (by simpa only [powN,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num : (1/10000 : ℝ) ≤ 1))
  have hq : 0 < ((n+1-A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (n : ℝ) / ((n+1-A : ℕ) : ℝ) ≤ 101/100 := by
    apply (div_le_iff₀ hq).mpr
    rw [Nat.cast_sub (by omega), Nat.cast_succ]
    linarith only [hs,hb,hl]
  have hu := Real.log_le_sub_one_of_pos (div_pos hp' hq)
  rw [Real.log_div hp'.ne' hq.ne'] at hu
  have hu' := mul_le_mul_of_nonneg_left
    (show Real.log n - 1/100 ≤ Real.log ((n+1-A : ℕ) : ℝ) by linarith only [hu,he])
    (Nat.cast_nonneg A)
  have ha' : ((n+1-A : ℕ) : ℝ)^A ≤ (n.descFactorial A : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial n A
  have hb' : (n.descFactorial A : ℝ) ≤ (n : ℝ)^A := by
    exact_mod_cast Nat.descFactorial_le_pow n A
  have hc := Real.log_le_log (pow_pos hq _) ha'
  have hd := Real.log_le_log (lt_of_lt_of_le (pow_pos hq _) ha') hb'
  rw [Real.log_pow] at hc hd
  exact ⟨hu'.trans hc,hd⟩
set_option maxHeartbeats 800000 in
theorem L38_aux4 (hn : cutoff ≤ n) (h : Sparse n A x) :
    26/10 ≤ (A : ℝ) - g n ∧ (A : ℝ) - g n ≤ 36/10 := by
  obtain ⟨hn1,_⟩ := L36_aux1 hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  obtain ⟨ha,han,_,_⟩ := L36_aux4 hn h
  obtain ⟨ha₁,ha₂,hL,ha₃,ha₄⟩ := L38_aux2 hn h
  have hp := (Nat.cast_pos.mpr ha : (0 : ℝ) < A)
  have hl := (L36_aux2 hn).1
  have hl' : 0 < L n := by linarith only [hl]
  have h₂ := Real.log_two_gt_d9
  have h₃ := Real.log_two_lt_d9
  have hm : 24/100 * A * Real.log 2 ≤ x * Real.log n ∧
      x * Real.log n ≤ 51/100 * A * Real.log 2 := by
    rw [hL, ← mul_assoc]
    have hx := mul_le_mul_of_nonneg_right h.2.2.1 hl'.le
    have hy := mul_le_mul_of_nonneg_right h.2.2.2 hl'.le
    constructor <;> apply mul_le_mul_of_nonneg_right _ (by linarith only [h₂] : 0 ≤ Real.log 2)
      <;> linarith only [hx,hy,ha₁,ha₂,hl]
  have hch : 0 < (n.choose A : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos han)
  have hf : 0 < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : Real.log (n.descFactorial A : ℝ) =
      Real.log (A.factorial : ℝ) + Real.log (n.choose A : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Real.log_mul hf.ne' hch.ne']
  have he := congrArg Real.log h.2.1
  unfold nu powN d at he
  rw [Real.log_mul hch.ne' (by positivity),Real.log_rpow (by norm_num),
    Real.log_rpow hn0,Nat.cast_choose_two] at he
  have hg : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
    unfold g
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by linarith only [h₂]),mul_assoc,← hL]
  obtain ⟨hfl,hfu⟩ := L38_aux1 ha
  obtain ⟨hdl,hdu⟩ := L38_aux3 hn h
  have hlg := mul_le_mul_of_nonneg_left (abs_le.mp ha₄).1 hp.le
  have hug := mul_le_mul_of_nonneg_left (abs_le.mp ha₄).2 hp.le
  have hhg := congrArg (fun r : ℝ => (A : ℝ) * r) hg
  have hlt := mul_le_mul_of_nonneg_left h₂.le hp.le
  have hut := mul_le_mul_of_nonneg_left h₃.le hp.le
  constructor <;> apply le_of_mul_le_mul_right _ (show 0 < (A : ℝ) * Real.log 2 from
    mul_pos hp (by linarith only [h₂]))
  · linarith only [hm.2,hd,he,hfu,hdl,hug,hhg,hut,ha₃,hp]
  · linarith only [hm.1,hd,he,hfl,hdu,hlg,hhg,hlt,hp]
theorem L38_aux5 (hn : cutoff ≤ n) (h : Sparse n A x)
    {j : ℕ} (hj : j ≤ samples n A) :
    1000000 * (L n)^2 * ((j : ℝ)+1) ≤ n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hp' : (0 : ℝ) < n := by linarith only [hp]
  have hu := L36_aux3 hn
  have hL := (L36_aux2 hn).1
  have hL' := (L36_aux2 hn).2.1
  have h₁ : 1000 * L n ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at hu
    linarith only [hl,hu,hL']
  have h₂ : (j : ℝ)+1 ≤ 3 * (n : ℝ) ^ x := by
    have ht : (j : ℝ) ≤ 2 * nu n A :=
      (Nat.cast_le.mpr hj).trans (Nat.floor_le (by rw [h.2.1]; unfold powN; positivity))
    rw [h.2.1] at ht
    unfold powN at ht
    linarith only [ht,Real.one_le_rpow hp.le (show 0 ≤ x by linarith only [h.2.2.1])]
  have h₃ : (3 : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) := by linarith only [h₁,hL]
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hp'.le _))
  have h₅ := pow_le_pow_left₀ (show 0 ≤ 1000 * L n by linarith only [hL]) h₁ 2
  have h₆ := mul_le_mul h₅ h₄ (by positivity) (by positivity)
  rw [show (1000 * L n)^2 = 1000000 * (L n)^2 by ring, sq ((n : ℝ) ^ (1/10000 : ℝ)),
    ← Real.rpow_add hp',← Real.rpow_add hp',← Real.rpow_add hp'] at h₆
  refine h₆.trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
    (show 1/10000 + 1/10000 + (1/10000+x) ≤ 1 by linarith only [h.2.2.2])
set_option maxHeartbeats 800000 in
theorem L38_aux6 (hn : cutoff ≤ n) (h : Sparse n A x) (hk : Base n k)
    {j : ℕ} (hj : j ≤ samples n A) :
    Params n (n-A*j) (k-j) (A-1) := by
  have hL := (L36_aux2 hn).1
  have hL' : 0 < L n := by linarith only [hL]
  have hg := (L36_aux2 hn).2.2.2
  have ha := L38_aux4 hn h
  have hp := (L36_aux4 hn h).1
  have hu := L38_aux5 hn h hj
  have hj' := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hls : 100 ≤ Real.sqrt (L n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hL])
  have hs : 1 / Real.sqrt (L n) ≤ 1/100 :=
    (div_le_iff₀ (by linarith only [hls])).mpr (by linarith only [hls])
  let z := (n : ℝ) / ((k : ℝ)+1)
  have hz : |z - g n| ≤ 1/100 := by
    have hw := hk.2.2
    rw [Nat.cast_succ] at hw
    exact hw.trans hs
  have he : z * ((k : ℝ)+1) = n := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have ha' : (A : ℝ) ≤ 3 * L n := by linarith only [ha.2,hg.2,hL]
  have hz' : z ≤ 3 * L n := by linarith only [hz₂,hg.2,hL]
  have hk' : 10000 * L n * ((j : ℝ)+1) ≤ (k : ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hL'
    have hb := mul_le_mul_of_nonneg_right hz' (show 0 ≤ (k : ℝ)+1 by positivity)
    have hf : 0 ≤ (L n)^2 * ((j : ℝ)+1) := by positivity
    linarith only [hb,hu,he,hf]
  have hlj := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (j : ℝ)+1)
  have hk'' : j < k := Nat.cast_lt.mp (show (j : ℝ) < k by
    linarith only [hL,hk',hlj,hj'])
  have hn' : (A : ℝ) * j * 100 ≤ n := by
    have ht := mul_le_mul_of_nonneg_right ha' hj'
    have hsq : L n ≤ (L n)^2 := by nlinarith only [hL]
    have hs' := mul_le_mul_of_nonneg_right hsq hj'
    linarith only [ht,hs',hu,sq_nonneg (L n),mul_nonneg hL'.le hj']
  have hn'' : A*j*100 ≤ n := by exact_mod_cast hn'
  have hp' : 0 < (k : ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr hk'')
  have hr : |((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ) - z| ≤ 1/10 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk''.le, Nat.cast_mul, abs_le]
    have hu₁ := mul_le_mul_of_nonneg_right hz' hj'
    have hu₂ := mul_le_mul_of_nonneg_right ha' hj'
    have hz₀ : 0 ≤ z := by unfold z; positivity
    have hb₁ := mul_nonneg hz₀ hj'
    have hb₂ := mul_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A) hj'
    rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp',div_le_iff₀ hp']
    constructor <;> linarith only [hu₁,hu₂,hb₁,hb₂,hk',he,hL,hlj,hj',hz',hz₀]
  refine ⟨by omega, Nat.sub_le _ _, by omega, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hz₁,hz₂,(abs_le.mp hr).1,(abs_le.mp hr).2]
  rw [Nat.cast_sub hp,Nat.cast_one]
  constructor <;> linarith only [hz₁,hz₂,(abs_le.mp hr).1,(abs_le.mp hr).2,ha.1,ha.2]
theorem L38_aux7 (H : Fam n) {U V : Block n} (hu : U ∈ H)
    (hv : V ∈ H) (hne : U ≠ V) (h : ¬ 1 < (component H U).card) :
    Disjoint U V := by
  by_contra hh
  have hu' : U ∈ component H U := Finset.mem_filter.mpr ⟨hu,Relation.ReflTransGen.refl⟩
  have hv' : V ∈ component H U :=
    Finset.mem_filter.mpr ⟨hv,Relation.ReflTransGen.single ⟨hu,hv,hh⟩⟩
  exact h (Finset.one_lt_card.mpr ⟨U,hu',V,hv',hne⟩)
theorem L38_aux8 (H : Fam n) {j : ℕ} (hj : j ≤ H.card) :
    ((matchings H j).card : ℝ) * (((H.card-j : ℕ) : ℝ) -
      num H (fun U => 1 < (component H U).card)) ≤
      (matchings H (j+1)).card * (H.card : ℝ) := by
  let B := H.filter fun U => 1 < (component H U).card
  let S := ((matchings H j) ×ˢ H).filter fun a => a.2 ∉ a.1 ∪ B
  have hs : S.card ≤ ((matchings H (j+1)) ×ˢ H).card := by
    apply Finset.card_le_card_of_injOn (fun a => (insert a.2 a.1,a.2))
    · rintro ⟨P,U⟩ h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,hu⟩ := Finset.mem_product.mp h₁
      have hP : U ∉ P := fun h => h₂ (Finset.mem_union.mpr (Or.inl h))
      have hb : U ∉ B := fun h => h₂ (Finset.mem_union.mpr (Or.inr h))
      have he : insert U P ∈ matchings (insert U H) (j+1) := by
        apply L36_aux8 hp hP
        intro V hv hne
        exact L38_aux7 H hu ((Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1) hv) hne
          (fun hc => hb (Finset.mem_filter.mpr ⟨hu,hc⟩))
      rw [Finset.insert_eq_of_mem hu] at he
      exact Finset.mem_product.mpr ⟨he,hu⟩
    rintro ⟨P,U⟩ hp ⟨Q,V⟩ hq he
    change (insert U P,U) = (insert V Q,V) at he
    have hUV : U = V := congrArg Prod.snd he
    subst V
    have hn (R : Fam n) (h : (R,U) ∈ S) : U ∉ R :=
      fun hh => (Finset.mem_filter.mp h).2 (Finset.mem_union.mpr (Or.inl hh))
    have hi : insert U P = insert U Q := congrArg Prod.fst he
    have heq : P = Q := by
      simpa only [Finset.erase_insert (hn P hp),Finset.erase_insert (hn Q hq)]
        using congrArg (fun R : Fam n => R.erase U) hi
    rw [heq]
  rw [Finset.card_product] at hs
  have hw : (S.card : ℝ) ≤ (matchings H (j+1)).card * (H.card : ℝ) := by exact_mod_cast hs
  refine le_trans ?_ hw
  have hS : (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
  have hB : num H (fun U => 1 < (component H U).card) = (B.card : ℝ) := by
    unfold num B
    congr 2
    ext; simp
  rw [hB,hS]
  unfold S
  rw [Finset.sum_filter, Finset.sum_product, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro P hp
  have hp' := (Finset.mem_filter.mp hp).2.1
  have ht : (H.filter fun U => U ∉ P ∪ B) = H \ (P ∪ B) := by ext; simp
  have he : H.card ≤ (H \ (P ∪ B)).card + (P ∪ B).card :=
    Finset.card_le_card_sdiff_add_card
  have hu := Finset.card_union_le P B
  rw [Finset.sum_boole,ht,Nat.cast_sub hj]
  have hm : H.card ≤ (H \ (P ∪ B)).card + j + B.card := by omega
  have hh : (H.card : ℝ) ≤ ((H \ (P ∪ B)).card : ℝ) + j + B.card := by exact_mod_cast hm
  linarith only [hh]
theorem L38_aux9 (hn : cutoff ≤ n) :
    3 * powN n (-2/1000) ≤ 2 * powN n (-1/750) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hn' : (0 : ℝ) < n := by linarith
  have hs : 3 ≤ (n : ℝ) ^ (1/1500 : ℝ) :=
    (show 3 ≤ powN n (1/10000) by linarith only [hl,L36_aux3 hn]).trans
      (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num))
  unfold powN
  rw [show (-1/750 : ℝ) = 1/1500 + -2/1000 by norm_num,Real.rpow_add hn',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (by positivity)
theorem L38_aux10 (hn : cutoff ≤ n) (h : Sparse n A x) (hd : SparseDiff n A)
    (ht : typical n A H) (hk : Base n k) (hj : j ∈ maxSet H)
    (he : value A k H j = sparseD A k H) :
    ((H.card-j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750) := by
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have hm : 0 < nu n A := by rw [h.2.1]; exact Real.rpow_pos_of_pos hn' _
  have hj' : j ≤ H.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hc : 0 < ((matchings H j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hj).2)
  by_contra! hg
  have hs : j < H.card := by
    by_contra! h'
    rw [show H.card-j = 0 by omega] at hg
    have hp : 0 < 2 * nu n A * powN n (-1/750) := by unfold powN; positivity
    exact (not_lt_of_ge hp.le) (by simpa using hg)
  have ht' : (0 : ℝ) < H.card := Nat.cast_pos.mpr (by omega)
  let z := powN n (-2/1000)
  have hz : 0 < z := Real.rpow_pos_of_pos hn' _
  have hb : z * H.card < ((H.card-j : ℕ) : ℝ) -
      num H (fun U => 1 < (component H U).card) := by
    have hu := mul_le_mul_of_nonneg_left ht.1.1 hz.le
    have hv := mul_le_mul_of_nonneg_left (L38_aux9 hn) hm.le
    unfold z at *
    linarith only [hu,hv,hg,ht.2]
  have hu : ((matchings H j).card : ℝ) * z < (matchings H (j+1)).card := by
    apply lt_of_mul_lt_mul_right _ ht'.le
    rw [mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hb hc) (L38_aux8 H hj')
  have hjn : j+1 ∈ maxSet H := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.card_pos.mp (Nat.cast_pos.mp
      (lt_trans (mul_pos hc hz) hu))⟩
  have hl := Real.log_lt_log (mul_pos hc hz) hu
  rw [Real.log_mul hc.ne' hz.ne'] at hl
  unfold z powN at hl
  rw [Real.log_rpow hn'] at hl
  have hi := (L36_aux7 (A := A) (k := k) hjn).trans he.ge
  have hw := hd.2 k (Or.inr hk) j (lt_of_lt_of_le hs (Nat.le_floor ht.1.1))
  unfold value at hi
  linarith only [hi,hw,hl]
theorem L38 (hn : cutoff ≤ n) (h : Sparse n A x) (cat : Catalog n)
    (hd : SparseDiff n A) (hk : Base n k) (ht : typical n A H)
    (he : (fibers A H).Nonempty) (high : thinT n ≤ sparseD A k H) :
    ∃ j r, ThinSetup n A k H j r := by
  obtain ⟨l,hl,hv⟩ := L36_aux6 H A k
  have hl' : l ≤ H.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
  have hp := L38_aux6 hn h hk (hl'.trans (Nat.le_floor ht.1.1))
  obtain ⟨p,hp'⟩ := (cat _ _ _ hp).2.2
  exact ⟨l,p,hk,ht,he,hl,high.trans hv.ge,hv,L38_aux10 hn h hd ht hk hl hv,hp'⟩
def forcePhi (A : ℕ) (H P : Fam n) (R : Block n) (q h : ℝ) : ℝ :=
  av ((allG n).filter (fun G => proper G (H ∪ P))) fun G =>
    if family A G = H then Real.exp (-q*smallY (A-1) R G + h*(edgeCount G - d n/2)) else 0
def UnrestrictedPhi (A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ D ∈ matchings H j, ∀ k, Win n k →
    ∀ P ∈ bins (leftV D) (k-j) (A-1),
    let B := A-1
    let V := nu n B
    let q := topCount (n-A*j) (k-j) B / V
    forcePhi A H P Finset.univ q 0 ≤ Real.exp
      (-nu n A - q*V + q^2*V/2 - q * num P (fun U => U.card = B) + powN n (1/10))
theorem L40b_aux1 (p : Block n) (hp : p.card = 2) :
    ∃ T : Graph n → Graph n, Function.Involutive T ∧
      ∀ G, (indep (T G) p ↔ ¬ indep G p) ∧
        (indep G p → G ≤ T G) ∧
        ∀ U, p ∉ pairs U → (indep G U ↔ indep (T G) U) := by
  let T : Graph n → Graph n := fun G =>
    { Adj := fun u v => u ≠ v ∧ (if ({u,v} : Block n) = p then ¬ G.Adj u v else G.Adj u v)
      symm := by
        constructor
        intro u v h
        rw [Finset.pair_comm, G.adj_comm v u]
        exact ⟨h.1.symm, h.2⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hi : Function.Involutive T := by
    intro G
    apply SimpleGraph.ext
    funext u v
    apply propext
    by_cases huv : u = v
    · subst v
      exact iff_of_false (fun h => h.1 rfl) (fun h => h.ne rfl)
    by_cases he : ({u,v} : Block n) = p <;> simp [T, huv, he]
  refine ⟨T, hi, fun G => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨u,v,hne,he⟩ := Finset.card_eq_two.mp hp
    have h (F : Graph n) : indep F p ↔ ¬ F.Adj u v := by
      rw [he]
      constructor
      · exact fun k => k u (by simp) v (by simp)
      intro k x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact hxy.ne rfl
      · exact k hxy
      · exact k hxy.symm
      · exact hxy.ne rfl
    rw [h, h]
    simp [T, hne, he.symm]
  · intro hg
    apply SimpleGraph.le_iff_adj.mpr
    intro u v e
    refine ⟨e.ne, ?_⟩
    split
    next he => exact False.elim (hg u (by rw [← he]; simp) v (by rw [← he]; simp) e)
    exact e
  · intro U hu
    have eq (u) (hu' : u ∈ U) (v) (hv : v ∈ U) :
        (T G).Adj u v ↔ G.Adj u v := by
      have he : ({u,v} : Block n) ≠ p := by
        intro h
        apply hu
        apply Finset.mem_powersetCard.mpr
        exact ⟨by rw [← h]; intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption, hp⟩
      exact ⟨fun e => by simpa only [if_neg he] using e.2,
        fun e => ⟨e.ne, by simpa only [if_neg he] using e⟩⟩
    exact ⟨fun h u a v b e => h u a v b ((eq u a v b).mp e),
      fun h u a v b e => h u a v b ((eq u a v b).mpr e)⟩
theorem L40b_aux2 (S : Fam n) (hs : ∀ p ∈ S, p.card = 2) (W : Graph n → ℝ)
    (hw : ∀ p ∈ S, ∀ G F : Graph n, G ≤ F →
      (∀ U, p ∉ pairs U → (indep G U ↔ indep F U)) → W G ≤ W F) :
    (∑ G : Graph n, if proper G S then W G else 0) ≤
      (2 : ℝ)^(-(S.card : ℝ)) * ∑ G, W G := by
  induction S using Finset.induction_on with
  | empty => simp [proper]
  | @insert p S hp ih =>
    have h2 := hs p (by simp)
    have hs' (a) (ha : a ∈ S) := hs a (Finset.mem_insert_of_mem ha)
    have h := ih hs' (fun a ha => hw a (Finset.mem_insert_of_mem ha))
    obtain ⟨T,hi,ht⟩ := L40b_aux1 p h2
    let f := fun G => if proper G (insert p S) then W G else 0
    let g' := fun G => if proper G S then W G else 0
    have hf (G : Graph n) : f G = if indep G p then g' G else 0 := by
      have e : proper G (insert p S) ↔ indep G p ∧ proper G S := by simp [proper]
      by_cases a : indep G p <;> simp [f, g', e, a]
    have step (G : Graph n) (a : indep G p) : g' G ≤ g' (T G) := by
      have e : proper G S ↔ proper (T G) S := by
        have ee (U) (hu : U ∈ S) : indep G U ↔ indep (T G) U := by
          apply (ht G).2.2 U
          intro he
          have eq := Finset.eq_of_subset_of_card_le
            (Finset.mem_powersetCard.mp he).1 (by rw [hs' U hu, h2])
          exact hp (eq.symm ▸ hu)
        exact ⟨fun b U hu => (ee U hu).mp (b U hu), fun b U hu => (ee U hu).mpr (b U hu)⟩
      unfold g'
      rw [e]
      split
      · exact hw p (by simp) _ _ ((ht G).2.1 a) (ht G).2.2
      exact le_rfl
    have key (G : Graph n) : 2*(f G + f (T G)) ≤ g' G + g' (T G) := by
      rw [hf, hf, (ht G).1]
      by_cases a : indep G p
      · simp only [a, if_true, not_true_eq_false, if_false, add_zero]
        linarith only [step G a]
      have b := step (T G) ((ht G).1.mpr a)
      rw [hi G] at b
      simp only [if_neg a, if_pos a, zero_add]
      linarith only [b]
    have eq (Z : Graph n → ℝ) : (∑ G, Z G) = ∑ G, Z (T G) :=
      Finset.sum_bijective T hi.bijective (by simp) (by intro i _; rw [hi i])
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun G _ => key G)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← eq f, ← eq g'] at hc
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, neg_add,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) 1,
      Real.rpow_one]
    change (∑ G, f G) ≤ _
    change (∑ G, g' G) ≤ _ at h
    linarith only [hc,h]
theorem L40b_aux3 (U : Block n) (G : Graph n) :
    proper G (pairs U) ↔ indep G U := by
  constructor
  · intro h a ha b hb e
    have hmem : ({a,b} : Block n) ∈ pairs U :=
      Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption, Finset.card_pair e.ne⟩
    exact h _ hmem a (by simp) b (by simp) e
  intro h p hp a ha b hb
  have hs := (Finset.mem_powersetCard.mp hp).1
  exact h a (hs ha) b (hs hb)
theorem L40b_aux4 (F : Fam n) (W : Graph n → ℝ) (hw : Monotone W) :
    av ((allG n).filter (fun G => proper G F)) W ≤ av (allG n) W := by
  let S := inside F
  have hs : ∀ p ∈ S, p.card = 2 := by
    intro p hp
    obtain ⟨U,_,hu⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_powersetCard.mp hu).2
  have he (G : Graph n) : proper G F ↔ proper G S := by
    constructor
    · intro h p hp
      obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp hp
      exact (L40b_aux3 U G).mpr (h U hU) p hu
    intro h U hu
    exact (L40b_aux3 U G).mp (fun p hp => h p (Finset.mem_biUnion.mpr ⟨U,hu,hp⟩))
  let a := (2 : ℝ)^(-(S.card : ℝ))
  let R := (allG n).filter (fun G => proper G F)
  have bound (Z : Graph n → ℝ) (hz : Monotone Z) :
      ∑ G ∈ R, Z G ≤ a * ∑ G ∈ allG n, Z G := by
    unfold R allG
    rw [Finset.sum_filter]
    simp only [he]
    exact L40b_aux2 S hs Z (fun _ _ _ _ h _ => hz h)
  have h1 := bound (fun _ => 1) (fun _ _ _ => le_rfl)
  have h2 := bound (fun _ => -1) (fun _ _ _ => le_rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,mul_neg] at h1 h2
  have hc : (R.card : ℝ) = a * (allG n).card := by linarith only [h1,h2]
  have ha : 0 < a := by unfold a; positivity
  unfold av
  rw [hc]
  refine (div_le_div_of_nonneg_right (bound W hw) (by positivity)).trans ?_
  rw [mul_div_mul_left _ _ ha.ne']
theorem L40b_aux5 (U : Block n) (W : Graph n → ℝ)
    (hw : ∀ p ∈ pairs U, ∀ G F : Graph n, G ≤ F →
      (∀ V, p ∉ pairs V → (indep G V ↔ indep F V)) → W G = W F) :
    (∑ G : Graph n, if indep G U then W G else 0) =
      (2 : ℝ)^(-d U.card) * ∑ G, W G := by
  have hs : ∀ p ∈ pairs U, p.card = 2 := fun p hp => (Finset.mem_powersetCard.mp hp).2
  have h1 := L40b_aux2 _ hs W (fun p hp G F h e => (hw p hp G F h e).le)
  have h2 := L40b_aux2 _ hs (fun G => -W G)
    (fun p hp G F h e => by rw [hw p hp G F h e])
  have eq : ((pairs U).card : ℝ) = d U.card := by simp [d,pairs]
  have he (G : Graph n) : (if indep G U then -W G else 0) =
      -(if indep G U then W G else 0) := by split <;> simp
  simp only [L40b_aux3, eq, he, Finset.sum_neg_distrib, mul_neg,
    neg_le_neg_iff] at h1 h2
  exact le_antisymm h1 h2
theorem L40b_aux6 (U V : Block n) (W : Graph n → ℝ) (hw : Monotone W) :
    (∑ G : Graph n, if indep G U ∧ indep G V then W G else 0) ≤
      (2 : ℝ)^(-d U.card) * (2 : ℝ)^(d (U ∩ V).card - d V.card) * ∑ G, W G := by
  let S := pairs U ∪ pairs V
  have hs : ∀ p ∈ S, p.card = 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h <;> exact (Finset.mem_powersetCard.mp h).2
  have he (G : Graph n) : proper G S ↔ indep G U ∧ indep G V := by
    rw [← L40b_aux3, ← L40b_aux3]
    simp [proper, S, or_imp, forall_and]
  have hi : pairs U ∩ pairs V = pairs (U ∩ V) := by
    ext p
    simp [pairs, Finset.subset_iff, forall_and, and_assoc, and_left_comm, and_comm]
  have hc : -(S.card : ℝ) = -d U.card + (d (U ∩ V).card - d V.card) := by
    have h := Finset.card_union_add_card_inter (pairs U) (pairs V)
    rw [hi] at h
    change S.card + _ = _ at h
    have hc := congrArg (fun m : ℕ => (m : ℝ)) h
    simp only [Nat.cast_add, pairs, Finset.card_powersetCard] at hc
    unfold d
    linarith only [hc]
  have h := L40b_aux2 S hs W (fun _ _ _ _ a _ => hw a)
  simp only [he, hc, Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  exact h
theorem L40b_aux7 (S : Fam n) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) :
    let W := fun G : Graph n => ∏ U ∈ S, if indep G U then 1-w U.card else 1
    Monotone W ∧ (∀ G, 0 ≤ W G) ∧ (∀ G, W G ≤ 1) ∧
      ∀ G, 1 - (∑ U ∈ S, if indep G U then w U.card else 0) ≤ W G := by
  dsimp only
  have hf (G : Graph n) (U : Block n) : 0 ≤ if indep G U then 1-w U.card else 1 := by
    split
    · exact sub_nonneg.mpr (hw _).2
    norm_num
  refine ⟨?_, fun G => Finset.prod_nonneg (fun U _ => hf G U), ?_, ?_⟩
  · intro G F h
    apply Finset.prod_le_prod (fun U _ => hf G U)
    intro U _
    have sub : indep F U → indep G U :=
      fun k a ha b hb e => k a ha b hb (SimpleGraph.le_iff_adj.mp h a b e)
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact sub_le_self _ (hw _).1
    · exact False.elim (h₁ (sub h₃))
    exact le_rfl
  · intro G
    apply Finset.prod_le_one (fun U _ => hf G U)
    intro U _
    split
    · exact sub_le_self _ (hw _).1
    exact le_rfl
  intro G
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases h : indep G a
    · rw [if_pos h, if_pos h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw _).2))
      have h0 : 0 ≤ ∑ U ∈ S, if indep G U then w U.card else 0 := by
        apply Finset.sum_nonneg
        intro U _
        split
        · exact (hw _).1
        exact le_rfl
      linarith only [mul_nonneg (hw a.card).1 h0]
    simpa only [if_neg h, zero_add, one_mul] using ih
set_option maxHeartbeats 800000 in
theorem L40b_aux8 (S : Fam n) (U : Block n) (w : ℕ → ℝ)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (δ : ℝ) (hd : δ ≤ 1)
    (hN : (∑ V ∈ S with 2 ≤ (U ∩ V).card,
      w V.card * (2 : ℝ)^(d (U ∩ V).card - d V.card)) ≤ δ) :
    let W := fun G : Graph n => ∏ V ∈ S, if indep G V then 1-w V.card else 1
    (1-δ) * (2 : ℝ)^(-d U.card) * (∑ G, W G) ≤
      ∑ G, if indep G U then W G else 0 := by
  let N := S.filter (fun V => 2 ≤ (U ∩ V).card)
  let R := S.filter (fun V => ¬ 2 ≤ (U ∩ V).card)
  let f := fun (G : Graph n) (V : Block n) => if indep G V then 1-w V.card else 1
  let T := fun G => ∏ V ∈ R, f G V
  let B := fun G => ∏ V ∈ N, f G V
  let c := fun V : Block n => w V.card * (2 : ℝ)^(d (U ∩ V).card - d V.card)
  let D := fun (V : Block n) (G : Graph n) =>
    if indep G U ∧ indep G V then T G else 0
  let p := (2 : ℝ)^(-d U.card)
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨hm,ht,_,_⟩ := L40b_aux7 R w hw
  obtain ⟨_,_,hb,hb'⟩ := L40b_aux7 N w hw
  have hT : 0 ≤ ∑ G, T G := Finset.sum_nonneg (fun G _ => ht G)
  have eq : (∑ G, if indep G U then T G else 0) = p * ∑ G, T G := by
    apply L40b_aux5
    intro e he G F _ a
    apply Finset.prod_congr rfl
    intro V hV
    have h : e ∉ pairs V := by
      intro hh
      obtain ⟨h₁,h₂⟩ := Finset.mem_powersetCard.mp he
      have h₃ := (Finset.mem_powersetCard.mp hh).1
      have h₄ : e ⊆ U ∩ V := fun _ hx => Finset.mem_inter.mpr ⟨h₁ hx,h₃ hx⟩
      exact (Finset.mem_filter.mp hV).2 (h₂ ▸ Finset.card_le_card h₄)
    unfold f
    rw [a V h]
  have de (V : Block n) : w V.card * (∑ G, D V G) ≤ c V * (p * ∑ G, T G) := by
    refine (mul_le_mul_of_nonneg_left (L40b_aux6 U V T hm) (hw _).1).trans ?_
    unfold c p
    exact le_of_eq (by ring)
  intro W
  have ew (G) : W G = B G * T G :=
    (Finset.prod_filter_mul_prod_filter_not S (fun V => 2 ≤ (U ∩ V).card) (f G)).symm
  have wt : ∑ G, W G ≤ ∑ G, T G := by
    apply Finset.sum_le_sum
    intro G _
    rw [ew]
    exact mul_le_of_le_one_left (ht G) (hb G)
  have point (G) :
      (if indep G U then T G else 0) - (∑ V ∈ N, w V.card * D V G) ≤
        if indep G U then W G else 0 := by
    by_cases h : indep G U
    · rw [if_pos h, if_pos h, ew]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb' G) (ht G))
      rw [sub_mul, one_mul, Finset.sum_mul]
      apply sub_le_sub_left
      apply Finset.sum_le_sum
      intro V _
      by_cases hv : indep G V <;> simp [D,h,hv]
    simp [D,h]
  refine le_trans (mul_le_mul_of_nonneg_left wt (mul_nonneg (sub_nonneg.mpr hd) hp)) ?_
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun G _ => point G))
  rw [Finset.sum_sub_distrib, eq, Finset.sum_comm (s := Finset.univ) (t := N)]
  simp only [← Finset.mul_sum]
  have dh := Finset.sum_le_sum (s := N) (fun V _ => de V)
  rw [← Finset.sum_mul] at dh
  have hd' : ∑ V ∈ N, c V ≤ δ := hN
  have hh := dh.trans (mul_le_mul_of_nonneg_right hd' (mul_nonneg hp hT))
  linarith only [hh]
set_option maxHeartbeats 800000 in
theorem L40b_aux9 (S : Fam n) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (δ : ℝ) (hd : δ ≤ 1)
    (hN : ∀ U ∈ S, ∀ R ⊆ S, U ∉ R → (∀ V ∈ R, U.card ≤ V.card) →
      (∑ V ∈ R with 2 ≤ (U ∩ V).card, w V.card * (2 : ℝ)^(d (U ∩ V).card - d V.card)) ≤ δ) :
    av (allG n) (fun G => ∏ V ∈ S, if indep G V then 1-w V.card else 1) ≤
      Real.exp (-(1-δ) * ∑ V ∈ S, w V.card * (2 : ℝ)^(-d V.card)) := by
  let a := fun V : Block n => w V.card * (2 : ℝ)^(-d V.card)
  let W := fun (R : Fam n) (G : Graph n) =>
    ∏ V ∈ R, if indep G V then 1-w V.card else 1
  have hc : 0 < ((allG n).card : ℝ) := by unfold allG; positivity
  unfold av
  apply (div_le_iff₀ hc).mpr
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image S Finset.card he
      let R := S.erase U
      have hr : R ⊆ S := Finset.erase_subset _ _
      have hu : U ∉ R := by simp [R]
      have hi := ih R (Finset.erase_ssubset hU)
        (fun V hv R' hr' => hN V (hr hv) R' (hr'.trans hr))
      have hs := L40b_aux8 R U w hw δ hd (hN U hU R hr hu (fun V hv => hmin V (hr hv)))
      have eq : S = insert U R := (Finset.insert_erase hU).symm
      have e (G : Graph n) :
          W S G = W R G - w U.card * (if indep G U then W R G else 0) := by
        unfold W
        rw [eq, Finset.prod_insert hu]
        split <;> ring
      have nn : 0 ≤ ∑ G, W R G :=
        Finset.sum_nonneg (fun G _ => (L40b_aux7 R w hw).2.1 G)
      have hstep : (∑ G, W S G) ≤ Real.exp (-(1-δ)*a U) * ∑ G, W R G := by
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) nn)
        have hy := mul_le_mul_of_nonneg_left hs (hw U.card).1
        change w U.card * ((1-δ)* (2 : ℝ)^(-d U.card) * (∑ G, W R G)) ≤
          w U.card * ∑ G, if indep G U then W R G else 0 at hy
        unfold a
        linarith only [hy]
      change (∑ G, W S G) ≤ Real.exp (-(1-δ) * ∑ V ∈ S, a V) * _
      refine hstep.trans ?_
      rw [eq, Finset.sum_insert hu, mul_add, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
theorem L40b_aux10 {t i : ℕ} (ht : 2*t ≤ n) (hi : i ≤ t) :
    (n.choose (t-i) : ℝ) * (n : ℝ)^i ≤ (n.choose t : ℝ) * (2*(t : ℝ))^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let r := t - (i+1)
    have er : r+1 = t-i := by unfold r; omega
    have h : n.choose r * n ≤ n.choose (t-i) * (2*t) := by
      calc
        _ ≤ n.choose r * (2*(n-r)) := Nat.mul_le_mul_left _ (by omega)
        _ = n.choose (r+1) * (2*(r+1)) := by
          have e := Nat.choose_succ_right_eq n r
          linarith only [e]
        _ ≤ _ := by rw [er]; exact Nat.mul_le_mul_left _ (by omega)
    have h' : (n.choose r : ℝ) * n ≤ (n.choose (t-i) : ℝ) * (2*t) := by exact_mod_cast h
    rw [pow_succ, pow_succ]
    change (n.choose r : ℝ) * _ ≤ _
    calc
      _ = ((n.choose r : ℝ) * n) * (n : ℝ)^i := by ring
      _ ≤ ((n.choose (t-i) : ℝ) * (2*t)) * (n : ℝ)^i :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      _ = ((n.choose (t-i) : ℝ) * (n : ℝ)^i) * (2*t) := by ring
      _ ≤ _ := by
        rw [← mul_assoc (n.choose t : ℝ) _ (2*t)]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (show (0 : ℝ) ≤ 2*t by positivity)
set_option maxHeartbeats 800000 in
theorem L40b_aux11 {s t i : ℕ} {w : ℝ} (hL : 1000 ≤ L n)
    (hn : (n : ℝ) = (2 : ℝ)^L n)
    (ht : 2*t ≤ n) (hs : s ≤ t) (ht' : (t : ℝ) ≤ (2 : ℝ)^(L n/1000))
    (hi : 2 ≤ i) (hi' : i < t) (hil : (i : ℝ) ≤ 5*L n/4)
    (hw : 0 ≤ w) (hm : w * nu n t ≤ n) :
    (s.choose i : ℝ) * (n.choose (t-i) : ℝ) * (w * (2 : ℝ)^(d i - d t)) ≤
      (2 : ℝ)^(-(98/100)*L n) := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  have hn0 : (0 : ℝ) < n := hn.symm ▸ Real.rpow_pos_of_pos h0 _
  have hs' : (s.choose i : ℝ) ≤ (t : ℝ)^i := by
    exact_mod_cast (Nat.choose_le_choose i hs).trans (Nat.choose_le_pow t i)
  have htwo : (2 : ℝ) ≤ (2 : ℝ)^(L n/1000) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ L n/1000 by linarith)
  have hbase : (t : ℝ)*(2*t) ≤ (2 : ℝ)^(3*L n/1000) := by
    refine (mul_le_mul ht' (mul_le_mul htwo ht' (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]
    apply Real.rpow_le_rpow_of_exponent_le h1
    linarith
  have hcomb := mul_le_mul hs' (L40b_aux10 ht hi'.le) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hn0 i)
  calc
    _ = (s.choose i : ℝ) * ((n.choose (t-i) : ℝ) * (n : ℝ)^i) *
        (w * (2 : ℝ)^(-d t) * (2 : ℝ)^d i) := by
      rw [sub_eq_add_neg, Real.rpow_add h0]
      ring
    _ ≤ (t : ℝ)^i * ((n.choose t : ℝ) * (2*(t : ℝ))^i) *
        (w * (2 : ℝ)^(-d t) * (2 : ℝ)^d i) := mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = (w * nu n t) * ((t : ℝ)*(2*t))^i * (2 : ℝ)^d i := by
      unfold nu
      rw [mul_pow]
      ring
    _ ≤ (n : ℝ) * ((2 : ℝ)^(3*L n/1000))^i * (2 : ℝ)^d i := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul hm (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [hn, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le,
        ← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le h1
      have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
      unfold d
      rw [Nat.cast_choose_two]
      by_cases hl : (i : ℝ) ≤ 7
      · nlinarith only [hL, hi2, mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ i by positivity),
          mul_le_mul_of_nonneg_right hi2 (show 0 ≤ L n by linarith),
          mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ i by positivity)]
      · have hh : (7 : ℝ) ≤ i := le_of_not_ge hl
        nlinarith only [hL, hi2, mul_le_mul_of_nonneg_left hil (show (0 : ℝ) ≤ i by positivity),
          mul_le_mul_of_nonneg_right hh (show 0 ≤ L n by linarith)]
set_option maxHeartbeats 600000 in
theorem L40b_aux12 {s t i : ℕ} {w : ℝ} (hL : 1000 ≤ L n)
    (hn : (n : ℝ) = (2 : ℝ)^L n)
    (hs : s ≤ t) (ht' : (t : ℝ) ≤ (2 : ℝ)^(L n/1000))
    (htl : 1999*L n/1000 ≤ (t : ℝ)-1)
    (hi' : i < t) (hil : 5*L n/4 < (i : ℝ)) (hw : w ≤ 1) :
    (s.choose i : ℝ) * (n.choose (t-i) : ℝ) * (w * (2 : ℝ)^(d i - d t)) ≤
      (2 : ℝ)^(-(98/100)*L n) := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  have hs' : (s.choose i : ℝ) ≤ (t : ℝ)^(t-i) := by
    have e := Nat.choose_le_pow t (t-i)
    rw [Nat.choose_symm hi'.le] at e
    exact_mod_cast (Nat.choose_le_choose i hs).trans e
  have hb : (n.choose (t-i) : ℝ) ≤ (n : ℝ)^(t-i) := by exact_mod_cast Nat.choose_le_pow n (t-i)
  calc
    _ ≤ (s.choose i : ℝ) * (n.choose (t-i) : ℝ) * (2 : ℝ)^(d i - d t) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hw) (by positivity)
    _ ≤ ((2 : ℝ)^(L n/1000))^(t-i) * (n : ℝ)^(t-i) * (2 : ℝ)^(d i - d t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (hs'.trans (pow_le_pow_left₀ (by positivity) ht' _)) hb (by positivity) (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [hn, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le,
        ← Real.rpow_add h0, ← Real.rpow_add h0, Nat.cast_sub hi'.le]
      apply Real.rpow_le_rpow_of_exponent_le h1
      unfold d
      rw [Nat.cast_choose_two, Nat.cast_choose_two]
      by_cases he : t = i+1
      · have ht : (t : ℝ) = i+1 := by exact_mod_cast he
        rw [ht] at htl ⊢
        linarith only [hL,htl]
      have he' : (i : ℝ)+2 ≤ t := by exact_mod_cast (show i+2 ≤ t by omega)
      have hsum : (32/10)*L n ≤ (t : ℝ)+i-1 := by linarith only [hL,htl,hil]
      have hm := mul_le_mul_of_nonneg_right hsum (show (0 : ℝ) ≤ (t : ℝ)-i by linarith)
      have hm' := mul_le_mul_of_nonneg_left he' (show 0 ≤ L n by linarith)
      linarith only [hm,hm',hL]
theorem L40b_aux13 (S : Fam n) (U : Block n) (t i : ℕ)
    (h : ∀ V ∈ S, V.card = t ∧ (U ∩ V).card = i) :
    S.card ≤ (U.card.choose i) * (n.choose (t-i)) := by
  let R := U.powersetCard i ×ˢ (Finset.univ : Block n).powersetCard (t-i)
  have e : R.card = (U.card.choose i) * (n.choose (t-i)) := by
    simp [R, Finset.card_product, Finset.card_powersetCard]
  rw [← e]
  apply Finset.card_le_card_of_injOn (fun V => (U ∩ V, V \ U))
  · intro V hv
    obtain ⟨hV,hi⟩ := h V hv
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,hi⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    rw [Finset.card_sdiff,hV,hi]
  intro V _ D _ he
  have eq := congrArg (fun p : Block n × Block n => p.2 ∪ p.1) he
  change V \ U ∪ (U ∩ V) = D \ U ∪ (U ∩ D) at eq
  rwa [Finset.inter_comm U, Finset.inter_comm U, Finset.sdiff_union_inter,
    Finset.sdiff_union_inter] at eq
set_option maxHeartbeats 900000 in
theorem L40b_aux14 {w : ℕ → ℝ} (hL : 1000 ≤ L n)
    (hn : (n : ℝ) = (2 : ℝ)^L n)
    (ha : (A : ℝ)+1 ≤ (2 : ℝ)^(L n/1000))
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (S : Fam n) (U : Block n) (hu : U ∉ S)
    (hs : ∀ V ∈ S, U.card ≤ V.card ∧ V.card ≤ A ∧
      2*V.card ≤ n ∧ 1999*L n/1000 ≤ (V.card : ℝ)-1 ∧ w V.card * nu n V.card ≤ n) :
    (∑ V ∈ S with 2 ≤ (U ∩ V).card, w V.card * (2 : ℝ)^(d (U ∩ V).card - d V.card)) ≤
      (2 : ℝ)^(-(96/100)*L n) := by
  let R := S.filter (fun V => 2 ≤ (U ∩ V).card)
  let g' := fun V : Block n => (V.card,(U ∩ V).card)
  let T := Finset.range (A+1) ×ˢ Finset.range (A+1)
  let f := fun V : Block n => w V.card * (2 : ℝ)^(d (U ∩ V).card - d V.card)
  have ht (V) (hv : V ∈ R) : g' V ∈ T := by
    have hv' := (hs V (Finset.mem_filter.mp hv).1).2.1
    have hx : (U ∩ V).card ≤ V.card := Finset.card_le_card Finset.inter_subset_right
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show V.card < A+1 by omega),
      Finset.mem_range.mpr (show (U ∩ V).card < A+1 by omega)⟩
  let C := (2 : ℝ)^(-(98/100)*L n)
  have bound (p : ℕ × ℕ) (_ : p ∈ T) : (∑ V ∈ R with g' V = p, f V) ≤ C := by
    obtain ⟨t,i⟩ := p
    let D := R.filter (fun V => g' V = (t,i))
    have he (V) (hv : V ∈ D) : V.card = t ∧ (U ∩ V).card = i := by
      simpa [g'] using (Finset.mem_filter.mp hv).2
    by_cases hD : D.Nonempty
    · obtain ⟨V,hv⟩ := hD
      obtain ⟨hV,hi⟩ := he V hv
      obtain ⟨hv',hi'⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
      obtain ⟨hs',ha',ht',hl,hm⟩ := hs V hv'
      rw [hV] at hs' ha' ht' hl hm
      rw [hi] at hi'
      have hit : i < t := by
        by_contra! hg
        have e := Finset.eq_of_subset_of_card_le
          (show U ∩ V ⊆ V from Finset.inter_subset_right) (by omega)
        have hsub : V ⊆ U := by rw [← e]; exact Finset.inter_subset_left
        have ev := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hu (ev ▸ hv')
      have ht0 : (t : ℝ) ≤ (2 : ℝ)^(L n/1000) :=
        le_trans (Nat.cast_le.mpr ha') (by linarith only [ha])
      calc
        _ = ∑ _V ∈ D, w t * (2 : ℝ)^(d i - d t) := by
          apply Finset.sum_congr rfl
          intro X hx
          unfold f
          rw [(he X hx).1,(he X hx).2]
        _ = (D.card : ℝ) * (w t * (2 : ℝ)^(d i - d t)) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ (U.card.choose i : ℝ) * (n.choose (t-i) : ℝ) * (w t * (2 : ℝ)^(d i - d t)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw _).1 (by positivity))
          exact_mod_cast L40b_aux13 D U t i he
        _ ≤ C := by
          rcases le_or_gt (i : ℝ) (5*L n/4) with h|h
          · exact L40b_aux11 hL hn ht' hs' ht0 hi' hit h (hw t).1 hm
          exact L40b_aux12 hL hn hs' ht0 hl hit h (hw t).2
    change (∑ V ∈ D, f V) ≤ C
    rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.sum_empty]
    unfold C
    positivity
  change (∑ V ∈ R, f V) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to ht f]
  refine (Finset.sum_le_sum bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold T C
  rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ha ha (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  linarith
set_option maxHeartbeats 700000 in
theorem L40b_aux15 (hn : cutoff ≤ n) :
    10000000000000000 ≤ L n ∧ (n : ℝ) = (2 : ℝ)^L n ∧
    1000*L n ≤ (2 : ℝ)^(L n/1000) ∧
    0 ≤ Real.log (L n) / Real.log 2 ∧ Real.log (L n) / Real.log 2 ≤ L n/1000000 := by
  let f := fun m : ℕ => 2 ^ m
  have hf (m : ℕ) : m ≤ f m := Nat.lt_two_pow_self.le
  have step (m j : ℕ) : m ≤ f^[j] m := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hf _)
  have hlower (m : ℕ) (hm : 2^m ≤ n) : (m : ℝ) ≤ L n ∧ (n : ℝ) = (2 : ℝ)^L n := by
    have hc : (2 : ℝ)^m ≤ (n : ℝ) := by exact_mod_cast hm
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) m) hc
    have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    constructor
    · apply (le_div_iff₀ h2).mpr
      have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) m) hc
      rw [Real.log_pow] at h
      exact h
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), L,
      mul_div_cancel₀ _ h2.ne', Real.exp_log h0]
  have hi : 10000000000000000 ≤ f^[4] 10000 := by
    rw [Function.iterate_succ_apply]
    have ht : 10000000000000000 ≤ f 10000 :=
      le_trans (show (10000000000000000 : ℕ) ≤ 2 ^ 60 by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num : (60 : ℕ) ≤ 10000))
    exact ht.trans (step _ 3)
  have hbase : ∀ m : ℕ, 10000000000000000 ≤ m → f m ≤ n →
      10000000000000000 ≤ L n ∧ (n : ℝ) = (2 : ℝ)^L n := by
    intro m hm hn'
    obtain ⟨h₁,h₂⟩ := hlower m hn'
    exact ⟨le_trans (by exact_mod_cast hm : (10000000000000000 : ℝ) ≤ m) h₁,h₂⟩
  have heq : cutoff = f (f^[4] 10000) := Function.iterate_succ_apply' f 4 10000
  rw [heq] at hn
  obtain ⟨hl, hb⟩ := hbase _ hi hn
  clear hn heq hi
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 ≤ L n := by linarith
  refine ⟨hl, hb, ?_, div_nonneg (Real.log_nonneg (by linarith)) h2.le, ?_⟩
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e : L n/2000 ≤ Real.log 2 * (L n/1000) := by
      linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hp, hp]
    refine le_trans ?_ (Real.exp_le_exp.mpr e)
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ L n/2000 by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith only [mul_le_mul_of_nonneg_right hl hp, he, hp]
  apply (div_le_iff₀ h2).mpr
  have hh := Real.log_le_rpow_div hp (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hh
  have hl' : 100000000 ≤ Real.sqrt (L n) := by
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (L n)]
  have hm := mul_le_mul_of_nonneg_right hl' (Real.sqrt_nonneg (L n))
  rw [← sq, Real.sq_sqrt hp] at hm
  linarith only [hm, hh, hp, mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hp]
set_option maxHeartbeats 500000 in
theorem L40b_aux16 (m : ℕ) :
    let E := (m : ℝ) * Real.log m - Real.log (m.factorial : ℝ)
    0 ≤ E ∧ 9/10 * ((m : ℝ)-10) ≤ E ∧ E ≤ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    dsimp only at ih ⊢
    have hm := Nat.cast_nonneg (α := ℝ) m
    have hp : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hp' : (0 : ℝ) < (m : ℝ)+1 := by linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hp'.ne' hp.ne']
    by_cases h : m = 0
    · subst m
      norm_num
    have h0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hu := Real.log_le_sub_one_of_pos (div_pos hp' h0)
    rw [Real.log_div hp'.ne' h0.ne'] at hu
    have hh := mul_le_mul_of_nonneg_right hu h0.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ h0.ne'] at hh
    have hl := Real.log_le_sub_one_of_pos (div_pos h0 hp')
    rw [Real.log_div h0.ne' hp'.ne'] at hl
    have hd := mul_le_mul_of_nonneg_right hl hp'.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp'.ne'] at hd
    have hn := mul_le_mul_of_nonneg_left (Real.log_le_log h0 (show (m : ℝ) ≤ m+1 by linarith)) hm
    constructor
    · linarith only [hn,ih.1]
    constructor
    · by_cases h9 : (m : ℝ) ≤ 9
      · linarith only [hn,ih.1,h9]
      have hx := mul_le_mul_of_nonneg_right hd hm
      apply le_of_mul_le_mul_right _ hp'
      linarith only [hx, mul_le_mul_of_nonneg_right ih.2.1 hp'.le, le_of_not_ge h9]
    linarith only [hh,ih.2.2]
theorem L40b_aux17 (hA : 1 ≤ A) (ha : 101*A ≤ n) :
    (A : ℝ) * Real.log n - (A : ℝ)/100 ≤ Real.log (n.choose A : ℝ) + Real.log (A.factorial : ℝ) ∧
    Real.log (n.choose A : ℝ) + Real.log (A.factorial : ℝ) ≤ (A : ℝ) * Real.log n := by
  have han : A ≤ n := by omega
  have ha' : 101*(A : ℝ) ≤ n := by exact_mod_cast ha
  have h1 : (0 : ℝ) < (n : ℝ)-A := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hn : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) A]
  have hf : 0 < (A.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos A
  have hc : 0 < (n.choose A : ℝ) := by exact_mod_cast Nat.choose_pos han
  have he : ((n-A : ℕ) : ℝ)^A ≤ (n.descFactorial A : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (show n-A ≤ n+1-A by omega) A).trans
      (Nat.pow_sub_le_descFactorial n A)
  rw [Nat.cast_sub han] at he
  have hu : (n.descFactorial A : ℝ) ≤ (n : ℝ)^A := by
    exact_mod_cast Nat.descFactorial_le_pow n A
  have e : (n.descFactorial A : ℝ) = (A.factorial : ℝ)*(n.choose A : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [e] at he hu
  have h₁ := Real.log_le_log (pow_pos h1 _) he
  have h₂ := Real.log_le_log (mul_pos hf hc) hu
  rw [Real.log_pow, Real.log_mul hf.ne' hc.ne'] at h₁ h₂
  have h₃ := Real.log_le_sub_one_of_pos (div_pos hn h1)
  rw [Real.log_div hn.ne' h1.ne'] at h₃
  have h₄ : (n : ℝ) / ((n : ℝ)-A) ≤ 101/100 := (div_le_iff₀ h1).mpr (by linarith)
  have h₅ := mul_le_mul_of_nonneg_left (show Real.log n - Real.log ((n : ℝ)-A) ≤ 1/100 by
    linarith only [h₃,h₄]) (Nat.cast_nonneg (α := ℝ) A)
  constructor <;> linarith only [h₁,h₂,h₅]
set_option maxHeartbeats 800000 in
theorem L40b_aux18 (h : Sparse n A x) (hA : 1 ≤ A) (ha : 101*A ≤ n)
    (hL : 10000000000000000 ≤ L n)
    (hlo : 199*L n/100 ≤ A) (hhi : (A : ℝ) ≤ 201*L n/100) :
    85/100*(A : ℝ) ≤ (x*L n - (A : ℝ)*(g n+1-A)/2)*Real.log 2 ∧
      (x*L n - (A : ℝ)*(g n+1-A)/2)*Real.log 2 ≤ 101/100*(A : ℝ) := by
  have h0 : 0 < (A : ℝ) := by exact_mod_cast hA
  have h1 : 0 < 2*L n := by linarith
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < (n.choose A : ℝ) := by exact_mod_cast Nat.choose_pos (show A ≤ n by omega)
  have hn := congrArg Real.log h.2.1
  unfold nu powN at hn
  rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_rpow hr] at hn
  have hl := Real.log_le_sub_one_of_pos (div_pos h1 h0)
  have hu := Real.log_le_sub_one_of_pos (div_pos h0 h1)
  rw [Real.log_div h1.ne' h0.ne'] at hl
  rw [Real.log_div h0.ne' h1.ne'] at hu
  have hlow : 2*L n / A ≤ 101/100 := (div_le_iff₀ h0).mpr (by linarith)
  have hupp : (A : ℝ)/(2*L n) ≤ 101/100 := (div_le_iff₀ h1).mpr (by linarith)
  have htl := mul_le_mul_of_nonneg_left (show Real.log (2*L n) - Real.log A ≤ 1/100 by
    linarith only [hl,hlow]) h0.le
  have htu := mul_le_mul_of_nonneg_left (show Real.log A - Real.log (2*L n) ≤ 1/100 by
    linarith only [hu,hupp]) h0.le
  have eq : (x*L n - (A : ℝ)*(g n+1-A)/2)*Real.log 2 =
      Real.log (n.choose A : ℝ) - (A : ℝ)*Real.log n + (A : ℝ)*Real.log (2*L n) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : L n ≠ 0)]
    have ex : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ h2.ne'
    have ey : (2 * Real.log (L n) / Real.log 2) * Real.log 2 =
        2 * Real.log (L n) := div_mul_cancel₀ _ h2.ne'
    unfold d at hn
    rw [Nat.cast_choose_two] at hn
    unfold g
    linarith only [hn, congrArg (fun t => x*t) ex, congrArg (fun t => (A : ℝ)*t) ex,
      congrArg (fun t => (A : ℝ)*t) ey]
  rw [eq]
  obtain ⟨_,hfl,hfu⟩ := L40b_aux16 A
  obtain ⟨hcl,hcu⟩ := L40b_aux17 hA ha
  constructor <;> linarith only [htl,htu,hfl,hfu,hcl,hcu,hlo,hL]
set_option maxHeartbeats 500000 in
theorem L40b_aux19 (h : Sparse n A x) (hA : 1 ≤ A) (ha : 101*A ≤ n)
    (hL : 10000000000000000 ≤ L n) (hl : 0 ≤ Real.log (L n) / Real.log 2)
    (hu : Real.log (L n) / Real.log 2 ≤ L n/1000000) :
    14/10 ≤ ((A-1 : ℕ) : ℝ) - g n ∧ ((A-1 : ℕ) : ℝ) - g n ≤ 27/10 := by
  have hg := abs_le.mp h.1
  unfold g at hg
  rw [mul_div_assoc] at hg
  have hlo : 199*L n/100 ≤ A := by linarith
  have hhi : (A : ℝ) ≤ 201*L n/100 := by linarith
  obtain ⟨h₁,h₂⟩ := L40b_aux18 h hA ha hL hlo hhi
  have h0 : 0 < (A : ℝ) := by exact_mod_cast hA
  have hx : 0 ≤ x*L n - (A : ℝ)*(g n+1-A)/2 :=
    le_of_mul_le_mul_right (by rw [zero_mul]; linarith only [h₁,h0])
      (show 0 < Real.log 2 by linarith [Real.log_two_gt_d9])
  have h₃ := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9]) hx
  have h₄ := mul_le_mul_of_nonneg_left
    (show 69/100 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hx
  have hl' := mul_le_mul_of_nonneg_right h.2.2.1 (show 0 ≤ L n by linarith)
  have hu' := mul_le_mul_of_nonneg_right h.2.2.2 (show 0 ≤ L n by linarith)
  rw [Nat.cast_sub hA,Nat.cast_one]
  constructor
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h₁,h₃,hu',hlo,h0]
  apply le_of_mul_le_mul_left _ h0
  linarith only [h₂,h₄,hl',hhi,h0]
set_option maxHeartbeats 500000 in
theorem L40b_aux20 (h : Sparse n A x) (ht : typical n A H)
    (hj : j ∈ maxSet H) (hn : (n : ℝ) = (2 : ℝ)^L n)
    (hL : 1000 ≤ L n) (hz : 1000*L n ≤ (2 : ℝ)^(L n/1000)) :
    (j : ℝ)*(4*L n) ≤ (n : ℝ)/1000 := by
  have hj' : j ≤ H.card := by
    have h' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  have hb : (j : ℝ) ≤ 2 * powN n x := by
    rw [← h.2.1]
    exact le_trans (Nat.cast_le.mpr hj') ht.1.1
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hk : 2*(4*L n)*1000 ≤ (2 : ℝ)^(2*L n/1000) := by
    rw [show 2*L n/1000 = L n/1000 + L n/1000 by ring, Real.rpow_add h2]
    have hm := mul_le_mul hz hz (by linarith) (by linarith)
    linarith only [hm,mul_le_mul_of_nonneg_right hL (show 0 ≤ L n by linarith),hL]
  refine le_trans (mul_le_mul_of_nonneg_right hb (by linarith)) ?_
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr
  calc
    _ = powN n x * (2*(4*L n)*1000) := by ring
    _ ≤ powN n x * (2 : ℝ)^(2*L n/1000) := mul_le_mul_of_nonneg_left hk (by unfold powN; positivity)
    _ ≤ _ := by
      unfold powN
      rw [hn, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith only [mul_le_mul_of_nonneg_left h.2.2.2 (show 0 ≤ L n by linarith),hL]
set_option maxHeartbeats 800000 in
theorem L40b_aux21 (h : Sparse n A x) (hk : Win n k)
    (hL : 10000000000000000 ≤ L n) (hg : g n ≤ 2*L n)
    (hA : (A : ℝ) ≤ 3*L n)
    (hj : (j : ℝ)*(4*L n) ≤ (n : ℝ)/1000)
    (hoff : 14/10 ≤ ((A-1 : ℕ) : ℝ) - g n ∧ ((A-1 : ℕ) : ℝ) - g n ≤ 27/10) :
    Params n (n-A*j) (k-j) (A-1) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := hk.1; omega)
  have hs : 100 ≤ Real.sqrt (L n) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ L n by linarith), Real.sqrt_nonneg (L n)]
  have hw : |(n : ℝ)/k - g n| ≤ 1/100 := hk.2.2.trans
    (one_div_le_one_div_of_le (by norm_num) hs)
  rw [abs_le] at hw
  have hl : (g n - 1/100)*(k : ℝ) ≤ n := (le_div_iff₀ hkp).mp (by linarith)
  have hu : (n : ℝ) ≤ (g n + 1/100)*(k : ℝ) := (div_le_iff₀ hkp).mp (by linarith)
  have hkn := hu.trans (mul_le_mul_of_nonneg_right
    (show g n + 1/100 ≤ 4*L n by linarith) hkp.le)
  have hjk : 1000*(j : ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*L n by linarith)
    linarith only [hj,hkn]
  have hjk' : j < k := by exact_mod_cast (show (j : ℝ) < k by linarith)
  have hmn : (A : ℝ)*j ≤ (n : ℝ)/1000 := by
    linarith only [hj, mul_le_mul_of_nonneg_right (show (A : ℝ) ≤ 4*L n by linarith)
      (Nat.cast_nonneg (α := ℝ) j)]
  have haj : A*j ≤ n := by
    have : (A : ℝ)*j ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hm : 85*n ≤ 100*(n-A*j) := by
    have hm' : 85*(n : ℝ) ≤ 100*((n-A*j : ℕ) : ℝ) := by
      rw [Nat.cast_sub haj, Nat.cast_mul]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hm'
  refine ⟨hm,Nat.sub_le _ _,by omega,?_⟩
  rw [Nat.cast_sub haj, Nat.cast_mul, Nat.cast_sub hjk'.le]
  have hp : 0 < (k : ℝ)-j := by linarith
  have ha := abs_le.mp h.1
  have lo : g n - 1/10 ≤ ((n : ℝ) - A*j)/((k : ℝ)-j) := by
    apply (le_div_iff₀ hp).mpr
    linarith only [hl,hjk,hkp,mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg (α := ℝ) j)]
  have up : ((n : ℝ) - A*j)/((k : ℝ)-j) ≤ g n + 1/10 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hu,hjk,hkp,mul_le_mul_of_nonneg_right ha.1 (Nat.cast_nonneg (α := ℝ) j)]
  rw [abs_le]
  constructor
  · constructor <;> linarith only [lo,up]
  constructor <;> linarith only [lo,up,hoff.1,hoff.2]
theorem L40b_aux22 {M K c : ℕ} (cat : Catalog n) (hp : Params n M K c)
    (hc : 1 ≤ c) (hk : K ≤ n) (hv : 0 < nu n c) :
    let q := topCount M K c / nu n c
    0 ≤ q ∧ q * nu n c ≤ n := by
  let z := zeta M K c
  have hz : Saddle M K c z := Classical.epsilon_spec (cat M K c hp).1.exists
  have hpos (i) : 0 < wt z i := by
    have := hz.1
    unfold wt
    positivity
  have he : wt z c ≤ Hpoly c z :=
    Finset.single_le_sum (f := wt z) (fun i _ => (hpos i).le) (Finset.mem_Icc.mpr ⟨hc,le_rfl⟩)
  have he' := (hpos c).trans_le he
  have hd : distSize c z c ≤ 1 := by
    apply (div_le_iff₀ he').mpr
    simpa using he
  have hd' : 0 ≤ distSize c z c := div_nonneg (hpos c).le he'.le
  have h0 : 0 ≤ topCount M K c := mul_nonneg (by positivity) hd'
  dsimp only
  rw [div_mul_cancel₀ _ hv.ne']
  exact ⟨div_nonneg h0 hv.le, (mul_le_of_le_one_right (Nat.cast_nonneg K) hd).trans
    (Nat.cast_le.mpr hk)⟩
set_option maxHeartbeats 500000 in
theorem L40b_aux23 (c : ℕ) (P : Fam n) (G : Graph n) (hp : proper G P)
    (q : ℝ) (w : ℕ → ℝ) (hw : w c = 1-Real.exp (-q)) :
    let T := (Finset.univ : Block n).powersetCard c \ P
    Real.exp (-q * smallY c Finset.univ G) =
      Real.exp (-q * num P (fun U => U.card = c)) *
        ∏ V ∈ T, if indep G V then 1-w V.card else 1 := by
  intro T
  have hy : smallY c Finset.univ G = ((family c G).card : ℝ) := by
    have all (S : Fam n) (p : Block n → Prop) (h : ∀ U, p U) : num S p = (S.card : ℝ) := by
      unfold num
      rw [Finset.filter_eq_self.mpr (fun U _ => h U)]
    exact all (family c G) (fun U => U ⊆ Finset.univ) (fun U => Finset.subset_univ U)
  have he : ((family c G ∩ P).card : ℝ) = num P (fun U => U.card = c) := by
    unfold num
    apply congrArg (fun S : Fam n => (S.card : ℝ))
    ext U
    simp only [family, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,hp U h.1⟩,h.1⟩⟩
  have hf : T.filter (indep G) = family c G \ P := by
    ext V
    simp [T, Finset.mem_powersetCard, family, and_assoc, and_comm, and_left_comm]
  have ht : (∏ V ∈ T, if indep G V then 1-w V.card else 1) =
      ∏ _V ∈ T.filter (indep G), Real.exp (-q) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro V hv
    have e := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hv).1).2
    rw [e,hw,sub_sub_cancel]
  have hc := Finset.card_sdiff_add_card_inter (family c G) P
  rw [hy,ht,Finset.prod_const,hf,← Real.exp_nat_mul,← Real.exp_add,← he]
  congr 1
  rw [← hc, Nat.cast_add]
  ring
set_option maxHeartbeats 650000 in
theorem L40b_aux24 {B : ℕ} (hb : B < A) (H P : Fam n) (q : ℝ) (w : ℕ → ℝ)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (hwb : w B = 1-Real.exp (-q))
    (hb' : B = A-1) :
    let X := (Finset.univ : Block n).powersetCard A \ H
    let Y' := (Finset.univ : Block n).powersetCard B \ P
    let W := fun G : Graph n => ∏ V ∈ X ∪ Y', if indep G V then 1-w V.card else 1
    forcePhi A H P Finset.univ q 0 ≤
      Real.exp (-q * num P (fun U => U.card = B)) * av (allG n) W := by
  intro X Y' W
  have hx (U) (h : U ∈ X) : U.card = A :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
  have hy (U) (h : U ∈ Y') : U.card = B :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
  have dis : Disjoint X Y' := Finset.disjoint_left.mpr (fun U h h' =>
    hb.ne ((hy U h').symm.trans (hx U h)))
  have hm : Monotone W := (L40b_aux7 (X ∪ Y') w hw).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L40b_aux4 (H ∪ P) W hm) (Real.exp_pos _).le)
  unfold forcePhi av
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro G hG
  by_cases he : family A G = H
  · have hP : proper G P := fun U h =>
      (Finset.mem_filter.mp hG).2 U (Finset.mem_union.mpr (Or.inr h))
    have e : (∏ U ∈ X, if indep G U then 1-w U.card else 1) = 1 := by
      apply Finset.prod_eq_one
      intro U hu
      have hn : ¬ indep G U := by
        intro h
        apply (Finset.mem_sdiff.mp hu).2
        rw [← he]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx U hu,h⟩
      rw [if_neg hn]
    rw [if_pos he,zero_mul,add_zero,← hb']
    unfold W
    rw [Finset.prod_union dis,e,one_mul]
    exact (L40b_aux23 B P G hP q w hwb).le
  rw [if_neg he]
  exact mul_nonneg (Real.exp_pos _).le ((L40b_aux7 (X ∪ Y') w hw).2.1 G)
theorem L40b_aux25 (c : ℕ) (P : Fam n) (w : ℕ → ℝ)
    (hw : 0 ≤ w c ∧ w c ≤ 1) (hp : (P.card : ℝ) ≤ 2*n)
    (hn : (n : ℝ) = (2 : ℝ)^L n) (hl : L n ≤ d c) :
    w c * nu n c - 2 ≤
      ∑ V ∈ (Finset.univ : Block n).powersetCard c \ P, w V.card * (2 : ℝ)^(-d V.card) := by
  let X := (Finset.univ : Block n).powersetCard c
  have hX : X.card = n.choose c := by simp [X, Finset.card_powersetCard]
  have hs : (∑ V ∈ X \ P, w V.card * (2 : ℝ)^(-d V.card)) =
      ((X \ P).card : ℝ) * (w c * (2 : ℝ)^(-d c)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro V hv
    rw [(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hv).1).2]
  have hi : ((X ∩ P).card : ℝ) ≤ 2*n :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hp
  have hu : (n : ℝ)*(2 : ℝ)^(-d c) ≤ 1 := by
    rw [hn, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show L n + -d c ≤ 0 by linarith)
  have hcut := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (Nat.cast_nonneg (X ∩ P).card) hw.2).trans hi)
    (show 0 ≤ (2 : ℝ)^(-d c) by positivity)
  have hc := Finset.card_sdiff_add_card_inter X P
  rw [hX] at hc
  rw [hs,nu,← hc,Nat.cast_add]
  linarith only [hu,hcut]
theorem L40b_aux26 {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ 1-Real.exp (-q) ∧ 1-Real.exp (-q) ≤ 1 ∧ 1-Real.exp (-q) ≤ q ∧
      q-q^2/2 ≤ 1-Real.exp (-q) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    sub_le_self _ (Real.exp_pos _).le, by linarith [Real.one_sub_le_exp_neg q], ?_⟩
  have he := Real.sum_le_exp_of_nonneg hq 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hm := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1-q+q^2/2 by nlinarith [sq_nonneg (1-q)])
  have hn : 1 ≤ Real.exp q * (1-q+q^2/2) := by
    linarith only [hm, show 0 ≤ q^4 by positivity]
  rw [Real.exp_neg]
  have h := (div_le_iff₀ (Real.exp_pos q)).mpr
    (show 1 ≤ (1-q+q^2/2) * Real.exp q by rw [mul_comm]; exact hn)
  rw [one_div] at h
  linarith
theorem L40b_aux27 (hL : 1000 ≤ L n) (hn : (n : ℝ) = (2 : ℝ)^L n) :
    let δ := (2 : ℝ)^(-(96/100)*L n)
    0 ≤ δ ∧ δ ≤ 1 ∧ 4 + δ*(2*n) ≤ powN n (1/10) := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  intro δ
  refine ⟨by unfold δ; positivity, ?_, ?_⟩
  · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h1
      (show -(96/100)*L n ≤ 0 by linarith)
  have ha : δ * n = (2 : ℝ)^(L n/25) := by
    unfold δ
    rw [hn, ← Real.rpow_add h0]
    congr 1
    ring
  have hb : 1 ≤ (2 : ℝ)^(L n/25) := Real.one_le_rpow h1 (by linarith)
  calc
    _ ≤ (2 : ℝ)^(3 : ℕ) * (2 : ℝ)^(L n/25) := by linarith only [ha,hb]
    _ ≤ _ := by
      unfold powN
      rw [hn, ← Real.rpow_mul h0.le, ← Real.rpow_natCast, ← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le h1
      push_cast
      linarith
theorem L40b_aux28 {q v m a δ z : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) (hm : m ≤ n)
    (hqn : q*v ≤ n) (ha : m-2 + ((1-Real.exp (-q))*v-2) ≤ a)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hz : 4 + δ*(2*n) ≤ z) :
    -(1-δ)*a ≤ -m-q*v+q^2*v/2+z := by
  obtain ⟨_,_,hu,hl⟩ := L40b_aux26 hq
  have hy := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd)
  have hx := mul_le_mul_of_nonneg_left
    (add_le_add hm ((mul_le_mul_of_nonneg_right hu hv).trans hqn)) hδ
  linarith only [hx,hy,hδ,hz,mul_le_mul_of_nonneg_right hl hv]
set_option maxHeartbeats 1200000 in
theorem L40b_aux29 (hL : 1000 ≤ L n) (hn : (n : ℝ) = (2 : ℝ)^L n)
    (ha : (A : ℝ)+1 ≤ (2 : ℝ)^(L n/1000)) (ht : 2*A ≤ n)
    (hl : 1999*L n/1000 ≤ ((A-1 : ℕ) : ℝ)-1) (hb : A-1 < A)
    (hm : nu n A ≤ n) (hh : (H.card : ℝ) ≤ 2*n) (P : Fam n)
    (hp : (P.card : ℝ) ≤ 2*n) (q : ℝ) (hq : 0 ≤ q) (hqv : q * nu n (A-1) ≤ n) :
    forcePhi A H P Finset.univ q 0 ≤ Real.exp
      (-nu n A - q*nu n (A-1) + q^2*nu n (A-1)/2 -
        q * num P (fun U => U.card = A-1) + powN n (1/10)) := by
  let B := A-1
  let X := (Finset.univ : Block n).powersetCard A \ H
  let Y' := (Finset.univ : Block n).powersetCard B \ P
  let w := fun t : ℕ => if t = A then (1 : ℝ) else 1-Real.exp (-q)
  let a := fun V : Block n => w V.card * (2 : ℝ)^(-d V.card)
  let δ := (2 : ℝ)^(-(96/100)*L n)
  have hwa : w A = 1 := if_pos rfl
  have hwb : w B = 1-Real.exp (-q) := if_neg hb.ne
  obtain ⟨hβ,hβ1,hβq,_⟩ := L40b_aux26 hq
  have hw (t) : 0 ≤ w t ∧ w t ≤ 1 := by unfold w; split <;> constructor <;> first | assumption | norm_num
  have hv : 0 ≤ nu n B := by unfold nu; positivity
  have hx (U) (h : U ∈ X) : U.card = A :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
  have hy (U) (h : U ∈ Y') : U.card = B :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
  have dis : Disjoint X Y' := Finset.disjoint_left.mpr (fun U h h' =>
    hb.ne ((hy U h').symm.trans (hx U h)))
  have hl' (t : ℕ) (h : B ≤ t) : 1999*L n/1000 ≤ (t : ℝ)-1 :=
    hl.trans (sub_le_sub_right (Nat.cast_le.mpr h) _)
  have hdl (t : ℕ) (h : B ≤ t) : L n ≤ d t := by
    unfold d
    rw [Nat.cast_choose_two]
    have h₁ := hl' t h
    nlinarith only [hL,h₁,mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ t by linarith)
      (show 0 ≤ (t : ℝ)-1 by linarith)]
  obtain ⟨hδ,hd,hz⟩ := L40b_aux27 hL hn
  have hu : av (allG n) (fun G => ∏ V ∈ X ∪ Y', if indep G V then 1-w V.card else 1) ≤
      Real.exp (-(1-δ) * ∑ V ∈ X ∪ Y', a V) := by
    apply L40b_aux9 _ w hw _ hd
    intro U _ R hr hu hmin
    apply L40b_aux14 hL hn ha hw R U hu
    intro V hv'
    refine ⟨hmin V hv',?_⟩
    rcases Finset.mem_union.mp (hr hv') with h|h
    · rw [hx _ h,hwa,one_mul]
      exact ⟨le_rfl,ht,hl' A hb.le,hm⟩
    rw [hy _ h,hwb]
    exact ⟨hb.le,(Nat.mul_le_mul_left 2 hb.le).trans ht,hl' B le_rfl,
      (mul_le_mul_of_nonneg_right hβq hv).trans hqv⟩
  have hX := L40b_aux25 A H w (hw A) hh hn (hdl A hb.le)
  have hY := L40b_aux25 B P w (hw B) hp hn (hdl B le_rfl)
  rw [hwa,one_mul] at hX
  rw [hwb] at hY
  have hs : nu n A-2 + ((1-Real.exp (-q))*nu n B-2) ≤ ∑ V ∈ X ∪ Y', a V := by
    rw [Finset.sum_union dis]
    exact add_le_add hX hY
  have he := L40b_aux28 hq hv hm hqv hs hδ hd hz
  refine (L40b_aux24 hb H P q w hw hwb rfl).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [B,δ] at he ⊢
  linarith only [he]
set_option maxHeartbeats 1000000 in
theorem L40b (hn : cutoff ≤ n) (h : Sparse n A x) (avd : NoHits)
    (ht : typical n A H) (cat : Catalog n) : UnrestrictedPhi A H := by
  obtain ⟨hL,hn',hz,hl,hu⟩ := L40b_aux15 hn
  clear hn
  have hl0 : 1000 ≤ L n := by linarith
  have hL0 : 0 ≤ L n := by linarith
  have hg : 199*L n/100 ≤ g n ∧ g n ≤ 2*L n := by
    unfold g
    rw [mul_div_assoc 2 (Real.log (L n)) (Real.log 2)]
    constructor <;> linarith only [hL,hl,hu]
  have ha1 : 1 ≤ A := by
    exact_mod_cast (show (1 : ℝ) ≤ A by linarith [hg.1,(abs_le.mp h.1).1])
  have hA : (A : ℝ) ≤ 3*L n := by linarith [hg.2,(abs_le.mp h.1).2]
  have hB : 1999*L n/1000 ≤ ((A-1 : ℕ) : ℝ)-1 := by
    rw [Nat.cast_sub ha1,Nat.cast_one]
    have ha := (abs_le.mp h.1).1
    unfold g at ha
    rw [mul_div_assoc] at ha
    linarith only [hL,hu,ha]
  have hB1 : 1 ≤ A-1 := by
    exact_mod_cast (show (1 : ℝ) ≤ ((A-1 : ℕ) : ℝ) by linarith)
  have hza : (A : ℝ)+1 ≤ (2 : ℝ)^(L n/1000) := by linarith
  have hnz : (2 : ℝ)^(L n/1000) ≤ (n : ℝ) := by
    rw [hn']
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hbig : 101*A ≤ n := by
    exact_mod_cast (show (101 : ℝ)*A ≤ n by linarith)
  have hoff := L40b_aux19 h ha1 hbig hL hl hu
  have hat : 2*A ≤ n := by
    exact_mod_cast (show (2 : ℝ)*A ≤ n by linarith)
  have hm : nu n A ≤ n := by
    rw [h.2.1,powN,hn',← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_of_le_one_right hL0 (by linarith [h.2.2.2])
  have hh : (H.card : ℝ) ≤ 2*n :=
    ht.1.1.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  intro j hj D _ k hk P hp
  have hj' := L40b_aux20 h ht hj hn' hl0 hz
  have par := L40b_aux21 h hk hL hg.2 hA hj' hoff
  have hv : 0 < nu n (A-1) := by
    have hc := Nat.choose_pos (show A-1 ≤ n by omega)
    unfold nu
    positivity
  have hkn := (Nat.sub_le k j).trans hk.2.1
  have he : P.card = k-j := (Finset.mem_filter.mp hp).2.2.2.1
  have hp' : (P.card : ℝ) ≤ 2*n := by
    have hc : (P.card : ℝ) ≤ n := Nat.cast_le.mpr (he.le.trans hkn)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hq,hqv⟩ := L40b_aux22 cat par hB1 hkn hv
  exact L40b_aux29 hl0 hn' hza hat hB (by omega) hm hh P hp' _ hq hqv
def fewB (n A : ℕ) (x : ℝ) (G : Graph n) :=
  Y (A-1) G ≤ nu n (A-1) + powN n ((1+x)/2 + 1/1000)
def FirstCost (n A : ℕ) (x : ℝ) (H : Fam n) : Prop :=
  ∀ k, Win n k → ∀ j ∈ maxSet H,
    av (fibers A H) (fun G => if fewB n A x G then
      ∑ P ∈ matchings H j, num (bins (leftV P) (k-j) (A-1)) (proper G)
      else 0) ≤ Real.exp (value A k H j + thinT n / 2)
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
theorem L47a_aux6 (hn : cutoff ≤ n) (h : Sparse n A x) :
    nu n (A-1) ≤ 8 * Real.log n * powN n (1+x) := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  obtain ⟨ha,hb,hc,_,hd,_⟩ := L47a_aux4 hn h.1
  clear hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hl' : 0 ≤ Real.log n := by linarith
  have hA : A-1+1 = A := Nat.sub_add_cancel (by omega)
  have hx := L47a_aux5 n (A-1)
  rw [hA, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, hA, h.2.1] at hx
  have hsub : A-1 ≤ n := by
    have hh : (A:ℝ) ≤ n := by linarith
    exact (Nat.sub_le A 1).trans (Nat.cast_le.mp hh)
  have he : (n:ℝ)/2 ≤ ((n-(A-1):ℕ):ℝ) := by
    rw [Nat.cast_sub hsub, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
    linarith
  have hv : 0 ≤ nu n (A-1) := by unfold nu; positivity
  have hp : (2:ℝ)^(A-1) ≤ (n:ℝ)^2 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le A 1)).trans hd
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n/2)
  calc
    _ ≤ nu n (A-1) * ((n-(A-1):ℕ):ℝ) := mul_le_mul_of_nonneg_left he hv
    _ = _ := hx.symm
    _ ≤ powN n x * (4 * Real.log n) * (n:ℝ)^2 := by unfold powN; gcongr
    _ = _ := by unfold powN; rw [Real.rpow_add hn', Real.rpow_one]; ring
theorem L47a (hn : cutoff ≤ n) (h : Sparse n A x) :
    let t := powN n ((1+x)/2 + 1/1000)
    let v := nu n (A-1)
    0 < t ∧ 1000 * ((L n)^4 / (n : ℝ)^2 * v^2 + v) ≤ err n/4*t^2 := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  obtain ⟨_,hu,_,_,he⟩ := L47a_aux2 hn
  have hm := L47a_aux3 hn
  have hv := L47a_aux6 hn h
  clear hn
  let z := Real.log n
  let v := nu n (A-1)
  have hp : 0 < (n:ℝ) := by linarith
  have hz : 1 ≤ z := by unfold z; linarith
  have hv0 : 0 ≤ v := by unfold v nu; positivity
  have bound : ∀ p : ℝ, p ≤ 100000000 * z^6 → p*v ≤ powN n (1 + x + 1/10000) * (8*z) := by
    intro p h'
    calc
      _ ≤ powN n (1/10000) * (8*z*powN n (1+x)) :=
        mul_le_mul (h'.trans hm) hv hv0 (by unfold powN; positivity)
      _ = _ := by unfold powN; rw [Real.rpow_add hp (1+x)]; ring
  have hx := h.2.2.2
  have hsq : (L n)^4 * v ≤ (n:ℝ)^2 := by
    have hu' := pow_le_pow_left₀ (by unfold L; positivity : 0 ≤ L n) hu 4
    have hm' : (L n)^4 * (8*z) ≤ 100000000*z^6 := by
      have aa := mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ 8*z)
      change (L n)^4 * (8*z) ≤ (2*z)^4 * (8*z) at aa
      linarith only [aa, pow_le_pow_right₀ hz (by decide : 5 ≤ 6), pow_nonneg (by linarith : 0 ≤ z) 6]
    have hh := bound _ hm'
    have hle := Real.rpow_le_rpow_of_exponent_le h1
      (by linarith : 1 + x + 1/10000 ≤ (2:ℝ))
    rw [Real.rpow_two] at hle
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 8*z)
    unfold powN at hh
    linarith only [hh, mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 8*z)]
  have ha : (L n)^4 / (n:ℝ)^2 * v^2 ≤ v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hsq hv0]
  let t := powN n ((1+x)/2 + 1/1000)
  have ht : 0 < t := by unfold t powN; positivity
  have hb : 8000 * z * v ≤ t^2 := by
    have hm' : 8000*z * (8*z) ≤ 100000000*z^6 := by
      linarith only [pow_le_pow_right₀ hz (by decide : 2 ≤ 6), sq_nonneg z]
    have hh := bound _ hm'
    have hle := Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num; linarith : 1 + x + 1/10000 ≤ ((1+x)/2+1/1000)*(↑(2:ℕ):ℝ))
    rw [Real.rpow_mul_natCast hp.le] at hle
    change powN n _ ≤ t^2 at hle
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 8*z)
    linarith only [hh, mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 8*z)]
  refine ⟨ht, ?_⟩
  rw [he]
  change 1000 * ((L n)^4 / (n:ℝ)^2 * v^2 + v) ≤ 1/z/4*t^2
  apply le_trans (b := 2000 * v)
  · linarith only [ha]
  have hz' : 0 < z := by linarith
  field_simp
  linarith only [hb]
theorem L47 (hn : cutoff ≤ n) (h : Sparse n A x) (hv : VarianceBound n (A-1)) :
    pr n (fun G => ¬ fewB n A x G) ≤ err n/4 := by
  let t := powN n ((1+x)/2 + 1/1000)
  obtain ⟨ht,hb⟩ := L47a hn h
  have hs := hv.2.trans hb
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  refine le_trans ?_ hs
  change mass (allG n) (fun G => ¬ fewB n A x G) * t^2 ≤ _
  unfold mass av
  rw [L7, div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro G _
  split
  next hg =>
    unfold fewB at hg
    rw [one_mul]
    apply pow_le_pow_left₀ ht.le
    linarith
  next => rw [zero_mul]; exact sq_nonneg _
section
open Finset Real
variable {S T U D R V Z:Block n}{K c:ℕ}{Q:Fam n}
theorem L48_s1 (v:ℕ)(a:80≤ v)(b:(fun m:ℕ=>2^m)^[5] v≤n):
 1≤(n:ℝ)∧10^18≤log n:=by
 have f (k:ℕ):v≤(fun m:ℕ=>2^m)^[k] v:=by
  induction k with
  | zero=>exact le_rfl
  | succ k ih=>
   rw [Function.iterate_succ_apply']
   exact ih.trans (Nat.lt_two_pow_self).le
 have c:(10^19:ℕ)≤(fun m:ℕ=>2^m)^[4] v:=by
  rw [Function.iterate_succ_apply']
  exact (by norm_num:(10^19:ℕ)≤2^80).trans
   (Nat.pow_le_pow_right (by decide) (a.trans (f 3)))
 rw [Function.iterate_succ_apply']at b
 have l:=log_two_gt_d9
 have p:0< log 2:=by positivity
 have e (m:ℕ)(r:10^19≤ m)(d:2^m≤n):1≤(n:ℝ)∧10^18≤log n:=by
  have d':(2:ℝ)^m≤n:=mod_cast d
  have j:=log_le_log (by positivity) d'
  rw [log_pow]at j
  refine ⟨(one_le_pow₀ (by norm_num:(1:ℝ)≤2)).trans d',?_⟩
  have g:(10:ℝ)^19≤ m:=mod_cast r
  linarith only [j,l,mul_le_mul_of_nonneg_right g p.le]
 exact e _ c b
theorem L48_s2 {a b c:ℝ}:a≤b→0≤c→c*a≤c*b:=mul_le_mul_of_nonneg_left
theorem L48_s3 {a b c:ℝ}:a≤b→0≤c→a*c≤b*c:=mul_le_mul_of_nonneg_right
set_option maxHeartbeats 1200000 in
theorem L48_s4 (b:cutoff≤n)(h:Sparse n A x):
 1≤(n:ℝ)∧10^18≤log n∧2≤A∧2*A≤n∧
 1100*(A:ℝ)≤powN n (1/100000)∧19999/10000*log n≤A*log 2:=by
 have l:=log_two_gt_d9
 have u:=log_two_lt_d9
 have p:0< log 2:=by positivity
 rw [cutoff]at b
 obtain ⟨f,t⟩:=L48_s1 10000 (by decide) b
 clear b
 have w:L n*log 2=log n:=div_mul_cancel₀ _ p.ne'
 have y:10^18≤L n:=(le_div_iff₀ p).mpr (by linarith)
 have z:1≤L n:=by linarith
 have a:=log_nonneg z
 have aux (v m:ℝ)(d:0<v)(e:0< m):log v≤v/m+m:=by
  have i:=log_le_sub_one_of_pos (div_pos d e)
  rw [log_div d.ne' e.ne']at i
  linarith only [i,log_le_sub_one_of_pos e]
 have G (v:ℝ)(d:0<v):=aux v (10^10) d (by positivity)
 have r:=G (L n) (by linarith)
 have m:0≤2*log (L n)/log 2:=by positivity
 have q:2*log (L n)/log 2≤L n/100000:=
  (div_le_iff₀ p).mpr (by nlinarith)
 obtain ⟨i,j⟩:=abs_le.mp h.1
 unfold g at i j
 have s:(2:ℝ)≤A:=by linarith
 have v:(A:ℝ)≤4*log n:=by nlinarith
 have a0:0<(A:ℝ):=by linarith
 have k:1100*(A:ℝ)≤powN n (1/100000):=by
  unfold powN
  have no:0<(n:ℝ):=by linarith
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow no]
  linarith [G (1100*A) (by positivity)]
 have v':(2:ℝ)*A≤n:=by
  refine le_trans (by linarith:(2:ℝ)*A≤1100*A) (k.trans ?_)
  exact (rpow_le_rpow_of_exponent_le f (by norm_num:1/100000≤(1:ℝ))).trans_eq (rpow_one _)
 refine ⟨f,t,mod_cast s,mod_cast v',k,?_⟩
 linarith [L48_s3 (by linarith:19999/10000*L n≤A) p.le]
theorem L48_s5 (b:cutoff≤n)(h:Sparse n A x)(d:typical n A H):
  4*(A:ℝ)*#(unionV H)≤powN n (1/1000+x):=by
 obtain ⟨v,t,u,_,w,_⟩:=L48_s4 b h
 clear b
 have p:0<(n:ℝ):=by linarith
 have a:(#(unionV H):ℝ)≤#H*(A:ℝ):=by
  exact_mod_cast card_biUnion_le_card_mul H id A (fun U j=>(d.1.2.1 U j).1.le)
 have e:=d.1.1
 rw [h.2.1]at e
 have f:=mul_self_le_mul_self (by positivity) w
 unfold powN at *
 rw [←rpow_add p]at f
 rw [rpow_add p]
 have g:8*(A:ℝ)^2≤(n:ℝ)^(1/1000:ℝ):=by
  linarith [sq_nonneg (A:ℝ),f.trans (rpow_le_rpow_of_exponent_le v
   (by norm_num:(1:ℝ)/100000+1/100000≤1/1000))]
 linarith only [L48_s2 a (Nat.cast_nonneg A),
  L48_s3 e (sq_nonneg (A:ℝ)),L48_s3 g
  (show 0≤(n:ℝ)^x by positivity)]
theorem L48_s6 (S T:Block n)(h:#S=#T):
  ∃ f:Fin n→Fin n,Function.Involutive f∧
   (∀ x,x∉S→x∉T→f x=x)∧S.image f=T:=by
 have he:#(S\T)=#(T\S):=by
  have g:=card_sdiff_add_card_inter S T
  have j:=card_sdiff_add_card_inter T S
  rw [inter_comm]at j
  omega
 let e:=equivOfCardEq he
 let f:=fun x=>if h:x∈S\T then (e ⟨x,h⟩).val else
  if h:x∈T\S then (e.symm ⟨x,h⟩).val else x
 have k (x:Fin n)(o:x∈S\T):f x=(e ⟨x,o⟩).val:=dif_pos o
 have p (x:Fin n)(o:x∈T\S):f x=(e.symm ⟨x,o⟩).val:=by
  unfold f;rw [dif_neg (by grind:x∉S\T),dif_pos o]
 have q:Function.Involutive f:=by
  intro x
  by_cases a:x∈S\T
  · rw [k _ a,p _ (e ⟨x,a⟩).property]
    simp
  by_cases b:x∈T\S
  · rw [p _ b,k _ (e.symm ⟨x,b⟩).property]
    simp
  simp only [f,dif_neg a,dif_neg b]
 refine ⟨f,q,fun x g j=>by simp [f,g,j],?_⟩
 apply eq_of_subset_of_card_le
 · intro y r
   obtain ⟨x,o,rfl⟩:=mem_image.mp r
   by_cases j:x∈T
   · simp [f,o,j]
   have d:=mem_sdiff.mpr ⟨o,j⟩
   rw [k x d]
   exact (mem_sdiff.mp (e ⟨x,d⟩).property).1
 rw [card_image_of_injective S q.injective,h]
theorem L48_s7 {α:Type} [DecidableEq α] {f:α→α}(a:Function.Involutive f)
  (S:Finset α):(S.image f).image f=S:=by
 rw [image_image,show f∘f=id from funext a,image_id]
theorem L48_s8 (r:Profile){f:Fin n→Fin n}
  (d:Function.Involutive f)(g:R.image f=R)
  {P:Fam n}(s:P∈shapes R K c r):
  P.image (image f)∈shapes R K c r:=by
 have t:=d.injective
 have u:=image_injective t
 simp only [shapes,bins,mem_filter,mem_univ,true_and,card_image_of_injective _ u,
  forall_mem_image,filter_image,card_image_of_injective _ t]at s⊢
 obtain ⟨⟨k,v,z,B⟩,E⟩:=s
 refine ⟨⟨?_,?_,z,B⟩,E⟩
 · intro U m V o e
   obtain ⟨U,a,rfl⟩:=mem_image.mp m
   obtain ⟨V,b,rfl⟩:=mem_image.mp o
   refine disjoint_left.mpr fun w F J=>?_
   obtain ⟨x,p,rfl⟩:=mem_image.mp F
   obtain ⟨y,q,j⟩:=mem_image.mp J
   exact disjoint_left.mp (k a b (fun h=>e (congrArg _ h))) p (t j▸q)
 · unfold unionV at v⊢
   rw [image_biUnion,←g,←v,biUnion_image]
   rfl
theorem L48_s9 (a:Q∈shapes R K c r)(i:ℕ):
  (((R\Z).powersetCard i).filter (fun S=>∃ U∈Q,S⊆U)).card≤K*c.choose i:=by
 simp only [shapes,bins,mem_filter]at a
 refine (card_le_card (show _⊆Q.biUnion (fun U=>U.powersetCard i) from ?_)).trans ?_
 · simp only [subset_iff,mem_filter,mem_powersetCard,mem_biUnion]
   grind
 rw [←a.1.2.2.2.1]
 exact card_biUnion_le_card_mul Q _ _ fun U b=>by
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ (a.1.2.2.2.2 U b).2
set_option maxHeartbeats 1200000 in
theorem L48_s10 (z:S⊆R\Z)(H:Fam n)(K c:ℕ)
  (r:Profile):
  let w:=fun Q:Fam n=>(2:ℝ)^(#(inside H∩inside Q∩pairs Z))
  (((R\Z).card.choose #S):ℝ)*
   (∑ Q∈shapes R K c r,if ∃ U∈Q,S⊆U then w Q else 0)≤
   K*(c.choose #S:ℝ)*∑ Q∈shapes R K c r,w Q:=by
 intro w
 let D:=shapes R K c r
 let F:=(R\Z).powersetCard #S
 let g:=fun (T:Block n)(Q:Fam n)=>if ∃ U∈Q,T⊆U then w Q else 0
 have B:#F=(R\Z).card.choose #S:=card_powersetCard _ _
 change (((R\Z).card.choose #S):ℝ)*(∑ Q∈D,g S Q)≤_
 rw [←B,←nsmul_eq_mul,←sum_const]
 have he (T:Block n)(J:T∈F):(∑ Q∈D,g S Q)=∑ Q∈D,g T Q:=by
  obtain ⟨J,L⟩:=mem_powersetCard.mp J
  unfold g D
  obtain ⟨f,j,fix,he⟩:=L48_s6 S T L.symm
  let g:=fun U:Block n=>U.image f
  let F:=fun Q:Fam n=>Q.image g
  have k:Function.Involutive g:=L48_s7 j
  have m:Function.Involutive F:=L48_s7 k
  have o {x}(N:x∈Z):f x=x:=fix x (by grind) (by grind)
  have p:R.image f=R:=by
   apply eq_of_subset_of_card_le _ (card_image_of_injective _ j.injective).ge
   intro v q
   obtain ⟨u,O,rfl⟩:=mem_image.mp q
   have:=j u
   grind
  have E (Q:Fam n)(U:Block n):(∃ V∈F Q,g U⊆V)↔∃ V∈Q,U⊆V:=by
   simp [F,g,image_subset_image_iff j.injective]
  have s (Q:Fam n):w (F Q)=w Q:=by
   suffices inside H∩inside (F Q)∩pairs Z=inside H∩inside Q∩pairs Z by
    unfold w;rw [this]
   ext e
   by_cases a:e∈pairs Z
   · obtain ⟨b,c⟩:=mem_powersetCard.mp a
     have d:g e=e:=image_congr (g:=id) (fun _ h=>o (b h)) |>.trans image_id
     have:=E Q e
     rw [d]at this
     simp only [mem_inter,inside,mem_biUnion,pairs,mem_powersetCard,c,and_true,this]
   simp [a]
  refine sum_bij (fun Q _=>F Q) (fun Q t=>L48_s8 r j p t)
   (fun _ _ _ _ y=>m.injective y)
   (fun Q t=>⟨F Q,L48_s8 r j p t,m Q⟩) ?_
  intro Q t
  have:=E Q S
  change g S=T at he
  rw [he]at this
  simp only [s,this]
 rw [sum_congr rfl he,sum_comm,mul_sum]
 refine sum_le_sum fun Q t=>?_
 unfold g
 rw [←sum_filter,sum_const,nsmul_eq_mul]
 have s:0≤w Q:=by unfold w;positivity
 exact L48_s3 (mod_cast L48_s9 (Z:=Z) t #S) s
theorem L48_s11 (b:V∈Q)(f:disj Q):
  let S:=V∩D∩unionV (component H U)
  (inside H∩inside Q∩pairs D).card≤(inside H∩pairs S).card+
   (inside H∩inside Q∩pairs (D\S)).card:=by
 intro S
 refine (card_le_card ?_).trans (card_union_le _ _)
 intro e he
 have g:=he
 simp only [mem_inter,inside,pairs,mem_biUnion,mem_powersetCard]at he
 obtain ⟨⟨⟨T,k,et,c⟩,W,m,ew,_⟩,ed,_⟩:=he
 by_cases a:∃ x∈e,x∈S
 · obtain ⟨x,o,h⟩:=a
   simp only [S,mem_inter,unionV,mem_biUnion,id]at h
   obtain ⟨⟨v,_⟩,J,p,xj⟩:=h
   unfold component at p
   obtain ⟨j,r⟩:=mem_filter.mp p
   have q:T∈component H U:=by
    unfold component
    exact mem_filter.mpr ⟨k,r.tail ⟨j,k,fun d=>disjoint_left.mp d xj (et o)⟩⟩
   have:V=W:=Classical.byContradiction fun ne=>disjoint_left.mp (f b m ne) v (ew o)
   subst W
   apply mem_union_left
   exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp g).1).1,
    mem_powersetCard.mpr ⟨subset_inter (subset_inter ew ed) (et.trans (subset_biUnion_of_mem id q)),c⟩⟩
 apply mem_union_right
 exact mem_inter.mpr ⟨(mem_inter.mp g).1,mem_powersetCard.mpr ⟨by grind,c⟩⟩
set_option maxHeartbeats 850000 in
theorem L48_s12 {t:Fin n}
  (s:U∈H)(v:t∈U)(y:t∈D)(z:D⊆R)
  (a:Q∈shapes R K c r):
  let C:=unionV (component H U)
  let w:=fun Z:Block n=>(2:ℝ)^(#(inside H∩inside Q∩pairs Z))
  w D≤w (D.erase t)+∑ i∈Icc 2 c,
   ∑ S∈(C.powersetCard i).filter (fun S=>S⊆D∧t∈S),
    (2:ℝ)^#(inside H∩pairs S)*(if ∃ V∈Q,S⊆V then w (D\S) else 0):=by
 intro C w
 let F:=fun i=>(C.powersetCard i).filter (fun S=>S⊆D∧t∈S)
 let p:=fun S:Block n=>
  (2:ℝ)^#(inside H∩pairs S)*(if ∃ V∈Q,S⊆V then w (D\S) else 0)
 have B (Z:Block n):0≤w Z:=by unfold w;positivity
 have pp' i (S:Block n)(_:S∈F i):0≤p S:=by
  unfold p w;split<;>positivity
 have ps (i:ℕ)(_:i∈Icc 2 c):=sum_nonneg (pp' i)
 unfold shapes bins at a
 simp only [mem_filter]at a
 have a':=a.1.2
 have b:t∈unionV Q:=by rw [a'.2.1];exact z y
 obtain ⟨V,d,f⟩:=mem_biUnion.mp b
 let S:=V∩D∩C
 have g:U∈component H U:=by
  unfold component;exact mem_filter.mpr ⟨s,.refl⟩
 have j:t∈S:=mem_inter.mpr ⟨mem_inter.mpr ⟨f,y⟩,
  mem_biUnion.mpr ⟨U,g,v⟩⟩
 have k:S⊆V:=by grind
 have m:S⊆D:=by grind
 have E:w D≤(2:ℝ)^#(inside H∩pairs S)*w (D\S):=by
  unfold w
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (L48_s11 (D:=D) (U:=U) d a'.1)
 rcases le_or_gt 2 #S with h|h
 · have J:#S∈Icc 2 c:=mem_Icc.mpr
    ⟨h,(card_le_card k).trans (a'.2.2.2 V d).2⟩
   have o:S∈F #S:=mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,m,j⟩
   have L:=(single_le_sum (pp' #S) o).trans (single_le_sum ps J)
   unfold p at L
   rw [if_pos (show ∃ V∈Q,S⊆V from ⟨V,d,k⟩)]at L
   exact (E.trans L).trans (le_add_of_nonneg_left (B _))
 have he:S={t}:=by
  ext u
  rw [mem_singleton]
  exact ⟨fun s=>card_le_one.mp (by omega:#S≤1) _ s _ j,fun e=>e▸j⟩
 have q:pairs S=∅:=card_eq_zero.mp (by rw [pairs,card_powersetCard,Nat.choose_eq_zero_of_lt h])
 rw [q,inter_empty,card_empty,pow_zero,one_mul,he,sdiff_singleton_eq_erase]at E
 exact E.trans (le_add_of_nonneg_right (sum_nonneg ps))
set_option maxHeartbeats 2400000 in
theorem L48_s13 (H:Fam n)(R:Block n)(K c:ℕ)(r:Profile)
  (J:K≤n)(L:c≤n)
  (d:∀ Z⊆unionV H,∀ i≤c,n.choose i≤2*((R\Z).card.choose i))
  (p:ℝ)(N:0≤p)
  (e:∀ U∈H,∀ i∈Icc 2 c,
   2*(n:ℝ)*(c.choose i:ℝ)*(∑ S∈(unionV (component H U)).powersetCard i,
    (2:ℝ)^#(inside H∩pairs S))≤p*n.choose i)
  (D:Block n)(f:D⊆unionV H)(g:D⊆R):
  (∑ Q∈shapes R K c r,(2:ℝ)^(#(inside H∩inside Q∩pairs D)))≤
   (#(shapes R K c r):ℝ)*exp (#D*(c:ℝ)*p):=by
 induction D using strongInductionOn with
 | _ D ih=>
  by_cases he:D.Nonempty
  · obtain ⟨t,O⟩:=he
    obtain ⟨U,h,P⟩:=mem_biUnion.mp (f O)
    let Y:=shapes R K c r
    let M:=(#Y:ℝ)*exp (((#D:ℝ)-1)*c*p)
    have j:0≤M:=by unfold M;positivity
    have T:∀ Z⊂D,(∑ Q∈shapes R K c r,
      (2:ℝ)^(#(inside H∩inside Q∩pairs Z)))≤M:=by
     intro Z k
     have sub:=k.1
     refine (ih Z k (sub.trans f) (sub.trans g)).trans ?_
     have m:(#Z:ℝ)+1≤#D:=by
      exact_mod_cast (show #Z+1≤#D from card_lt_card k)
     unfold M Y
     gcongr
     linarith
    let C:=unionV (component H U)
    have st (i:ℕ)(li:i∈Icc 2 c):
      (∑ Q∈Y,
       ∑ S∈(C.powersetCard i).filter (fun S=>S⊆D∧t∈S),
        (2:ℝ)^#(inside H∩pairs S)*
         (if ∃ V∈Q,S⊆V then (2:ℝ)^((inside H∩inside Q∩pairs (D\S)).card)
         else 0))≤p*M:=by
     have e:=e U h i li
     have W:=(mem_Icc.mp li).2
     have X:(0:ℝ)< n.choose i:=Nat.cast_pos.mpr (Nat.choose_pos (W.trans L))
     let w:=fun (Z:Block n)(Q:Fam n)=>
      (2:ℝ)^(#(inside H∩inside Q∩pairs Z))
     let E:=C.powersetCard i
     let F:=E.filter (fun S=>S⊆D∧t∈S)
     let a:=fun S:Block n=>(2:ℝ)^#(inside H∩pairs S)
     let b:=fun S:Block n=>∑ Q∈Y,if ∃ V∈Q,S⊆V then w (D\S) Q else 0
     have stp (S:Block n)(hs:S∈F):
       (n.choose i:ℝ)*b S≤2*(n:ℝ)*(c.choose i:ℝ)*M:=by
      obtain ⟨T',sub,O'⟩:=mem_filter.mp hs
      have L':=(mem_powersetCard.mp T').2
      have he:S⊆R\(D\S):=by grind
      have o:=L48_s10 he H K c r
      rw [L']at o
      have q:=d (D\S) (sdiff_subset.trans f) i W
      have s:(n.choose i:ℝ)≤2*((R\(D\S)).card.choose i:ℝ):=mod_cast q
      have u:0≤b S:=sum_nonneg fun _ _=>by unfold w;split<;>positivity
      refine (L48_s3 s u).trans ?_
      rw [mul_assoc]
      refine (L48_s2 o (by norm_num:(0:ℝ)≤2)).trans ?_
      rw [←mul_assoc,←mul_assoc]
      refine mul_le_mul ?_ (T _ (sdiff_ssubset sub ⟨t,O'⟩))
       (sum_nonneg fun _ _=>by positivity) (by positivity)
      have J':(K:ℝ)≤n:=Nat.cast_le.mpr J
      gcongr
     rw [sum_comm]
     apply le_of_mul_le_mul_left _ X
     rw [mul_sum]
     calc
      _≤∑ S∈F,a S*(2*(n:ℝ)*(c.choose i:ℝ)*M):=by
       refine sum_le_sum fun S v=>?_
       rw [←mul_sum,mul_left_comm]
       exact L48_s2 (stp S v) (by positivity)
      _≤∑ S∈E,a S*(2*(n:ℝ)*(c.choose i:ℝ)*M):=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun S _ _=>by unfold a;positivity)
      _≤_:=by
       rw [←sum_mul]
       change 2*(n:ℝ)*(c.choose i:ℝ)*(∑ S∈E,a S)≤p*n.choose i at e
       linarith only [L48_s3 e j]
    have snd:=sum_le_sum st
    rw [sum_comm]at snd
    refine (sum_le_sum (fun Q y=>
     L48_s12 (D:=D) (K:=K) (c:=c) (r:=r) h P O g y)).trans ?_
    rw [sum_add_distrib]
    refine (add_le_add (T _ (erase_ssubset O)) snd).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    have z:((c+1-2:ℕ):ℝ)≤c:=mod_cast (by omega:c+1-2≤c)
    rw [show (#D:ℝ)*c*p=(#D-1:ℝ)*c*p+c*p by ring,exp_add,←mul_assoc (#(shapes R K c r):ℝ)]
    change M+((c+1-2:ℕ):ℝ)*(p*M)≤M*exp (c*p)
    linarith only [L48_s3 z (mul_nonneg N j),L48_s2 (add_one_le_exp ((c:ℝ)*p)) j]
  rw [not_nonempty_iff_eq_empty.mp he]
  have B:pairs (∅:Block n)=∅:=card_eq_zero.mp (by rw [pairs,card_powersetCard];simp)
  simp [B]
theorem L48_s14 {N A:ℕ}(a:2*A≤n)
  (g:N≤n)(h:4*A*(n-N)≤n)(i:ℕ)(j:i≤A):
  n.choose i≤2*N.choose i:=by
 cases i with
 | zero=>simp
 | succ i=>
  have b (z:ℕ)(d:N+z≤n):(N+z).choose (i+1)≤N.choose (i+1)+z*n.choose i:=by
   induction z with
   | zero=>simp
   | succ z ih=>
    rw [←Nat.add_assoc,Nat.choose_succ_succ,add_mul,one_mul,Nat.succ_eq_add_one]
    have:=Nat.choose_le_choose i (show N+z≤n by omega)
    specialize ih (by omega)
    omega
  have e:=b (n-N) (by omega)
  rw [Nat.add_sub_of_le g]at e
  suffices 2*(n-N)*n.choose i≤n.choose (i+1) by linarith only [e,this]
  apply Nat.le_of_mul_le_mul_right _ (by omega:0< i+1)
  rw [Nat.choose_succ_right_eq,mul_comm (n.choose i)]
  have f:2*(n-N)*(i+1)≤n-i:=by
   have l:=Nat.sub_add_cancel (show i≤n by omega)
   nlinarith [Nat.mul_le_mul_left (2*(n-N)) j]
  nlinarith [Nat.mul_le_mul_right (n.choose i) f]
theorem L48_s15 (f:cutoff≤n)(h:Sparse n A x)(g:typical n A H)
  {P:Fam n}(j:P⊆H)(Z:Block n)(a:Z⊆unionV H)(i:ℕ)(k:i≤A-1):
  n.choose i≤2*((leftV P\Z).card.choose i):=by
 obtain ⟨b,_,d,d',_⟩:=L48_s4 f h
 have he:=L48_s5 f h g
 clear f
 have o:leftV H⊆leftV P\Z:=by
  have s:unionV P⊆unionV H:=by
   simp only [unionV,subset_iff,mem_biUnion];grind
  unfold leftV;grind
 have p:=card_le_card o
 rw [leftV,card_sdiff_of_subset (subset_univ _),
  card_univ,Fintype.card_fin]at p
 have e:n-#(leftV P\Z)≤#(unionV H):=by omega
 refine L48_s14 d'
  (by simpa using card_le_univ (leftV P\Z)) ?_ _ (by omega)
 have l:=he.trans ((rpow_le_rpow_of_exponent_le b
  (by linarith only [h.2.2.2]:1/1000+x≤1)).trans_eq (rpow_one _))
 exact (Nat.mul_le_mul_left _ e).trans (mod_cast l)
theorem L48_s16 (a:2*A≤n)(i:ℕ)(b:i≤A):
  n^i≤n.choose i*(2*A)^i:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have e:=Nat.choose_succ_right_eq n i
  specialize ih (by omega)
  rw [pow_succ,pow_succ]
  have f:n.choose i*n≤n.choose (i+1)*(2*A):=by
   nlinarith [Nat.mul_le_mul_left (n.choose i) (by omega:n≤2*(n-i)),
    Nat.mul_le_mul_left (n.choose (i+1)) b]
  nlinarith [Nat.mul_le_mul_right n ih,Nat.mul_le_mul_right ((2*A)^i) f]
theorem L48_s17 (f:typical n A H)(g:U∈H):
  (U∩unionV (H.erase U)).card≤1100:=by
 let F:=(component H U).erase U
 have sub:U∩unionV (H.erase U)⊆F.biUnion (fun V=>U∩V):=by
  simp only [subset_iff,unionV,mem_inter,mem_biUnion,mem_erase,id,F,component,mem_filter]
  rintro x ⟨a,V,⟨e,v⟩,b⟩
  exact ⟨V,⟨e,v,Relation.ReflTransGen.single ⟨g,v,fun d=>disjoint_left.mp d a b⟩⟩,a,b⟩
 refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1 ?_).trans ?_)
 · intro V h
   simp only [F,mem_erase,component,mem_filter]at h
   exact f.1.2.2 U g V h.2.1 h.1.symm
 rw [mul_one]
 exact (card_le_card (erase_subset _ _)).trans (f.1.2.1 U g).2
set_option maxHeartbeats 700000 in
theorem L48_s18 (j:typical n A H)(o:U∈H)(S:Block n):
  #(inside H∩pairs S)+(#(S∩U)-1100)*#(S\U)≤
   S.card.choose 2:=by
 let X:=(S∩U)\unionV (H.erase U)
 let Y:=S\U
 have d:#(S∩U)-1100≤#X:=by
  have f:=card_sdiff_add_card_inter (S∩U) (unionV (H.erase U))
  have h:=(card_le_card (show (S∩U)∩unionV (H.erase U)⊆U∩unionV (H.erase U) by grind)).trans (L48_s17 j o)
  unfold X
  omega
 have r:#(X×ˢY)≤#(pairs S\inside H):=by
  apply card_le_card_of_injOn (fun p:Fin n×Fin n=>{p.1,p.2})
  · rintro ⟨x,y⟩ h
    simp only [mem_coe,mem_product,X,Y,Finset.mem_sdiff,mem_inter,unionV,mem_biUnion,mem_erase,id]at h
    have q:x≠y:=by grind
    simp only [mem_coe,Finset.mem_sdiff,pairs,inside,mem_powersetCard,insert_subset_iff,
     singleton_subset_iff,mem_biUnion,card_pair q]
    grind
  rintro ⟨x,y⟩ h ⟨u,v⟩ k e
  change ({x,y}:Block n)={u,v} at e
  have a:x∈({u,v}:Block n):=by rw [←e];simp
  have b:y∈({u,v}:Block n):=by rw [←e];simp
  simp only [mem_coe,mem_product,X,Y,Finset.mem_sdiff,mem_inter,mem_insert,mem_singleton]at h k a b
  grind
 rw [card_product]at r
 have f:=card_sdiff_add_card_inter (pairs S) (inside H)
 rw [inter_comm,show #(pairs S)=S.card.choose 2 from card_powersetCard 2 S]at f
 have g:=(Nat.mul_le_mul_right #Y d).trans r
 unfold Y at g
 omega
theorem L48_s19 (C U:Block n)(i l:ℕ):
  ((C.powersetCard i).filter (fun S=>#(S\U)=l)).card≤
   U.card.choose (i-l)*C.card.choose l:=by
 let f:=fun S:Block n=>(S∩U,S\U)
 rw [←card_powersetCard,←card_powersetCard,←card_product]
 apply card_le_card_of_injOn f
 · intro S a
   have:=card_sdiff_add_card_inter S U
   simp only [mem_coe,mem_filter,mem_powersetCard]at a
   simp only [mem_coe,f,mem_product,mem_powersetCard]
   grind
 intro S _ T _ he
 simp only [f,Prod.mk.injEq]at he
 rw [←sdiff_union_inter S U,he.1,he.2,sdiff_union_inter]
theorem L48_s20 (e:typical n A H)(f:U∈H)
  (g:S⊆unionV (component H U)):
  ∃ V∈component H U,#S≤1100*#(S∩V):=by
 have a:U∈component H U:=by unfold component;exact mem_filter.mpr ⟨f,.refl⟩
 obtain ⟨V,b,d⟩:=exists_max_image (component H U)
  (fun V=>#(S∩V)) ⟨U,a⟩
 refine ⟨V,b,?_⟩
 have sub:S⊆(component H U).biUnion (fun W=>S∩W):=by
  simp only [unionV,subset_iff,mem_biUnion,mem_inter,id]at g⊢
  grind
 exact (card_le_card sub).trans
  ((card_biUnion_le_card_mul _ _ _ d).trans (Nat.mul_le_mul_right _ (e.1.2.1 U f).2))
theorem L48_s21 (i:ℕ)(a:i≤A):n.choose A≤n.choose i*n^(A-i):=(Nat.le_mul_of_pos_right _ (Nat.choose_pos a)).trans
  ((Nat.choose_mul a).le.trans (Nat.mul_le_mul_left _ ((Nat.choose_le_pow ..).trans
   (Nat.pow_le_pow_left (Nat.sub_le n i) _))))
set_option maxHeartbeats 2800000 in
theorem L48_s22 (b:cutoff≤n)(h:Sparse n A x)
  {i m l e F:ℕ}(u:2≤ i)(v:i≤A-1)(k:i≤1100*m)
  (he:e+(m-1100)*l≤ i.choose 2)(o:0<F)
  (f:F≤(1100*A)^i)(g:F≤(1100*A)^(A-i+2*l)):
  let z:=1100*(A:ℝ)
  2*(n:ℝ)*z*z*((A-1).choose i:ℝ)*F*2^e≤powN n (1/20-x)*n.choose i:=by
 intro z
 obtain ⟨B,t,a,c,w,y⟩:=L48_s4 b h
 clear b
 have p:0<(n:ℝ):=by linarith
 have a':(2:ℝ)≤A:=mod_cast a
 have q:0< z:=by unfold z;linarith
 have z2:=(log_le_log q w).trans_eq (log_rpow p _)
 have E:i≤A:=by omega
 have i2:(2:ℝ)≤ i:=mod_cast u
 have ia:(i:ℝ)+1≤A:=mod_cast (by omega:i+1≤A)
 have l2:=log_two_lt_d9.le
 have w2:0≤log 2:=by positivity
 have np (j:ℕ)(J:j≤n):(0:ℝ)< n.choose j:=mod_cast Nat.choose_pos J
 have ni:=np i (by omega)
 have na:=np A (by omega)
 have L:(0:ℝ)<(A-1).choose i:=mod_cast Nat.choose_pos v
 have qf:0<(F:ℝ):=by positivity
 have ac (j:ℕ):((A-1).choose j:ℝ)≤z^j:=
  by unfold z;exact_mod_cast (Nat.choose_le_pow (A-1) j).trans (Nat.pow_le_pow_left (by omega: A-1≤1100*A) _)
 have lf (j:ℕ)(J:F≤(1100*A)^j):log F≤j*log z:=
  (log_le_log qf (show (F:ℝ)≤z^j by unfold z;exact_mod_cast J)).trans_eq (log_pow ..)
 unfold powN
 rw [←log_le_log_iff (by positivity) (by positivity)]
 simp (disch:=positivity) only [log_mul,log_pow,log_rpow]
 have xi:=L48_s3 h.2.2.2 (by linarith:0≤log n)
 rcases le_total ((i:ℝ)*log 2) (3/2*log n) with j|j
 · have N:(e:ℝ)≤(i:ℝ)*(i-1)/2:=by
    rw [←Nat.cast_choose_two]
    exact_mod_cast (show e≤ i.choose 2 by omega)
   have O:=log_le_log L (ac i)
   have sr:=log_le_log (pow_pos p i)
    (show (n:ℝ)^i≤n.choose i*z^i by
     refine (show (n:ℝ)^i≤n.choose i*(2*A:ℝ)^i by exact_mod_cast L48_s16 c i E).trans ?_
     have:(2:ℝ)*A≤z:=by unfold z;linarith
     gcongr)
   simp (disch:=positivity) only [log_mul,log_pow]at O sr
   linarith only [O,sr,lf i f,t,l2,xi,i2,
    L48_s3 N w2,
    L48_s3 j (sub_nonneg.mpr i2),
    L48_s2 z2 (show 0≤2+3*(i:ℝ) by positivity),
    L48_s2 l2 (Nat.cast_nonneg i),
    mul_nonneg (sub_nonneg.mpr i2) (sub_nonneg.mpr t)]
 have r:=log_le_log na (show (n.choose A:ℝ)≤n.choose i*(n:ℝ)^(A-i) by
  exact_mod_cast L48_s21 i E)
 rw [log_mul ni.ne' (by positivity),log_pow,Nat.cast_sub E]at r
 have s:=h.2.1
 unfold nu powN d at s
 apply_fun log at s
 rw [log_mul na.ne' (by positivity),log_rpow (by norm_num),log_rpow p,Nat.cast_choose_two]at s
 have ac':=ac (A-1-i)
 rw [Nat.choose_symm v]at ac'
 have O:=log_le_log L ac'
 rw [log_pow,Nat.cast_sub v,Nat.cast_sub (by omega:1≤A),Nat.cast_one]at O
 have sf:=lf _ g
 rw [Nat.cast_add,Nat.cast_sub E,Nat.cast_mul,Nat.cast_ofNat]at sf
 have N:(e:ℝ)+((↑(m-1100:ℕ)):ℝ)*l≤(i:ℝ)*(i-1)/2:=by
  rw [←Nat.cast_choose_two]
  exact_mod_cast he
 have P:(i:ℝ)≤1100*m:=mod_cast k
 have T:(m:ℝ)≤((m-1100:ℕ):ℝ)+1100:=mod_cast (by omega:m≤ m-1100+1100)
 have ml:2*log z≤((m-1100:ℕ):ℝ)*log 2:=by
  linarith only [j,z2,t,l2,L48_s3 P w2,L48_s3 T w2]
 have W:0≤(A:ℝ)-i-1:=by linarith
 have z4:2*((A:ℝ)-i)+1≥0:=by linarith
 linarith only [s,r,O,sf,t,l2,z2,W,
  L48_s3 N w2,L48_s3 ml (Nat.cast_nonneg l),
  L48_s3 y W,L48_s3 j W,
  L48_s3 l2 W,mul_nonneg W (sub_nonneg.mpr t),
  L48_s2 z2 z4,y]
set_option maxHeartbeats 1500000 in
theorem L48_s23 (b:cutoff≤n)(h:Sparse n A x)(s:typical n A H)
  (U)(w:U∈H) (i)(y:i∈Icc 2 (A-1)):
  2*(n:ℝ)*((A-1).choose i:ℝ)*(∑ S∈(unionV (component H U)).powersetCard i,
   (2:ℝ)^#(inside H∩pairs S))≤powN n (1/20-x)*n.choose i:=by
 obtain ⟨u,v⟩:=mem_Icc.mp y
 let J:=component H U
 let C:=unionV J
 let z:=1100*(A:ℝ)
 let I:=J×ˢrange (i+1)
 let W:=fun S:Block n=>(2:ℝ)^#(inside H∩pairs S)
 let D:=C.powersetCard i
 let F:=fun a:Block n×ℕ=>D.filter fun S=>
  #(S\a.1)=a.2∧i≤1100*#(S∩a.1)
 have sub:D⊆I.biUnion F:=by
  intro S B
  obtain ⟨B,he⟩:=mem_powersetCard.mp B
  obtain ⟨V,d,E⟩:=L48_s20 s w B
  refine mem_biUnion.mpr ⟨(V,#(S\V)),mem_product.mpr ⟨d,mem_range.mpr ?_⟩,
   mem_filter.mpr ⟨mem_powersetCard.mpr ⟨B,he⟩,rfl,he▸E⟩⟩
  exact Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans_eq he)
 have sum:(∑ S∈D,W S)≤∑ a∈I,∑ S∈F a,W S:=by
  have t (S)(B:S∈D):W S≤∑ a∈I,if S∈F a then W S else 0:=by
   obtain ⟨a,k,B⟩:=mem_biUnion.mp (sub B)
   refine le_trans ?_ (single_le_sum (f:=fun j=>if S∈F j then W S else 0)
    (fun _ _=>by unfold W;split<;>positivity) k)
   rw [if_pos B]
  refine (sum_le_sum t).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a _=>?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
 let p:=2*(n:ℝ)*((A-1).choose i:ℝ)
 let q:=powN n (1/20-x)*n.choose i
 have pn:0≤p:=by unfold p;positivity
 have qn:0≤q:=by unfold q powN;positivity
 have a2:=(L48_s4 b h).2.2.1
 have iz:(#I:ℝ)≤z*z:=by
  unfold I z
  rw [card_product,card_range]
  exact_mod_cast Nat.mul_le_mul ((s.1.2.1 U w).2.trans (show 1100≤1100*A by omega))
   (show i+1≤1100*A by omega)
 have step (a)(k:a∈I):z*z*(p*∑ S∈F a,W S)≤q:=by
  obtain ⟨V,l⟩:=a
  by_cases e:(F (V,l)).Nonempty
  · obtain ⟨S,B,m⟩:=exists_max_image _ W e
    have f:=card_pos.mpr e
    obtain ⟨L,o,N⟩:=mem_filter.mp B
    have co:=(mem_powersetCard.mp L).2
    have r:=(mem_product.mp k).1
    unfold J component at r
    simp only [mem_filter]at r
    have k':=L48_s18 s r.1 S
    change #(S\V)=l at o
    rw [o,co]at k'
    have c:#C≤1100*A:=by
     refine (card_biUnion_le_card_mul J id A ?_).trans (Nat.mul_le_mul_right A (s.1.2.1 U w).2)
     intro V d
     simp only [J,component,mem_filter]at d
     exact (s.1.2.1 _ d.1).1.le
    have fc:(F (V,l)).card≤(1100*A)^i:=by
     refine (card_le_card (filter_subset _ D)).trans ?_
     unfold D
     rw [card_powersetCard]
     exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left c i)
    have ff:(F (V,l)).card≤(1100*A)^(A-i+2*l):=by
     have sub':F (V,l)⊆(C.powersetCard i).filter (fun T=>#(T\V)=l):=by
      simp only [F,D,subset_iff,mem_filter];grind
     have cc:=(card_le_card sub').trans (L48_s19 C V i l)
     have ll:l≤ i:=Nat.le_of_lt_succ (mem_range.mp (mem_product.mp k).2)
     rw [(s.1.2.1 V r.1).1,←Nat.choose_symm (show i-l≤A by omega)]at cc
     rw [show A-i+2*l=A-(i-l)+l by omega,pow_add]
     exact cc.trans (Nat.mul_le_mul ((Nat.choose_le_pow ..).trans
      (Nat.pow_le_pow_left (by omega) _)) ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left c _)))
    have g:=L48_s22 b h u v N k' f fc ff
    have u':=sum_le_sum m
    rw [sum_const,nsmul_eq_mul]at u'
    refine (L48_s2 (L48_s2 u' pn)
     (by positivity:0≤z*z)).trans ?_
    unfold W p z q
    refine le_trans ?_ g
    exact le_of_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty,mul_zero,mul_zero]
  exact qn
 refine (L48_s2 sum pn).trans ?_
 apply le_of_mul_le_mul_left _ (show 0< z*z by
  have:0<(A:ℝ):=mod_cast (by omega:0<A)
  unfold z;positivity)
 rw [mul_sum,mul_sum]
 refine (sum_le_sum step).trans ?_
 rw [sum_const,nsmul_eq_mul]
 exact L48_s3 iz qn
end
open Finset Real in
set_option maxHeartbeats 900000 in
theorem L48 (hn : cutoff ≤ n) (h : Sparse n A x) (ht : typical n A H)
    (j : ℕ) (hj : j ∈ maxSet H) (P : Fam n) (hp : P ∈ matchings H j)
    (k : ℕ) (hk : Win n k) (r : Profile) :
    av (shapes (leftV P) (k-j) (A-1) r) (fun Q => (2 : ℝ)^Ipair H Q)
      ≤ Real.exp (powN n (1/10)) := by
 have hs:=mem_powerset.mp (mem_filter.mp hp).1
 have hk':=(Nat.sub_le k j).trans hk.2.1
 let R:=leftV P
 let K:=k-j
 let D:=R∩unionV H
 have he (Q:Fam n) (hq:Q∈shapes R K (A-1) r):
     (2:ℝ)^Ipair H Q=(2:ℝ)^(#(inside H∩inside Q∩pairs D)):=by
   simp only [shapes,bins,mem_filter] at hq
   have eq:inside H∩inside Q∩pairs D=inside H∩inside Q:=by
     apply inter_eq_left.mpr
     rw [show D=unionV Q∩unionV H by rw [hq.1.2.2.1]]
     simp only [inside,pairs,unionV,subset_iff,mem_inter,mem_biUnion,mem_powersetCard,id]
     grind
   rw [eq,Ipair,rpow_natCast]
 obtain ⟨h1,_,_,hA,_⟩:=L48_s4 hn h
 have hh:=L48_s13 H R K (A-1) r hk' (by omega) (L48_s15 hn h ht hs)
   (powN n (1/20-x)) (by unfold powN;positivity) (L48_s23 hn h ht) D
   inter_subset_right inter_subset_left
 have ha:=L48_s5 hn h ht
 clear hn
 have hp:0 < (n:ℝ):=by linarith
 have pw:(#D:ℝ)*((A-1:ℕ):ℝ)*powN n (1/20-x)≤powN n (1/10):=by
   have d:#D*(A-1)≤4*A*#(unionV H):=by
     rw [mul_comm #D]
     exact Nat.mul_le_mul (by omega) (card_le_card inter_subset_right)
   have l:=(show (#D:ℝ)*((A-1:ℕ):ℝ)≤4*A*#(unionV H) by exact_mod_cast d).trans ha
   unfold powN at *
   refine (L48_s3 l (by positivity:0≤(n:ℝ)^(1/20-x))).trans ?_
   rw [←rpow_add hp]
   exact rpow_le_rpow_of_exponent_le h1 (by linarith)
 unfold av
 rw [sum_congr rfl he]
 by_cases hs:(shapes R K (A-1) r).Nonempty
 · rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr hs:
     (0:ℝ) < (shapes R K (A-1) r).card),mul_comm (exp _)]
   exact hh.trans (L48_s2 (exp_le_exp.mpr pw) (by positivity))
 rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,zero_div]
 exact (exp_pos _).le
def NoBoost (n A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ P ∈ matchings H j, ∀ k, Win n k → ∀ r : Profile,
    av (shapes (leftV P) (k-j) (A-1) r) (fun Q => (2 : ℝ)^Ipair H Q)
      ≤ Real.exp (powN n (1/10))
set_option maxHeartbeats 1300000 in
section
open Finset Real
lemma L49_s1 (m:ℕ) (h:0< m):
  m*log m-m≤log m.factorial∧log m.factorial≤ m*log m-m+1+log m:=by
 constructor
 ·have a:=pow_div_factorial_le_exp (m:ℝ) (by positivity) m
  rw[←log_le_iff_le_exp (by positivity),log_div (by positivity) (by positivity),log_pow] at a
  linarith
 induction m with
 | zero=>omega
 | succ m ih=>
  by_cases e:m=0
  ·subst m;norm_num
  have p:0<(m:ℝ):=by positivity
  have a:=log_le_sub_one_of_pos (show (0:ℝ)< m/(m+1:ℝ) by positivity)
  rw[log_div p.ne' (by positivity)] at a
  have b:=mul_le_mul_of_nonneg_right a (by positivity:(0:ℝ)≤ m+1)
  rw[sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity:(m:ℝ)+1≠0)] at b
  rw[Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  push_cast
  linarith[ih (by omega)]
set_option maxHeartbeats 800000 in
lemma L49_s2 (a:ℕ) (p:0<a) (h:(1000001:ℝ)*a≤n):
  let W:=a*(log n-log a+1)-(a:ℝ)*(a-1:ℝ)/2*log 2
  W-1-log a-a/10^6≤log (nu n a)∧log (nu n a)≤W:=by
 intro W
 have q:0<(a:ℝ):=by positivity
 have r:(a:ℝ)<n:=by linarith
 have t:=Nat.cast_le.mp r.le
 have u:0<(n:ℝ)-a:=by linarith
 have v:=q.trans r
 have c:=Nat.choose_pos t
 have l:log n-log ((n:ℝ)-a)≤1/10^6:=by
  rw[←log_div v.ne' u.ne']
  refine (log_le_sub_one_of_pos (div_pos v u)).trans ?_
  rw[sub_le_iff_le_add,div_le_iff₀ u];linarith
 have i:=Nat.pow_sub_le_descFactorial n a
 have j:=Nat.descFactorial_le_pow n a
 rw[Nat.descFactorial_eq_factorial_mul_choose] at i j
 have f:((n:ℝ)-a)^a≤(a.factorial:ℝ)*n.choose a:=by
  rw[←Nat.cast_sub t]
  exact_mod_cast (Nat.pow_le_pow_left (by omega:n-a≤n+1-a) a).trans i
 have g:(a.factorial:ℝ)*n.choose a≤(n:ℝ)^a:=by exact_mod_cast j
 have b:=log_le_log (by positivity) f
 have e:=log_le_log (by positivity) g
 rw[log_pow,log_mul (by positivity) (by positivity)] at b e
 unfold W nu d
 rw[log_mul (by positivity) (by positivity),log_rpow (by norm_num:(0:ℝ)<2),Nat.cast_choose_two]
 obtain ⟨y,z⟩:=L49_s1 a p
 constructor<;>nlinarith only[y,z,l,q,b,e]
set_option maxHeartbeats 5000000 in
lemma L49_s3 (hn:cutoff≤n) (h:Sparse n A x):
  1≤(n:ℝ)∧10^9≤log n∧10^7*log n≤powN n (1/10000)∧
  10000≤L n∧2≤A∧(A:ℝ)≤3*log n∧
  26/10≤(A:ℝ)-g n∧(A:ℝ)-g n≤37/10∧powN n (x+9999/10000)≤nu n (A-1):=by
 have l:10^9≤log n:=by
  let f:ℕ→ℕ:=fun i=>2^i
  suffices ∀ t:ℕ,40≤t→f^[5] t≤n→10^9≤log n from this 10000 (by decide) hn
  clear hn
  intro t ht hn
  have a (i:ℕ):i≤f i:=(Nat.lt_two_pow_self).le
  have b:10^10≤f t:=
   le_trans (by decide:10^10≤(2:ℕ)^40) (Nat.pow_le_pow_right (by decide) ht)
  have w (k:ℕ) (u:10^10≤k) (v:f k≤n):10^9≤log n:=by
   have y:(2:ℝ)^k≤n:=by change 2^k≤n at v;exact_mod_cast v
   have m:=log_le_log (by positivity) y
   rw[log_pow] at m
   have r:(10^10:ℝ)≤k:=by exact_mod_cast u
   nlinarith only[m,r,log_two_gt_d9]
  exact w (f (f (f (f t)))) (b.trans ((a _).trans ((a _).trans (a _)))) hn
 clear hn
 have o:=log_two_gt_d9
 have u:=log_two_lt_d9
 have d:0<log 2:=by linarith
 have r:0<log n:=by linarith
 have p:=(log_pos_iff (by positivity:0≤(n:ℝ))).mp r
 have e:=zero_lt_one.trans p
 have a:L n*log 2=log n:=div_mul_cancel₀ _ d.ne'
 have b:0<L n:=div_pos r d
 have i:10000≤L n:=by nlinarith only[u,a,b,l]
 have f:L n≤2*log n:=by nlinarith only[o,a,b]
 have t (z:ℝ) (hz:0<z):log z≤z/10^6+30:=by
  have k:=log_le_sub_one_of_pos (show 0<z/2^20 by positivity)
  rw[log_div hz.ne' (by positivity),log_pow] at k
  push_cast at k
  linarith
 have g1:=t (L n) b
 have g2:=log_nonneg (show 1≤L n by linarith)
 have s:10^7*log n≤powN n (1/10000):=by
  unfold powN
  rw[←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) r.ne',log_rpow e]
  linarith[t (10^7) (by norm_num),t _ r]
 have z:=s.trans (rpow_le_rpow_of_exponent_le p.le (by norm_num:(1:ℝ)/10000≤1))
 rw[rpow_one] at z
 have j:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g L;field_simp
 obtain ⟨g3,g4⟩:=abs_le.mp h.1
 have g5:199999/100000*log n≤(A:ℝ)*log 2:=by
  nlinarith only[g3,d,g1,f,l,u,j]
 have g6:(A:ℝ)*log 2≤200001/100000*log n:=by
  nlinarith only[g4,d,g2,l,u,j]
 have A0:0≤(A:ℝ):=by positivity
 have q:28/10*log n≤(A:ℝ):=by nlinarith only[g5,l,u,A0]
 have v:(A:ℝ)≤3*log n:=by nlinarith only[g6,l,o,A0]
 have hA:2≤A:=by exact_mod_cast (by linarith:(2:ℝ)≤A)
 have a0:0<(A:ℝ):=by linarith
 obtain ⟨x1,x2⟩:=h.2.2
 obtain ⟨c1,c2⟩:=L49_s2 A (by omega) (n:=n) (by linarith)
 rw[h.2.1,powN,log_rpow e] at c1 c2
 have Y (a b:ℝ) (p:0<a) (q:0<b) (t:a≤1.001*b):log a-log b≤0.001:=by
  have w:=log_le_sub_one_of_pos (div_pos p q)
  rw[log_div p.ne' q.ne'] at w
  linarith[(div_le_iff₀ q).mpr t]
 have b0:0<2*L n:=by positivity
 have y1:=Y _ _ a0 b0 (by apply le_of_mul_le_mul_right _ d;linarith)
 have y2:=Y _ _ b0 a0 (by apply le_of_mul_le_mul_right _ d;linarith)
 rw[log_mul (by norm_num) b.ne'] at y1 y2
 refine ⟨p.le,l,s,i,hA,v,?_,?_,?_⟩
 ·by_contra! bad
  have k:0.4≤log n-log A+1-((A:ℝ)-1)*log 2/2:=by
   nlinarith only[bad,d,o,u,j,y1,y2]
  nlinarith only[k,a0,l,r,g1,f,x2,c1,q,u,y1]
 ·by_contra! bad
  have k:log n-log A+1-((A:ℝ)-1)*log 2/2≤0.1:=by
   nlinarith only[bad,d,o,u,j,y1,y2]
  nlinarith only[k,a0,r,l,x1,c2,v]
 have k:0<A-1:=by omega
 have h1:((A-1:ℕ):ℝ)=A-1:=by rw[Nat.cast_sub (by omega),Nat.cast_one]
 have h2:A-1≤n:=by exact_mod_cast (show ((A-1:ℕ):ℝ)≤n by linarith)
 have h3:=Nat.choose_pos h2
 have h4:=(L49_s2 (A-1) k (n:=n) (by linarith)).1
 have h5:=log_le_log (by positivity) (show ((A-1:ℕ):ℝ)≤A by linarith)
 unfold powN
 rw[←log_le_log_iff (by positivity) (by unfold nu;positivity),log_rpow e]
 rw[h1] at h4 h5
 nlinarith only[h5,h4,c2,g5,v,l,u,a0]
set_option maxHeartbeats 1600000 in
lemma L49_s4 (R:Block n) (K c:ℕ) (f:ℕ→ℝ) (hf:∀ i,0≤f i):
  (K.factorial:ℝ)*(∑ P∈bins R K c,∏ U∈P,f U.card)≤
  R.card.factorial*(∑ i∈Icc 1 c,f i/i.factorial)^K:=by
 let W (P:Fam n):=∏ U∈P,f U.card
 have hw (P:Fam n):0≤W P:=prod_nonneg fun _ _=>hf _
 let Z:=∑ i∈Icc 1 c,f i/i.factorial
 have hz:0≤Z:=sum_nonneg fun i _=>div_nonneg (hf _) (by positivity)
 induction K generalizing R with
 | zero=>
  have h:bins R 0 c⊆{∅}:=fun P p=>
   mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp p).2.2.2.1)
  rw[pow_zero,mul_one,Nat.factorial,Nat.cast_one,one_mul]
  refine (sum_le_sum_of_subset_of_nonneg (f:=W) h (fun P _ _=>hw P)).trans ?_
  simpa [W] using (show (1:ℝ)≤R.card.factorial by exact_mod_cast Nat.factorial_pos _)
 | succ k ih=>
  let D:=bins R (k+1) c
  have e (P) (p:P∈D):((k+1:ℕ):ℝ)*W P=
    ∑ i∈Icc 1 c,∑ U∈R.powersetCard i,if U∈P then W P else 0:=by
   obtain ⟨_,r,a,b⟩:=(mem_filter.mp p).2
   have t:∀ U∈P,U.card∈Icc 1 c:=fun U u=>mem_Icc.mpr (b U u)
   rw[←a,←nsmul_eq_mul,←sum_const,←sum_fiberwise_of_maps_to t]
   refine sum_congr rfl fun i _=>?_
   rw[←sum_filter]
   congr 1
   ext U
   have z (u:U∈P):U⊆R:=by rw[←r];exact fun _ v=>mem_biUnion.mpr ⟨U,u,v⟩
   simp only[mem_filter,mem_powersetCard]
   grind
  rw[Nat.factorial_succ,Nat.cast_mul,mul_comm _ (k.factorial:ℝ),mul_assoc,mul_sum,
    sum_congr rfl e,sum_comm,mul_sum,pow_succ,←mul_assoc,
    mul_sum _ _ ((R.card.factorial:ℝ)*Z^k)]
  refine sum_le_sum fun i _=>?_
  rw[sum_comm,mul_sum]
  by_cases a:i≤R.card
  ·apply le_trans (b:=∑ _U∈R.powersetCard i,f i*((R.card-i).factorial*Z^k))
   ·refine sum_le_sum fun U u=>?_
    obtain ⟨s,t⟩:=mem_powersetCard.mp u
    have b:=ih (R\U)
    rw[card_sdiff_of_subset s,t] at b
    rw[←sum_filter]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (hf _))
    rw[mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let E:=D.filter fun P=>U∈P
    let g:=fun P:Fam n=>P.erase U
    have l:Set.LeftInvOn (insert U) g E:=fun P p=>insert_erase (mem_filter.mp p).2
    have m:E.image g⊆bins (R\U) k c:=by
     intro Q q
     obtain ⟨P,p,rfl⟩:=mem_image.mp q
     obtain ⟨p,v⟩:=mem_filter.mp p
     obtain ⟨d,r,h,j⟩:=(mem_filter.mp p).2
     refine mem_filter.mpr ⟨mem_univ _,fun _ x _ y=>d (mem_of_mem_erase x)
      (mem_of_mem_erase y),?_,by simp[g,card_erase_of_mem v,h],
      fun _ x=>j _ (mem_of_mem_erase x)⟩
     rw[←r]
     ext x
     have z (V) (w:V∈P) (a:V≠U) (h:x∈V):=disjoint_left.mp (d w v a) h
     simp only[g,unionV,mem_biUnion,id_eq,mem_erase]
     grind
    have o:=sum_le_sum_of_subset_of_nonneg (f:=W) m (fun P _ _=>hw P)
    rw[sum_image l.injOn] at o
    refine le_trans ?_ (mul_le_mul_of_nonneg_left o (hf _))
    rw[mul_sum,←t]
    exact le_of_eq (sum_congr rfl fun P p=>
     (mul_prod_erase P (fun V:Block n=>f V.card) (mem_filter.mp p).2).symm)
   rw[sum_const,nsmul_eq_mul,card_powersetCard,Nat.cast_choose ℝ a]
   change _≤R.card.factorial*Z^k*(f i/i.factorial)
   apply le_of_eq
   field_simp
  rw[not_nonempty_iff_eq_empty.mp (mt powersetCard_nonempty.mp a),sum_empty]
  exact mul_nonneg (by positivity) (div_nonneg (hf _) (by positivity))
lemma L49_s5 (P:Fam n):
  pr n (fun G=>proper G P)≤(2:ℝ)^(-((inside P).card:ℝ)):=by
 let C:=(allG n).filter (fun G=>proper G P)
 let D:=(inside P).powerset
 let f (z:Graph n×Fam n):Graph n:=
  {Adj:=fun u v=>z.1.Adj u v∨(u≠v∧{u,v}∈z.2)
   symm:=⟨by
    intro u v h
    rw[pair_comm]
    exact h.imp SimpleGraph.Adj.symm (fun a=>⟨a.1.symm,a.2⟩)⟩
   loopless:=⟨fun _ h=>h.elim z.1.irrefl (fun a=>a.1 rfl)⟩ }
 have m {z:Graph n×Fam n} (h:z∈C×ˢD) {u v:Fin n}
   (p:({u,v}:Block n)∈inside P):¬ z.1.Adj u v:=by
  obtain ⟨U,t,e⟩:=mem_biUnion.mp p
  have s:=(mem_powersetCard.mp e).1
  exact (mem_filter.mp (mem_product.mp h).1).2 U t
   u (s (by simp)) v (s (by simp))
 have s {z:Graph n×Fam n} (h:z∈C×ˢD):z.2⊆inside P:=
  mem_powerset.mp (mem_product.mp h).2
 have r {z w:Graph n×Fam n} (h:z∈C×ˢD) (k:w∈C×ˢD)
   (e:f z=f w):z.2⊆w.2:=by
  intro E x
  have b:=s h x
  obtain ⟨U,t,w1⟩:=mem_biUnion.mp b
  obtain ⟨u,v,d,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp w1).2
  have a:(f z).Adj u v:=Or.inr ⟨d,x⟩
  rw[e] at a
  exact (a.resolve_left (m k b)).2
 have i {z w:Graph n×Fam n} (h:z∈C×ˢD) (k:w∈C×ˢD)
   (e:f z=f w) {u v:Fin n} (a:z.1.Adj u v):w.1.Adj u v:=by
  have b:(f z).Adj u v:=Or.inl a
  rw[e] at b
  exact b.resolve_right (fun x=>m h (s k x.2) a)
 have l:(C×ˢD).card≤(allG n).card:=by
  apply card_le_card_of_injOn f (fun _ _=>mem_univ _)
  intro z h w k e
  refine Prod.ext (SimpleGraph.ext ?_) (ext fun _=>
   ⟨fun x=>r h k e x,fun x=>r k h e.symm x⟩)
  funext u v
  exact propext ⟨i h k e,i k h e.symm⟩
 unfold D allG at l
 rw[card_product,card_powerset,card_univ] at l
 unfold pr
 rw[rpow_neg (by norm_num:(0:ℝ)≤2),rpow_natCast,←one_div,
  div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 exact_mod_cast l
lemma L49_s6 (P:Fam n) (h:∀ U∈P,∀ V∈P,U≠V→(U∩V).card≤1):
  ((inside P).card:ℝ)=∑ U∈P,d U.card:=by
 have b:(P:Set (Block n)).PairwiseDisjoint pairs:=by
  intro U u V v d
  refine disjoint_left.mpr fun e x y=>?_
  have s:e⊆U∩V:=subset_inter (mem_powersetCard.mp x).1 (mem_powersetCard.mp y).1
  have he':=(card_le_card s).trans (h U u V v d)
  rw[(mem_powersetCard.mp x).2] at he'
  contradiction
 unfold inside
 rw[card_biUnion b,Nat.cast_sum]
 simp only[d,pairs,card_powersetCard]
lemma L49_s7 {α:Type} (s:Finset α) (Z:α→ℝ):
  (∑ a∈s,Z a)/s.card*s.card=∑ a∈s,Z a:=by
 by_cases he:s=∅
 ·simp[he]
 exact div_mul_cancel₀ _ (by simpa using he)
lemma L49_s8 (A:ℕ) (x:ℝ) (H Q:Fam n) (q:ℝ) (hq:0≤q):
  let V:=nu n (A-1)+powN n ((1+x)/2+1/1000)
  mass (fibers A H) (fun G=>fewB n A x G∧proper G Q)*pr n (fun G=>family A G=H)≤
  exp (q*V)*forcePhi A H Q univ q 0*pr n (fun G=>proper G (H∪Q)):=by
 intro V
 unfold mass pr fibers fiber forcePhi av allG
 rw[L7,←mul_div_assoc,←mul_div_assoc,mul_assoc (exp _),L49_s7,L49_s7]
 apply div_le_div_of_nonneg_right _ (by positivity)
 simp only[sum_filter,mul_sum,smallY,num,subset_univ,filter_true,zero_mul,add_zero]
 refine sum_le_sum fun G _=>?_
 by_cases t:family A G=H∧fewB n A x G∧proper G Q
 ·have s:proper G (H∪Q):=by
   intro U u
   rcases mem_union.mp u with a|a
   ·rw[←t.1] at a
    exact (mem_filter.mp a).2.2
   exact t.2.2 U a
  rw[if_pos t.1,if_pos t.2,if_pos s,if_pos t.1,←exp_add,one_le_exp_iff]
  have a:Y (A-1) G≤V:=t.2.1
  unfold Y at a
  nlinarith only[a,hq]
 split_ifs<;>first | positivity | grind
lemma L49_s9 (R:Block n) (K c:ℕ) (f:ℕ→ℝ) (hf:∀ i,0≤f i)
  (w:Fam n→ℝ) (C:ℝ) (h:∀ r,av (shapes R K c r) w≤C):
  (∑ P∈bins R K c,w P*∏ U∈P,f U.card)≤
   C*(∑ P∈bins R K c,∏ U∈P,f U.card):=by
 let I:=Icc 1 c
 let D:=bins R K c
 let r (P:Fam n) i:=if i∈I then (P.filter fun U=>U.card=i).card else 0
 have b:∀ P∈D,r P∈D.image r:=fun _ p=>mem_image_of_mem r p
 rw[←sum_fiberwise_of_maps_to b,
  ←sum_fiberwise_of_maps_to b (fun P=>∏ U∈P,f U.card),mul_sum]
 refine sum_le_sum fun s u=>?_
 have e:D.filter (fun P=>r P=s)=shapes R K c s:=by
  obtain ⟨Q,_,rfl⟩:=mem_image.mp u
  ext P
  simp only[D,shapes,mem_filter,funext_iff,r,I]
  grind
 rw[e]
 let W:=∏ i∈I,(f i)^(s i)
 have a (P) (p:P∈shapes R K c s):(∏ U∈P,f U.card)=W:=by
  simp only[shapes,bins,mem_filter] at p
  have v:∀ U∈P,U.card∈I:=fun U u=>mem_Icc.mpr (p.1.2.2.2.2 U u)
  rw[←prod_fiberwise_of_maps_to' v f]
  refine prod_congr rfl fun i j=>?_
  rw[prod_const,p.2 i j]
 have m:=mul_le_mul_of_nonneg_right (h s) (by positivity:0≤((shapes R K c s).card:ℝ))
 unfold av at m
 rw[L49_s7] at m
 rw[sum_congr rfl (fun P p=>congrArg (w P*·) (a P p)),sum_congr rfl a,
  sum_const,nsmul_eq_mul,←sum_mul,←mul_assoc]
 exact mul_le_mul_of_nonneg_right m (prod_nonneg fun i _=>pow_nonneg (hf _) _)
lemma L49_s10 {z q:ℝ} {c:ℕ} (u:1≤c) (h:0<z)
  (g:0≤q) (hq':q≤1):
  0<Hpoly c z∧0≤distSize c z c∧distSize c z c≤1∧
  (∑ i∈Icc 1 c,exp (i*log z-d i*log 2-
   q*(if i=c then 1 else 0))/i.factorial)≤
   Hpoly c z*exp (distSize c z c*(-q+q^2)):=by
 have a:c∈Icc 1 c:=mem_Icc.mpr ⟨u,le_rfl⟩
 have w:∀ i,0<wt z i:=fun i=>by unfold wt;positivity
 have b:wt z c≤Hpoly c z:=single_le_sum (fun i _=>(w i).le) a
 have p:=(w c).trans_le b
 refine ⟨p,div_nonneg (w c).le p.le,(div_le_iff₀ p).mpr (by rwa[one_mul]),?_⟩
 have m:exp (-q)-1≤ -q+q^2:=by
  have hq'':|-q|≤1:=by rwa[abs_neg,abs_of_nonneg g]
  linarith only[(abs_le.mp (abs_exp_sub_one_sub_id_le hq'')).2]
 have t (i:ℕ) (_:i∈Icc 1 c):
   exp (i*log z-d i*log 2-
    q*(if i=c then 1 else 0))/i.factorial=
    wt z i+(if i=c then wt z i*(exp (-q)-1) else 0):=by
  unfold wt
  rw[rpow_def_of_pos (by norm_num:(0:ℝ)<2)]
  rw[sub_eq_add_neg,exp_add,sub_eq_add_neg,exp_add,exp_nat_mul,exp_log h,
   mul_neg,mul_comm (log 2)]
  split<;>simp;ring
 rw[sum_congr rfl t,sum_add_distrib,sum_ite_eq',if_pos a]
 have l:=mul_le_mul_of_nonneg_left
  (add_one_le_exp (distSize c z c*(-q+q^2))) p.le
 refine le_trans ?_ l
 change Hpoly c z+_≤_
 rw[mul_add,←mul_assoc,distSize,mul_div_cancel₀ _ p.ne',mul_one]
 linarith only[mul_le_mul_of_nonneg_left m (w c).le]
lemma L49_s11 (m k:ℕ) (hm:0< m) (hk:0<k):
  (m.factorial:ℝ)/k.factorial≤
   exp (m*log m-m-k*log k+k+1+log m):=by
 rw[←log_le_iff_le_exp (by positivity),log_div (by positivity) (by positivity)]
 linarith[(L49_s1 m hm).2,(L49_s1 k hk).1]
lemma L49_s12 {α β γ:Type} (S:Finset α) (D:Finset β) (C:β→Finset γ)
  (E:α→Prop) (P:α→γ→Prop):
  av S (fun a=>if E a then ∑ i∈D,num (C i) (P a) else 0)=
   ∑ i∈D,∑ j∈C i,mass S (fun a=>E a∧P a j):=by
 simp only[av,mass,L7,←sum_div,sum_comm (t:=S)]
 congr 1
 refine sum_congr rfl fun a _=>?_
 by_cases e:E a<;>simp[e]
set_option maxHeartbeats 7000000 in
theorem L49 (hn : cutoff ≤ n) (h : Sparse n A x) (cat : Catalog n)
    (ht : typical n A H) (law : PoissonLaw n A) (hh : NoBoost n A H)
    (hp : UnrestrictedPhi A H) :
    FirstCost n A x H := by
 intro k hk j hj
 rw[L49_s12]
 have X:(0:ℝ)<(matchings H j).card:=
  Nat.cast_pos.mpr (card_pos.mpr (mem_filter.mp hj).2)
 rw[value,add_comm _ (log (matchings H j).card),add_assoc,
  exp_add (log (matchings H j).card),exp_log X,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun P hP=>?_
 let R:=leftV P
 let B:=A-1
 let K:=k-j
 have r:R.card=n-A*j:=by
  obtain ⟨s,e,d⟩:=mem_filter.mp hP
  have x:(P:Set (Block n)).PairwiseDisjoint id:=d
  have t (U) (u:U∈P):U.card=A:=(ht.1.2.1 U (mem_powerset.mp s u)).1
  unfold R leftV unionV
  rw[card_sdiff_of_subset (subset_univ _),card_biUnion x]
  simp only[id_eq,sum_congr rfl t,sum_const,e,card_univ,Fintype.card_fin]
  simp[mul_comm]
 rw[←r]
 obtain ⟨o,L0,s0,i,a,b,c,d1,b0⟩:=L49_s3 hn h
 clear hn
 have N:0<(n:ℝ):=by linarith only[o]
 have p:Params n R.card K B:=by
  rw[r]
  unfold K B
  have y:0<log n:=by linarith only[L0]
  have t:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
  have v:=(Nat.cast_le.mpr t).trans ht.1.1
  rw[h.2.1] at v
  have z:10000*log n*j≤n:=by
   have g:=rpow_le_rpow_of_exponent_le o (show 1/10000+x≤1 by linarith[h.2.2.2])
   rw[rpow_add N,rpow_one] at g
   unfold powN at s0 v
   nlinarith only[s0,v,g,y,Nat.cast_nonneg (α:=ℝ) j]
  have u:0<(k:ℝ):=Nat.cast_pos.mpr (by have:=hk.1;omega)
  have w:100≤ sqrt (L n):=(le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  obtain ⟨g,r⟩:=abs_le.mp (hk.2.2.trans (one_div_le_one_div_of_le (by norm_num) w))
  have m:(n:ℝ)≤4*log n*k:=(div_le_iff₀ u).mp (by linarith)
  have e:(1000:ℝ)*j≤k:=by
   apply le_of_mul_le_mul_left _ y;linarith
  have f:j<k:=Nat.cast_lt.mp (by linarith:(j:ℝ)<k)
  have x3:(0:ℝ)≤j:=by positivity
  have q:100*(A*j)≤n:=by
   exact_mod_cast (show 100*((A:ℝ)*j)≤n by
    nlinarith only[b,N,z,x3])
  have x0:0<(k:ℝ)-j:=by linarith
  have x1:=div_mul_cancel₀ (n:ℝ) u.ne'
  have x2:(n:ℝ)/k-1/100≤(n-(A:ℝ)*j)/(k-j:ℝ)∧(n-(A:ℝ)*j)/(k-j:ℝ)≤(n:ℝ)/k:=by
   rw[le_div_iff₀ x0,div_le_iff₀ x0]
   have a1:(n:ℝ)/k≤A:=by linarith
   have a2:(A:ℝ)≤(n:ℝ)/k+4:=by linarith
   constructor<;>nlinarith only[x1,x3,e,a1,a2]
  refine ⟨by omega,Nat.sub_le _ _,by omega,?_⟩
  rw[Nat.cast_sub (by omega:A*j≤n),Nat.cast_mul,Nat.cast_sub f.le,
   Nat.cast_sub (by omega:1≤A),Nat.cast_one,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩<;>linarith
 have n0:0<n:=by exact_mod_cast o
 have m:0<R.card:=by have:=p.1;omega
 have c:1≤B:=by unfold B;omega
 let z:=zeta R.card K B
 have l:0<z:=(epsilon_spec (cat _ _ _ p).1.exists).1
 let T:=topCount R.card K B
 let V:=nu n B
 let q:=T/V
 have g:K≤n:=(Nat.sub_le k j).trans hk.2.1
 have v:0<V:=lt_of_lt_of_le (by unfold powN;positivity) b0
 have D:=L49_s10 c l (le_refl (0:ℝ)) (by norm_num)
 have R0:0≤T:=mul_nonneg (Nat.cast_nonneg _) D.2.1
 have R1:T≤(n:ℝ):=(mul_le_of_le_one_right (Nat.cast_nonneg _) D.2.2.1).trans (Nat.cast_le.mpr g)
 have u:0≤q:=div_nonneg R0 v.le
 have E:q≤powN n (1/10000-x):=by
  apply (div_le_iff₀ v).mpr
  have i:0≤powN n (1/10000-x):=by unfold powN;positivity
  refine R1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b0 i))
  unfold powN
  rw[←rpow_add N,show 1/10000-x+(x+9999/10000)=1 by ring,rpow_one]
 have y:=h.2.2.1
 have w:q≤1:=E.trans (rpow_le_one_of_one_le_of_nonpos o (by linarith))
 let t:=powN n ((1+x)/2+1/1000)
 have f:q*t≤powN n (2491/10000):=by
  refine (mul_le_mul_of_nonneg_right E (by unfold t powN;positivity:0≤t)).trans ?_
  unfold t powN
  rw[←rpow_add N]
  exact rpow_le_rpow_of_exponent_le o (by linarith)
 have g2:T*q^2≤1:=by
  refine (mul_le_mul R1 (pow_le_pow_left₀ u E _) (sq_nonneg _) (by positivity)).trans ?_
  unfold powN
  have j:=rpow_le_one_of_one_le_of_nonpos o (show 1+(1/10000-x+(1/10000-x))≤0 by linarith)
  rwa[rpow_add N,rpow_add N,rpow_one,←sq] at j
 have M:=log_le_log (by positivity) (Nat.cast_le.mpr p.2.1:(R.card:ℝ)≤n)
 have A1 (a b:ℝ) (e:a≤b):powN n a≤powN n b:=rpow_le_rpow_of_exponent_le o e
 have i0:100*powN n (2491/10000)≤thinT n:=by
  refine (mul_le_mul_of_nonneg_right (show 100≤powN n (1/10000) by linarith)
   (by unfold powN;positivity:0≤powN n (2491/10000))).trans ?_
  unfold thinT powN
  rw[←rpow_add N]
  exact rpow_le_rpow_of_exponent_le o (by norm_num)
 let F (i:ℕ):=exp (i*log z-d i*log 2-q*(if i=B then 1 else 0))
 have aF:∀ i,0≤F i:=fun i=>(exp_pos _).le
 obtain ⟨i,_,_,s⟩:=L49_s10 c l u w
 let Z:=∑ j∈Icc 1 B,F j/j.factorial
 have h0:0≤Z:=sum_nonneg fun j _=>div_nonneg (aF j) (by positivity)
 have hZ:Z≤exp (log (Hpoly B z)+distSize B z B*(-q+q^2)):=by
  rw[exp_add,exp_log i]
  exact s
 have h1:(∑ P∈bins R K B,∏ U∈P,F U.card)≤(R.card.factorial:ℝ)/K.factorial*Z^K:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (K.factorial:ℝ)]
  exact L49_s4 _ _ _ _ aF
 have g1:=pow_le_pow_left₀ h0 hZ K
 rw[←exp_nat_mul] at g1
 have b:=(L49_s9 R K B F aF _ _ (hh j hj P hP k hk)).trans
  (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul (L49_s11 _ _ m p.2.2.1)
   g1 (pow_nonneg h0 _) (exp_pos _).le)) (exp_pos _).le)
 let C:=exp (log 2+q*t+q^2*V/2+powN n (1/10)-R.card*log z)
 refine le_trans ?_ ((mul_le_mul_of_nonneg_left b (show 0≤C from (exp_pos _).le)).trans ?_)
 ·rw[mul_sum]
  refine sum_le_sum fun Q e=>?_
  have y:=hp j hj P hP k hk Q e
  simp only[←r] at y
  let m:=exp (-nu n A)*(2:ℝ)^(-(H.card:ℝ)*d A)
  have a:0< m:=by unfold m;positivity
  have c:eps n≤1/2:=by unfold eps;linarith[show err n≤1/100 from min_le_left _ _]
  have D:=law H ht.1
  change |pr n (fun G=>family A G=H)-m|≤eps n*m at D
  have l:m/2≤pr n (fun G=>family A G=H):=by
   nlinarith only[(abs_le.mp D).1,c,a]
  apply le_of_mul_le_mul_right _ (by positivity:0< m/2)
  refine le_trans ?_ ((L49_s8 A x H Q q u).trans ?_)
  ·exact mul_le_mul_of_nonneg_left l (by unfold mass num;positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left y (exp_pos _).le)
   (L49_s5 (H∪Q)) (by unfold pr;positivity) (by positivity)).trans ?_
  obtain ⟨o,k,_⟩:=(mem_filter.mp e).2
  have a1:((inside H).card:ℝ)=H.card*d A:=by
   rw[L49_s6 H ht.1.2.2,←nsmul_eq_mul,←sum_const]
   exact sum_congr rfl fun U u=>by rw[(ht.1.2.1 U u).1]
  have a2:=L49_s6 Q (fun U u V v d=>by
   rw[disjoint_iff_inter_eq_empty.mp (o u v d)]
   simp)
  have a3:((inside (H∪Q)).card:ℝ)=H.card*d A+(∑ U∈Q,d U.card)-Ipair H Q:=by
   rw[show inside (H∪Q)=inside H∪inside Q from union_biUnion,eq_sub_iff_add_eq,←a1,←a2]
   unfold Ipair
   exact_mod_cast card_union_add_card_inter (inside H) (inside Q)
  have a4:(∑ U∈Q,(U.card:ℝ))=R.card:=by
   unfold R
   rw[←Nat.cast_sum,←k,unionV,card_biUnion (show (Q:Set (Block n)).PairwiseDisjoint id from o)]
   rfl
  have a5:m/2=m*exp (-log 2):=by rw[exp_neg,exp_log (by norm_num),div_eq_mul_inv]
  unfold C F
  rw[a3,a5,←exp_sum,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,←mul_sum,a4,sum_boole]
  simp only[num,m,q,T,V,K,B,t,rpow_def_of_pos (by norm_num:(0:ℝ)<2),←exp_add,exp_le_exp]
  ring_nf;exact le_rfl
 unfold C
 rw[←exp_add,←exp_add,←exp_add,exp_le_exp,Dscore,S]
 have e:q^2*V/2-T*q= -T^2/(2*V):=by unfold q;field_simp;ring
 rw[neg_div] at e
 simp only[q,T,V,K,B,z,topCount] at f g2 e ⊢
 linarith only[f,g2,e,L0,s0,i0,M,log_two_lt_d9,A1 (1/10000) (1/10) (by norm_num),
  A1 (1/10) (2491/10000) (by norm_num)]
end
theorem L50_aux1 (G : Graph n) :
    ∃ R : Fam n, disj R ∧ unionV R = Finset.univ ∧ R.card = chi G ∧
      proper G R ∧ ∀ U ∈ R, 1 ≤ U.card := by
  obtain ⟨C⟩ : G.Colorable (chi G) :=
    SimpleGraph.colorable_chromaticNumber G.colorable_of_fintype
  let D := Finset.univ.image (fun v => C v)
  let F := fun c : Fin (chi G) => Finset.univ.filter fun v => C v = c
  have mem (v : Fin n) : C v ∈ D := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have occ (c : Fin (chi G)) (hc : c ∈ D) : (F c).Nonempty := by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hc
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have inj : Set.InjOn F (D : Set (Fin (chi G))) := by
    intro c hc d _ he
    obtain ⟨v,hv⟩ := occ c hc
    have hv' : v ∈ F d := he ▸ hv
    exact (Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv').2
  have ct : D.card = chi G := by
    let col : G.Coloring D := SimpleGraph.Coloring.mk (fun v => ⟨C v,mem v⟩)
      (fun {v w} ha h => C.valid ha (congrArg Subtype.val h))
    have hle := ENat.toNat_le_of_le_natCast
      (SimpleGraph.chromaticNumber_le_iff_colorable.mpr col.colorable)
    rw [Fintype.card_coe] at hle
    have hge := Finset.card_le_univ D
    rw [Fintype.card_fin] at hge
    exact Nat.le_antisymm hge hle
  refine ⟨D.image F,?_,?_,(Finset.card_image_of_injOn inj).trans ct,?_,?_⟩
  · intro U hU V hV hne
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hV
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    exact hne (congrArg F ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv').2))
  · ext v
    exact iff_of_true (Finset.mem_biUnion.mpr
      ⟨F (C v),Finset.mem_image.mpr ⟨C v,mem v,rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩) (Finset.mem_univ v)
  · intro U hU
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hU
    exact fun _ hv _ hw ha =>
      C.valid ha ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
  · intro U hU
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.card_pos.mpr (occ c hc)
theorem L50_aux2 (ha : 3 ≤ A) {G : Graph n} (ht : regular n A (family A G))
    {U : Block n} (hu : indep G U) : U.card ≤ A := by
  by_contra! h
  obtain ⟨T,hT⟩ := Finset.powersetCard_nonempty.mpr (show A+1 ≤ U.card from h)
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hT
  have hem (u : Fin n) (h : u ∈ T) : T.erase u ∈ family A G := by
    unfold family
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [Finset.card_erase_of_mem h,hc,Nat.add_sub_cancel], ?_⟩
    exact fun v hv w hw => hu v (hs (Finset.mem_of_mem_erase hv))
      w (hs (Finset.mem_of_mem_erase hw))
  obtain ⟨u,hU⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hU' := Finset.card_erase_of_mem hU
  obtain ⟨v,hV⟩ := Finset.card_pos.mp (show 0 < (T.erase u).card by omega)
  have hne : T.erase u ≠ T.erase v :=
    fun he => Finset.notMem_erase _ _ (show v ∈ T.erase v from he ▸ hV)
  have sub : (T.erase u).erase v ⊆ T.erase u ∩ T.erase v := by
    intro i hi
    obtain ⟨hv,hi⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_inter.mpr ⟨hi,Finset.mem_erase.mpr ⟨hv,Finset.mem_of_mem_erase hi⟩⟩
  have hb := (Finset.card_le_card sub).trans
    (ht.2.2 _ (hem u hU) _ (hem v (Finset.mem_of_mem_erase hV)) hne)
  rw [Finset.card_erase_of_mem hV] at hb
  omega
theorem L50_aux3 (ha : 3 ≤ A) {G : Graph n} (ht : regular n A (family A G)) :
    ∃ j ∈ maxSet (family A G), j ≤ chi G ∧ ∃ P ∈ matchings (family A G) j,
      ∃ Q ∈ bins (leftV P) (chi G - j) (A-1), proper G Q := by
  obtain ⟨R,hd,hc,hk,hp,hn⟩ := L50_aux1 G
  let P := R.filter (fun U => U.card = A)
  let Q := R.filter (fun U => ¬ U.card = A)
  have sp : P ⊆ R := Finset.filter_subset _ _
  have sq : Q ⊆ R := Finset.filter_subset _ _
  have sh : P ⊆ family A G := by
    intro U hU
    unfold family
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨(Finset.mem_filter.mp hU).2,hp U (sp hU)⟩
  have pm : P ∈ matchings (family A G) P.card :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sh, rfl, fun _ h _ h' => hd (sp h) (sp h')⟩
  have pm' : P.card ∈ maxSet (family A G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.card_le_card sh)),P,pm⟩
  refine ⟨_,pm',(Finset.card_le_card sp).trans_eq hk,P,pm,Q,?_,fun U hU => hp U (sq hU)⟩
  unfold bins
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨fun _ h _ h' => hd (sq h) (sq h'),?_,?_,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => ?_⟩
      obtain ⟨V,hV,hv'⟩ := Finset.mem_biUnion.mp hh
      have hne : U ≠ V := by
        rintro rfl
        exact (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hV).2
      exact Finset.disjoint_left.mp (hd (sq hU) (sp hV) hne) hv hv'
    · intro hv
      have hv' : v ∈ unionV R := by rw [hc]; exact Finset.mem_univ _
      obtain ⟨U,hU,hv'⟩ := Finset.mem_biUnion.mp hv'
      refine Finset.mem_biUnion.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,fun he => ?_⟩,hv'⟩
      exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_biUnion.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,he⟩,hv'⟩)
  · have he : P.card + Q.card = R.card :=
      Finset.card_filter_add_card_filter_not (fun U : Block n => U.card = A)
    omega
  · intro U hU
    have ht' := L50_aux2 ha ht (hp U (sq hU))
    have hne : U.card ≠ A := (Finset.mem_filter.mp hU).2
    exact ⟨hn U (sq hU), by omega⟩
theorem L50_aux4 {α ι : Type} (s : Finset α) (I : Finset ι) (f : ι → α → ℝ)
    (P : α → Prop) (d : ℝ) (hd : 0 ≤ d)
    (hf : ∀ i ∈ I, ∀ a, 0 ≤ f i a)
    (he : ∀ a ∈ s, P a → ∃ i ∈ I, 1 ≤ f i a ∧ av s (f i) ≤ d) :
    mass s P ≤ I.card * d := by
  let J := I.filter (fun i => av s (f i) ≤ d)
  have hm : ∀ a ∈ s, (if P a then (1:ℝ) else 0) ≤ ∑ i ∈ J, f i a := by
    intro a ha
    have hp : ∀ i ∈ J, 0 ≤ f i a := fun i hi => hf i (Finset.mem_filter.mp hi).1 a
    split
    next h =>
      obtain ⟨i,hi,hv,hh⟩ := he a ha h
      exact hv.trans (Finset.single_le_sum hp (Finset.mem_filter.mpr ⟨hi,hh⟩))
    next => exact Finset.sum_nonneg hp
  unfold mass
  rw [L7]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hm) (by positivity)).trans ?_
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ ≤ ∑ _i ∈ J, d := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ = J.card * d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hd
theorem L50_aux5 (hn : cutoff ≤ n) :
    ((n:ℝ)+1)^2 * Real.exp (-(thinT n)/2) ≤ err n / 2 := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  have he := (L47a_aux2 hn).2.2.2.2
  have hb := L47a_aux3 hn
  clear hn
  have ht : 1 ≤ Real.log n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 100000000 * Real.log n ^ 6 ≤ thinT n :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have ht' : 100 * Real.log n ≤ thinT n := by
    linarith [pow_le_pow_right₀ ht (by decide : 1 ≤ 6)]
  have hw : 0 < Real.log n := by linarith
  have hz : Real.log ((n:ℝ)+1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [he, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    Real.log_div (by positivity) (by norm_num),Real.log_div one_pos.ne' hw.ne', Real.log_one]
  push_cast
  linarith only [hz,Real.log_two_lt_d9,ht',ht,Real.log_le_self hw.le]
theorem L50 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hg : pr n (fun G => ¬ typical n A (family A G)) ≤ err n/4)
    (hy : pr n (fun G => ¬ fewB n A x G) ≤ err n/4)
    (hf : ∀ H, typical n A H → FirstCost n A x H) :
    Necessary (thin n A) (thinT n) := by
  have ha := (L47a_aux4 hn h.1).1
  let bad := fun G : Graph n => Win n (chi G) ∧ thin n A G (chi G) < -thinT n
  let event := fun G : Graph n => typical n A (family A G) ∧ fewB n A x G ∧ bad G
  have mainbd : pr n event ≤ err n/2 := by
    apply L8 (family A)
    intro H _
    let I := Finset.range (n+1) ×ˢ Finset.range (n+1)
    let f := fun (i : ℕ × ℕ) (G : Graph n) =>
      if fewB n A x G then
        ∑ P ∈ matchings H i.2, num (bins (leftV P) (i.1-i.2) (A-1)) (proper G)
      else 0
    have hp : ∀ i ∈ I, ∀ G, 0 ≤ f i G := by
      intro i _ G
      unfold f
      split
      · exact Finset.sum_nonneg fun _ _ => by unfold num; positivity
      exact le_rfl
    refine (L50_aux4 _ I f event (Real.exp (-(thinT n)/2)) (Real.exp_pos _).le hp ?_).trans ?_
    · intro G hG he
      obtain ⟨ht,hb,hk,hu⟩ := he
      unfold fiber at hG
      simp only [Finset.mem_filter] at hG
      have heq : family A G = H := hG.2
      subst H
      obtain ⟨j,hj,hj0,P,hP,Q,hQ,hq⟩ := L50_aux3 ha ht.1
      have hk' := hk.2.1
      have hj' := hj0.trans hk'
      refine ⟨(chi G,j),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk'),
          Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj')⟩,?_,?_⟩
      · unfold f
        rw [if_pos hb]
        refine le_trans ?_ (Finset.single_le_sum (f := fun R : Fam n =>
          num (bins (leftV R) (chi G-j) (A-1)) (proper G))
          (fun _ _ => by unfold num; positivity) hP)
        unfold num
        exact_mod_cast Finset.card_pos.mpr
          (show ((bins (leftV P) (chi G-j) (A-1)).filter (proper G)).Nonempty from
            ⟨Q,Finset.mem_filter.mpr ⟨hQ,hq⟩⟩)
      · refine (hf _ ht _ hk j hj).trans (Real.exp_le_exp.mpr ?_)
        unfold thin Uthin at hu
        rw [if_pos ht] at hu
        have hle : value A (chi G) (family A G) j ≤ sparseD A (chi G) (family A G) := by
          unfold sparseD
          rw [dif_pos (show (maxSet (family A G)).Nonempty from ⟨j,hj⟩)]
          exact Finset.le_sup' _ hj
        linarith only [hu,hle]
    · unfold I
      rw [Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← sq]
      exact L50_aux5 hn
  change pr n bad ≤ _
  refine (L1 (B := fun G => (¬typical n A (family A G) ∨ ¬fewB n A x G) ∨ event G)
    ?_).trans ((L2 _ _).trans ?_)
  · intro G hG
    by_cases ht : typical n A (family A G)
    · by_cases hb : fewB n A x G
      · exact Or.inr ⟨ht,hb,hG⟩
      exact Or.inl (Or.inr hb)
    exact Or.inl (Or.inl ht)
  · exact (add_le_add ((L2 _ _).trans (add_le_add hg hy)) mainbd).trans (by linarith)

open OMA.R_erdos_1156_R3_H2_R1 (trialRecords)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma trialNonempty (n A k : ℕ) (H : Fam n) :
    (Classical.choose (trialRecords n A k H)).Nonempty ↔
    Catalog n ∧ PoissonLaw n A ∧ ∃ j r,
      Base n k ∧ typical n A H ∧ (fibers A H).Nonempty ∧ j ∈ maxSet H ∧
      thinT n ≤ value A k H j ∧ value A k H j = sparseD A k H ∧
      ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750) ∧
      ProfileOK n (n-A*j) (k-j) (A-1) r :=
  (Classical.choose_spec (trialRecords n A k H)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem sparseStep : OMA.R_erdos_1156_R3_H2_R1.H1 := by
  intro n A x hn logN center ha hx lo hi
  have h : Sparse n A x := ⟨ha, hx, lo, hi⟩
  intro budget win prob t
  have cat := L25 hn
  have hl := L31 hn h L30b
  obtain ⟨law,hg⟩ := L33 hn h hl (L32 hn h)
  have hd := L34 hn h cat
  have hb : |((A-1 : ℕ) : ℝ) - g n| ≤ 6 := by
    have hm : ((A-1 : ℕ) : ℝ) + 1 ≥ (A : ℝ) := by exact_mod_cast (by omega : A-1+1 ≥ A)
    have hu : ((A-1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
    obtain ⟨h₁,h₂⟩ := abs_le.mp h.1
    rw [abs_le]; constructor <;> linarith
  have nec := L50 hn h hg (L47 hn h (L20 hn hb))
    (fun H ht => L49 hn h cat ht hl (L48 hn h ht) (L40b hn h L30b ht cat))
  refine ⟨thin n A, L17 hn, nec, L35 hd,
    L37 law (L36a hn h) hg (fun _ hk => L36 hn h hd hk), ?_⟩
  intro conditional
  change Enough (thin n A) (thinT n)
  intro k hk
  have h0 := L11 n
  nth_rw 1 [← add_halves (err n)]
  apply L10 (family A) _ (typical n A) _ (by linarith) (by linarith)
  intro H he ht
  by_cases high : thinT n ≤ sparseD A k H
  · obtain ⟨j,r,u⟩ := L38 hn h cat hd hk ht he high
    have active : (Classical.choose (trialRecords n A k H)).Nonempty :=
      (trialNonempty n A k H).mpr
        ⟨cat, hl, j, r, u.hk, u.ht, u.he, u.hj, u.high, u.best, u.unused, u.profile⟩
    have small : mass (fibers A H) (fun G => k < chi G) ≤ err n / 2 :=
      conditional k H active
    refine le_trans ?_ small
    unfold mass
    rw [L7, L7]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro G _
    by_cases hc : k < chi G
    · rw [if_pos hc]
      split <;> norm_num
    · rw [if_neg hc, if_neg (show ¬ (thinT n ≤ thin n A G k ∧ k < chi G) from fun he => hc he.2)]
  unfold mass
  rw [L7]
  have heq : ∀ G ∈ fiber (family A) H, ¬ (thinT n ≤ thin n A G k ∧ k < chi G) := by
    intro G hG hbad
    have hs := hbad.1
    unfold thin Uthin at hs
    simp only [fiber, Finset.mem_filter] at hG
    rw [hG.2, if_pos ht] at hs
    exact high hs
  refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (by linarith)
  exact Finset.sum_nonpos fun G hG => le_of_eq (if_neg (heq G hG))

end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R3_H2_R1.H1 := OMA.S_erdos_1156.sparseStep
